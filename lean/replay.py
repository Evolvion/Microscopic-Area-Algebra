#!/usr/bin/env python3
"""Offline, from-source compilation, declaration audit and kernel replay.

Run after installing the pinned Lake dependencies and their compiled objects.
Only a successful fresh replay replaces REPLAY.json. Use --check-hashes
without Lean, or --verify-record to repeat the checks without writing.
"""

from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PROJECT = "AreaAlgebra"
RECORD = ROOT / "REPLAY.json"
PDF = ROOT.parent / "Microscopic-Area-Algebra.pdf"
PIN = (ROOT / "lean-toolchain").read_text().strip()
ELAN_NAME = PIN.replace("/", "--").replace(":", "---")
ELAN_HOME = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
BANNED = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b|"
                    r"\bset_option\s+(?:warningAsError|linter\.\w+)\s+false")


def without_comments(source):
    """Remove nested Lean block comments and end-of-line comments."""
    depth = 0
    for line in source.splitlines():
        content = []
        i = 0
        while i < len(line):
            if line.startswith("/-", i):
                depth += 1
                i += 2
            elif depth and line.startswith("-/", i):
                depth -= 1
                i += 2
            elif not depth and line.startswith("--", i):
                break
            else:
                if not depth:
                    content.append(line[i])
                i += 1
        yield "".join(content).strip()
    if depth:
        raise ValueError("Unclosed Lean comment")


def modules(root):
    return [root / f"{PROJECT}.lean", *sorted((root / PROJECT).rglob("*.lean"))]


def snapshot(dest=None):
    """Hash the exact input bytes, optionally staging those bytes for compilation."""
    paths = modules(ROOT) + [ROOT / name for name in (
        "Audit.lean", "replay.py", "lean-toolchain", "lakefile.toml", "lake-manifest.json")]
    files = {}
    for path in sorted(paths, key=lambda p: p.relative_to(ROOT).as_posix()):
        name = path.relative_to(ROOT).as_posix()
        data = path.read_bytes()
        files[name] = sha256(data).hexdigest()
        if dest is not None:
            target = dest / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
    lines = "".join(f"{digest}  {name}\n" for name, digest in files.items())
    return {"inputs_sha256": sha256(lines.encode("utf-8")).hexdigest(),
            "companion_pdf_sha256": sha256(PDF.read_bytes()).hexdigest() if PDF.is_file() else None,
            "files_sha256": files}


def match_hashes(expected, actual):
    if expected == actual:
        return
    before, after = expected["files_sha256"], actual["files_sha256"]
    changed = sorted(name for name in before.keys() | after.keys()
                     if before.get(name) != after.get(name))
    if expected["companion_pdf_sha256"] != actual["companion_pdf_sha256"]:
        changed.append(PDF.name)
    raise SystemExit("Replay input mismatch: " + (", ".join(changed) or "combined SHA-256"))


def project(root=ROOT):
    """Graph plus a source inventory, independently verified against Audit.lean."""
    graph, statements = {}, set()
    for path in modules(root):
        name = ".".join(path.relative_to(root).with_suffix("").parts)
        graph[name] = []
        ns = []
        for line in without_comments(path.read_text()):
            if BANNED.search(line):
                raise ValueError(f"{path.name}: forbidden proof shortcut or option: {line}")
            if line.startswith("import "):
                mod = line.split()[1]
                if mod.startswith(PROJECT + "."):
                    graph[name].append(mod)
                elif not mod.startswith("Mathlib."):
                    raise ValueError(f"{path.name}: unregistered import {mod}")
            elif line.startswith("namespace "):
                ns.append(line.split()[1])
            elif line.startswith("end ") and ns and line.split()[1] == ns[-1]:
                ns.pop()
            elif match := re.match(r"^(?:@\[[^]]+\]\s+)?(?:theorem|lemma)\s+(\S+)", line):
                statements.add(".".join([*ns, match[1]]))
        if ns:
            raise ValueError(f"{path.name}: unclosed namespaces {ns}")
    missing = {m for deps in graph.values() for m in deps} - graph.keys()
    if missing:
        raise ValueError(f"Unknown local imports: {sorted(missing)}")
    if not statements:
        raise ValueError("No theorem statements found")
    return graph, statements


def installed(packages, source_root):
    """Check exact dependency revisions without calling Lake or any network service."""
    manifest = json.loads((source_root / "lake-manifest.json").read_text())
    roots, revisions = [], {}
    for package in manifest["packages"]:
        source = packages / package["name"]
        if not (source / ".git").exists():
            raise SystemExit(f"Missing checkout {source}. Prepare Lake dependencies.")
        rev = subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip()
        if rev != package["rev"]:
            raise ValueError(f"{package['name']} at {rev}, expected {package['rev']}")
        revisions[package["name"]] = rev
        lib = source / ".lake/build/lib/lean"
        if lib.is_dir():
            roots.append(lib)
    print(f"Checked {len(manifest['packages'])} pinned dependency revisions.", flush=True)
    return roots, revisions


def check(tools, work, source_root, roots, graph, statements, jobs):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *roots])),
               LEAN_NUM_THREADS="2", PATH=str(tools) + os.pathsep + os.environ.get("PATH", ""))
    lean = [tools / "lean", "-j2", "-DwarningAsError=true", "-R", source_root]

    def compile_module(module):
        path = Path(*module.split("."))
        obj = (work / path).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        print(f"Checking {module}", flush=True)
        subprocess.run([*lean, "-o", obj, (source_root / path).with_suffix(".lean")], cwd=work,
                       env=env, check=True)

    order = TopologicalSorter(graph)
    order.prepare()
    ready, running = [], {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            ready.extend(order.get_ready())
            while ready and len(running) < jobs:
                module = ready.pop(0)
                running[pool.submit(compile_module, module)] = module
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in done:
                future.result()
                order.done(running.pop(future))

    audit = subprocess.run([*lean, source_root / "Audit.lean"], cwd=work, env=env,
                           stdout=subprocess.PIPE, text=True)
    if audit.returncode:
        print(audit.stdout)
        audit.check_returncode()
    modules = set(re.findall(r"^MODULE (\S+)$", audit.stdout, re.M))
    checked = set(re.findall(r"^PROOF (\S+)$", audit.stdout, re.M))
    if modules != set(graph):
        raise ValueError(f"Umbrella import mismatch: {sorted(modules ^ set(graph))}")
    if not statements <= checked:
        raise ValueError(f"Missing theorem constants: {sorted(statements - checked)}")
    totals = re.search(r"^Audited (\d+) declarations in (\d+) modules\.$", audit.stdout, re.M)
    axioms = re.search(r"^Axioms used: \[([^\]]*)\]$", audit.stdout, re.M)
    if not totals or int(totals[2]) != len(modules) or not axioms:
        raise ValueError("Missing or inconsistent declaration audit summary")
    for line in audit.stdout.splitlines():
        if not line.startswith(("MODULE ", "PROOF ", "TRACE ")):
            print(line)
    shared = {"CurrentSmearing.field", "CurrentInvariant.invariant", "CurrentZero.vacuum",
              "CurrentExcitation.excited", "CurrentSector.Compression.rigid",
              "CurrentDirect.Local.scalar", "CurrentDirect.Free.level"}
    cyclic = shared | {"CurrentBoson.total", "CurrentWords.cyclic", "CurrentPhysical.cyclic"}
    paths = {
        "EXAMPLE": ("Concrete current", {"CurrentExample.realized", "CurrentDense.dense",
                                         "CurrentQuadrature.available", "CurrentExample.commutator",
                                         "CurrentSmearing.field", "CurrentPacket.centralTerm"}),
        "NORM": ("Lemma 48", shared | {"CurrentPhysical.compression"}),
        "CYCLIC": ("Stress cyclicity", cyclic),
        "DUAL": ("Corollary 49", cyclic | {"CurrentDual.lineDual", "CurrentDual.transport"}),
        "FLOW": ("Alternate flow proof", {"CurrentLemma.compression"}),
    }
    counts = {}
    for tag, (label, required) in paths.items():
        reached = set(re.findall(rf"^TRACE {tag} (\S+)$", audit.stdout, re.M)) & statements
        absent = {f"{PROJECT}.{key}" for key in required} - reached
        if absent:
            raise ValueError(f"{label} is missing proof dependencies {sorted(absent)}")
        counts[label] = len(reached)
        print(f"{label} reaches {len(reached)} named project proofs including its conclusion.")
    print(f"Confirmed {len(statements)} named public theorems and lemmas.", flush=True)
    checker = subprocess.run([tools / "leanchecker", "-v", PROJECT], cwd=work, env=env,
                             check=True, stdout=subprocess.PIPE, text=True)
    replayed = set(re.findall(r"^replaying (\S+)$", checker.stdout, re.M))
    if replayed != modules:
        raise ValueError(f"Kernel replay mismatch: {sorted(replayed ^ modules)}")
    print(f"Lean kernel replay passed for all {len(replayed)} project modules.")
    return {"kernel_replay": "passed", "proof_modules": len(graph) - 1,
            "modules_replayed_including_umbrella": len(replayed),
            "audited_declarations": int(totals[1]), "named_theorems_and_lemmas": len(statements),
            "axioms": sorted(filter(None, axioms[1].split(", "))),
            "named_proofs_reached_including_root": counts}


def save_record(version, results, hashes):
    record = {"completed_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
              "lean_version": version, "results": results, "hashes": hashes}
    with TemporaryDirectory(dir=ROOT, prefix=".replay-") as directory:
        temp = Path(directory) / RECORD.name
        temp.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
        temp.replace(RECORD)
    print(f"Wrote {RECORD.name} for {hashes['inputs_sha256']}.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, default=ELAN_HOME / "toolchains" / ELAN_NAME,
                        help="location of the pinned Lean installation")
    parser.add_argument("-j", "--jobs", type=int, default=2,
                        help="independent compilation jobs (default 2)")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="read-only cache of pinned Lake checkouts and their compiled objects")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check-hashes", action="store_true",
                      help="compare files with REPLAY.json using only Python")
    mode.add_argument("--verify-record", action="store_true",
                      help="replay and compare recorded results without replacing REPLAY.json")
    args = parser.parse_args()
    expected = None
    if args.check_hashes or args.verify_record:
        if not RECORD.is_file():
            raise SystemExit(f"Missing {RECORD.name}. Run a full replay first.")
        expected = json.loads(RECORD.read_text(encoding="utf-8"))
        match_hashes(expected["hashes"], snapshot())
        if args.check_hashes:
            print(f"File hashes match {RECORD.name}. No Lean replay was run.")
            return
    tools = args.prefix.expanduser().resolve() / "bin"
    version = subprocess.check_output([tools / "lean", "--version"], text=True).strip()
    if "version " + PIN.split(":v")[1] + "," not in version:
        raise RuntimeError(f"Expected {PIN}, found {version}")
    print(version, flush=True)
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with TemporaryDirectory(prefix="area-replay-") as directory:
        work = Path(directory).resolve()
        source_root = work / "sources"
        hashes = snapshot(source_root)
        if expected is not None:
            match_hashes(expected["hashes"], hashes)
        graph, statements = project(source_root)
        roots, revisions = installed(args.packages.resolve(), source_root)
        commit = subprocess.check_output([tools / "lean", "--githash"], text=True).strip()
        results = {"toolchain": PIN, "lean_commit": commit, "dependency_revisions": revisions}
        results.update(check(tools, work, source_root, roots, graph, statements, args.jobs))
    match_hashes(hashes, snapshot())
    if expected is None:
        save_record(version, results, hashes)
    else:
        if results != expected["results"]:
            raise SystemExit(f"Fresh replay results differ from {RECORD.name}.")
        print(f"Fresh replay agrees with {RECORD.name}.")


if __name__ == "__main__":
    main()
