#!/usr/bin/env python3
"""Build the REVTeX article in an isolated directory and check its references."""
import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PAPER = ROOT / "paper"
PDF = "Microscopic-Area-Algebra.pdf"
ERRORS = re.compile(
    r"(?:Overfull|Underfull) \\[hv]box|Missing character|undefined references|"
    r"(?:Citation|Reference).*undefined|multiply defined|Font shape .* undefined|"
    r"Token not allowed in a PDF string|float is stuck|Deferred float stuck|"
    r"Warning--|undefined citations|float too large|floats lost|"
    r"destination.*same identifier|undefined control sequence|Package amsmath Warning",
    re.IGNORECASE)
LABEL = re.compile(r"^\\newlabel\{([^}]+)\}\{\{([^{}]*)\}\{(\d+)\}", re.M)


def markers(work):
    """Read final labels and citation numbers for the PDF."""
    aux = (work / "article.aux").read_text()
    labels = {key: (no, int(page)) for key, no, page in LABEL.findall(aux)}
    cites = {key: int(n) for key, n in re.findall(r"^\\bibcite\{([^}]+)\}\{\{(\d+)", aux, re.M)}
    if "LastPage" not in labels or not cites:
        raise ValueError("Missing page count or bibliography")
    def expanded(name):
        text = (work / (name + ".tex")).read_text()
        return re.sub(r"\\input\{([-a-zA-Z0-9]+)\}", lambda m: expanded(m[1]), text)
    tex = expanded("article")
    bibliography = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    used = dict.fromkeys(k for group in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", tex)
                         for k in group.split(","))
    if bibliography != list(used) or set(bibliography) != cites.keys():
        raise ValueError("Check bibliography coverage and order of first citation")
    for kind in ("equation", "theorem"):
        ids = re.findall(r"^\\newlabel\{[^}]+\}\{\{(\d+)\}.*?\{" + kind + r"\.", aux, re.M)
        if not ids or sorted(map(int, ids)) != list(range(1, len(ids)+1)):
            raise ValueError(f"Check {kind} numbers and labels")
    if len(labels) != len(LABEL.findall(aux)):
        raise ValueError("Duplicate label")
    return labels, cites


@contextmanager
def compiled(offline):
    if not shutil.which("tectonic"):
        raise SystemExit("Install Tectonic to build the paper.")
    with TemporaryDirectory(prefix="area-algebra-") as directory:
        work = Path(directory)
        for src in PAPER.glob("*.tex"):
            shutil.copyfile(src, work / src.name)
        command = ["tectonic", "--untrusted", "--keep-logs", "--keep-intermediates"]
        if offline:
            command.append("--only-cached")
        result = subprocess.run(command + ["article.tex"], cwd=work, text=True,
                                env=dict(os.environ, SOURCE_DATE_EPOCH="1798675200"),
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout)
        logs = (work / "article.log").read_text(errors="replace")
        issues = [line for line in logs.splitlines() if ERRORS.search(line)]
        if issues:
            raise SystemExit("Typesetting errors\n" + "\n".join(issues))
        labels, cites = markers(work)
        print(f"Article: {labels['LastPage'][1]} pages and {len(cites)} references.")
        yield work


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="use cached Tectonic resources")
    parser.add_argument("--check", action="store_true", help="compare the PDF without writing")
    args = parser.parse_args()
    with compiled(args.offline) as work:
        src, target = work / "article.pdf", ROOT / PDF
        if args.check:
            if not target.is_file() or src.read_bytes() != target.read_bytes():
                raise SystemExit(f"{PDF} differs from the clean build")
            print("Matched", PDF)
        else:
            shutil.copyfile(src, target)
            print("Built", PDF)


if __name__ == "__main__":
    main()
