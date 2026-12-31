#!/usr/bin/env python3
"""Build the offline article and Lean readers from the checked source files."""
import argparse
from html import escape, unescape
from pathlib import Path
import re
import sys

from reader import Reader, anchor, require
from explorer import Library

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
import build


def header(page, title, name="Jan Vorel"):
    home = (ROOT / "index.html").read_text()
    mast = re.search(r'<a class="tg-skip".*?</header>', home, re.S)[0]
    mast = mast.replace(' aria-current="page"', '')
    mast = mast.replace(f'href="{page}.html"', f'href="{page}.html" aria-current="page"')
    style, body = ("explorer", "tg-home proofs") if page == "lean" else ("reader", "reading")
    return f"""<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light"><meta name="author" content="{escape(name)}">
<meta name="referrer" content="no-referrer">
<title>{escape(title)} · {escape(name)}</title>
<link rel="stylesheet" href="guide/main.css"><link rel="stylesheet" href="guide/{style}.css">
<script defer src="guide/{style}.js"></script>
</head><body class="{body}">{mast}
"""


def notes():
    mapping = {}
    for line in (HERE / "notes.txt").read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            key, title, body, target = line.split("|")
            require(key not in mapping and all((title, body, target)), "Check reading note " + key)
            mapping[key] = (title, body, target)
    return mapping


def verify(pages, reader):
    """Check links in the pages and those the readers assemble at run time."""
    identifiers = {}
    for name, html in pages.items():
        ids = re.findall(r' id="([^"]+)"', html)
        require(len(set(ids)) == len(ids), f"Duplicate ID in {name}")
        active = re.findall(r'<a href="([^"]+)" aria-current="page"', html)
        require(active == [name], f"Check active navigation link in {name}")
        require(not re.search(r"@@[A-Z]+@@|ZZ(?:LINK|UNIT)\d+ZZ", html), f"Template residue in {name}")
        identifiers[name] = set(ids)

    def validate(name, link):
        if link.startswith(("mailto:", "https://")):
            return
        target, _, fragment = link.partition("#")
        target = target or name
        require(target in pages or (ROOT / target).is_file(),
                f"Unknown file from {name}: {link}")
        if not fragment:
            return
        if target in reader.page_counts:
            require(fragment.startswith("page=") and 1 <= int(fragment[5:]) <= reader.page_counts[target],
                    f"Bad page {link}")
            return
        require(fragment in identifiers[target], f"Broken reference from {name}: {link}")

    for name, html in pages.items():
        for link in re.findall(r' (?:href|src)="([^"]+)"', html):
            validate(name, unescape(link))
        for key, link, page, demo in re.findall(
                r'<option value="([^"]+)" data-href="([^"]+)" data-page="(\d+)" data-demo="([^"]*)"', html):
            validate(name, unescape(link))
            validate(name, reader.file + "#" + key)
            validate(name, reader.pdf + "#page=" + page)
            if demo:
                validate(name, "index.html#" + demo)
        if name != reader.file:
            for key, text in re.findall(r'<a href="letter\.html#([^"]+)"[^>]*>(.*?)</a>', html, re.S):
                label = re.search(r'\b(?:(?:Theorem|Example|Lemma|Proposition|Corollary) \d+|'
                                  r'Equation \(\d+\)|Table [IVX]+)(?!\w)', re.sub(r"<[^>]+>", "", text), re.I)
                if label:
                    actual = reader.data.get(key, {}).get("label", "")
                    require(label[0].lower() == actual.lower(),
                            f"Check {label[0]} in {name}, {key} leads to {actual}")
    for item in reader.data.values():
        if "demo" in item:
            validate(reader.file, "index.html#" + item["demo"])
        if "page" in item:
            validate(reader.file, reader.pdf + "#page=" + item["page"])
    for topic in reader.topics.values():
        if "module" in topic:
            target = topic["direct"][0] if topic["direct"] else topic["module"]
            validate(reader.file, "lean.html#" + target)
    print("Validated file, equation, module, source line and PDF links.")


def check_coverage(reader, library, guide):
    """Check result labels and proof destinations, leaving proof scope to human review."""
    source = (ROOT / "lean/COVERAGE.md").read_text()
    rows = re.findall(r"^\| \[([^]]+)\]\(\.\./letter.html#([^\)]+)\) \| "
                      r"(Reduced|Component|Reuse|Written) \| (.*)$", source, re.M)
    claims = {key: item["label"] for key, item in reader.data.items()
              if re.fullmatch(r"(?:Theorem|Example|Lemma|Proposition|Corollary) [0-9]+",item["label"])}
    require(len(rows) == len(claims) and {key: title for title, key, *_ in rows} == claims,
            "The coverage review must list each numbered result once with its printed number")
    coverage = {}
    for title, key, status, body in rows:
        names = re.findall(r"\[([^]]+)\]\(\.\./lean.html#([^)]+)\)", body)
        require(bool(names) == (status != "Written"), "Check formal references for " + title)
        coverage[key] = (status, [line for _, line in names])
        for name, line in names:
            require(name in library.proofs and library.proofs[name][0] == line,
                    f"Check coverage link {name} in {title}")
        target = guide[key][2]
        if target != "-" and not target.startswith("checks/"):
            require(target in dict(names), f"Reader and coverage links differ for {title}")
    require(f"{library.count} named theorems and lemmas" in source, "Update the proof count")
    summary = ", ".join(f"{sum(s == label for _, _, s, _ in rows)} {label.lower()}"
                        for label in ("Reduced", "Component", "Reuse", "Written"))
    print(f"Coverage links and numbering matched for {len(rows)} results ({summary}).")
    return coverage


def generate(work):
    library = Library()
    guide = notes()
    reader = Reader(build.markers(work), build.PDF, guide, library)
    keys = {anchor(k) for k in reader.labels} | {"abstract"}
    require(keys <= guide.keys(), "Missing reading notes " + str(sorted(keys - guide.keys())))
    pages = {"index.html": (ROOT / "index.html").read_text(),
             reader.file: reader.render(header("letter", reader.title, reader.name))}
    coverage = check_coverage(reader, library, guide)
    pages["lean.html"] = library.render(header("lean", "Lean proof explorer"), reader, coverage)
    for _, _, target in guide.values():
        if target.startswith("checks/"):
            require((ROOT / target).is_file(), "Missing program " + target)
        elif target != "-":
            library.target(target)
    verify(pages, reader)
    del pages["index.html"]
    return {name: ("\n".join(line.rstrip() for line in page.splitlines()).rstrip()
                                   + "\n").encode() for name, page in pages.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare generated pages without writing")
    args = parser.parse_args()
    with build.compiled(offline=True) as work:
        require((work / "article.pdf").read_bytes() == (ROOT / build.PDF).read_bytes(),
                "Rebuild the PDF with build.py before generating the readers.")
        products = generate(work)
        for name, data in products.items():
            path = ROOT / name
            if args.check:
                require(path.is_file() and path.read_bytes() == data, f"Regenerate {name}")
            else:
                path.write_bytes(data)
        print("Checked" if args.check else "Generated", ", ".join(products))


if __name__ == "__main__":
    main()
