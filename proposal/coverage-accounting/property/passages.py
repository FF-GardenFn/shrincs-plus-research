"""Compare continuous passages to page-marked ePrint transcriptions."""
from collections import defaultdict
from hashlib import sha256
import re
from textwrap import shorten

if not __debug__:
    raise SystemExit("Assertions must be enabled")

MARKER = re.compile(r"^=== PDF page (\d+) of (\d+) \(ePrint (\d+-\d+)\) ===$", re.M)
HEADER = re.compile(r"ePrint (\d{4}[-/]\d+), PDF page ([1-9]\d*)")
BLOCK = re.compile(r"^```text[ \t]*\n(.*?)^```[ \t]*$", re.M | re.S)
VISIBLE = {j: 0x2400 + j for j in (1, 2, 3)}


def normalize(text):
    return " ".join(text.split())


def read_pages(directory, paper):
    path = directory / (paper + ".txt")
    text = path.read_text(encoding="utf-8").translate(VISIBLE)
    marks = list(MARKER.finditer(text))
    if not marks:
        raise ValueError(f"{path.name} has no page markers")
    pages = {}
    for i, mark in enumerate(marks):
        number, total, name = mark.groups()
        if name != paper or int(number) != i + 1 or int(total) != len(marks):
            raise ValueError(f"{path.name} has inconsistent marker {mark.group()}")
        end = marks[i + 1].start() if i + 1 < len(marks) else len(text)
        pages[i + 1] = normalize(text[mark.end():end])
    return pages


def blocks(markdown):
    texts = BLOCK.findall(markdown)
    if not texts or len(texts) != markdown.count("```text"):
        raise ValueError("Missing or unclosed text block")
    return texts


def inventory(files, expected, papers):
    """Require the listed page sequence and fingerprint the entire normalized body."""
    lines = []
    excerpts = defaultdict(list)
    for name, page in files.items():
        seen = defaultdict(list)
        for i, block in enumerate(blocks(page), 1):
            header, _, body = block.partition("\n")
            match = HEADER.fullmatch(header)
            quote = normalize(body)
            if not match or not quote or "```" in body:
                raise ValueError(f"{name} has a malformed quotation at block {i}")
            paper, number = match.groups()
            pid, n = paper.replace("/", "-"), int(number)
            seen[pid].append(n)
            excerpts[pid, n].append(quote)
            if papers is not None and quote not in papers.get(pid, {}).get(n, ""):
                raise ValueError(f"{name} block {i} does not match {header}\n{quote}")
            digest = sha256(quote.encode("utf-8")).hexdigest()[:16]
            sample = shorten(quote, width=60, placeholder="…")
            lines.append(f"{name} | {header} | {digest} | {sample}")
        if seen != expected[name]:
            raise ValueError(f"{name} quotation list differs\nexpected {expected[name]}\nfound {dict(seen)}")
    return lines, excerpts


def check_links(files):
    """Check the local anchors and the page links attached to the excerpts."""
    source = files["QUOTES.md"]
    anchors = {title.lower().replace(" ", "-") for title in re.findall(r"^## (.*)$", source, re.M)}
    for anchor in re.findall(r"\(QUOTES\.md#([^)]+)\)", normalize(files["README.md"])):
        if anchor not in anchors:
            raise ValueError(f"Missing QUOTES.md section: {anchor}")
    for match in BLOCK.finditer(source):
        label = source[:match.start()].rstrip().splitlines()[-1]
        pid, number = HEADER.fullmatch(match[1].splitlines()[0]).groups()
        url = "https://eprint.iacr.org/" + pid.replace("-", "/") + ".pdf#page=" + number
        if f"({url})" not in label or f"PDF p. {number}" not in label:
            raise ValueError(f"Wrong page link above {match[1].splitlines()[0]}")
