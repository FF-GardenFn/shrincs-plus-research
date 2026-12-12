"""Check the delivered citations and short quotations against local forum posts."""

import argparse
import csv
from collections import Counter
import re
import sys
from pathlib import Path


OUT = Path(__file__).resolve().parent
DEFAULT_FORUM = OUT / "forum-export"
HEADER = re.compile(
    r"^## Post (\d+) by (.+?) on (\d{4}-\d{2}-\d{2})"
    r"(?:, reply to post \d+)?, (\d+) likes?\nLink: (\S+)$", re.M
)
URL = re.compile(r"https?://[^\s)\]<>]+")
MARKDOWN = re.compile(r"\[([^\]\n]+)\]\((https?://[^\s)]+)\)")
QUOTE = re.compile(r'“([^“”\n]+)”|"([^"\n]+)"')
FIELDS = ["topic_id", "post_number", "handle", "date", "likes", "link"]


def normal(text):
    return " ".join(text.split())


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rows(path):
    with path.open(encoding="utf-8", newline="") as stream:
        return list(csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))


def read_forum(forum):
    sources = {}
    export = rows(forum / "INDEX.tsv")
    published = rows(OUT / "FORUM-INDEX.tsv")
    require(len(export) == len(published) == 73 and published[0] == export[0], "topic index")
    tagged = 0
    for original, public in zip(export[1:], published[1:]):
        topic, title, url, count, first, last, _ = original
        if topic == "2552":
            # A descriptive title omits a company name. The URL stays exact.
            original[1] = "Reconstruction of an estimate for computing discrete logarithms (descriptive title)"
        require(original == public, f"index mismatch in {topic}")
        text = (forum / (topic + ".md")).read_text(encoding="utf-8")
        posts = list(HEADER.finditer(text))
        require(len(posts) == int(count), f"post count mismatch in {topic}")
        require(posts[0][3] == first and posts[-1][3] == last, f"date range in {topic}")
        tags = text.splitlines()[3].partition("tags: ")[2].split(", ")
        tagged += int("post-quantum" in tags)
        require(f"Topic {topic}: {url}" in text, f"topic URL in {topic}")
        for idx, match in enumerate(posts):
            number, author, date, likes, link = match.groups()
            require(link not in sources, f"duplicate Link line {link}")
            require(link.endswith(f"/{topic}/{number}"), f"incorrect post identity {link}")
            end = posts[idx + 1].start() if idx + 1 < len(posts) else len(text)
            body = normal(text[match.end():end])
            sources[link] = ([topic, number, author, date, likes, link], body)
    require(len(sources) == 816, "unexpected number of posts")
    print(f"Index matches {len(export)-1} topics, {tagged} tagged, "
          f"{len({r[0][2] for r in sources.values()})} distinct handles.")
    return sources


def check_questions(sources):
    landscape = (OUT / "LANDSCAPE.md").read_text(encoding="utf-8")
    questions = landscape.partition("## The questions being argued\n")[2]
    questions = questions.partition("\n## Rough agreement")[0].split("\n### ")[1:]
    require(questions, "question sections missing")
    for section in questions:
        title, *lines = section.splitlines()
        all_posts = set()
        peaks = None
        stance_rows = 0
        for line in lines:
            citations = [url for _, url in MARKDOWN.findall(line)]
            if line.startswith("**Most likes") or line.startswith("**Likes**"):
                peaks = line
                continue
            all_posts.update(citations)
            if not line.startswith("| ") or line.startswith("| Stance or reservation"):
                continue
            cells = line.strip("|").split("|")
            require(len(cells) == 3 and citations, f"{title} malformed stance")
            authors = {sources[url][0][2] for url in citations}
            require(len(authors) == int(cells[1]), f"{title} incorrect stance count")
            stance_rows += 1
        require(stance_rows and peaks, f"{title} missing stance counts or likes")
        scores = {url: int(sources[url][0][4]) for url in all_posts}
        cutoff = max(1, sorted(scores.values(), reverse=True)[min(len(scores), 3) - 1])
        expected = {url for url, score in scores.items() if score >= cutoff}
        listed = set()
        for group in peaks.split(" · ")[1:]:
            score = int(group.split()[0])
            for _, url in MARKDOWN.findall(group):
                require(scores.get(url) == score, f"{title} incorrect like count")
                listed.add(url)
        require(listed == expected, f"{title} incorrect highest liked posts")
    return len(questions)


def check_attributions():
    landscape = (OUT / "LANDSCAPE.md").read_text(encoding="utf-8")
    sections = landscape.split("## The questions being argued\n")[1].split("\n## Rough agreement")[0].split("\n### ")[1:]
    notes = (OUT / "ATTRIBUTIONS.md").read_text(encoding="utf-8")
    groups = notes.split("\n## ")[1:]
    require(len(groups) == len(sections) == 17, "attribution sections")
    counts = Counter()
    distinct = set()
    for group, section in zip(groups, sections):
        title, *lines = group.splitlines()
        require(title == section.splitlines()[0], f"question order at {title}")
        entries = [line for line in lines if line.startswith("| [")]
        require(entries, f"no attributions for {title}")
        for line in entries:
            cells = [c.strip() for c in line.strip("|").split("|")]
            require(len(cells) == 4 and all(cells), f"incomplete attribution in {title}")
            url = MARKDOWN.fullmatch(cells[0])
            require(url and url[2] in section, f"post outside {title}")
            require(cells[2] in {"confirmed", "weak", "wrong"}, "unknown verdict")
            key = (title, url[2], cells[1])
            require(key not in distinct, f"duplicate reading in {title}")
            distinct.add(key)
            counts[cells[2]] += 1
    summary = ", ".join(f"{counts[v]} {v}" for v in ("confirmed", "weak", "wrong"))
    require(f"{len(distinct)} readings against {len({k[1] for k in distinct})} distinct posts" in notes,
            "attribution total")
    readme = normal((OUT / "README.md").read_text(encoding="utf-8"))
    require(f"{len(distinct)} attributions with {len({k[1] for k in distinct})}" in readme and
            f"{counts['confirmed']} were confirmed, {counts['weak']} weak and {counts['wrong']} wrong" in readme,
            "README reading counts")
    require(summary.replace("weak, ", "weak and ") in notes, "verdict totals")
    print(f"Recorded readings in all {len(groups)} questions, {summary}.")


def check(forum):
    sources = read_forum(forum)
    header, *registry = rows(OUT / "LINKS.tsv")
    require(header == FIELDS, "unexpected LINKS.tsv header")
    registered = set()
    for i, row in enumerate(registry, 2):
        require(len(row) == len(header), f"LINKS.tsv line {i} field count")
        link = row[-1]
        require(link in sources, f"LINKS.tsv line {i} unknown Link line {link}")
        require(row == sources[link][0], f"LINKS.tsv line {i} metadata mismatch")
        require(link not in registered, f"duplicate in LINKS.tsv line {i}")
        registered.add(link)

    seen = set()
    occurrences = quotations = 0
    require(len(rows(OUT / "MECHANISMS.tsv")) == 216, "expected 215 mechanisms")
    for name in ("LANDSCAPE.md", "SUMMARY.md", "MECHANISMS.tsv", "ATTRIBUTIONS.md", "README.md"):
        markdown = name.endswith(".md")
        lines = (OUT / name).read_text(encoding="utf-8").splitlines()
        require(bool(lines), f"empty {name}")
        for i, line in enumerate(lines, 1):
            at = f"{name} line {i}"
            if name == "README.md":
                for target in re.findall(r"\]\((?!https?://)([^)]+)\)", line):
                    require((OUT / target.partition("#")[0]).is_file(), f"{at} missing file")
                line = re.sub(r"\]\((?!https?://)[^)]+\)", "]", line)
            urls = URL.findall(line)
            if markdown:
                links = MARKDOWN.findall(line)
                require([url for _, url in links] == urls, f"{at} malformed link")
                require(line.count("](") == len(links), f"{at} bad link target")
                for label, url in links:
                    require(url in sources, f"{at} unknown Link line {url}")
                    topic, number, handle = sources[url][0][:3]
                    require(label == f"{handle} {topic}/{number}", f"{at} wrong link label")
            elif i > 1:
                parts = line.split("\t")
                require(len(parts) == 8, f"{at} expected eight fields")
                require(parts[2] in sources, f"{at} bad first link")
                require(parts[3] == sources[parts[2]][0][3], f"{at} wrong post date")
            for url in urls:
                require(url in sources, f"{at} not a Link line {url}")
                seen.add(url)
                occurrences += 1

            # A quotation always has its own citation immediately after the closing mark.
            require(not re.search(r'["“”]', QUOTE.sub("", line)), f"{at} unmatched quote")
            for match in QUOTE.finditer(line):
                passage = normal(match[1] or match[2])
                require(0 < len(passage.split()) <= 20, f"{at} quote length")
                tail = line[match.end():].lstrip()
                citation = (MARKDOWN if markdown else URL).match(tail)
                require(citation, f"{at} missing adjacent quote citation")
                source = citation[2] if markdown else citation[0]
                require(passage in sources[source][1],
                        f"{at} quotation absent from {source} ({passage})")
                quotations += 1

    require(seen == registered, f"registry difference {seen ^ registered}")
    require(quotations > 0 and seen, "no quotations or citations checked")
    count = check_questions(sources)
    check_attributions()
    print(f"OK. {len(sources)} posts, {count} questions, {len(seen)} distinct links, "
          f"{occurrences} citations, {quotations} quotations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("forum", type=Path, nargs="?", default=DEFAULT_FORUM,
                        help="directory containing INDEX.tsv and the numbered topic files")
    args = parser.parse_args()
    try:
        check(args.forum)
    except (OSError, ValueError, csv.Error) as error:
        sys.exit(str(error))
