"""Check the citations against an offline export of the forum, including post boundaries."""
import csv
from collections import Counter
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
STUDY = HERE.parent / "exposure-census"
LINK = re.compile(r'\[([^\]\n]+)\]\(([^)\n]+)\)')
HEADER = re.compile(r'^## Post (\d+) by (.+?) on (\d{4}-\d\d-\d\d)[^\n]*\nLink: (\S+)\n', re.M)
# Take a whole figure, with any grouping, precision and unit. Do not find 100 inside 1,100.
NUMBER = re.compile(r'(?<![\w.,])(?:v?\d+(?:\.\d+){2}|\d+/\d+|\d+(?:,\d{3})*(?:\.\d+)?(?:%|M|K)?)(?!\w|[.,]\d)')
PHRASE = re.compile(r'`([^`\n]+)`|"([^"\n]+)"|“([^”\n]+)”')
POST_PREFIX = "https://delvingbitcoin.org/t/"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_export(folder):
    data = {}
    with (folder / 'INDEX.tsv').open(encoding='utf-8') as f:
        topics = list(csv.DictReader(f, delimiter='\t'))
    require({p.stem for p in folder.glob('*.md')} == {r['topic'] for r in topics},
            'Topics and index differ')
    for topic in topics:
        raw = (folder / (topic['topic'] + '.md')).read_text(encoding='utf-8')
        headers = list(HEADER.finditer(raw))
        require(len(headers) == int(topic['posts']), 'incomplete topic ' + topic['topic'])
        for i, m in enumerate(headers):
            n, author, day, url = m.groups()
            require(url == topic['url'] + '/' + n and url not in data, 'post header ' + url)
            end = headers[i + 1].start() if i+1 < len(headers) else len(raw)
            body = ' '.join(raw[m.end():end].split())
            without_urls = re.sub(r'https?://\S+', '', body)
            data[url] = author, day, body, set(NUMBER.findall(without_urls))
    print(f'Export contains {len(topics)} topics and {len(data)} posts')
    return data


def check(folder):
    docs = read_export(folder)
    cited = Counter()
    count = Counter()
    md = (HERE / 'README.md').read_text(encoding='utf-8')

    def source(url, label):
        require(url in docs, 'Missing exact post link ' + url)
        author, day, body, nums = docs[url]
        require(label in (author, f'{author}, {day}'), f'{url} has header {author}, {day}, got {label}')
        cited[url] += 1
        return body, nums

    def quotations(url, fragment, required_numbers=False):
        _, _, body, nums = docs[url]
        figures = NUMBER.findall(fragment)
        if required_numbers:
            require(figures, 'No source figures for ' + url)
        for token in figures:
            require(token in nums, f'{url} lacks figure {token!r} in {fragment[:85]!r}')
            count['figures'] += 1
        for parts in PHRASE.findall(fragment):
            quote = ' '.join(''.join(parts).split())
            require(quote in body, f'{url} lacks phrase {quote!r}')
            count['phrases'] += 1

    for label, link in LINK.findall(md):
        if not link.startswith('https://'):
            require(link in ('../exposure-census/', '../forum-map/fetch_forum.py', 'check_links.py', 'check_links.out') and
                    (HERE / link).exists(), 'Unknown local link ' + link)
            count['local'] += 1
    require(md.count('](') == len(LINK.findall(md)), 'Broken Markdown link')
    history, rest = md.split('## Beside our snapshot\n')
    comparison, instructions = rest.split('## Checking the sources\n')
    require('https://' not in instructions, 'Unexpected external link after comparisons')
    # A citation governs only the text up to the next post in its paragraph or table row.
    for block in history.strip().split('\n\n'):
        for paragraph in (block.splitlines() if block.startswith('|') else [block]):
            matches = list(LINK.finditer(paragraph))
            url = None
            pos = 0
            for m in matches + [None]:
                fragment = paragraph[pos:m.start() if m else None]
                if url:
                    quotations(url, fragment)
                else:
                    require(not NUMBER.search(fragment) and not PHRASE.search(fragment),
                            'Unattributed quotation ' + fragment[:90])
                if not m:
                    break
                label, link = m.groups()
                if link.startswith(POST_PREFIX):
                    source(link, label)
                    url = link
                else:
                    require(url and link.startswith('https://github.com/bitcoin/bips/') and
                            link in docs[url][2], 'Unverified document link ' + link)
                    count['documents'] += 1
                pos = m.end()

    with (STUDY / 'tables/earlier.csv').open(encoding='utf-8', newline='') as f:
        refs = list(csv.DictReader(f))
    # Check each quoted value, even when it also appears in the narrative.
    for row in refs:
        url = row['post']
        source(url, row['author'] + ', ' + row['date'])
        if row['height']:
            quotations(url, f"{int(row['height']):,}")
        quotations(url, row['quoted'], True)

    sys.path.insert(0, str(STUDY))
    from verify_readme import results
    figures = results()
    expected = figures['comparison']
    require(comparison.strip().endswith(expected), 'Comparison differs from the checked figures and links')
    preface = comparison.strip().removesuffix(expected)
    require(NUMBER.findall(preface) == [figures['block']] and not PHRASE.search(preface),
            'Unexpected reference or block in comparison preface')
    for label, link in LINK.findall(comparison):
        if link.startswith('https://'):
            source(link, label)
    # Also verify the exact post addresses used on the companion page.
    for _, link in LINK.findall((STUDY/'README.md').read_text(encoding='utf-8')):
        if link.startswith(POST_PREFIX):
            require(link in docs, 'Missing study post ' + link)
            count['study'] += 1
    for url in sorted(cited, key=lambda u: tuple(map(int, u.split('/')[-2:]))):
        author, day = docs[url][:2]
        print(f"OK  {url.rsplit('/', 2)[1]}/{url.split('/')[-1]}  {author}  {day}")
    print(f"{len(cited)} distinct posts, {count['figures']} figure checks, "
          f"{count['phrases']} phrases, {count['documents']} linked document, "
          f"{len(refs)} comparisons")
    print(f"PASS  also checked {count['study']} forum links on the measurement page")


if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parent / 'forum-map' / 'forum-export'
    try:
        check(path)
    except (ValueError, OSError, KeyError) as e:
        sys.exit(f'FAIL  {e}')
