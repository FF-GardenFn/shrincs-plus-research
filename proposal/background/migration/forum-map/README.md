# What the forum has said about moving old outputs

**Scope.** I started with the forum’s `post-quantum` tag and followed links to related discussions.
The [index](FORUM-INDEX.tsv) for 12 December 2026 covers 72 topics, about 816 posts. The saved headings
give 816 records under 183 distinct handles, including one deletion notice. The first post is dated
3 December 2024. At export, 48 topics carried the tag and 24 did not. The index records the selection
but does not preserve every route by which a topic was found.

**Reading the map.** This counts posts in these topics. It is not a poll. Each of the 17 questions has
a short account of the argument followed by the positions, reservations and questions we could tie to
particular posts. A row counts each linked handle once. The same handle can occur in other rows,
sometimes after a change of view. Adding the rows would count some participants more than once.
Likes attach to a whole post. The map shows the highest counts in each question, including ties.

For example, a key already visible in an output and a key first shown in a spend give someone able to
compute a private key from a public key different amounts of time
[ClaraShk 1730/1](https://delvingbitcoin.org/t/bitcoin-and-quantum-computing/1730/1) [duncan0k 2866/11](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/11).
Neither observation says what a backup can prove [Vincent 3099/3](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/3).
The sections on exposure and on recovery therefore use different tests.

## Files

| File | What to look for |
|---|---|
| [LANDSCAPE.md](LANDSCAPE.md) | Start with the questions or go to [rough agreement](LANDSCAPE.md#rough-agreement), [disagreement](LANDSCAPE.md#live-disagreement) and [open questions](LANDSCAPE.md#unanswered-questions). The [measurements](LANDSCAPE.md#measurements-already-published) keep each scan’s height, definition and corrections. |
| [MECHANISMS.tsv](MECHANISMS.tsv) | 215 mechanisms and variants in date order. Each row gives the credit, first linked account, requirements, rule, cases and objections. The date is the post date. A report of a proposal need not imply support or priority. |
| [SUMMARY.md](SUMMARY.md) | Reading record and key to the overlapping cases A1 through G. The cases describe requirements and give no estimate of adoption. |
| [FORUM-INDEX.tsv](FORUM-INDEX.tsv) | One row per topic with its URL, count, endpoint dates and views. Topic 2552 has a descriptive title. The original URL is retained. |
| [LINKS.tsv](LINKS.tsv) | One row per cited post, with topic, post number, handle, date, likes and the exact link in the export. |
| [ATTRIBUTIONS.md](ATTRIBUTIONS.md) | What the linked posts support. The verdict is on the original reading. We narrowed or corrected every weak or wrong attribution in this check. |
| [check_links.py](check_links.py) and [recorded output](check_links.txt) | Offline check of the citations, quotations, counts and coverage of the reading record. |

The tabular files use tabs between fields. In the inventory the first link may be a mention.
For work reported from elsewhere we point to the forum post that gives the original credit.
A later objection can come from a different topic.

## Checking the sources

We compared 173 attributions with 160 distinct posts across all 17 questions. Of these, 159 were
confirmed, 12 weak and 2 wrong. We separated a request for evidence from a position on the answer.
In the discussion of consensus limits, for example, we kept the argument for flexibility in
script construction [gmaxwell 3485/66](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/66)
and removed the broader attribution about widespread theft.

Run from this folder with the standard library. The posts belong to their authors and are not copied
here: [fetch_forum.py](fetch_forum.py) rebuilds the export from the forum's public interface, slowly,
into `forum-export/`, which the check reads by default. To use another copy, pass its directory.

```
python3 -B fetch_forum.py FORUM-INDEX.tsv forum-export
python3 -B check_links.py
python3 -B check_links.py path/to/another/export
```

The export needs `INDEX.tsv` and one numbered Markdown file per topic with the original post headings
and `Link:` lines. It is separate from this folder. The check compares those lines and metadata with the
register, looks up quotations in post bodies after normalizing whitespace, and recounts handles and likes.
It checks the attribution record against the questions. The meaning of a reply still takes a reading.

## Limits

We did not survey topics outside the tag or the mailing list independently. We used material from
outside the tag only where linked, and mailing-list arguments only as quoted or described in these
posts. We did not follow external references. The export has numbering gaps and lacks full edit
histories, images and linked datasets. A post date can precede a later edit.

The balances and timings here are the forum authors’ reported figures. We did not rerun a chain scan
or benchmark for this map. A count of scripts or outputs cannot identify people or establish which
backups are available. The nature and practical cost of the reported weakness remain open.
