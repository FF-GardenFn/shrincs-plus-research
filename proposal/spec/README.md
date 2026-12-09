# Pinned outside documents (not committed)

The scripts under `proposal/` read two documents that are not copied into this repository:

| File expected here | Source | Revision |
|---|---|---|
| `SHRINCS.md` | the specification the proposal links, [SHRINCS/shrincs-bip](https://github.com/SHRINCS/shrincs-bip) | `f6ec72bce4835a4b881a759c464c34c1aeb6d7a8` |
| `RULES.md` | the signature-size challenge, [Layr-Labs/shrincs.golf](https://github.com/Layr-Labs/shrincs.golf) | `cc25945a7da0bdd6a0287bc165d7e3535871a9e6` |

Run `python3 proposal/fetch_sources.py` from the repository root. It downloads both files at these revisions and
checks their SHA-256 against [sources.lock.json](../../sources.lock.json). With `--from DIR` it takes the files from a
local directory instead and applies the same check. It never overwrites a file that differs.
