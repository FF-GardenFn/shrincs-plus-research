# Known issues

Points in the documents that a reader should not take at face value. They were found while the documents were
being prepared for publication and are listed here instead of being silently edited. Corrections are welcome.

- The original body of ASTRA-SECURITY-2026-12-03.md says the reference result is proved. Its numerical bounds and core algebra received independent checks; the candidate-specific oracle coupling, hidden-input independence, and exact-image transfer remain open. The report body's SHA-256 still matches. Its word “asked” denotes an oracle query. A role also remains in an existing link label in SECURITY-ACCOUNTING.md because the link must be preserved verbatim.
- The 2,868-byte combined layout in d5 is not a full certificate. The standalone verifier component inherited a placeholder axiom; the decoder theorem is unfinished.
- The no-loss result in r-grid is a paper argument, with a divisibility obligation still open. The separate r-f5grid argument also leaves pairing open. Neither establishes the proposed grid as a certified entry.
- For the 2,826-byte padding design, distinguish the rewired layout in q1a from the unchanged physical indices in q1b. The result in r1 is explicitly on paper; the machine bounds are open. The short r2 note gives proposed 2,831- and 2,828-byte targets, not a complete build specification.
- `p831/notes/bud-NOTES.md` gives the completeness event as `Pr[all messages fail]`. The release note describes the failure bound over all messages. Check the intended event against the theorem before quoting that shorthand.
- `p824/k1`, `p824/k3` and `p824/z1`: some preserved reproduction commands use a `work/` prefix, while the named scripts are staged directly in those subfolders. Confirm the intended working directory or packaging before publication.
- **F5 acceptance probability.** `f5/SPEC.md` and `f5/release/NOTE.md` describe the per-target acceptance probability as unchanged. The fiber results give equal numbers of accepted word pairs, an exact target-dependent count of raw answers and the bounds used by the proofs. Check whether equality with the base holds for raw answers too.
- **Carry1 splice.** `archive/carry1/SPEC.md` places the splice after eight levels of the climb. Section 8 of `archive/carry1/asm/README.md` records the implemented trigger at node 171 before the climb, with range failure at 2,343 blocks instead of 2,351. Confirm which version the specification should describe.
- **Tail7 calls and blocks.** `archive/tail7/SECURITY-ROUTE.md` uses 392,639 as a call count. The archived reduction identifies it as a block count and gives 390,079 + 3 per trial + 1 for calls. Its claim that every archived statement is correct needs reconciliation with that correction and the recorded kernel timeout.
- **Tail9 scope and probability.** `archive/tail9/lean/Solution.lean` states 2,886 bytes and 577,200 cycles for the preceding design; it does not establish the 2,881-byte result. The feasibility study gives 1/128 in its closing uniformity statement, including a parenthetical reference to six bits on 883; its budget analysis uses 1/64 for that case.
- **Folding tool input.** `challenge/p844f/tools/fold_images.py` reads an assembly tree at `ref/asm` under the entry's folder, which is not in this repository. The routine it assembles is the folded `dense_eval`; a readable version, written for the 2,848-byte images, is `challenge/p848f/asm/src/f5d_dense.s`. The tool does not run as staged.
- **Paths after the move to `archive/`.** The earlier directions were moved from `challenge/` to `archive/`. Links were updated. Comments in tool files under `challenge/` (`asm/leanwords.py`, `asm/f5run.c`) and one code span in `challenge/f5/asm/README.md` still name `../../carry1/asm/`; read it as `archive/carry1/asm/`. Paths on this page that do not start with `archive/` are relative to `challenge/`.
- **`proposal/`: names inside the reports.** The five studies call each other "lane A" to "lane E"; `proposal/README.md` maps them to folders. Their run logs sometimes name `material/spec/SHRINCS.md` (here `proposal/spec/SHRINCS.md`, fetched, not committed) and `material/ours/` (the root of this repository).
- **`proposal/background/no-transition/witness.py`** executes code blocks taken from the specification file. It was not rerun for this repository; the other scripts under `proposal/` were.
- **`proposal/`: what is not established** is listed in `proposal/README.md`: the mixed design's security analysis, any quantum analysis, the mixed design in code other than ours, and adaptive signing under the grouping rule.
- **Last printed digit of some floats.** Ledgers written at full precision, for example
  `proposal/mixed-layers/candidates.tsv`, can differ in the last printed digit of a tail probability or a mean
  between Python builds (seen between two builds of CPython 3.11 on the same machine). Rerunning `reproduce.py` on
  another build can rewrite such a file with those differences. Sizes, compression counts and margins as the reports
  print them do not change. The checks under `proposal/background/signature-budget/` compare these floats to one
  part in 10^12 and everything else exactly.
- **Units.** The challenge's "compressions" are 64-byte blocks of an idealized random oracle. The draft's are SHA-256 compressions. A size reached under the challenge's limits is not a size at the draft's costs.

Also: where a document refers to an earlier working note, review or log that is not in this repository, the
reference was turned into plain text; the technical statement it supported stands on the files that are here.
