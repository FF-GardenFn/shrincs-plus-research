Working notes from the build of the pad-table probability bounds; kept for their technical detail.

# SEC-A exports

**Physical adapter, SECURITY §§3–4.** Import `ShrincsGolfCandidate.M167_2832.SecPadTableProd`. In `ShrincsGolfCandidate.M167_2832.SecCircuit`, use:

```lean
PadTable.hidden_byte_pair_hit_le red n tw byte bounded zero ts a atom uniform s z
```

Here `n` counts the columns before the terminal column (pass `3` for the four lower joins). The result bounds the unconditional atom of the selected pair by `256 * a^2`, including on exhaustion, when the first trial supplies the right word. Repeated keys are allowed; no tweak-law or distinctness argument is needed. The arbitrary-predicate export `PadTable.hidden_pair_hit_le` remains available for the union call.
