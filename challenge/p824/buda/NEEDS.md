Working notes from the build of the 2,822-byte budget interfaces; kept for their technical detail.

The present Params draft has the new chain sums, codebook sizes, counter caps and auth0 radices. It lacks these six root-namespace headers. Their temporary definitions are at the top of BudgetsPad.lean, with the SPEC §1/§8 names and types:

| Name | Definition |
|---|---|
| `searchedLayers : List Nat` | `[0, 1, 3]` |
| `padEnabled (l : Nat) : Bool` | `searchedLayers.contains l` |
| `PAD_TRIALS : Nat` | `32768` |
| `padBase (l : Nat) : Nat` | `if l = 3 then 6 else 5` |
| `padJoins (l : Nat) : Nat` | `htHeight l - 1 - padBase l` |
| `padMod (l : Nat) : Nat` | `if l = 3 then 161 else 256` |

Once Params exports the six declarations, BudgetsPad can use them directly without duplicate definitions. No WotsCode header is missing.

The draft still has `S_BYTES = 2825` and `AUTH_TOP_HI_RADIX = 70`. BUD-A certifies the primary size 2822 and derives the compact radix 111 from the semantic Merkle radix. Codec must connect the compact wire to those values. In the live BudgetsQueries, `htTreeCost 3` is still 516; the new skip-chain count is 517. `KEYGEN_COMPS = 392639` remains the price of the ordinary build plus the successful final block.

BudgetsSign needs BudgetsPad to use `BudgetWitnesses.Ujt` and `Budgets.PadRow.levelOK_real` in place of the old local table/checks in BudgetsSign. `PadRow.signBase` and `PadRow.Z` are definitionally the existing `zSign` and `zrR`. Use the exported `Budgets.zKeygen` directly. The uniform fresh-search/failure law, finite-domain `prob_not_PadGood_le`, cache invariant, retry recursion and ideal-program bounds need the SC/DEF program lemmas; they remain separate from the arithmetic and are not hypotheses or axioms of BUD-A.

The build command is `lake build ShrincsGolfCandidate.M167_2832.BudgetWitnesses ShrincsGolfCandidate.M167_2832.BudgetsPad` from the configured project. The supplied checkout has neither a Lean toolchain nor the organizer's Lake project. Independent arithmetic and Lean-source readback were checked locally; kernel elaboration is outstanding.
