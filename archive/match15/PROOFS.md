# Match15 proof receipt

The proofs apply to signed image revision `7f61f422430422183babfc06ce4e3597ef71b849`. [Four complete signatures and their observed costs](vectors/receipt.json) · [frozen images](images/manifest.json) · organizer comparator. Replay from the challenge directory:

```sh
python3 -B match15/rvproof.py
python3 -B match15/mathproof.py
```

Each command recompiles in a fresh directory and compares the result with its receipt. The compiler is Lean 4.33.1, revision `819816b2`. The compiler driver checks the axiom report for each exported theorem; the only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The receipts are component proofs, not output from the official challenge checker.

**What the signed verifier does.** [Restore.lean](Restore.lean) proves the semantics and exact cost of the call at PC `0x2438`, the stub at `0x2a70…0x2a90` and the return to `0x243c`. The [machine receipt](restore-kernel.json) binds the complete verifier code (SHA-256 `9d56ac86e7a059755ef8cf029f3c42c0f4c1c7509898de9627d6c426661a5ffa`), data, ten fetched words, the #370 sources and the RISC-V declarations. It reconstructs all 1,701 words from the binary. The proof uses the pinned definition of `fetch`, `ordinaryStep`, `instructionCycles` and the parent's `Steps` relation. It allows arbitrary image data and entry memory.

| Entry register conditions | Exact ordinary instructions/cycles, including call and return | Sibling word in x14 at exit |
|---|---:|---|
| x9 ≠ 3 | 5 | unchanged |
| x9 = 3, x22 ≠ 8 | 7 | unchanged |
| x9 = 3, x22 = 8 | 10 | original x14 OR (original x28 AND 0x7fff0000) |

No path issues a hash or changes memory. All registers except x1, x5 and x14 retain their entry values; the postcondition also fixes x1 and x5, including the displaced parent's height-minus-one instruction. If x14 holds the genuine sibling with bits 16…30 cleared and x28 carries the same 15 bits as that sibling, `terminal_exact` proves x14 equals the entire genuine sibling word at exit. The [subsequent caller proof](TERMINAL.md) covers the parent node reader and both root-frame store paths. It still requires the earlier buffer expansion, H_msg splice and physical traversal to establish the register and memory conditions.

**What is true about the encoding.** [WireRetry.lean](WireRetry.lean) proves both directions of the 23,088-bit wire map given the shared label, and rejection by the parent-wire compactor for a different label. Fifteen bits and the parent's one padding bit are omitted. Raw 256-bit answers with a specific label correspond bijectively to a 225-bit prefix and a 16-bit suffix, i.e. exactly `2^241` answers per label. This says nothing about uniformity after a key is selected. [Arithmetic and wire receipt](math-kernel.json).

**The conditional keygen calculation.** [The reference](tree15.py) and [RV implementation](match.c) collect 160 distinct left labels, then stop on the first matching right label. A successful run costs `391872 + 4L + 3R` blocks, where L and R count *all* attempted paths. The fixed term includes four paid calls to replay the winning left path and one final root hash. This is a source-level cost decomposition tested on both keys; it is not yet a universal machine theorem.

The calculation requires a precise premise: after any reached cold keygen history with t previous trials on the same side, the current final Merkle input is fresh with probability at least `1 − 3t/2^127` (left) or `1 − 2t/2^127` (right), and a fresh answer has the uniform 15-bit label. The left collection then has a next-new-label probability ≥127/128 until 160 labels are stored: at most 159 labels are excluded. Conditional on the full left collection and past right trials, a right trial has success probability ≥1/208. Charging repeated intermediate frames as possible failures avoids assuming independent trial results.

Under those per-history bounds, left exhaustion by 1,024 attempts implies at least 865 failed additions; the union over ≤2^1024 subsets costs ≤2^-5031. Right exhaustion by 32,768 attempts costs ≤(207/208)^32768 ≤2^-227. Both counts are per key. The kernel checks the integer inequalities, including the positive denominators and the room for the parent's old all-message terms **if those terms can be re-established**. This is not a completeness theorem for Match15.

For the keygen moment let z = 2^(16/395263). With z bounded above by 1.00002806, the per-history geometric envelope for all paid trials is

```text
z^391872 × (127 z^4 / (128 − z^4))^160 × z^3 / (208 − 207 z^3)
```

The kernel checks an integer enclosure strictly below **61,793**, against a budget of 65,536. Evaluating the expression at the rational upper endpoint gives about 61,792.4923. To transfer the result to the official expectation, prove the per-history hazard by tracking the **first repeated intermediate input**, prove that each half's changing addresses start empty in the cold execution, and connect the stopped process and the cold/replayed costs to these program images. Failed or unreached stages must be priced according to the official experiment.

**What prevents qualification.** Even perfect retry estimates do not prove strong unforgeability. Replacing the two successful child labels by independent uniform labels cannot reproduce their joint law: equality is certain on a successful matched key but has probability 1/32,768 for two independent fresh labels. This is an obstruction to that proposed proof shortcut; it is not an attack on the scheme. The adaptive proof must preserve previous answered queries, include failed pad rows and the disclosed authentication siblings, and charge every replay in the official total-query game. Universal machine/termination bounds, all-message completeness, both compression moments, the full security theorem and an unchanged official checker receipt are still open. Verification has **no compression headroom** at the measured 2,367 blocks.
