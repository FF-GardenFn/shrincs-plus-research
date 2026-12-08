Common facts for the 2,824-byte port of the finished 2,831-byte pilot onto the live tree.

The live entry is the upstream `submission/` (S = 2,825, A = 19,568, submission c5cfe450), directory
ShrincsGolfCandidate/M167_2832. The pilot has 74 changed or new files (certified on the earlier
accepted tree, submission 62ad48fd). A mechanical three-way merge used that earlier tree as the common ancestor.
Conflict markers identify overlapping edits; unmarked files merged cleanly or were unchanged on the live tree.
This merge was not compiled. `s1/s1a-report.md` and `s1/s1b-report.md` are two independent paper studies of this
port, and `s1/s1a-witnesses.json` holds the exact constants (`s1/s1a-audit.py` computes them).

The port changes three things on the live tree and nothing else.

1. The search in the TOP tree, as in the pilot (layer 3, 416 live leaves in 512 slots): the label D of the wholly
   unused interval [448,512) (the node at height 6, index 7) is replaced, as an input to its parent, by D XOR t for
   the first t in 0..32767 such that the right half-root Y_t (height 8, index 1) and the left half-root L (height 8,
   index 0), read as natural numbers below 136 * 2^120, agree MODULO 161 (the pilot's condition was agreement on the
   low 8 bits; the live message gate T = HMSG_T_MSG = 128,500 is divisible by 4, so a byte no longer determines a
   byte of the quotient). Two joins per candidate, t = 0 is the live tree, exhaustion of the 32,768 candidates is a
   failure of key generation or of the running signature, exactly as in the pilot.
2. Wire. The live encoding stores the top sibling y as r = y mod T (carried by the message digest) and the quotient
   q = floor(y / T): 13 little-endian raw bytes starting at byte 2565 and a high digit of radix 70 in the small
   field (AUTH_TOP_HI_RADIX). The port stores q' = floor(q / 161) instead: 12 raw bytes at 2565..2576 and a high
   digit of radix 111 = ceil(136 * 2^120 / (128500 * 161 * 2^96)). Regions 2565 + 64 + 28 + 167 = 2,824 bytes. The
   verifier computes its own half-root x by the live climb (eight joins), restores
   q = 161 q' + ((22 * (x - r)) mod 161) (22 is the inverse of 128,500 modulo 161; the subtraction is modulo 161),
   y = 128500 q + r, rejects y >= 136 * 2^120, and finishes as live. One wire per accepted opening.
3. One verifier compression is freed, because the allowance at 2,824 bytes is floor(4121 * 2824 / 5024) = 2,316 and
   the live verifier uses 2,317: layer 2's chain sum htV 2 goes from 471 to 470. Dependent constants (all in
   `s1/s1a-witnesses.json`): N_HTX_2 = 5046182090992630561397905801875009, htCarryT 2 = 35824, htMaxCtr 2 = 744937,
   htAuth0HiRadix 2 = 249, BARRETT_M2 = 0x83b4d068a56c7467, the rank metadata words, the small-field product, the
   budget witnesses (SR2_NUM = 11186809, the retry row potentials U_0 = 20165 ...). K_HIT_144, the four rejection
   exponents htPrBits and M_PR stay as live. VERIFY_COMPS = 2316.

Claim: S = 2824, verifier compressions at most 2,316, cycle ceiling 200 * 2824 = 564,800.

The pilot proof avoids comparing two different `match`es on an evaluated program and applying
`rfl`, `decide` or `simp` to a term containing the search result. Irreducible definitions protect the search
result and the resulting heap; induction on variable fuel gives the search facts.
The proof sources require a configured Lean build and follow the live files' constraints: no `sorry`, no new axioms and no `native_decide` where the live file avoids it.
