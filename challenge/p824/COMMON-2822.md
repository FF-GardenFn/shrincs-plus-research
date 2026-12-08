The 2,822-byte entry supersedes the 2,824 row where the two rows differ.

Base: the live upstream `submission/` (S = 2,825, submission c5cfe450), directory
ShrincsGolfCandidate/M167_2832. There are four paper studies with exact scripts and witnesses (s1a, s1b: one
search; t1a, t1b: three searches; the t1 pair agree to the last digit and their witnesses files hold every constant).
The pilot is our finished 2,831-byte entry on an earlier accepted tree (one search in the top tree), with its
specification, machine design, programs and proof notes: the model for everything here.

The 2,822 row changes four things on the live tree and nothing else.
1. Top tree (layer 3), as in the pilot but modulo 161: the label D of the unused interval [448,512) (node at height
   6, index 7) becomes D XOR t as input to its parent for the first t in 0..32767 such that the right half-root and
   the left half-root, as natural numbers below M = 136 * 2^120, agree modulo 161. Two joins per candidate. In key
   generation and, before the salt, in signing. Exhaustion is a failure (no retry).
2. Layers 0 and 1 (height 10, 992 live leaves, pad leaves 992..1023): the pad subtree's node D = (height 5, index
   31) becomes D XOR t as input to its parent for the first t in 0..32767 such that the right half-root (height 9,
   index 1) and the left half-root (height 9, index 0) agree on the low byte. Four joins per candidate (heights 6,
   7, 8, 9, with the fixed left siblings (5,30), (6,14), (7,6), (8,2)). Run each time signing builds such a tree
   (after the layer's counter search succeeds). The winner's values replace the live ones everywhere: the pair the
   next layer signs, and the authentication path (a signed leaf in [512,768), [768,896), [896,960), [960,992) takes
   the winner's sibling at height 8, 7, 6, 5 respectively, the last being D XOR t itself; a signed leaf in the left
   half takes the winner's right half-root). Exhaustion is a failure of the running signature. "Which layers are
   searched" is ONE definition (layers 0 and 1); the fallback row 2,823 turns layer 1 off.
3. Chain sums htV = (418, 418, 471, 418) (live: 419, 419, 471, 419). For each changed layer: rank count
   N = 4235435847296044771504420980982282 (22 digits in 0..42, sum 418, at most one digit 41), carry 42681, counter
   caps 680443 (layers 0, 1) and 2721772 (layer 3), auth0 high radix 209, Barrett constant 0x9ceae12d3ca197e9.
   Layer 2 is untouched. K_HIT_144, htPrBits (23, 23, 30, 92) and M_PR stay. VERIFY_COMPS = 64 + 525 + 1725 = 2314.
4. Wire, 2,822 bytes: the live 2,825-byte layout with three holes, in live coordinates bytes 2190 and 2325 (the low
   byte of the travelling half-root of layers 0 and 1: Merkle slots 12 and 21, 15 raw bytes each in the live wire,
   14 here, their high digits of radix 136 unchanged) and 2565 (the top sibling's quotient: the live wire stores
   q = floor(y / 128500) in 13 raw bytes and a high digit of radix 70; here q' = floor(q / 161) in 12 raw bytes and
   a high digit of radix 111). Region lengths 2563 + 64 + 28 + 167. The verifier restores each lower byte from the
   half-root it computed itself, and the top quotient as q = 161 q' + ((22 * (x - r)) mod 161) with x its own
   half-root and r the message-carry residue, y = 128500 q + r, rejecting y >= M. One wire per accepted opening.
Claim: S = 2822, verifier compressions at most 2,314, cycle ceiling 200 * 2822 = 564,400.

The pilot proof avoids comparing two different `match`es on an evaluated program and applying `rfl`, `decide`,
`simp` or `norm_num` to a term containing a search result or a tree build. Named lemmas expose the irreducible
definitions of the search results and subsequent state. The proof uses induction on VARIABLE fuel before
instantiation at 32,768 and keeps large numerals out of types.
The proof sources require a configured Lean build and follow the live files' constraints: no `sorry`, no new axioms, no `native_decide` where the live file avoids it, and no command that runs code at compile time.

`z1/SPEC.md` has nine sections. Section 8 identifies the source files and gives the names and types of their interfaces.
`z1/constants.json` holds every constant; `z1/reference.py` is the executable reference.
Where this page and SPEC.md differ, SPEC.md specifies the row. `z2/SECURITY.md` is the proof plan of the security chain.
