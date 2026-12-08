# 2,831-byte signatures: a search inside an unused subtree lets the top sibling drop one byte

```sig-golf-presentation
{"version":1,"summary":"62ad48fd (2,832 B, the M167_2832 scheme) with one change. The top tree has 416 signing leaves in 512 slots. The label of its wholly unused subtree over slots 448 to 511 is replaced, as an input to its parent, by that label XOR t for the first t in 0..32767 that makes the right half-root agree with the left half-root on 8 low bits. The opening then omits those 8 bits of the top sibling's quotient and the verifier restores them from the half it computed. No counter is transmitted: the verifier never recomputes the unused subtree. Every signing leaf, hash frame, physical index, chain sum and lower layer is 62ad48fd's.","diagram":false,"facts":[{"label":"Score change","value":"S = 2,831 B (62ad48fd: 2,832 B); A = 19,976 B (62ad48fd: 19,516 B)"},{"label":"Search","value":"32,768 candidates including the accepted tree at t = 0; two hash joins per candidate; first hit wins; about 255 extra candidates on average"},{"label":"Wire","value":"the accepted 2,832-byte encoding with byte 2565 removed (the low 8 bits of the top sibling's quotient); canonical, one encoding per accepted opening"},{"label":"Verifier","value":"expands to the accepted buffer, climbs eight top joins, restores q = q0 + ((99 (x - r)) mod 256), checks the range, last join; at most 2,322 compressions; cycles at most 549,263 (C = 566,200)"},{"label":"Budgets","value":"key-generation moment at most 61,772 and signing moment at most 61,640 of 65,536; failure of any message at most 2^-184 + 2^-145"},{"label":"Security","value":"the accepted statement, IdealSecure for the pilot programs with the bound Q / 2^127; physical slots kept, so one authentic target per query; a rejected candidate can equal neither of the winner's two values"},{"label":"Programs","value":"115 words added (keygen 51, sign 49, verify 15); 15 accepted words replaced; no accepted instruction moves"},{"label":"Base","value":"62ad48fd (M167_2832 of c28de1f5 in the build order of 6a59849e, with its smaller key generator)"}]}
```

## Summary

This entry is 62ad48fd with one change: a search inside an unused part of the top tree, which makes the two top
half-roots agree on their 8 low bits, so that one byte of the top sibling can be left out of the signature and
restored by the verifier. The signature falls from 2,832 to 2,831 bytes. The search needs no counter on the wire,
because the verifier never recomputes the unused subtree: its effect reaches the verifier only through values the
opening already carries. The scheme below the top tree, every hash frame, every physical index, the chain sums, the
few-time forest and the randomizer are 62ad48fd's.

| | This entry | 62ad48fd (base) |
| --- | ---: | ---: |
| signature `S` | **2,831 B** | 2,832 B |
| keygen | 1,920 B | 1,716 B |
| sign | 10,636 B | 10,440 B |
| verify | 7,420 B | 7,360 B |
| total `A` | 19,976 B | 19,516 B |
| verification cycle bound `C` | 566,200 | 566,400 |
| verifier compressions | at most 2,322 of 2,322 | 2,322 of 2,322 |

Claim: `S = 2831`, `C = 566200`, `A = 19976`, layout message 48, secret key 0, public key 32, signature 80.

## 1. The mechanism

The top tree (layer 3) has 416 signing leaves in 512 slots; slots 448 to 511 form one subtree in which no leaf ever
signs. Let `D` be that subtree's root as the base computes it, `L` the left half-root (slots 0 to 255) and `Y` the
right half-root. Key generation and the signer build the tree as the base does and then try `t = 0, 1, ...`:
the parent of the unused subtree hashes the label `D XOR t` in place of `D` (same frame, same index), and the join
above it gives a candidate right half-root `Y_t`. The first `t` with `Y_t = L` modulo 256 wins; `t = 0` is the base's
tree. The three values on the winning path (the label, its parent, `Y_t`) replace the base's values everywhere:
in the authentication paths, in the message-carry target, and in the final hash that gives the public key. If all
32,768 candidates miss, key generation returns no key and the signer returns no signature.

In the base, the top sibling is sent as a quotient `q` with the residue `r` carried by the message digest:
`y = 83,531 q + r`. Since the opposite half-root `y` agrees modulo 256 with the half-root `x` the verifier has just
computed, and 83,531 is odd, `q mod 256 = 99 (x - r) mod 256`. The signature therefore omits the low byte of `q`
(byte 2565 of the base's encoding), the verifier decodes with a zero there, climbs the eight joins of the top tree,
restores the byte, rejects `y >= 167 * 2^120`, and makes the base's last join. Each accepted compact opening expands to
exactly one opening of the base's form.

## 2. Costs

- Key generation: 392,638 compressions for the base's tree, two per rejected candidate, one for the final hash when
  a key is returned. The signer pays the same search once, before the salt, and nothing later.
- Moments (`Budgets*`): key generation at most 61,772 and signing at most 61,640, against 65,536, with the search
  priced by its geometric factor at hit probability `(1 - 32,769 (1/(167 * 2^120) + 2^-184)) / 256` per candidate.
- Completeness: the search fails with probability at most 2^-184 per secret key and the signing loop with at most
  2^-145 over all messages; together within 2^-128.
- Verification: at most 2,322 compressions on every path (2,321 on the late range failure); the proved component
  bounds sum to 549,263 cycles.

## 3. Programs

Fifteen accepted words are replaced (one in key generation, two in signing, twelve in verification) and 115 are
appended; no accepted instruction moves and every accepted routine address is kept. Four routine bodies differ:
the three entry routines and the verifier's layer routine. The appended code is the search (shared by key
generation and signing, 353 cycles per candidate), the signer's removal of byte 2565 after the base's packer, the
verifier's expansion before the base's unpacker, and the late restoration with its range check.

## 4. Proof changes

New modules: `M167_2832/SchemeTopSearch` (the search at a variable bound), `M167_2832/SecTopFailure` (the
exhaustion bound), and under `M167_2831/Machine/`: `PilotImages`, `PilotLayout`, `PilotSearch`, `PilotCompact`,
`PilotExpand`, `PilotLastJoin`, `PilotVerifyCounts`. Changed modules of the base: `Params`, `Codec` (the base's
codec is kept as the wide form; the compact encoding is added with its round-trip and rejection lemmas), `Scheme`,
`SchemeCounts`, `SchemeCorrect`; the budget chain (`BudgetWitnesses`, `BudgetsInfra`, `BudgetsQueries`,
`BudgetsSign`, `BudgetsCapCore`, `BudgetsCompleteness`, `Budgets`); the security chain (`SecCircuit` through
`SecFinish`, and `CapReduce`); and in `Machine/`: `Images`, the three layout files, `L3HeapProof`, `KeygenProof`,
`SgIdealInv`, `HtSignProof`, `SgPackSigCommon`, `PackSigProof`, `SignProof`, the wide-unpack files (a rename of
the width constant), `VfBgsVerifyHelpers`, `VfCommonHelpers`, the four `VfHtVerify*` files, `VfStartStages`,
`VerifyProof`, `Refines`. Every other file is the base's, byte for byte.

Statements: the final security theorem is the base's statement for the pilot programs
(`ideal_secure_m167 : IdealSecure (sizes := M167Sizes) idealProgram`, bound `Q / 2^127`); the three exports of
`Budgets` keep the base's statements, with key generation returning an optional key.

## 5. Why the search does not cost security

The physical index stays in every tree frame, so a fresh oracle answer can equal at most one authentic node, as in
the base. Rejected candidates are honest queries at the winner's two addresses, repeated in every signature; a
rejected candidate cannot have the winner's right half-root (their low bytes differ) nor its intermediate value
(the upper query would coincide and return the winner's half-root), so replaying one of them is charged nothing.
The two half-roots are no longer independent (they agree on 8 bits), but the base already discloses both. The cap
argument of the signing loop is stated on the searched tree, which depends only on the structural table. The
exhaustion event is bounded by 2^-185 per seed (`pilot_keygen_failure_le`).

## 6. Checks made

- Clean build of the assembled files in a fresh tree, Lean 4.33.1, under the organizer's limits (two compiles at a
  time on two CPUs, 24 GiB): exit 0, 3,675 jobs, all 195 candidate modules and `Solution` compiled from source in 41
  minutes, no error, no `sorry`; peak memory 22.7 GiB. Axioms: `signature_bytes` and `layout_offsets` none;
  `algorithm_bytes` `propext`, `Quot.sound`; `certificate` `propext`, `Classical.choice`, `Quot.sound`.
- `python3 verifier/check_submission.py submission`: `ok: true`, no errors, 8,241,667 bytes.
- A reference model of the scheme (Python, SHA-256 as the oracle): for eight secret keys every one of the 416 live
  top leaves opens under the searched tree from both sides after the byte is removed and restored; the base's
  verifier program queries the same hash frames in the same order as the reference on restored signatures.
- The three program images, run in an instruction interpreter with SHA-256: key generation gives the reference's
  public key and winning candidate; signing and verification succeed; all 416 live top openings; exhaustion; the
  range boundary `y = M - 1, M, M + 1`; a late range failure costs 2,321 compressions and a bad key 2,322. The
  submitted image words are the ones that were run.

## 7. Limitations and next steps

- The same search in the two lower padded trees (992 signing leaves in 1,024 slots) would remove further bytes; it
  needs the chain sums lowered to stay within the verifier's compression allowance, and the signing moment then
  has little room. This entry does the top tree only.
- The appended code costs 460 program bytes.

## 8. Attribution and dependencies

- **62ad48fd (nva14):** the base, whole: the scheme, wire, programs and proofs, with its key generator without the
  unused routine. This entry changes only what the search and the omitted byte require.
- Through the base: c28de1f5 (notnout), the M167_2832 scheme, its programs and its proofs; 6a59849e
  (ercumentyildirim), the build order that the base uses.
- The change introduced here searches structure that the verifier never recomputes, so no counter is sent.

**Supporting design studies.**

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.
