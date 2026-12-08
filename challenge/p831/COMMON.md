The 2,831-byte pilot uses the specification’s "pilot" rows.

The accepted entry (S = 2,832, A = 19,516) is in the upstream directory
`submission/ShrincsGolfCandidate/M167_2832`. The pilot changes one thing: in the TOP tree only (layer 3, 416 live leaves in 512
slots, all indices as accepted) the output label D of the wholly unused interval [448,512) (the node at height 6,
index 7) is replaced, as an input to its parent, by D XOR t for the first t in 0..32767 such that the resulting right
half-root Y_t (height 8, index 1) agrees with the left half-root L (height 8, index 0) on the low 8 bits. Each
candidate costs two joins: wireH 3 0 3 6 (node(6,6), D XOR t) reduced by merkleNodeOf gives node(7,3)_t, and
wireH 3 0 1 7 (node(7,2), node(7,3)_t) reduced gives Y_t. t = 0 is the accepted tree and wins if it already agrees.
The winner's three values (the label D XOR t as the sibling at height 6, node(7,3)_t, Y_t) replace the accepted
ones everywhere: authentication paths, the message-carry target r = (opposite half) mod 83,531, the public key
(the accepted final hash wireH 3 0 0 8 L Y_t, low 128 bits). Exhaustion of the 32,768 candidates is a failure of
key generation or of the running signature (never a zero key, never a retry with another salt).
Wire: the accepted 2,832-byte encoding with byte 2565 removed (bits [20520,20528): the low 8 bits of the quotient
`authTopRem` = floor(Y / 83,531) for the opposite half Y): 2,831 bytes. The verifier inserts a zero byte there,
decodes as accepted to a quotient q0, computes its own half-root x by the accepted climb, and restores
q = q0 + ((99 * (x - r)) mod 256) with r the message-carry residue, then y = 83,531 q + r, rejects y >= 167 * 2^120,
and finishes as accepted. Nothing else changes: lower layers, the few-time forest, WOTS ranks and sums, counters,
all hash frames. Claim: S = 2831, verifier compressions at most 2,322, cycle ceiling 200 * 2831 = 566,200.
The proof sources require a configured Lean build and follow the accepted files' constraints: no `sorry`, no new axioms and no `native_decide` where the accepted file avoids it.
