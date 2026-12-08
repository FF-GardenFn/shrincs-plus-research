# Constant-sum encodings and conditional FORS coverage

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

**Exact: the antichain proves one-time monotonicity and fixes chain work.** A radix-\(w\), \(\ell\)-chain layer of sum \(t\) can encode every 128-bit root iff
\[
[x^t](1+x+\cdots+x^{w-1})^\ell\ge 2^{128}.
\]
Lexicographic unranking gives a deterministic encoding with at most \(\ell w\) digit trials and no hash retries. Two distinct codewords of equal sum each have a coordinate smaller than the other. Thus advancing chains from one disclosed vector cannot reach the prescribed positions for another root. This is an order property; it does not prove that a different signature cannot verify.

For \(w=16,\ell=34\), the coefficient at 210 is below \(2^{128}\), and the coefficient at 211 exceeds it. By symmetry, sum \(t=299\) works. Signing from the chain starts takes exactly **299 chain steps**; verification takes **211** for every root; generating all endpoints takes **510**. Secret derivation and tree construction are additional.

**Comparator work: under an explicit layout.** For \((h,d,a,k)=(45,5,16,8)\), assume ordinary FORS and hypertree paths, a 32-byte type/address header, padding to 64-byte blocks, one derivation per secret element, and one hash per list of endpoints or FORS roots. Then:

- Signature length is \(16[1+8(17)+45+5(34)]=5{,}632\) bytes.
- Verification takes \(2+8(17)+3+5(211+9+9)=1{,}286\) compressions, below the allowed \(4{,}619\).
- Key generation costs \(K=512(34\cdot16+9)+511=283{,}647\) compressions. Full-tree signing, even rederiving the public root and separately computing the five selected WOTS signatures, costs at most \(6K+8(3\cdot2^{16}-1)+3+5(34+299)+4=3{,}276{,}410\).

Those deterministic counts suffice for the two compression moment budgets **if realized by the images**. They do not establish the verifier’s \(1{,}126{,}400\)-cycle ceiling, universal termination, or all-message correctness.

**Exact conditional FORS estimate.** Fix the public key. Model each of \(n\) distinct signing digests and one fresh test digest as independent uniform tuples: one of \(B=2^h\) addresses and \(k\) independent indices in \([m]\), \(m=2^a\). The comparator uses 173 disjoint oracle-output bits. If \(D_{uj}\) is the set of indices disclosed at address \(u\) in FORS tree \(j\), the conditional probability of full coverage is exactly \(B^{-1}\sum_u\prod_j(|D_{uj}|/m)\). Averaging gives
\[
p_n=\mathbb E\!\left[\bigl(1-(1-1/m)^T\bigr)^k\right],
\qquad T\sim\operatorname{Binomial}(n,1/B).
\]
At \(n=2^{40}\), the comparator gives **\(2^{128}p_n=0.18639533\ldots\)**; a simple rigorous upper bound is \(m^kp_n\le\mathbb E[T^k]<0.186408\). There are nevertheless \(2^{34}-1/64\) expected pairs of signing digests sharing an address. Address reuse alone is therefore the wrong event to charge. Changing only \(h\) to 40 raises \(2^{128}p_n\) to about \(4{,}138.96\).

**Adaptive scope.** In the ideal experiment, presample independent sequences of \(n\) signing tuples and \(q\) fresh public test tuples, including final verification if fresh. Whatever their adaptive interleaving, coverage only grows when signing tuples are added, so the probability that any test is covered is at most \(q p_n\). A public digest input later used by the signer needs separate treatment. If the digest binds \((PK,M,R)\) injectively and each unsigned message’s nonce is independently uniform and hidden, \(g\) prior nonce guesses for that message cost at most \(g/2^{128}\). Each guess is charged to at most one first signing request, giving **\(q/2^{128}\)** overall. This handles overlap in the ideal model without assuming that a transcript selected by the adversary is typical.

**Open: exact strong unforgeability.** The shared-oracle proof must justify that ideal experiment for the actual keyed nonce and address encodings; show that every honest use of a given WOTS key signs the same child root; and bound guesses of undisclosed values, alternate chains or authentication paths, and alternate signatures on an already signed message. Canonical parsing and explicit constants matter. The organizer’s security statement requires their **combined** probability to be at most \(Q/2^{127}\) for every \(Q\ge1\), counting all hash calls, not compressions. The antichain and coverage calculation establish useful parts of that proof, but not the inequality itself.
