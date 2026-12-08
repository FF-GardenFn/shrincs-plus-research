# FixedSum29 security in the random-oracle model

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

**Status: proposed reduction, not an accepted proof.** The reference-security conclusion remains a proposal. Independent checks cover the numerical bounds and the core algebra; the candidate-specific planted-oracle coupling, hidden-input independence and exact-image transfer are open. “One canonical payload per header” applies to the node tags only, not the public digest tag. The incumbent’s occupancy *types* use eight trees, despite historical comments: its iid-tape lemmas can be reused after establishing the new field law; its raw parser and end-to-end certificates do not transfer. See [the accounting review](SECURITY-ACCOUNTING.md) and [the obligations](../proofs/OBLIGATIONS.md).

Original report SHA-256: 63cf1a7b882e67d4760c8ff0fbbaf177e9371e116986d7d6a1c4901825dbfc84.

---

**Proved for the random-oracle interpretation of `reference.py`:** every WOTS address signs one fixed child root, including when many messages reuse a bottom FORS location. With the accounting below, the reference algorithms satisfy the classical single-user bound \(\Pr[\mathrm{win}]\le Q/2^{127}\), including a second signature on an old message. This is a mathematical proof for the reference algorithms; transfer to exact program images remains open.

**Interface and costs.** Write \(N=\mathrm{Byte}^{16}\), \(M=\mathrm{Byte}^{32}\), and \(U=|N|=2^{128}\). The oracle is \(H:\coprod_{k\ge1}\mathrm{Byte}^{64k}\to M\). For fixed \(H\), keygen has type \(M\to N\), sign has type \(M\times M\to\Sigma\), and verify has type \(N\times M\times\Sigma\to\mathrm{Bool}\), where
\[
\Sigma=N\times(N\times N^{16})^8\times(N^{29}\times N^9)^5
\]
is exactly 5,232 bytes. `reference.py:13–31` uses a 16-byte little-endian `<BBHIQ` header, the indicated payload, then zeroes to the next block boundary:

| Tag | Payload, in order | Bytes submitted to \(H\) |
|---|---|---:|
| 1 NONCE | full 32-byte seed, message | 128 |
| 2 DIGEST | public root, 16-byte nonce, message | 128 |
| 3 WPRF / 7 FPRF | full 32-byte seed | 64 |
| 4 STEP / 8 FLEAF | one node | 64 |
| 5 WPUB | 29 ordered endpoints | 512 |
| 6 XNODE / 9 FNODE | ordered left and right nodes | 64 |
| 10 FJOIN | eight ordered roots | 192 |

There is **no public seed in the node frames**. A WOTS step header is `(4,layer,step,chain,globalLeaf)`; `reference.py:68–73` gives the XMSS and FORS parent addresses. The fixed arity per tag, bounded address fields and fixed payload widths make the typed encoding injective. Out-of-image raw queries still receive full oracle answers. Nodes use the first 16 bytes; tag 2 selects eight little-endian 16-bit indices and a separate 45-bit location. All 32 answer bytes remain visible to a raw querier.

A full XMSS tree takes \(X=512(29\cdot25+1)+511=372{,}223\) **calls**. Keygen takes \(X\); sign takes \(5X+511+8(3\cdot65536-1)+3+29+359=3{,}434{,}873\); verify takes \(1+8\cdot17+1+5(337+1+9)=1{,}873\). Thus a completed typed run with \(s\) signing requests and \(q_A\) adversary hash calls costs exactly \(372{,}223+3{,}434{,}873s+q_A+1{,}873\), including repeats. `CONSTRUCTION.md:26` counts **compressions** instead. The game counts calls (`OFFICIAL-RULES.md:121–135`).

**Per-address binding.** For bottom location \(b\), the WOTS address at layer \(\ell\) is \((\ell,g)\), \(g=b\mathbin{\gg}9\ell\). Define its canonical child \(C_{\ell,g}\) as follows:

- \(C_{0,g}\) is tag 10 on the roots of the eight **complete** FORS trees at \(g\). The selected indices change which secrets and siblings are returned; they never change these roots.
- For \(\ell>0\), \(C_{\ell,g}\) is the XMSS root at layer \(\ell-1\), tree \(g\). Its 512 WOTS leaves are commitments to full endpoints, independent of where signing stopped to copy a chain value.

These are identities for every seed and oracle (`reference.py:34–58,76–83,100–130`). A simulator can therefore fix **one** child and one vector of disclosure positions per WOTS address. Only the sets of disclosed FORS indices grow on reuse. This enforces the invariant without signer state or a restriction on repeated locations.

Here is the probabilistic binding interface. For each public header \(a\), fix its canonical payload \(x_a\) and output prefix \(y_a\). A verifier query can witness either a **different payload returning \(y_a\)** or a **correct, still-hidden input** at tag 4 or 8. There is one output target per header, not one target per signature.

To justify the rates, sample independent full 256-bit answers for the canonical circuit and an independent residual oracle. Install each canonical answer at its canonical input. In dependency order, each input is determined before sampling its header’s answer, and no header has two canonical payloads. This gives exactly the random-oracle law conditional on the seed. For the probability comparison, treat all Merkle values, child roots and WOTS values at or after their disclosure positions as visible. The cuts depend only on child-root labels. Earlier chain inputs and unreleased FORS secrets remain independent uniform nodes.

Run a comparison transcript that answers tests of still-hidden inputs from the residual oracle and records guesses without reporting them. On FORS disclosure, use the canonical entry thereafter; a prior query at that secret was already a recorded guess. Each hidden-input test costs at most \(1/U\) in this transcript. Each first residual query at a payload costs at most \(1/U\) for matching its header’s fixed output target; repeats create no new match. This argument does not condition a fresh-guess bound on previous guesses having failed. Likewise, mask the private frames: a raw tag 1, 3 or 7 query names at most one possible **full seed**, at bytes 16–47, so costs at most \(1/U^2\).

To see that the witnesses suffice, descend from the accepted public root. Without an alternate-payload hit, each parent forces its ordered children, and WPUB forces all 29 endpoints. The positions \(s_j=24-d_j\) sum to 359; `params.py:20–60` gives injectivity by rank/unrank. A different child therefore starts strictly earlier in some chain. To reach the canonical endpoint it must merge through an alternate payload or use the hidden canonical input at step \(s_j-1\). For the same child, tracing back to the same starts forces the exact signature values. Descending through FJOIN, FNODE and FLEAF likewise forces every selected FORS opening. Thus for fixed `(message, nonce)` all accepting bytes are canonical outside the recorded events. An undisclosed canonical FORS secret is tested by the **counted final verifier**.

**Adaptive occupancy.** Put \(B=2^{45}\), \(I=2^{16}\), so \(I^8=U\). At the first signing of a message \(m\), its masked tag-1 nonce is uniform. If \(d_m\) earlier tag-2 queries named this public root and \(m\), their chance of having named that nonce is at most \(d_m/U\). Across first signings, \(\sum_m d_m\le q_d\), the number of external digest calls: the frame identifies exactly one message. Outside this prior-query event, assigning the next independent full digest answer to the new signing coordinate is exact lazy sampling. Repeated messages use their old answer.

Presample the permitted \(n=2^{40}\) signing answers as a proof tape; unused entries incur no calls. For this **whole** tape let \(T_b\) count visits to \(b\) and \(D_{bi}\) count distinct indices in column \(i\) there. A fresh external digest, even one asked *before* later disclosures, is covered with conditional probability
\[
p=\frac1B\sum_b\prod_{i=1}^8\frac{D_{bi}}I
\;\le\;\frac{\sum_b T_b^8}{BU}.
\]
The fixed-tape conditioning matters: the adversary can choose its next query type from its observations. The mean in `CONSTRUCTION.md:30` alone does not justify multiplying two adaptive counts.

Here is a concrete tail bound. The factorial-moment expansion gives \(\mathbb E[\sum_b T_b^8]/B\le\sum_{j=1}^8 {8\brace j}/32^j=204956838785/2^{40}<3/16\). For \(F=\sum_b\min(T_b,4)^8\), moving one tape entry changes \(F\) by at most \(4^8-3^8=58{,}975\). Bounded differences gives \(\Pr[F>B/5]\le\exp[-2(B/80)^2/(n\,58975^2)]<2^{-145}\). Also, for \(N_j=\#\{b:T_b\ge j\}\),
\[
\Pr[N_j\ge r]\le\frac{(B/(32^j j!))^r}{r!},
\]
by choosing \(r\) bins and disjoint groups of \(j\) visits. For \((j,r)=(5,2^{16}),(7,32),(22,1)\) the bounds are respectively below \(2^{-65536},2^{-181},2^{-134}\). Outside these four exceptions,
\[
\sum_b T_b^8\le B/5+2^{16}6^8+32\cdot21^8<B/4.
\]
Consequently \(p\le1/(4U)\) except on a tape event of probability \(\delta<2^{-133}\). This covers late disclosure and adaptive stopping. A digest coordinate first filled by the signer needs no fresh trial: with its original message and nonce, canonical acceptance is a transcript replay.

**Combining the rates.** Stop before exceeding \(Q\). On the same comparison transcript let \(q_s,q_d,q_b\) count external private-frame, digest and public-node calls, including final verification; let \(q_h\le q_b\) count tags 4 and 8. For a feasible budget the preceding bounds give
\[
\Pr[\mathrm{win}]
\le \delta+\mathbb E\!\left[\frac{q_s}{U^2}+\frac{5q_d}{4U}
                      +\frac{q_b+q_h}{U}\right]
\le \delta+\frac{2(Q-372{,}223)}U
\le \frac Q{2^{127}}.
\]
The exceptional tape probability fits within the calls already charged for keygen. Below the keygen-plus-verify cost the win probability is zero.

**Upstream comparison and remaining work.** `ShrincsSecurityOracleEmbedding.joint`, `erase_raw` and `raw_joint` are parametric and transfer verbatim for an injective wire map. `ShrincsSecurityCandidateTargets.wire_injective`, `machine_address_unique` and `target_bound` use a different address carrier and public hash frame. `ShrincsSecurityDigestPrior.prior_history` and `total_count` retain their counting argument but need the tag-2 request above. `ShrincsSecurityWotsEndpoint.classify` fixes 35 chains ending at 15; it needs the 29-chain, endpoint-24 antichain statement. `ShrincsSecurityXmssEndpoint.classify` and `ShrincsSecurityForsEndpoint.field` retain the ordered-path argument but need the actual FixedSum29 headers and canonical openings. Neither the ten-tree `ShrincsSecurityOccupancyRates.finite_rate` nor the modulo-four `ShrincsSecurityDomainRates.one_call` transfers.

The remaining proof work is to formalize these reference-specific statements and, for machine transfer, prove output/failure agreement and **reference calls ≤ machine calls** for every input and oracle, including final verification. Those are the hypotheses illustrated by `ShrincsSecurityCompiledTransfer.outputs`, `costs` and `security`. No FixedSum29 images or such refinement proofs are among the supplied files.