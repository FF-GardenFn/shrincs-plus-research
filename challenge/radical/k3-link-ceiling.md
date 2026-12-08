# The capacity of a one-time link

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

---

**PROVED: The links are closed at the two-value threshold.** At its own verifier budget, no accepted link can shed two values, even if the message chooses the opening in a hash graph. **CHECKED:** Moving compressions between links can save four values in total. With each accepted tree’s forest, positions, carries and counters held fixed, the wire-and-verifier floor is **2,768 bytes** for the 2,832 tree and **2,780 bytes** for the 2,844 tree: **64 bytes below each**. Ordinary products cannot attain either floor under the corresponding keygen budget.

**PROVED: The graph bound.** Model each secret-derived value as a vertex with one prescribed hash input. An opening supplies a cut: its values suffice to evaluate the committed root. The cut and evaluation order may depend on the message. Two messages must have incomparable openings under forward derivation. This is structural one-time security; oracle guesses and collisions are separate charges in RULES.md:135.

Put \(B(n,t)=\binom{t+n-1}{n-1}\). If the compulsory final hash costs \(b\) compressions, then **\(N\le B(n,V-b)\)**. Expand that hash, then trace its required inputs backwards in a fixed order, visiting shared vertices once. Before each of the first \(n-1\) supplied values, record how many new hash vertices were expanded. These nonnegative counts sum to at most \(V-b\), giving at most \(B(n,V-b)\) records.

The record determines the disclosed prefix \(P\). If one more value is needed, every path from a secret to the root avoiding \(P\) must pass through it. Two candidate last values therefore lie on the same such path. The earlier one, together with \(P\), derives the later: otherwise a path to the later value avoiding both could be extended to the root. The two openings would be comparable. An opening ending early likewise cannot coexist with an extension of itself. Thus each record represents at most one message. The argument covers merges, shared subgraphs and message-dependent walks; it does not assume parallel chains.

**PROVED: Tightness.** With caps \(c_i\), the maximum product antichain below verifier sum \(t\) is the coefficient of \(\prod_i(1+x+\cdots+x^{c_i})\) at rank \(\min(t,\lfloor\sum c_i/2\rfloor)\): the product’s symmetric chain decomposition meets that rank on every chain surviving truncation. Taking every cap equal to \(t\) realizes all \(B(n,t)\) weak compositions. Hence the bound is **exact with the prescribed six-block endpoint hash**. If a graph may replace that hash, only one final compression is compulsory; \(B(n,V-1)\) is the general upper bound derived here. This is not a theorem about arbitrary oracle programs: a signer allowed about \(2^{128}\) trials could search for a message-specific preimage of a fixed 128-bit root, outside the graph model and the contest budgets.

**CHECKED: Accepted layers.** \(V\) below includes the six endpoint blocks but excludes the digest hash and position path. \(N\) counts ranks **per carried label**. The 2,844 decoder carries another 15 bits; the 2,832 decoder carries \(\log_2 52410=15.678\) or \(\log_2 39270=15.261\). Its restriction to at most one digit \(w-2\) costs only 0.071 or 0.025 bits against the unrestricted rank at the same caps. Sources: Digits.lean:230, DigitsCarry.lean:18, F5d/DenseRank.lean:12, WotsCode.lean:34, Params.lean:280.

| Tree, layers | \(n,V\) | Achieved bits | Six-block maximum | Any-graph upper | Gap, bits: six / general upper | Values removable: six / general upper |
|---|---:|---:|---:|---:|---:|---:|
| 2,832: 0, 1, 3 | 22, 424 | 111.706 | 118.169 | 118.520 | 6.463 / 6.814 | 1 / 1 |
| 2,832: 2 | 21, 469 | 112.123 | 116.665 | 116.968 | 4.542 / 4.846 | 0 / 1 |
| 2,844: 0 | 23, 367 | 111.445 | 117.970 | 118.394 | 6.525 / 6.948 | 1 / 1 |
| 2,844: 1 | 22, 413 | 111.550 | 117.382 | 117.742 | 5.832 / 6.192 | 1 / 1 |
| 2,844: 2 | 21, 467 | 111.442 | 116.543 | 116.847 | 5.100 / 5.405 | 1 / 1 |
| 2,844: 3 | 20, 515 | 111.730 | 114.615 | 114.878 | 2.886 / 3.148 | 0 / 0 |

**CHECKED:** The last column inverts the binomial bound at the actual rank count. The closest call is the 2,832 tree’s layer 2: twenty values give **112.071** bits at 463 chain steps and **112.129** at 464. One compression decides it. The closed 2,833 claim also used fixed sums, with position-specific caps and 86 WOTS openings (claim text:21).

**PROVED: A non-product can win strictly if the leaf format can change.** For any listed \(n\), give all chains length \(t=V-6\). Hash four endpoints into \(G\) in one block; hash \(G\) and the remaining endpoints in five blocks. Make chain five’s base \(H(a,b,c,d)\). Ordinary openings realize all \(B(n,t)\) messages. Add one message revealing \(G,a,b,c,d\) and endpoints 6 through \(n\). It sends \(n\) values and costs \(1+t+5=V\). Ordinary openings cannot derive the four base secrets; the extra opening cannot derive the endpoints under \(G\). This gives **\(B(n,t)+1\)** using raw 16-byte values; at \(n=20\) the same construction works with tagged binary joins. Even the general upper bound beats the flat product by at most **0.424 bits** here.

**CHECKED: Joint optimum.** For each exact accepted rank count \(A_i\) and candidate length \(k\), the calculation identified the least integer \(t_i(k)\) with \(B(k,t_i(k))\ge A_i\). An integer DP minimized \(\sum_i(t_i(k_i)+6)\) at each total number of values, then charged the larger of packed wire bytes and \(\lceil5024V_{\rm total}/4121\rceil\). Removing four ordinary chain values saves 64 bytes in both exported packings. The measured forests stay intact (g1:13, g5:9, SchemeCounts.lean:268).

| Fixed wrapper | Optimal values, bottom first | Link compressions, including leaves | Whole verification / allowance | Bytes |
|---|---|---|---:|---:|
| 2,844 | 20, 20, 21, 21 | 459, 461, 391, 395 | 2,276 / 2,280 | **2,780** |
| 2,832 | 20, 21, 21, 21 | 463, 395, 401, 395 | 2,235 / 2,270 | **2,768** |

**CHECKED: Why smaller fails.** Outside the links the costs are \(1+528+37+4=570\) and \(1+541+35+4=581\). The latter transmits 38 upper siblings; three joins are folded into the next digest. Charging all 38 separately gives 2,238 and the same optimum (SchemeCounts.lean:331). One byte below the displayed floors, wire permits only 81 or 82 link values. Even granting each graph a **one-block** final hash, these need respectively **2,324 > 2,279** and **2,283 > 2,269** compressions.

**CHECKED: Signer price.** The 2,768-byte witness’s top leaf alone costs \(21\cdot389+11+6=8,186\) blocks, or **3,405,376** for 416 leaves before tree merges. Keygen allows **395,263**. More generally, donating that entire budget to top-chain steps permits cap sums of only 1,543 or 950 per leaf in the two trees. Balancing caps maximizes every rank coefficient at fixed cap sum. Repeating the DP with that restriction, even ignoring seed costs and headers, requires at least **2,283** or **2,297** verifier blocks at the displayed value totals. Thus **2,768 is the four-link rate floor for these wrappers**; it is not a claimed attainable contest score or a floor for a different forest.
