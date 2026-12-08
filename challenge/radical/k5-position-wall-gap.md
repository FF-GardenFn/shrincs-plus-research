# The cost of authenticating a position

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

---

**PROVED: Verdict.** A 37-bit position costs **\([37,37]\) transmitted words** in this model: 592 bytes, excluding the target. For \(N\) terminals, the optimal worst case is \(\lceil\log_2 N\rceil\). The lower-bound constant and the construction constant are both **\(c=1\)**. None of the \(21\cdot16=336\) byte gap is reachable while retaining all 37 position bits.

**Model.** The addressed hash DAG is fixed. Its \(N\) terminal labels are independently supplied and otherwise unavailable. Every terminal must affect the fully evaluated root: changing it changes the root except upon an oracle-label collision. The verifier knows the index, receives the target from below, and compares the recomputed root with the authenticated root. An opening supplies \(k\) **other** literal 16-byte node labels, each counted once even if reused. It cannot supply the target. Forward evaluation must use the target on an unblocked dependency path. Public addresses are free to describe but occupy block space when hashed; guesses and encoded hints are excluded. k1-dependent-keys.md:27 · leader-2832/RULES.md:79

**PROVED: At most \(2^k\) terminals can open in \(k\) words.** Orient edges from root to inputs. Split each label into an edge so deleting it blocks every use. Add a source \(s\) with one edge to the root and an edge \(t\to z\) from each terminal to a common sink. Replace wide forks by binary forks *in the counting graph only*. This preserves paths and opening witnesses, including at nodes mixing terminals and intermediate values. Deleting an opening’s edges leaves only its target \(t\) reachable among terminals. Delete \(t\to z\) too: the reachable set \(W\) contains an \(s\)-to-\(t\) path and has at most \(k+1\) outgoing edges.

Write \(d(X)\) for the number of outgoing edges. Among sets containing \(S\) and excluding \(z\), let \(m(S)\) be the minimum \(d\), and \(A(S)\) the largest minimizer. It exists because directed cuts are submodular: \(d(U\cup V)+d(U\cap V)\le d(U)+d(V)\), edge by edge.

Start with \(S_0=\{s\}\). Write \(A_i=A(S_i)\), \(m_i=m(S_i)\). Form \(S_{i+1}\) by adding to \(A_i\) every non-sink head of its outgoing edges. Then \(m_0=1\) and \(m_{i+1}\le2m_i\): each boundary edge either ends at \(z\) or exposes a vertex with at most two outgoing edges.

Fix a witness \(W\). Its extra cut cost \(g_i=m(S_i\cup W)-m_i\) is nonnegative and starts at most \(k\). Put \(Y=A(S_i\cup W)\); submodularity gives \(A_i\subseteq Y\), since unioning \(Y\) with \(A_i\) preserves minimality. If \(t\notin A_i\), the first vertex outside \(A_i\) on the witness path belongs to both \(Y\) and \(A_{i+1}\). Their intersection strictly contains the **largest** minimizer \(A_i\), so its cost is at least \(m_i+1\). Hence
\[
g_{i+1}\le d(Y\cup A_{i+1})-m_{i+1}
\le d(Y)-d(Y\cap A_{i+1})\le g_i-1.
\]
Zero extra cost forces \(W\subseteq A_i\). Thus every eligible \(t\) lies in \(A_k\), and their distinct edges to \(z\) number at most \(m_k\le2^k\). A balanced binary tree attains the resulting worst-case bound.

**PROVED: Compression costs.** Counts start with terminal labels available. Each triple is **opening words / verifier compressions / build compressions**. Binary uses \(h/h/(N-1)\). For comparison, a raw four-input hash replaces two binary levels with three siblings and one compression. Four full words leave no room for a separate address; where one is required, that column is unavailable at one compression per node.

| \(N\) | Binary, optimal words | Raw four-input levels, binary root if needed |
|---:|---:|---:|
| 256 | 8 / 8 / 255 | 12 / 4 / 85 |
| 512 | 9 / 9 / 511 | 13 / 5 / 171 |
| 1,024 | 10 / 10 / 1,023 | 15 / 5 / 341 |
| 2,048 | 11 / 11 / 2,047 | 16 / 6 / 683 |

**PROVED: Mean and rejection.** Let \(k_t\) be each terminal’s shortest opening and \(L=\max k_t\). Graft a binary tree of depth \(L-k_t\) at each terminal. Every new leaf opens in at most \(L\) words, so the counting lemma gives \(\sum_t2^{L-k_t}\le2^L\). Thus **\(\sum_t2^{-k_t}\le1\)**, and Jensen gives uniform mean at least \(\log_2 N\).

For \(N=2^{37}\) and \(k=37-d<37\), at most **\(2^k-1\)** positions can be kept: the longer openings need positive weight too. This is sharp. Keep \(2^k-1\) leaves of a depth-\(k\) binary tree and put every remaining terminal below its last leaf. At retained fraction \(p\), independent re-salting costs \(1/p\) trials on average and loses \(-\log_2p>d\) position bits. Over \(2^{40}\) signatures, mean few-time load rises from \(8\) to \(8/p\). Saving even **one word** more than doubles the load, to above 16.

**PROVED: Signing budget.** At one compression per trial, set \(B=3{,}744{,}996\), \(z=2^{16/B}\). The geometric trial count has moment \(pz/[1-(1-p)z]\) when finite; fixed work \(C\) multiplies it by \(z^C\). At \(d=18\) the sharp tree’s scan alone has moment 4.47, but mean load exceeds **2.09 million**. At \(d\ge19\), even a retry cap cannot reconcile cost and completeness: the first \(m=2^{24}\) trials all miss with probability at least \((1-2^{-19})^m>2^{-47}\). That requires failure or more than \(m\) compressions, whose combined allowance is at most \(2^{-128}+2^{16(1-m/B)}<2^{-55}\). leader-2832/RULES.md:106

**CHECKED: Entry comparison.** The 2,844-byte entry uses \(10+10+9+8=37\) upper siblings. The 2,832-byte entry packs parts of siblings through digest carries; the 2,833-byte claim trades \(38+3\) path slots for \(37+4\) across routes. Neither exhibits a shorter literal opening at unchanged position entropy. study input:6 · 2,832-byte claim:70 · 2,833-byte claim:19
