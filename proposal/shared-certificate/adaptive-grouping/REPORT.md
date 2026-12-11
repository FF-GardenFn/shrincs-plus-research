**The finite-budget FORS reuse screen under preview and append**

**CHECKED — result.** With a fresh target and a paid starter, the largest append cap preserving 128 bits is **6 for the draft and 3 for the mixed design with its filter**. These limits hold even when the host sees full past signatures. Knowing the target prefix before signing reduces both limits to **1**. The meaning of “fresh” matters: a uniformly drawn target pays for landing in a favored bucket; a target already known to be there does not. [All 80-place endpoints](results.tsv) and [reproduction commands](RUNS.md) accompany this report.

**DERIVED — scope and labels.** Bits here mean minus the base-two logarithm of classical single-target FORS coverage. Larger is better. The mixed total is per *raw* target query, with its independent 11-bit filter. The draft total equals raw. No exponent here is a proof of security for the whole signature. PROVED means a mathematical statement in the specified experiment, with its proof here; CHECKED means a script result with the error control below. DERIVED identifies the model, parameter interpretation or operational consequence. OPEN identifies what the calculation does not establish.

**CHECKED — regression performed first.** Independently evaluating the finite, partial-group PGF below gave 130.23771822 bits at cap 1. Every printed fair digit in the [source table](../REPORT.md) agreed before the adaptive work began:

| Draft cap | 9 shared bits | 18 shared bits | 27 shared bits |
|---:|---:|---:|---:|
| 2 | 130.23771822 | 130.23771759 | 130.23739441 |
| 5 | 130.23771822 | 130.23771569 | 130.23642322 |
| 20 | 130.23771820 | 130.23770621 | 130.23157338 |
| 100 | 130.23771810 | 130.23765561 | 130.20587659 |
| 1,000 | 130.23771699 | 130.23708642 | 129.93448325 |

**DERIVED — experiment.** Write $q=2^{40}$, $P=2^9$, $S=2^{H-9}$, $T=2^a$, $\alpha=1-1/T$, $t(z)=1+(z-1)/S$. The [draft](../REPORT.md) uses $(H,a,k)=(45,13,10)$, 5,777 bytes. The [mixed design](../../mixed-layers/REPORT.md) here is the 5,131-byte, 11-filter-bit row, $(42,14,9)$, layer heights $8,8,8,9,9$ bottom first. Every new starter has an independent uniform prefix. Each admitted slot in prefix $i$ takes the next independent uniform suffix and $k$ independent uniform marks in a private stream for $i$. A fresh target has independent uniform prefix, suffix and marks after signing. In the known-prefix experiment only the prefix needs to be given beforehand; the suffix and marks can still be drawn fresh. All histories and host randomization are permitted subject to the observation rules below.

| DERIVED — host | What is committed, paid and observed |
|---|---|
| Fair | The group capacities and messages are fixed independently of their prefixes. For the displayed row use consecutive groups of size $c$, then the remainder. Reserve full capacity before any observation; a privately padded reservation costs the same even if canceled. |
| Prefix, fresh | Charge one slot irrevocably **before** showing the starter prefix. The host can continue this group to at most $c$ or start another, with arbitrary memory of prefixes. Each follower costs a slot before any observation of its candidate. Membership and sizes cannot use suffixes, marks, or information correlated with them, including across groups. |
| Full, fresh | Same charges and cap. All paid past signatures, routes and marks, including the current starter's, may inform the next decision. No prescreen of any candidate suffix or marks. An independent target is drawn only after signing. |
| Known | Same paid rules and cap, with a specified target prefix known from the start. Even full feedback is allowed. The analysis also applies to a previously fixed uniform suffix and marks in that prefix: the optimal policy needs none of that extra information. |
| Free; free-known | The study's *prefix-only* free-preview experiment: abandoned prefix previews cost zero and expose no suffix or opening. Only accepted slots consume the $q$ budget; an accepted group still has cap $c$. A prefix can be selected by retry, even at cap 1. “Free” draws a uniform target afterwards; “free-known” conditions on the favored prefix beforehand. |

**PROVED — budget convention.** In the paid games the starter cannot be refunded, banked as a reusable anchor, or reopened as a new group with the same preview. New groups have new independent starts. Underuse can be padded to exactly $q$ by artificial exposures: counts and sets of exposed marks only grow. A stopped or partially released run is therefore covered if every reservation remains charged. For upper bounds assume all paid exposures could have been seen; the attaining policies actually fill the budget. If rejected *openings* are released without charge, there is no bound of $q$ on prior exposures.

**PROVED — the composition.** For bounded $R$, its PGF is a polynomial. Differentiating $z^r$ term by term gives $z^jG^{(j)}(z)/j!=E[\binom Rj z^R]$, including $z=0$ by polynomial evaluation. This proves the [owner's identity](README.md#the-reuse-calculation) for any linear combination of such terms. Here $g(r)=(1-\alpha^r)^k$, so write

$$\mathcal S(G)=E[g(R)]=\sum_{j=0}^k(-1)^j {k\choose j}G(\alpha^j).$$

**PROVED — point 2, coordinate separation.** Number digest bits from 0, most significant first in each byte. The [draft parser](../stateless.py) takes bits $[0,130)$ as ten consecutive 13-bit marks; the low 36 bits of bytes $[17,22)$ are the tree ($[140,176)$); the low nine of bytes $[22,24)$ are the leaf ($[183,192)$). Share the **high nine of that 36-bit integer**, $[140,149)$. The suffix is the other 27 tree bits plus the nine leaf bits. Applying the [separately rounded mixed fields](../../mixed-layers/RUNS.md), the nine 14-bit marks occupy $[0,126)$, the low 34 of bytes $[16,21)$ select the tree ($[134,168)$), and byte 21 selects the bottom leaf. Share $[134,143)$; the suffix has $25+8=33$ bits. Eleven separate unused bits after these fields can be tested for zero, e.g. $[176,187)$; the argument needs disjointness, not this choice among unused bits.

**PROVED — why this preserves the marks.** On distinct previously unqueried ideal-hash inputs the bit strings are fresh independent uniforms, even if the next input is chosen from the past. Disjoint fields have a product law. For repeated trials, conditional on any string of previous prefix/filter failures and the first success, the untested fields on the success have that same uniform law: multiply the failure probabilities by the joint probability of the suffix, marks and success, then divide by the probability of the failure/success pattern. Induct over accepted slots. In particular, for prefix-only decisions, conditional on routes and on $R=r$, each target mark is missed in its tree with probability $\alpha^r$, independently over trees. Thus $g(r)$ is the **conditional mean coverage**; averaging the PGF gives equality. A strategy using just past address suffixes also preserves the marks given the route history, though its final per-prefix load no longer implies binomial visits. For the mixed *raw* query multiply coverage once by $2^{-11}$, never once per visit; if a passing target has already been supplied, use the **raw reuse bits without the +11** for conditional coverage.

**PROVED — full feedback breaks the conditional claim.** With two prefixes, one suffix, one binary mark, and three slots, take two slots in the starter prefix. If their marks are different, start a new group; if equal, append the third. A fresh target with $R=2$ then necessarily has the two distinct marks in its prefix. Its conditional coverage is 1, exceeding $g(2)=3/4$. For general alphabets the same selection biases a tree toward distinct marks. Even with many suffixes, the host can deviate from “always append third” only when the first two suffixes coincide *and* their first-tree marks differ: starting afresh then increases the chance of retaining exactly two visits at that address by $(1-1/P)/S$, adding preferentially distinct-mark pairs. Merely conditioning an ideal digest on its prefix is harmless; conditioning on a mark-dependent stopping outcome is different. The full-feedback bound below controls **both** $E[g(R)]$ and actual mean coverage. In the known-prefix case the optimal greedy policy below avoids this conditioning altogether.

**PROVED — exactly the convexity needed.** $g$ is increasing. For $x>0$,
$$g''(x)=k(\log\alpha)^2\alpha^x(1-\alpha^x)^{k-2}(k\alpha^x-1).$$
It turns concave past $\log k/(-\log\alpha)$; it is **not** convex up to $q$. Instead put $h(n)=\mathcal S(t^n)=E[g(\operatorname{Bin}(n,1/S))]$. Appending two independent Bernoulli trials gives $\Delta^2h(n)=S^{-2}E[\Delta^2 g(X)]$ for $X\sim\operatorname{Bin}(n,1/S)$. For $1\le x\le1026$, Bernoulli's inequality gives $\alpha^x\ge1-1026/T>3/4$, $1-\alpha^x\ge1/T$ and $-\log\alpha\ge1/T$. Thus $g''(x)\ge T^{-k}$ there, and integration over two unit steps gives $\Delta^2g(r)\ge T^{-k}$ for $1\le r\le1024$. At zero, $\Delta^2g(0)=((2-1/T)^k-2)T^{-k}\ge T^{-k}$. For both designs $E X\le q/S\le128$. Exponential Markov, using $E e^{uX}\le\exp(EX(e^u-1))$ at $u=\log(1024/EX)$, bounds $\Pr(X>1024)\le(e\,128/1024)^{1024}<2^{-1024}$ (zero mean is immediate). Elsewhere $\Delta^2g\ge-2$; the positive contribution wins since $T^{-k}\ge2^{-130}$. Therefore $h$ is increasing, convex on the integers through $q$, and $h(0)=0$. Linear interpolation gives a convex function on $[0,q]$.

**PROVED — fair and free PGFs.** A fair group of $j$ members contributes $L_j(z)=1+(t(z)^j-1)/P$. Independence gives $G=L_c^{\lfloor q/c\rfloor}L_{q\bmod c}$, also the ordinary binomial PGF when $c=1$. For any predetermined capacity partition the conditional risk given its target-prefix hits is $h(\text{sum of hit capacities})$. Transfer one slot from a smaller group to a larger one: if both or neither hit there is no difference; each single-hit case has probability $(1-1/P)/P$, and convexity of $h$ increases their sum. Repetition fills largest groups to the cap, proving the displayed partition is worst for exogenous capacities and the fair optimum is monotone in $c$. Unused reservations are dominated by filling with independent private dummies. For free prefixes, conditional on all prefix loads $y_i$, fresh risk is $\sum_i h(y_i)/P$. Convexity and $h(0)=0$ give $h(x)+h(y)\le h(x+y)$. Putting all $q$ slots in one prefix attains the maximum, by retrying each starter if necessary. Thus the exact optimal PGF is $1+(t^q-1)/P$, or $t^q$ for a known target prefix. This proof covers free prefix-only sizing, not arbitrary free previews of suffixes or marks.

**PROVED — known prefix and a family of feasible fresh-target policies.** Couple all policies to the same infinite sequence of starter prefixes, and to one stream of independent suffixes and marks per prefix. For a known target bucket, make each miss a singleton and each hit a group of $c$ (truncate the last at the budget). To obtain the $j$th paid target slot any policy must reach at least the $\lceil j/c\rceil$th hit in the starter sequence and pay at least one slot for each preceding miss. Greedy pays exactly that many misses and $j$ target slots. Consequently any policy's target exposures form an initial segment of the greedy target stream, path by path (a subset if some openings were withheld). This dominates the actual exposed-mark event as well as the reuse count. Greedy attains the optimum and uses no mark feedback.

**PROVED — exact renewal PGF.** Designate $m$ hot prefixes among $P$, $0<m<P$; use cap $c$ in those and 1 elsewhere. Set $b=m/P$. For a target in the hot class put $A=1$, $B_j=1+(t^j-1)/m$; for a cold target put $A=1+(t-1)/(P-m)$, $B_j=1$. Conditional on its class, a short group has PGF $A$ and a long group truncated to $j$ slots has PGF $B_j$. Condition on the first prefix to get the exact finite recursion
$$F_0=1,\qquad F_n=(1-b)A F_{n-1}+b B_{\min(n,c)}F_{\max(0,n-c)}.$$
Use $F_q^{\rm hot}$ with $m=1$ for the known-prefix optimum. For a fresh target $G_m=bF_q^{\rm hot}+(1-b)F_q^{\rm cold}$ is **achievable**, giving an upper endpoint in *bits*. We choose $m$ from the prefix ceiling's vertex below. No claim that a fixed hot set solves the adaptive fresh game is needed.

**PROVED — evaluating that recursion without iterating $2^{40}$ times.** At each PGF node let $\rho\in(0,1]$ be the unique root of $d/\rho+e/\rho^c=1$, where $d=(1-b)A$, $e=bB_c$. The left side decreases from infinity to $d+e\le1$ at 1. Run a renewal chain choosing short with probability $u=d/\rho$, long with $v=e/\rho^c$. Let $D_n$ be the number of slots left in the current group, 0 at a boundary. Multiplying complete-group weights along a path telescopes to $\rho^n$ times its tilted probability. If the final long group is incomplete, the correction is $K(j)=\rho^j B_{c-j}/B_c$ at residual $j>0$, $K(0)=1$. Hence $F_n=\rho^n E[K(D_n)]$ starting at a boundary. Stationary probabilities are $\pi_0=1/(1+(c-1)v)$ and $\pi_j=v\pi_0$ for $1\le j<c$, by balance in the countdown chain. Using the same random coins for two chains, $c$ consecutive short-choice coins bring both to zero, including coins ignored during countdown. Coupling to a stationary chain gives an error in $E K$ at most $\operatorname{range}(K)(1-u^c)^{\lfloor q/c\rfloor}$. On the production nodes the code checks $B_c>1/2$ and $u^c\lfloor q/c\rfloor>600$, hence error $<2e^{-600}<10^{-250}$. The node $z=1$ is exact. The implementation evaluates $\sum_{j=1}^{c-1}K(j)$ by finite geometric sums; a Newton proposal is certified by its interval residual divided by $d$, since the magnitude of the root function's derivative is at least $d$ on $(0,1]$.

**PROVED — controlling prefix loads without conditioning on the number of starts.** For $2\le c\le1000$ set $\epsilon=\lceil\sqrt{c\,10^{12}}\rceil/(6\,10^9)$, $\gamma=c(1+\epsilon)/(1-\epsilon)$, $\delta_1=2^{-32}$ and $\delta_2=2^{-350}$. Pre-sample all starter prefixes. For $n$ starts let $N_i(n)$ count prefix $i$. Simultaneously for every $n\ge\lceil q/c\rceil$ up to $q$ and all $i$,
$$ (1-\epsilon)n/P\le N_i(n)\le(1+\epsilon)n/P $$
except on an event of probability at most $\delta_1$. Indeed $\exp(\theta N_i(n))/(1+(\exp\theta-1)/P)^n$ is a mean-one nonnegative martingale. Its maximum reaches $e^x$ with probability at most $e^{-x}$: stop at its first crossing or the finite horizon $q$ and take expectations. Choose $\theta=\log(1\pm\epsilon)$ and use $\log(1+v)\le v$. At the respective crossings the log martingale is at least $(q/(cP))\epsilon^2/(2+\epsilon)$: $(1+\epsilon)\log(1+\epsilon)-\epsilon\ge\epsilon^2/(2+\epsilon)$ and $(1-\epsilon)\log(1-\epsilon)+\epsilon\ge\epsilon^2/2$ by differentiation. Sum over $2P$ tails. Since $\epsilon<0.006$, the exponent is at least $2^{31}/(36\,10^6(2.006))>42\log2$. This proves the claim uniformly at the host's stopping time.

**PROVED — a second, absolute count guard.** Put $n_0=\lfloor qP/(P+c-1)\rfloor$, $\mu=n_0/P$, choose $h_0=\lceil(n_0+\lceil\sqrt{500n_0P}\rceil)/P\rceil+250$, and
$$U=\min(q,\max(c h_0,\ q-n_0+h_0)).$$
Except with probability at most $\delta_2$, every bucket has at most $h_0$ hits among the first $n_0$ starts. The upper binomial tail at excess $x=\sqrt{500\mu}+250$ is at most $\exp(-x^2/(2\mu+x))\le e^{-250}$ by the same exponential bound; $Pe^{-250}<2^{-350}$. With at most $n_0$ starts, a bucket's load is at most $ch_0$. With more, at least $n_0-h_0$ slots were spent elsewhere. Thus $U$ simultaneously bounds all loads on this good event, even with feedback.

**PROVED — prefix-only dominating PGF.** With $n$ realized starts, $N_i\le y_i\le cN_i$ and $\sum_i y_i=q$. On the first good event there is an $L$ with $L\le y_i\le\gamma L$. Maximize $\sum_i h(y_i)$ over this relaxed polytope. At fixed $L$, moving mass from a smaller interior coordinate to a larger one cannot decrease a convex sum; at most one interior coordinate is left. With the number of upper coordinates fixed, the remaining coordinate is affine in $L$. The sum is again convex on its feasible interval in $L$, so one endpoint suffices; there all coordinates are endpoints (including the all-equal case). For $m=0,\ldots,P$ define
$$L_m=q/[P+m(\gamma-1)],\quad l_m=\lceil L_m\rceil,\quad u_m=\min(q,\lceil\gamma L_m\rceil),\qquad
 V_m(z)=((P-m)t^{l_m}+mt^{u_m})/P.$$
Rounding upward is conservative by monotonicity. Let $V$ be the vertex PGF that maximizes $\mathcal S(V_m)$, and $H_*=\mathcal S(V)$. Conditional on prefix loads, visits to a target suffix are binomial, hence good-event coverage is at most $H_*$. If the first guard fails but the second holds it is at most $h(U)$; in all cases it is at most $h(q)$. In these calculations $H_*\le h(U)\le h(q)$ (checked with separated interval endpoints). Thus a genuine PGF dominating every prefix policy **for this functional** is
$$G_{\rm p}^*=(1-\delta_1-\delta_2)V+\delta_1 t^U+\delta_2 t^q.$$
This is not a pointwise comparison of PGFs to be substituted into an alternating sum. The comparison was proved for $\mathcal S$ itself. For an actual prefix-only policy $\pi$ its exact PGF is $P^{-1}\sum_i E_\pi[t^{y_i}]$; the ceiling removes the unknown optimal policy. At $c=1$ use the exact fair PGF.

**PROVED — a stopped-moment bound for full signatures.** Define $M_k(x)=\sum_{\ell=1}^k {k\brace\ell}x^\ell$, where braces count partitions into nonempty blocks. For an address with $r$ visits, $g(r)\le(r/T)^k$ by the union bound in each tree. Even if all past marks are known, actual fresh-target coverage there is $\prod_t d_t/T^k\le r^k/T^k$, with $d_t$ the distinct marks in tree $t$. First consider one prefix with independent suffix draws $X_b$ in $S$ bins. Write $v=1/S$, $R_s(n)=\sum_{b\le n}{\bf1}_{X_b=s}$ and $Y(n)=S^{-1}\sum_s R_s(n)^k$. The following decomposition retains the effect of selection on realized suffix counts:
$$W_j(n)=S^{-1}\sum_s\ \sum_{\substack{A\subset[1,n]\\ |A|=j}}\ \prod_{b\in A}({\bf1}_{X_b=s}-v),\qquad
Y(n)=m_k(n)+\sum_{j=2}^k\beta_j(n)W_j(n),$$
$$m_k(n)=E[\operatorname{Bin}(n,v)^k]\le M_k(nv),\qquad
\beta_j(n)=\sum_{\ell=j}^k {k\brace\ell}\ell! {n-j\choose\ell-j}v^{\ell-j}\quad(n\ge j).$$
To prove it, use $x^k=\sum_\ell {k\brace\ell}\ell!{x\choose\ell}$ (partition ordered choices by equal indices). Expand each product of indicators on an $\ell$-subset into centered factors plus $v$. A chosen $j$-subset has $\binom{n-j}{\ell-j}$ extensions. The constant term is the binomial moment; its factorial moments are $(n)_\ell v^\ell\le(nv)^\ell$. $W_1$ vanishes since each draw selects one bin. Use $\beta_j(n)={k\brace j}j!$ when $n<j$, where $W_j=0$.

**PROVED — size of the stopping correction.** The $W_j$ are centered martingales, because every new subset contains a new mean-zero factor. Different subsets are orthogonal (a factor belonging to only one has mean zero). For a single subset, the covariance per draw at bins $s,t$ is $v{\bf1}_{s=t}-v^2$. Thus at a deterministic load $U$,
$$E W_j(U)^2={U\choose j}S^{-1}v^j[(1-v)^j+(S-1)(-v)^j]
\ \le\ (U/S)^j/(j!S)\quad (j\ge2).$$
For the inequality use $(1-v)^j+(S-1)v^j\le1$. Run each stream only when its prefix is used, and truncate its observed length at $n_i=\min(y_i,U)$. The choice to take a draw is made before its suffix/marks, even on a starter (reveal its prefix first). The stopped stream martingales therefore still have mean zero under the joint history. Their second moments are bounded by the fixed-$U$ second moments: on paths where the clipped length is less than $U$, complete the stream with its unused independent observations; the later increments are orthogonal to its stopped value. No independence of the host's chosen loads from its observed signatures was used.

**PROVED — explicit correction and ceiling.** Write $x=U/S$, $b_j={k\brace j}j!$, and
$$D_j(x)=\sum_{\ell=j+1}^k {k\brace\ell}\ell!x^{\ell-j}/(\ell-j)!.$$
For $n\le U$, $0\le\beta_j(n)-b_j\le D_j(x)n/U$, by bounding the binomial coefficients by powers over factorials. For each prefix the constant multiplying $W_j$ can be centered at $b_j+D_j/2$, giving absolute expectation at most $D_j\sqrt{E W_j(U)^2}/2$. Alternatively center at $b_j$ and apply Cauchy–Schwarz over the joint randomness **and a uniform prefix**: $P^{-1}\sum_i E[(n_i/U)^2]\le q/(PU)$. This gives the other factor in
$$D=\min(1/2,\sqrt{q/(PU)})\sum_{j=2}^{k-1}D_j(x)\sqrt{x^j/(j!S)}.$$
The coefficient for $j=k$ is constant and costs zero. Thus the expected stopped empirical moment, averaged over prefixes, is at most its expected deterministic term $P^{-1}\sum_i E[m_k(n_i)]$ plus $D$. For the deterministic term use convexity of the positive polynomial $M_k$ on the same good-event polytope:
$$M_*=\max_m [(P-m)M_k(l_m/S)+mM_k(u_m/S)]/P.$$
On the first bad event each *clipped* term is still at most $M_k(U/S)$. If the second guard fails, unclipped coverage can cost at most 1 more in absolute probability. Consequently both the true full-feedback coverage and the $g$-screen have the upper bound
$$B_{\rm full}=(M_*+\delta_1 M_k(U/S)+D)/T^k+\delta_2.$$
This proof does not infer binomial occupancies at stopped loads, or apply $g$ conditionally to mark-dependent stops.

**PROVED — full-feedback $G^*$ and its precise scope.** Write $B_{\rm p}=\mathcal S(G_{\rm p}^*)$. For the computed caps $B_{\rm p}<B_{\rm full}<h(q)$, verified before use. Set
$$\theta=(B_{\rm full}-B_{\rm p})/(h(q)-B_{\rm p}),\qquad
G_{\rm f}^*=(1-\theta)G_{\rm p}^*+\theta t^q.$$
This is a probability law on bounded reuse counts, and by linearity $\mathcal S(G_{\rm f}^*)=B_{\rm full}$. The domination is in the stopped-moment inequality above; this last mixture represents that scalar certificate in the owner's PGF framework. It is **not** a law of the observed stopped count, a stochastic order for every payoff, or a guarantee for another few-time scheme's derivatives. The hot policy gives the opposite endpoint for both fresh games, even for actual marked coverage. At cap 1 there is no allocation decision and both optima equal the independent result. **OPEN —** the exact fresh paid optimal policy and its PGF for general $c>1$ are not identified by these ceilings.

**DERIVED — relation to the prior intervals.** The [earlier bounds](../RUNS.md) used a binomial tail summed over all possible start counts, the convex tenth-moment polynomial at relaxed loads, and a feasible policy with a conservatively fixed number of starts (subtract its overspend probability). For full feedback the study rounded each possible stopping load up to a grid and added a uniform twentieth-moment variance bound. For a known prefix it bracketed between a fixed-load upper guard and the feasible hot policy. Here the prefix tail is time-uniform; rare load imbalance is charged at a bounded-load risk; exact binomial vertex risks and a finite-budget renewal calculation tighten the endpoints. Centered martingales replace the stopping grid. No study endpoint is used to select a bound or fit a PGF.

**CHECKED — comparison in bits.** Every new enclosure is strictly inside the printed interval; comparisons use unrounded interval endpoints. Caps 6 and 7 are additional checks against the source log. A singleton on the right is an exact optimum rounded to five places.

| Cap | Prefix only: old → new | Full: old → new | Known: old → new |
|---:|---|---|---|
| 2 | 129.91–129.92 → 129.91631–129.91676 | 129.84–129.92 → 129.91233–129.91676 | 127.71–127.72 → 127.71670 |
| 5 | 128.45–128.47 → 128.46134–128.46303 | 128.30–128.47 → 128.44631–128.46303 | 123.84–123.86 → 123.85129 |
| 6 | 128.01–128.03 → 128.02384–128.02593 | 127.84–128.03 → 128.00597–128.02593 | 122.99–123.00 → 122.99713 |
| 7 | 127.60–127.62 → 127.61476–127.61720 | 127.41–127.62 → 127.59437–127.61720 | 122.24–122.26 → 122.25074 |
| 20 | 123.85–123.88 → 123.87102–123.87746 | 123.51–123.88 → 123.83523–123.87746 | 116.52–116.53 → 116.52886 |
| 100 | 114.58–114.67 → 114.64014–114.66430 | 114.05–114.67 → 114.61492–114.66430 | 105.65–105.67 → 105.66431 |
| 1000 | 100.58–100.73 → 100.67852–100.71859 | 99.83–100.73 → 100.66103–100.71859 | 91.70–91.73 → 91.71859 |

**PROVED — numerical error control.** Integer parameters, vertex coordinates, ceilings and binomial coefficients use exact integers. At 176 working decimal digits, addition, multiplication and division enclose endpoints using directed rounding. Nonnegative integer powers use directed repeated squaring. Decimal's correctly rounded nearest logarithm and square root are widened by one adjacent representable number on each side. The only nonarithmetic approximation in evaluating the PGFs is the proved and explicitly added $10^{-250}$ renewal expectation remainder. The alternating $k+1$ terms are summed as intervals *before* taking logs. To select the maximizing vertex we sort by the certified upper bound $M/T^k$, evaluate exact-binomial risks for all contenders, and discard only on strict interval separation. All arithmetic enclosures of bit endpoints are checked narrower than $10^{-90}$. To print the TSV we require that both interval ends give the same 80-place directed rounding: each printed endpoint is on the safe side and differs from its mathematical endpoint by **less than $10^{-80}$ bit**. The distance *between* the two adaptive endpoints is strategy uncertainty, not numerical error. In exact rows the endpoints are just the two outward roundings of one number.

**CHECKED — evaluation.** [G.py](G.py) generates the following grids. Free-retry values are cap-independent and collected just below them. [results.tsv](results.tsv) gives both raw and total exponents for each of the 264 model/design/cap combinations; its hot-set size identifies the achievable endpoint, not a fitted optimal adaptive policy.

**CHECKED — draft raw = total.** Fair and known entries are rounded to nearest; two-ended entries round outward. Units: bits.

| Cap | Fair | Prefix only, fresh | Full feedback, fresh | Known prefix |
|---:|---:|---:|---:|---:|
| 1 | 130.237718224 | 130.23772 | 130.23772 | 130.23772 |
| 2 | 130.237718223 | 129.91631–129.91676 | 129.91233–129.91676 | 127.71670 |
| 3 | 130.237718222 | 129.42256–129.42344 | 129.41500–129.42344 | 126.08918 |
| 4 | 130.237718220 | 128.92878–128.93008 | 128.91693–128.93008 | 124.85613 |
| 5 | 130.237718219 | 128.46134–128.46303 | 128.44631–128.46303 | 123.85129 |
| 6 | 130.237718218 | 128.02384–128.02593 | 128.00597–128.02593 | 122.99713 |
| 7 | 130.237718217 | 127.61476–127.61720 | 127.59437–127.61720 | 122.25074 |
| 8 | 130.237718215 | 127.23122–127.23403 | 127.20859–127.23403 | 121.58569 |
| 9 | 130.237718214 | 126.87069–126.87387 | 126.84607–126.87387 | 120.98445 |
| 10 | 130.237718213 | 126.53014–126.53365 | 126.50377–126.53365 | 120.43478 |
| 11 | 130.237718212 | 126.20798–126.21184 | 126.18004–126.21184 | 119.92776 |
| 12 | 130.237718210 | 125.90153–125.90570 | 125.87223–125.90570 | 119.45665 |
| 13 | 130.237718209 | 125.60992–125.61434 | 125.57942–125.61434 | 119.01625 |
| 14 | 130.237718208 | 125.33051–125.33528 | 125.29894–125.33528 | 118.60248 |
| 15 | 130.237718207 | 125.06344–125.06848 | 125.03092–125.06848 | 118.21201 |
| 16 | 130.237718206 | 124.80704–124.81237 | 124.77369–124.81237 | 117.84214 |
| 17 | 130.237718204 | 124.56011–124.56574 | 124.52603–124.56574 | 117.49064 |
| 18 | 130.237718203 | 124.32200–124.32795 | 124.28728–124.32795 | 117.15561 |
| 19 | 130.237718202 | 124.09272–124.09902 | 124.05741–124.09902 | 116.83548 |
| 20 | 130.237718201 | 123.87102–123.87746 | 123.83523–123.87746 | 116.52886 |
| 100 | 130.237718102 | 114.64014–114.66430 | 114.61492–114.66430 | 105.66431 |
| 1,000 | 130.237716992 | 100.67852–100.71859 | 100.66103–100.71859 | 91.71859 |

**CHECKED — mixed raw.** Fair and known entries are rounded to nearest; two-ended entries round outward. Units: bits.

| Cap | Fair | Prefix only, fresh | Full feedback, fresh | Known prefix |
|---:|---:|---:|---:|---:|
| 1 | 119.338979384 | 119.33898 | 119.33898 | 119.33898 |
| 2 | 119.338979381 | 118.62335–118.62433 | 118.61669–118.62433 | 115.79499 |
| 3 | 119.338979378 | 117.55177–117.55364 | 117.53907–117.55364 | 113.45899 |
| 4 | 119.338979376 | 116.51840–116.52106 | 116.50023–116.52106 | 111.67138 |
| 5 | 119.338979373 | 115.57422–115.57758 | 115.55362–115.57758 | 110.20620 |
| 6 | 119.338979370 | 114.71748–114.72147 | 114.69538–114.72147 | 108.95641 |
| 7 | 119.338979367 | 113.93628–113.94090 | 113.91327–113.94090 | 107.86207 |
| 8 | 119.338979365 | 113.21958–113.22480 | 113.19604–113.22480 | 106.88592 |
| 9 | 119.338979362 | 112.55758–112.56337 | 112.53374–112.56337 | 106.00309 |
| 10 | 119.338979359 | 111.94142–111.94774 | 111.91749–111.94774 | 105.19605 |
| 11 | 119.338979356 | 111.36520–111.37195 | 111.34130–111.37195 | 104.45198 |
| 12 | 119.338979353 | 110.82419–110.83155 | 110.80038–110.83155 | 103.76115 |
| 13 | 119.338979351 | 110.31294–110.32078 | 110.28929–110.32078 | 103.11601 |
| 14 | 119.338979348 | 109.82959–109.83793 | 109.80613–109.83793 | 102.51056 |
| 15 | 119.338979345 | 109.36846–109.37709 | 109.34528–109.37709 | 101.93997 |
| 16 | 119.338979342 | 108.92881–108.93798 | 108.90589–108.93798 | 101.40025 |
| 17 | 119.338979340 | 108.51216–108.52160 | 108.48949–108.52160 | 100.88810 |
| 18 | 119.338979337 | 108.10742–108.11746 | 108.08505–108.11746 | 100.40072 |
| 19 | 119.338979334 | 107.72376–107.73407 | 107.70167–107.73407 | 99.93576 |
| 20 | 119.338979331 | 107.35204–107.36302 | 107.33021–107.36302 | 99.49118 |
| 100 | 119.338979110 | 93.44557–93.47699 | 93.43074–93.47699 | 84.47699 |
| 1,000 | 119.338976619 | 76.77301–76.81708 | 76.73595–76.81708 | 67.81707 |

**CHECKED — mixed total, including the 11-bit filter.** Fair and known entries are rounded to nearest; two-ended entries round outward. Units: bits.

| Cap | Fair | Prefix only, fresh | Full feedback, fresh | Known prefix |
|---:|---:|---:|---:|---:|
| 1 | 130.338979384 | 130.33898 | 130.33898 | 130.33898 |
| 2 | 130.338979381 | 129.62335–129.62433 | 129.61669–129.62433 | 126.79499 |
| 3 | 130.338979378 | 128.55177–128.55364 | 128.53907–128.55364 | 124.45899 |
| 4 | 130.338979376 | 127.51840–127.52106 | 127.50023–127.52106 | 122.67138 |
| 5 | 130.338979373 | 126.57422–126.57758 | 126.55362–126.57758 | 121.20620 |
| 6 | 130.338979370 | 125.71748–125.72147 | 125.69538–125.72147 | 119.95641 |
| 7 | 130.338979367 | 124.93628–124.94090 | 124.91327–124.94090 | 118.86207 |
| 8 | 130.338979365 | 124.21958–124.22480 | 124.19604–124.22480 | 117.88592 |
| 9 | 130.338979362 | 123.55758–123.56337 | 123.53374–123.56337 | 117.00309 |
| 10 | 130.338979359 | 122.94142–122.94774 | 122.91749–122.94774 | 116.19605 |
| 11 | 130.338979356 | 122.36520–122.37195 | 122.34130–122.37195 | 115.45198 |
| 12 | 130.338979353 | 121.82419–121.83155 | 121.80038–121.83155 | 114.76115 |
| 13 | 130.338979351 | 121.31294–121.32078 | 121.28929–121.32078 | 114.11601 |
| 14 | 130.338979348 | 120.82959–120.83793 | 120.80613–120.83793 | 113.51056 |
| 15 | 130.338979345 | 120.36846–120.37709 | 120.34528–120.37709 | 112.93997 |
| 16 | 130.338979342 | 119.92881–119.93798 | 119.90589–119.93798 | 112.40025 |
| 17 | 130.338979340 | 119.51216–119.52160 | 119.48949–119.52160 | 111.88810 |
| 18 | 130.338979337 | 119.10742–119.11746 | 119.08505–119.11746 | 111.40072 |
| 19 | 130.338979334 | 118.72376–118.73407 | 118.70167–118.73407 | 110.93576 |
| 20 | 130.338979331 | 118.35204–118.36302 | 118.33021–118.36302 | 110.49118 |
| 100 | 130.338979110 | 104.44557–104.47699 | 104.43074–104.47699 | 95.47699 |
| 1,000 | 130.338976619 | 87.77301–87.81708 | 87.73595–87.81708 | 78.81707 |

**CHECKED — free prefix retries, every listed cap (including 1).**

| Target | Draft | Mixed raw | Mixed with filter |
|---|---:|---:|---:|
| Fresh uniform | 95.921434798 | 71.663366004 | 82.663366004 |
| Known prefix | 86.921434798 | 62.663366004 | 73.663366004 |

**CHECKED — largest integer cap over the whole lifetime.** Loss is relative to the corresponding independent-route exponent: draft 130.237718224034 and mixed 119.338979383910 raw or 130.338979383910 filtered. Adding a constant does not change the loss. “None” means even cap 1 fails. The fair maxima come from a monotone binary search over $[1,q]$, certifying both adjacent integers. Paid append and free models have nested permitted strategy sets as cap increases: at a larger cap a host may carry out any smaller-cap policy. For every finite append threshold the certified lower endpoint passes at the stated cap and the achieved upper endpoint fails at the next; no threshold straddles an unresolved interval. The mixed raw 128 column already fails without grouping.

| Host | Draft ≥128 | Mixed raw ≥128 | Mixed +11 ≥128 | Draft loss ≤0.1 | Mixed loss ≤0.1 |
|---|---:|---:|---:|---:|---:|
| fair | 2,853,309,960 | none | 1,185,463,513 | 82,865,963 | 36,703,390 |
| prefix | 6 | none | 3 | 1 | 1 |
| full | 6 | none | 3 | 1 | 1 |
| known | 1 | none | 1 | 1 | 1 |
| free | none | none | none | none | none |
| free-known | none | none | none | none | none |

**CHECKED — adjacent fair caps.** These rounded totals show the size of the crossing. Decisions used the full arithmetic enclosures, including for the independent reference.

| Fair design | Threshold | Last passing cap | Total bits there | Total bits at cap + 1 |
|---|---|---:|---:|---:|
| draft | 128 bits | 2,853,309,960 | 128.00000000042950 | 127.99999999970541 |
| mixed | 128 bits | 1,185,463,513 | 128.00000000140839 | 127.99999999981819 |
| draft | ungrouped − 0.1 | 82,865,963 | 130.13771822431886 | 130.13771822326472 |
| mixed | ungrouped − 0.1 | 36,703,390 | 130.23897938483302 | 130.23897938309289 |

**DERIVED — device rules implied by the screen.**

| Budget and visibility | Rule supported by the calculated limits |
|---|---|
| Fair fixed reservations | For a practical cap of 20 (also 1,000), both designs pass 128 and the 0.1-bit loss limit. Commit the capacity schedule, ordered key/message membership and slots before the first observable prefix. Use internal fresh randomness, keep trials and prefix private until commitment, and release atomically. A partial group or cancellation consumes its reserved capacity; the last reservation may be shortened to the remaining lifetime **before** preview. A filled dummy group bounds a stopped release. The large fair caps above are mathematical limits, not device recommendations. |
| Paid prefix preview, fresh target | Use at most 6 (draft) or 3 (mixed + filter) for 128; use 1 for either 0.1-bit limit. Charge the starter before showing its prefix and each follower before its draw. To claim the narrower prefix-only interval keep suffixes and marks of paid signatures unavailable to **all** allocation decisions until the corresponding lifetime allocation is fixed; hiding them just for the current group is insufficient. A target prefix known in advance requires the known rule. |
| Paid full feedback, fresh target | The same caps 6 and 3 suffice for 128, and 1 for the 0.1-bit limit. Paid signatures may inform later choices, but no uncharged suffix, mark, candidate randomizer or reusable anchor may be exposed. The target must still be independent of the signing history. |
| Target prefix supplied beforehand | Cap 1 for either design and either design threshold (including the mixed filter in its 128-bit comparison). Charge every starter, including misses, before its prefix is visible. A claim for a fresh target cannot be transferred to a query conditioned to hit the favored prefix. |
| Free prefix previews | No cap works for either design at either design threshold. Move the charge before the preview, or use an atomic fixed reservation. Charging broadcast signatures alone does not bound released openings. |

**DERIVED — budget across uses.** Count every reservation against the same $q$ for the key, across uses, devices, cancellations, retries and restores. Fixing a message alone does not make a reusable deterministic starter fresh. In all rows a rejected private hash trial leaks no opening in the model; the number of such hash queries is not a lifetime signature count.

**PROVED — obligations closed within the experiment.** For the owner's point 1 there are exact PGFs for fair, known and free-prefix optima and proved functional envelopes for both fresh adaptive cases. For point 2 disjoint digest bits and private fresh trials give the conditional FORS formula for prefix-only decisions; pathwise known-prefix domination and the full-feedback marked bound cover the cases where conditional reasoning would be invalid. For point 3 the finite-budget evaluations, rounding guarantees and the threshold decisions follow from the enclosures above. **CHECKED —** [verify.py](verify.py) regenerates the outputs, compares bytes, enumerates small PGFs and optimal games including actual distinct-mark payoffs, and independently checks renewal against a finite rational recursion.

**OPEN — production and wider security.** The study's first open obligation is only partially closed: a keyed transcript, device nonce and actual public hash queries must realize these ideal independent private streams, including repeated inputs, collisions, adversarial grinding, timing, partial release, counter exhaustion, timeouts and restore. The result does not prove that reduction. Other hash roles, WOTS/FORS and multi-key terms, target search over many queries, the combined classical advantage and the quantum case remain open. So do crash-safe nonrefundable accounting, side channels, interoperability vectors, and consensus review of canonical encoding, expanded resource limits and fallback. No grouping rule here raises the 128-bit primitive width or establishes a security category.
