# How does sharing an address prefix change coverage?

Sharing an address prefix makes it more likely that two signatures visit the same address. How much does that change the probability that earlier disclosures cover a fresh target? Can we estimate the change using just the visit count under independent routing?

The answer depends on what an extra visit contributes. Two visits can supply complementary openings, or they can repeat an opening. The difference between successive gains in coverage tells us whether another visit becomes more or less useful.

For groups fixed before routing, marking two positions gives an exact way to average those differences. At the draft parameters, using independent visits instead estimates the change to within a few parts per billion. In a denser example it predicts the wrong sign.

## Setting

We keep the disclosure experiment fixed and change only the addresses. This separates the effect of routing from what a signature reveals.

**DESIGN** Partition $N$ earlier signatures into $n$ groups of sizes $c_j\ge1$. Choose a fresh, independent, uniform $h$-bit target address. Let $R$ count earlier signatures at that address. Independent routing ($i$) draws every address independently and uniformly. Grouped routing ($g$) draws an independent uniform $b$-bit prefix per group and independent uniform suffixes per signature, with $0\le b\le h$.

**PROVED** Write $p=2^{-h}$ for the probability of a single hit and $B=2^b$ for the number of prefixes. A prefix matches with probability $s=1/B$. Given a match, each member hits with probability $q=Bp$. Both policies have mean $\lambda=Np$. Let $I_j$ and $A_j$ generate the independent and grouped hit counts in group $j$. The probability generating functions for the totals $G_i(z)=\mathbb E_i[z^R]$ and $G_g(z)=\mathbb E_g[z^R]$ use $P(z)=1+p(z-1)$ and $Q(z)=1+q(z-1)$.

$$
G_i=\prod_j I_j=P^N,\qquad G_g=\prod_j A_j,\qquad
I_j=P^{c_j},\quad A_j=1-s+sQ^{c_j}.
$$

**DESIGN** Let $C(r)$ be the probability that a fresh raw target passes its acceptance test and the openings from $r$ earlier accepted signatures cover it. Assume this conditional curve is the same under both policies, as in the [second-difference note](../../shared-certificate/second-difference/). Write $\sigma_i=\mathbb E_i C(R)$ and $\sigma_g=\mathbb E_g C(R)$. The change is $\delta=\sigma_g-\sigma_i$. The gain from one visit is $\Delta C(r)=C(r+1)-C(r)$ and the change in that gain is $\Delta^2C(r)=C(r+2)-2C(r+1)+C(r)$.

## A. Which counts matter?

When $b>0$, pairs in the same group are more likely to hit together. Their excess probability supplies the total weight, and the following experiment locates it among the counts.

**PROVED** Let $D_j=(A_j-I_j)/(1-z)^2$ and $W=(G_g-G_i)/(1-z)^2$. These are polynomials with nonnegative coefficients. Write $w_r$ for the coefficient of $z^r$ in $W$, $m_j=D_j(1)=p^2(B-1)\binom{c_j}2$ and $M=W(1)=\sum_j m_j$. If $M=0$, then $\delta=0$. Otherwise choose any order of the groups.

1. Choose group $J=j$ with probability $m_j/M$. Mark a uniformly chosen pair of positions in it.
2. Count independent hits with probability $q$ before the first mark and $p$ strictly between the marks. Ignore both marks and all later positions in this group. Call this count $U_j$.
3. Independently given $J=j$, count hits in the other groups, using grouped routing before $j$ and independent routing after it. Call their total $V_j$.

The [sampling law](PROOFS.md#a-the-sampling-law) gives the same distribution for the sum in any order. In particular, $w_r=0$ above $N-2$.

$$
w_r=M\Pr[U_J+V_J=r],\qquad
\delta=\sum_{r=0}^{N-2}w_r\Delta^2C(r)=M\mathbb E[\Delta^2C(U_J+V_J)].
$$

**CHECKED** Take groups of sizes $3,1$ with $h=2$ and $b=1$. Then $p=1/4$, $q=1/2$, $D_1=(1+P+Q)/16=(9+3z)/64$ and $D_2=0$. Only the triple can be chosen. The pairs $(1,2),(1,3),(2,3)$ give generating functions $1,P,Q$, respectively. Averaging gives $\Pr[U_1=1]=1/4$. The singleton gives $\Pr[V_1=1]=1/4$. Thus $U_1+V_1$ has probabilities $(9,6,1)/16$ at counts $0,1,2$. Multiplying by $M=3/16$ gives weights $(27,18,3)/256$.

## B. When can independent visits stand in?

The shortcut uses the binomial probabilities $\pi_r=\binom Nr p^r(1-p)^{N-r}$. Suppose $M>0$. Set $\widehat\delta=M\mathbb E_i[\Delta^2C(R)]$, specifying $C$ through $N+2$. The last two independent counts still enter this average even though $w_{N-1}=w_N=0$.

**PROVED** The ratio $\rho_r=w_r/(M\pi_r)$ measures the distortion at count $r$. The [finite comparison](PROOFS.md#b-the-finite-comparison) works for unequal groups too. To compute its correction, draw twice without replacement from $r$ ones and $N-r$ copies of $-p/(1-p)$. Let $K_1$ be the mean of the first draw and $K_2$ the mean of the product.

Write $t_j=\binom{c_j}2$, $S_d=\sum_j\binom{c_j}d$ and $\nu=M/p^2$. Triples within groups contribute through $\alpha=(B-2)S_3/S_2$, and pairs in distinct groups through $\beta=(B-1)\sum_{j<l}t_jt_l/S_2$. The correction is $F_r=(\alpha-2)K_1+\beta K_2$.

Let $\ell=[r+(N-r)p/(1-p)]/N$ be the mean absolute draw and $`c_*=\max_j c_j`$. Put $`\theta_r=(B-1)(c_*-2)\ell/3+\nu\ell^2/2`$. When $\theta_r<1$, the residual $|\rho_r-1-F_r|$ is at most $E_r=(\ell+\theta_r)^2/(1-\theta_r)$. Thus $|\rho_r-1|\le\varepsilon_r=E_r+|F_r|$.

Choose an integer cutoff $0\le m\le N+1$ with $\theta_r<1$ at every count below it. Let $x>1$ and let $L_*$ bound $|\Delta^2 C(r)|$ through $N$. Then the [error bound](PROOFS.md#error-in-the-change-of-coverage) is

```math
\boxed{|\delta-\widehat\delta|
\le M\sum_{r<m}\pi_r\varepsilon_r|\Delta^2C(r)|
+L_*\,\frac{W(x)+M G_i(x)}{x^m}.}
```

The first term weights each local error by how much the gain changes at that count. The second bounds both tails. Increasing $x$ discounts low counts more strongly but can inflate the generating functions. For a curve in $[0,1]$ take $`L_*=2`$, or $`L_*=1`$ if it is nondecreasing.

**PROVED** Put $u=r-\lambda$. A simpler correction is $T_r=(\alpha-2)u/N+\nu(u^2-r)/(2N^2)$. For $n$ [equal groups](PROOFS.md#equal-groups) of size $c\ge2$, this becomes

$$
T_r=\frac1n\left[\frac{(B-2)(c-2)-6}{3c}u+
\frac{(B-1)(c-1)}{4c}(u^2-r)\right].
$$

For fixed $c,r$, bounded $\lambda$ and $B/n\to0$ as $n\to\infty$, $\rho_r-1=T_r+O((B/n)^2)$. This controls absolute error, even when the first term cancels. The mean matters even at zero visits. The bound guarantees a small relative error when the weighted local errors and the tail together are small compared with the change in coverage.

## C. What if the means differ?

A change in mean calls for first differences. The formula also works at equal means.

**PROVED** For any two visit laws of finite support on nonnegative integers and a common curve, let $a_r=\Pr_g[R>r]-\Pr_i[R>r]$. Then $\delta=\sum_{r\ge0}a_r\Delta C(r)$ and $\sum_r a_r=\mathbb E_g R-\mathbb E_i R$. [Proof of C](PROOFS.md#c-different-means)

## The draft routing

The example uses the forest of random subsets (FORS) coverage experiment. A target needs a match in every coordinate, possibly from different disclosures.

**DESIGN** Use $N=2^{40}$, $h=45$ and $b=9$, with 54,975,581,388 groups of 20 and one of 16. The mean is $\lambda=1/32$. Draw the target and each disclosure independently, using $k=10$ independent coordinates uniform on $2^a$ values with $a=13$. Every target passes. This gives $C(r)=[1-(1-2^{-13})^r]^{10}$. Take $m=41$ and $x=1024$.

**CHECKED** The [rational bounds](PROOFS.md#rational-bounds) give absolute error below $3.04\times10^{-56}$ and error relative to $|\delta|$ below $3.01\times10^{-9}$.

**NUMERICAL** At 220 and 280 decimal digits the following values agree after rounding. Here $T_r$ uses all group sizes and $\eta_r=E_r+|F_r-T_r|$ bounds the residual $|\rho_r-1-T_r|$. The last row gives the mass, change, full approximation, errors and absolute error bound from B. The [record](selfcheck.out) gives every ratio through $r=40$.

| $r$ | $\rho_r-1$ | $T_r$ | Residual | $\eta_r$ | $\varepsilon_r$ |
|---:|---:|---:|---:|---:|---:|
| 0 | -8.4757756364e-11 | -8.4757756369e-11 | 4.9499860968e-21 | 8.0205558642e-21 | 8.4757756377e-11 |
| 1 | 2.5585038529e-9 | 2.5585038532e-9 | 3.0013080326e-19 | 2.7295742033e-17 | 2.5585038805e-9 |
| 2 | 9.6169075006e-9 | 9.6169074925e-9 | 8.0377169109e-18 | 2.1835370901e-16 | 9.6169077108e-9 |
| 3 | 2.1090453258e-8 | 2.1090453162e-8 | 9.6283181452e-17 | 8.2618763128e-16 | 2.1090453987e-8 |
| 10 | 2.2502927499e-7 | 2.2502924968e-7 | 2.5312172532e-14 | 6.2563606911e-14 | 2.2502931223e-7 |
| 40 | 3.5494643267e-6 | 3.5494564898e-6 | 7.8368727222e-12 | 1.3317488714e-11 | 3.5494698072e-6 |
| **$M$** | **$\delta$** | **$\widehat\delta$** | **Absolute error** | **Relative error** | **Error bound** |
| 4.311662138421e-12 | 1.011755082730e-47 | 1.011755079745e-47 | 2.984836564901e-56 | 2.950157222682e-9 | 3.037994581642e-56 |

## Two limits of the shortcut

Local errors can be large even when the average is accurate. The average itself can also fail.

**NUMERICAL** With 512 full groups and no remainder, $B/n=1$. Keep the draft address length, prefix length, group size, curve and both precisions. At the last count shown the first term misses much of the deviation, yet the relative error in the change remains small.

```text
Few     r   rho   rho-1   T
Few     1   1.2986328122   0.2986328122   0.2986328123
Few     2   2.1971082241   1.1971082241   1.0713378903
Few     3   4.6044009129   3.6044009129   2.3181152339
Few     change = 3.013219168076e-56   approximation = 3.013219153740e-56
Few     relative error = 4.757629193933e-9
```

**CHECKED** In the dense case $h=2$, $b=1$, $n=3$, $c=2$, $a=1$ and $k=3$. The full approximation is about $-4.722\times10^{-3}$ and has the wrong sign.

```text
Dense   change = 3714569/1073741824
Dense   full approximation = -5192164227/1099511627776
```

## Scope and checks

The calculation concerns coverage of a fresh target. A security reduction needs additional arguments.

**OPEN** Group sizes chosen after observing routes need a separate analysis. If the conditional law of disclosures changes, one must justify the coverage curve for each policy. A reduction must justify the signer's law and account for events outside this experiment.

**DESIGN** Use Python 3.9 or later with assertions enabled, the standard library and [routing.py](../routing.py). Run `python3 -B check.py` to print the record. Run `python3 -B check.py --verify` to compare the record and both pages with a fresh run. The [proofs](PROOFS.md#reproduction-checks) describe the finite tests.
