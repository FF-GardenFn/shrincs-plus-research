# Proofs for fixed-group routing

The [main page](README.md) asks how sharing prefixes changes coverage of a fresh target. The proof separates a count distribution determined by routing from the change in the coverage gain at each count. Marking two positions gives the count distribution exactly.

To judge the independent-count approximation, we expand the ratio of the two count probabilities. The expected product of a sample drawn without replacement controls each term. The same estimates then control the error in coverage, including counts where the ratio estimate is unavailable.

## A. The sampling law

We first determine the hit law of each group. Factoring its change exposes the two positions to mark.

**DESIGN** Fix $n$ groups of positive sizes $c_j$ with sum $N$. Let $R$ count earlier signatures hitting an independent uniform $h$-bit target address. Under independent routing ($i$) each address is independently uniform. Under grouped routing ($g$) each group gets an independent uniform $b$-bit prefix and each signature gets an independent uniform suffix, with $0\le b\le h$. Write $X_j^i,X_j^g$ for the group counts.

For both policies use the same $C(r)$, the probability that a fresh raw target passes and the openings from $r$ earlier accepted signatures at its address cover it. Write $\sigma_i=\mathbb E_i C(R)$, $\sigma_g=\mathbb E_g C(R)$ and $\delta=\sigma_g-\sigma_i$. Put $\Delta C(r)=C(r+1)-C(r)$ and $\Delta^2 C(r)=\Delta C(r+1)-\Delta C(r)$. The [second-difference note](../../shared-certificate/second-difference/) describes the common-curve assumption.

**PROVED** Put $p=2^{-h}$, $B=2^b$, $s=1/B$, $q=Bp$, $P(z)=1+p(z-1)$ and $Q(z)=1+q(z-1)$. The probability generating function of a nonnegative integer count $X$ is $\mathbb E[z^X]$. Conditional on the target address, a grouped prefix matches with probability $s$. Given a match, the members hit independently with probability $q$. A mismatch gives no hits. The generating functions for the group and total counts are therefore

$$
I_j(z)=P(z)^{c_j},\qquad A_j(z)=1-s+sQ(z)^{c_j},
\qquad G_i=\prod_j I_j=P^N,\quad G_g=\prod_j A_j .
$$

Indeed, groups are independent given the address and the conditional laws are constant in it. Each member hits with marginal probability $sq=p$ under grouping. Both total means equal $\lambda=Np$.

### One group

A group of size $c=c_j$ can contribute only if it contains a pair. The factorization also gives a closed formula for its coefficients.

**PROVED** Let $D_j=(A_j-I_j)/(1-z)^2$. Subtract $P^c-1$ from $s(Q^c-1)$. Since $s(Q-1)=P-1=p(z-1)$, the finite geometric sums give

```math
\begin{aligned}
A_j-I_j
 &=p(z-1)\sum_{k=0}^{c-1}(Q^k-P^k)\\%
 &=p(q-p)(1-z)^2\sum_{\substack{d_q,d_p\ge0\\d_q+d_p\le c-2}}Q^{d_q}P^{d_p} .
\end{aligned}
```

For the second line, the term at $k=0$ vanishes. Each $k\ge1$ contributes $(Q-P)\sum_{d_q+d_p=k-1}Q^{d_q}P^{d_p}$, and $Q-P=(q-p)(z-1)$. Thus $D_j$ has nonnegative coefficients, degree at most $c-2$ if nonzero, and mass

$$
m_j=D_j(1)=p^2(B-1)\binom{c_j}2 .
$$

At one, each of the $\sum_{k=1}^{c-1} k$ terms contributes one inside the sum. For a singleton the sum is empty.

**PROVED** Write $[z^r]$ for coefficient extraction and $x_+=\max(x,0)$. For $0\le r\le c-2$ the coefficient $d_{j,r}=[z^r]D_j$ is

```math
\begin{aligned}
d_{j,r}
&=\mathbb E[(X_j^g-r-1)_+]-\mathbb E[(X_j^i-r-1)_+]\\%
&=\sum_{k=r+2}^{c}(k-r-1)\binom ck
 \left[sq^k(1-q)^{c-k}-p^k(1-p)^{c-k}\right].
\end{aligned}
```

Extend $d_{j,r}$ by zero outside its range. The coefficient at $k$ in $A_j-I_j$ is $d_{j,k}-2d_{j,k-1}+d_{j,k-2}$. Multiplying by $`f(k)=(k-r-1)_+`$ and summing gives $`\sum_k d_{j,k}\Delta^2 f(k)`$. The second difference is one at $k=r$ and zero elsewhere. This proves the first line. In the original sum $f(k)$ vanishes for $k<r+2$, so the mismatch atom at zero drops out. The remaining binomial probabilities give the second line, using $0^0=1$.

### All groups

Changing one group at a time gives a mixture of probability laws. The order determines the individual laws but drops out of the mixture.

**PROVED** Order the groups arbitrarily and let the first $j$ use grouped routing, leaving the rest independent. Subtract the product with only the first $j-1$ grouped. The unchanged factors multiply $A_j-I_j$. Summing the successive differences and dividing gives

$$
W(z)=\frac{G_g(z)-G_i(z)}{(1-z)^2}
=\sum_j D_j(z)\prod_{l<j} A_l(z)\prod_{l>j} I_l(z),
\qquad M=W(1)=\sum_j m_j .
$$

All coefficients $w_r=[z^r]W$ are nonnegative. Each nonzero term has degree at most $c_j-2+N-c_j=N-2$. If $M=0$, all weights vanish, the laws coincide and $\delta=0$.

Otherwise select $J=j$ with probability $m_j/M$. In group $j$, number positions from one and mark a uniform pair $\iota_1<\iota_2$. Let $U_j$ count independent hits with probability $q$ before $\iota_1$ and $p$ strictly between $\iota_1$ and $\iota_2$, counting nothing else. Its generating function for a given pair is $Q^{\iota_1-1}P^{\iota_2-\iota_1-1}$. Each term of the one-group sum corresponds to exactly one pair, since $\iota_1=d_q+1$ and $\iota_2=d_q+d_p+2$. Averaging gives $D_j/m_j$, with probabilities $d_{j,r}/m_j$.

Independently given $J=j$, sample $V_j=\sum_{l<j} X_l^g+\sum_{l>j} X_l^i$ from independent groups. Multiplying the two generating functions and mixing over $J$ gives $W/M$ in any order. The law of $V_j$ can depend on the order. With only two groups of positive mass, the other group contributes its grouped or its independent law according to its position. Finally, pairing the coefficients of $(1-z)^2W$ with $C$ gives the three shifts $C(r)-2C(r+1)+C(r+2)$. Thus

$$
w_r=M\Pr[U_J+V_J=r],\qquad
\delta=\sum_{r=0}^{N-2} w_r\Delta^2 C(r)=M\mathbb E[\Delta^2 C(U_J+V_J)].
$$

## B. The finite comparison

The approximation replaces the marked count in A by the independent visit count. We first bound the resulting distortion at a fixed count. The group sizes need not be equal.

**DESIGN** Assume $M>0$. Then $N\ge2$, $B\ge2$ and $0<p\le1/2$. The independent probabilities $\pi_r=\binom Nr p^r(1-p)^{N-r}$ are positive for $0\le r\le N$. Set $\rho_r=w_r/(M\pi_r)$ throughout that range, including $\rho_{N-1}=\rho_N=0$. Specify $C$ through $N+2$ so $\widehat\delta=M\mathbb E_i[\Delta^2 C(R)]$ uses every independent count.

Let $t_j=\binom{c_j}2$, $S_k=\sum_j\binom{c_j}k$ and $c_*=\max_j c_j$. Use zero for binomial coefficients above the group size. The following quantities count contributions from pairs, triples and pairs in distinct groups. The largest group controls the growth of the remaining coefficients.

$$
\nu=(B-1)S_2=M/p^2,\qquad
\alpha=(B-2)\frac{S_3}{S_2},\qquad
\beta=(B-1)\frac{\sum_{j<l} t_jt_l}{S_2},\qquad
\gamma=\frac{(B-1)(c_*-2)}3 .
$$

At fixed $r$, set $u=r-\lambda$. The first row below gives the two conditional product averages used in the proof. The second gives the finite correction $F_r$ and its simpler version $T_r$. The last defines $\ell$ and $\theta_r$, which control the remainder.

```math
\begin{aligned}
K_1&=\frac{u}{N(1-p)},&
K_2&=\frac{u^2-r+2pr-Np^2}{N(N-1)(1-p)^2},\\%
F_r&=(\alpha-2)K_1+\beta K_2,&
T_r&=\frac{(\alpha-2)u}{N}+\frac{\nu(u^2-r)}{2N^2},\\%
\ell&=\frac{r+(N-r)p/(1-p)}{N},&
\theta_r&=\gamma\ell+\nu\ell^2/2 .
\end{aligned}
```

**PROVED** If $\theta_r<1$, take $E_r=(\ell+\theta_r)^2/(1-\theta_r)$. Then

```math
\begin{aligned}
|\rho_r-1-F_r|&\le E_r,\\%
|\rho_r-1-T_r|&\le \eta_r=E_r+|F_r-T_r|,\\%
|\rho_r-1|&\le \varepsilon_r=E_r+|F_r|.
\end{aligned}
```

Only the first estimate requires a series bound. The other two follow by the triangle inequality. We prove the first in the next three steps.

### A polynomial for the ratio

Factoring out the independent law puts the effect of every prefix into a polynomial with no linear term. Its quadratic coefficient supplies the normalization.

**PROVED** Let $Y$ be $B-1$ on a prefix match and $-1$ otherwise. Its moments are

$$
\mu_k=\mathbb E[Y^k]=\frac{(B-1)^k+(B-1)(-1)^k}{B}.
$$

In particular $\mu_0=1$, $\mu_1=0$, $\mu_2=B-1$ and $\mu_3=(B-1)(B-2)$. Put $y=p(z-1)/P(z)$ and introduce the variable $t$. Let $H_j(t)=\mathbb E[(1+Yt)^{c_j}]$ and $H=\prod_j H_j$. On a match $P(z)\cdot(1+Yy)=Q$ and otherwise $P(z)\cdot(1+Yy)=1$. Consequently $A_j=P^{c_j}H_j(y)$ and $G_g-G_i=P^N(H(y)-1)$.

The coefficient of $t^k$ in $H_j$ is $\binom{c_j}k\mu_k$. Thus $H-1$ has zero constant and linear coefficients and quadratic coefficient $\mu_2 S_2=\nu$. Its degree is at most $N$. It follows that

$$
L(t)=(1-t)^2\frac{H(t)-1}{\nu t^2}
$$

is a polynomial of degree at most $N$ with constant one. Since $1-y=1/P$ and $y^2=p^2(1-z)^2/P^2$, we have $(1-y)^2/(\nu y^2)=1/(M(1-z)^2)$. This gives $W/M=P^NL(y)$ as a polynomial identity after cancellation.

For $0\le k\le N$, $P^Ny^k=p^k(z-1)^kP^{N-k}$ is a polynomial. Define $K_k=[z^r]\big(P^Ny^k\big)/\pi_r$. By linearity,

$$
\rho_r=\sum_{k=0}^N ([t^k]L(t)) K_k .
$$

This replaces whole monomials by their averages. In general $K_k$ need not equal $K_1^k$.

### Sampling without replacement

The coefficient operation has a probability interpretation that controls high powers without a sign assumption on their averages.

**PROVED** Take $N$ independent Bernoulli hit indicators $Z_l$ of mean $p$. Write $\xi_l=(Z_l-p)/(1-p)$. Since $\mathbb E[\xi_l z^{Z_l}]=p(z-1)$, independence gives

$$
\mathbb E\left[z^{\sum_l Z_l}\prod_{l=1}^k \xi_l\right]
=[p(z-1)]^kP^{N-k}.
$$

Extracting $[z^r]$ restricts the expectation to total $r$. Dividing by $\pi_r$ therefore gives $K_k=\mathbb E[\prod_{l=1}^k\xi_l\mid \sum_l Z_l=r]$. All such hit strings have probability $p^r(1-p)^{N-r}$ before conditioning. The first $k$ entries thus sample without replacement from $r$ ones and $N-r$ copies of $-p/(1-p)$.

The empty product gives $K_0=1$. The population sum is $u/(1-p)$ and the sum of squares is $(r-2pr+Np^2)/(1-p)^2$. Dividing the sum by $N$ gives $K_1$. Squaring the sum, subtracting the sum of squares and dividing by $N(N-1)$ gives the ordered pair average $K_2$ displayed above.

Put $\zeta=p/(1-p)\le1$. Then $|\xi_l|=\zeta+(1-\zeta)Z_l$. Every coefficient in the expansion of the absolute product is nonnegative. For $0\le j\le k$, the conditional probability that any $j$ specified positions hit is

$$
\frac{\binom rj}{\binom Nj}\le(r/N)^j.
$$

For $j\le r$ each factor $(r-i)/(N-i)$ for $0\le i<j$ is at most $r/N$. For $j>r$ the probability vanishes. Replacing each such probability by its upper bound gives

$$
|K_k|\le\mathbb E\left[\prod_{l=1}^k|\xi_l|\ \middle|\ \sum_l Z_l=r\right]
\le\big(\zeta+(1-\zeta)r/N\big)^k=\ell^k .
$$

### Collecting the remainder

The correction comes from three sources. To separate them from the rest, we count each additional group contributing to the product once, even though it supplies at least two powers of $t$.

**PROVED** Write $H_j(t)=1+t^2B_j(t)$ and use $\preceq$ for coefficientwise inequality. For $k\ge2$ the moment formula gives $\mu_k\ge0$. For odd $k$ this uses $(B-1)^k\ge B-1$. Since $|Y|\le B-1$,

$$
\mu_k\le\mathbb E|Y|^k\le (B-1)^{k-2}\mu_2=(B-1)^{k-1}.
$$

For $2\le k<c_j$ the ratio $\binom{c_j}{k+1}/\binom{c_j}k=(c_j-k)/(k+1)$ is at most $(c_*-2)/3$. Iterating from degree two and using the moment bound gives $[t^{k-2}]B_j\le (B-1)t_j\gamma^{k-2}$ for $2\le k\le c_j$. Higher coefficients vanish. A singleton has $B_j=0$. Hence

$$
0\preceq B_j(t)\preceq\frac{(B-1)t_j}{1-\gamma t}.
$$

Choose the nonempty set $S$ of groups supplying a nonconstant term to $H$. With $d=|S|$ its contribution to $L$ is

```math
\frac{(1-t)^2}{\nu}\,t^{2(d-1)}\prod_{j\in S}B_j(t).
```

Introduce a variable $v$ before collecting terms. Choose degree $e$ from $(1-t)^2$ and degrees $k_j$ from the $B_j$. The resulting power of $t$ is $2(d-1)+e+\sum_{j\in S}k_j$. Attach the factor $v^{d-1+e+\sum_{j\in S}k_j}$ and replace the resulting $t^k$ by $K_k$. Setting $v=1$ recovers $\rho_r$.

The constant in $v$ comes from $d=1$, $e=0$ and a single quadratic in $H_j$. It sums to $\mu_2S_2K_0/\nu=1$. There are exactly three ways to obtain degree one in $v$.

- Taking $e=1$ with a single quadratic contributes $-2K_1$.
- Taking a single cubic contributes $\mu_3S_3K_1/\nu=\alpha K_1$.
- Taking quadratics in two distinct groups contributes $\mu_2^2\sum_{j<l}t_jt_l K_2/\nu=\beta K_2$.

Their sum is $F_r$. To bound the remaining coefficients, take absolute values term by term and use $|K_k|\le\ell^k$. The prefactor now gives $(1+\ell v)^2$, each additional group gives $\ell^2v$ and each internal polynomial gives $B_j(\ell v)$. This yields the following coefficientwise bounds on the resulting nonnegative series.

```math
\begin{aligned}
\frac{(1+\ell v)^2}{\nu}
 \sum_{d\ge1}(\ell^2v)^{d-1}\sum_{|S|=d}\prod_{j\in S}B_j(\ell v)
&\preceq (1+\ell v)^2
 \sum_{d\ge1}\frac{(\nu\ell^2v)^{d-1}}{d!(1-\gamma\ell v)^d}\\%
&\preceq \frac{(1+\ell v)^2}{1-\theta_r v}.
\end{aligned}
```

For the first inequality, use the bound for $B_j$ and expand $\nu^d=(\sum_j (B-1)t_j)^d$. Discard the nonnegative terms with repeated indices. Each subset of $d$ distinct indices occurs in $d!$ orders. Thus $\sum_{|S|=d}\prod_{j\in S}((B-1)t_j)\le\nu^d/d!$.

For the second inequality, all factors after the first in $d!$ are at least two, so $d!\ge2^{d-1}$. Removing the common numerator, the larger series becomes

$$
\frac1{1-\gamma\ell v}\sum_{j\ge0}
\left(\frac{\nu\ell^2 v}{2(1-\gamma\ell v)}\right)^j
=\frac1{1-(\gamma\ell+\nu\ell^2/2)v}.
$$

The ratio of this geometric series has zero constant term, so this identity is valid as a formal series. Restoring the numerator, the coefficient at degree $j\ge2$ is

$$
\theta_r^j+2\ell\theta_r^{j-1}+\ell^2\theta_r^{j-2}
=(\ell+\theta_r)^2\theta_r^{j-2}.
$$

For $\theta_r<1$ these coefficients sum to $(\ell+\theta_r)^2/(1-\theta_r)=E_r$. They dominate the absolute contributions left after removing $1+F_r$. This proves the finite comparison.

### Equal groups

For many equal groups the finite correction has a simpler leading term. Centering the count keeps the effect of the mean visible.

**PROVED** With $n$ groups of size $c\ge2$, $N=nc$, $S_2=n\binom c2$, $S_3=S_2(c-2)/3$ and $\sum_{j<l}t_jt_l=\binom n2\left(\binom c2\right)^2$. Hence

$$
\alpha=(B-2)(c-2)/3,\qquad \nu=(B-1)n\binom c2,\qquad
\beta=(1-1/n)\nu/2 .
$$

Substitution in $T_r$ gives

$$
T_r=\frac1n\left[
 \frac{(B-2)(c-2)-6}{3c}(r-\lambda)
 +\frac{(B-1)(c-1)}{4c}\big((r-\lambda)^2-r\big)
\right].
$$

Hold $c,r$ fixed, keep $\lambda$ bounded and let $n\to\infty$ with $B/n\to0$. Then $u=O(1)$ and $p=\lambda/N=O(N^{-1})$. Both $(1-p)^{-1}$ and $(1-1/N)^{-1}$ are $1+O(N^{-1})$. Also $2pr-Np^2=O(N^{-1})$. It follows that

$$
K_1=u/N+O(N^{-2}),\qquad K_2=(u^2-r)/N^2+O(N^{-3}).
$$

Their multipliers in $F_r$ are $O(B)$ and $O(Bn)$, respectively. These substitutions therefore cost $O(B/n^2)$. Replacing $\beta$ by $\nu/2$ changes the multiplier by $\nu/(2n)=O(B)$ on a term of size $O(N^{-2})$, at the same cost.

Now $\ell=O(1/n)$, $\gamma=O(B)$ and $\nu=O(Bn)$ give $\theta_r=O(B/n)$. Eventually $\theta_r<1$ and $1-\theta_r$ is bounded away from zero. Thus $E_r=O((B/n)^2)$, which absorbs $O(B/n^2)$ since $B\ge2$. The finite comparison proves the absolute expansion

$$
\rho_r-1=T_r+O\big((B/n)^2\big).
$$

This allows cancellation in $T_r$. It does not guarantee a small error relative to $T_r$.

**PROVED** If also $B\to\infty$ and $\lambda\to0$, multiplication by $n/B$ makes the remainder $O(B/n)\to0$. In the displayed first term, $(B-2)/B$ and $(B-1)/B$ tend to one, $6/B$ tends to zero and $u\to r$. Thus

$$
\frac nB(\rho_r-1)\longrightarrow
 \frac{r(c-2)}{3c}+\frac{r(r-1)(c-1)}{4c}.
$$

At a fixed positive mean the uncentered expression can lose terms of first order. For example, at $r=0$ it gives zero, whereas $T_0=-(\alpha-2)\lambda/N+\nu\lambda^2/(2N^2)$ generally contains both linear and quadratic terms.

### Error in the change of coverage

We use the pointwise estimate where it is effective. Beyond a chosen cutoff a single generating-function evaluation controls both tails.

**PROVED** Suppose $|\Delta^2 C(r)|\le L_*$ for $0\le r\le N$. Choose an integer $0\le m\le N+1$ such that $\theta_r<1$ for all $r<m$, and take $x>1$. Extending the weights by zero, subtract the independent approximation from the identity in A. The error is the sum of $(w_r-M\pi_r)\Delta^2C(r)$ through $N$. Below $m$ the absolute coefficient is $M\pi_r|\rho_r-1|\le M\pi_r\varepsilon_r$. At and above $m$ use

```math
\sum_{r=m}^N|w_r-M\pi_r|\,|\Delta^2 C(r)|
\le L_*\sum_{r=m}^N (w_r+M\pi_r)x^{r-m}
\le L_*\frac{W(x)+M G_i(x)}{x^m}=\mathcal T .
```

The first inequality uses nonnegativity and $x^{r-m}\ge1$. The second adds nonnegative terms. Consequently

$$
|\delta-\widehat\delta|\le
M\sum_{r<m}\varepsilon_r\pi_r|\Delta^2 C(r)|+\mathcal T .
$$

For a curve in $[0,1]$, first differences lie in $[-1,1]$, so $`L_*=2`$ suffices. For a nondecreasing curve they lie in $`[0,1]`$, giving $`L_*=1`$. These conditions include the extension used by the approximation.

## C. Different means

For general count laws, a difference in means may leave only a single factor of $z-1$. That factor pairs with one gain in coverage.

**PROVED** Take any two visit laws on nonnegative integers with finite support, generating functions $G_i,G_g$ and a common curve over the whole range. Set $a_r=\Pr_g[R>r]-\Pr_i[R>r]$. Taking expectations of $z^k-1=(z-1)\sum_{0\le r<k}z^r$ under the two laws and subtracting gives

$$
G_g-G_i=(z-1)\sum_{r\ge0}a_r z^r .
$$

The coefficient shifts paired with $C$ give
$\delta=\sum_{r\ge0}a_r[C(r+1)-C(r)]$.
Each realized count $k$ contributes to exactly $k$ strict tails. Thus $\sum_r a_r=\mathbb E_g R-\mathbb E_i R$. This sum is also the derivative of the difference at one, so a nonzero mean difference gives a simple zero. The identity remains valid at equal means and requires no grouping assumption.

## Applying B to the draft routing

We can evaluate the full coverage sums at high precision without listing every count. A separate calculation with rational arithmetic gives strict error bounds.

**DESIGN** The draft has $N=2^{40}$, $h=45$ and $b=9$. Dividing by the group size gives 54,975,581,388 groups of 20 and a remainder of 16. Here $\lambda=1/32$. We use $m=41$ and $x=1024$.

**PROVED** In the forest of random subsets (FORS) experiment, write $\kappa$ for the number of coordinates denoted by $k$ on the main page. The target and each earlier disclosure independently draw every coordinate uniformly from $2^a$ values. All targets pass. For a fixed target, one coordinate misses in all $r$ draws with probability $(1-2^{-a})^r$. Coverage requires a match in each coordinate. The events are independent given the target, with probabilities constant in the target. Thus $C(r)=[1-(1-2^{-a})^r]^\kappa$ is nondecreasing and $L_*=1$ suffices. The draft uses $a=13$ and $\kappa=10$.

For $0\le j\le\kappa$ put $z_j=(1-2^{-a})^j$ and $f_j=(-1)^j\binom{\kappa}j$. The binomial theorem gives $C(r)=\sum_j f_j z_j^r$. Since $\Delta^2(z_j^r)=(z_j-1)^2 z_j^r$, the full expectations are

$$
\delta=\sum_{j=0}^\kappa f_j[G_g(z_j)-G_i(z_j)],\qquad
\widehat\delta=M\sum_{j=0}^\kappa f_j(z_j-1)^2 G_i(z_j).
$$

### Rational bounds

Two elementary estimates avoid raising rationals to the full number of signatures. One brackets the independent probabilities in the retained sum and the other bounds the tail.

**PROVED** Let $\tau=N-r$ and $b_r=\binom Nr p^r$. Then

$$
l_r=b_r(1-\tau p)\le\pi_r\le
b_r\left(1-\tau p+\binom{\tau}2p^2\right)=u_r .
$$

Let $X$ count hits in $\tau$ independent trials with hit probability $p$. Then

```math
1-X\le\mathbf 1_{\{X=0\}}\le1-X+\binom X2.
```

At zero there is equality. At positive integers the lower expression is nonpositive and the upper is $(X-1)(X-2)/2\ge0$. Take expectations, using $\mathbb E X=\tau p$ and $\mathbb E\binom X2=\binom{\tau}2p^2$ by summing hit and pair indicators. Multiplication by $b_r$ proves the bracket.

**PROVED** For $L_*=1$ and integer $x>1$, set

```math
e_x=\left\lceil\lambda(x-1)Q(x)^{c_*-1}\right\rceil,\qquad
T_*=\frac{3^{e_x}}{x^m}\left(\frac1{(x-1)^2}+M\right).
```

Since $Q(x)\ge1$, the finite geometric sum satisfies

$$
A_j(x)-1=s(Q(x)^{c_j}-1)=p(x-1)\sum_{k=0}^{c_j-1}Q(x)^k
\le c_jp(x-1)Q(x)^{c_*-1}.
$$

Sum this bound over groups and use $1+y\le\exp(y)$ on each factor. Then

$$
G_g(x)\le\exp\left(\sum_j(A_j(x)-1)\right)\le\exp(e_x)\le3^{e_x}.
$$

Here $\exp(1)<3$, for example by summing the exponential series with $k!\ge2^{k-1}$ for $k\ge1$ and strict inequality for $k\ge3$. Part A gives $G_i(x)\le G_g(x)$ and $W(x)\le G_g(x)/(x-1)^2$. Substitution proves $\mathcal T\le T_*$.

**PROVED** Under these hypotheses suppose also that $\Delta^2 C(r)\ge0$ and $\theta_r<1$ for $r<m$. Put

```math
A_*=M\sum_{r<m}u_r\varepsilon_r\Delta^2 C(r)+T_*,
\qquad
D_*=M\sum_{r<m}l_r\Delta^2 C(r)-T_*-A_* .
```

Using the upper bracket in the coverage bound of B gives $`|\delta-\widehat\delta|\le A_*`$. For the approximation alone the retained sum is at least $`M\sum_{r<m}l_r\Delta^2 C(r)`$. Its omitted tail can be negative, but its absolute value is at most $`M G_i(x)/x^m\le T_*`$. Thus $`\widehat\delta\ge D_*+A_*`$. Subtracting the possible error gives $`\delta\ge D_*`$. If $`D_*>0`$, the error relative to $|\delta|$ is at most $`A_*/D_*`$.

**CHECKED** With the partial group included, all retained second differences are nonnegative and $D_*>0$. The strict bounds below use rational arithmetic.

```text
Draft   r = 0..3   epsilon < 2.11e-8
Draft   r = 0..40  theta < 3.65e-6   epsilon < 3.55e-6   eta < 1.34e-11
Draft   absolute error < 3.04e-56   relative error < 3.01e-9   (rational bounds)
```

### Decimal evaluations

The numerical check uses the full sums for the change and its approximation. It also compares their difference with the bound from B evaluated using the actual binomial probabilities.

**NUMERICAL** The first computation takes coefficients from [routing.py](../routing.py) at 220 decimal digits. The second uses repeated squaring of truncated polynomials at 280 digits. Both evaluate the full expectations above and compare them with the retained sums. The left side is the absolute error. The head is the sum below $m$ in B, including the factor $M$. The right side is the head plus $\mathcal T$. The tail does not affect the displayed digits of the head. The same precision comparison applies to the example with fewer groups on the [main page](README.md#two-limits-of-the-shortcut).

```text
Decimal comparisons at 220 and 280 digits agree to relative tolerance 1e-60.
Draft   M = 4.311662138421e-12
Draft   change = 1.011755082730e-47   approximation = 1.011755079745e-47
Draft   left = 2.984836564901e-56   right = 3.037994581642e-56
Draft   head = 3.037994581642e-56   tail bound = 2.495908861789e-121
Draft   relative error = 2.950157222682e-9
```

## Reproduction checks

The [small experiments](small.py) compare the formulas with finite enumerations. Reversing the group order tests the sampling argument without changing the visit laws.

**CHECKED** The tests cover every integer partition for $0\le N\le8$, $0\le h\le4$ and $0\le b\le h$. Each partition and its reversal are used, even when they coincide. Exact polynomial products include full prefix sharing and the deterministic zero-bit address. The tests enumerate hit sets for the conditional products and add one certain visit to the grouped law to test part C. They check the coverage bound on a FORS curve, a concave curve and an alternating curve. Separate enumerations cover address strings, marked pairs and histories of binary coordinates. A small law tests both rational error bounds.

```text
Exact cases = 1005, positive mass = 580, unequal sizes = 690
Exact ratio bounds checked at 1169 counts with theta < 1
Both orders give W and, for positive mass, the mixture gives W/M.
The first-difference sum matches the change after adding one certain visit.
Enumeration agrees with the visit laws, marked-pair law and binary coverage curve.
The coverage bound holds for FORS, concave and alternating curves.
Worked example   probabilities = (9,6,1)/16   weights = (27,18,3)/256
```
