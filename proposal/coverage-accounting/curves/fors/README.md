# Coverage in a forest of independent trees

How does sharing address prefixes change the chance that earlier signatures supply every opening a fresh target needs in a Forest of Random Subsets (FORS)?

Early visits combine openings from different trees. Later visits increasingly repeat them.

- **PROVED** With several trees, the gain per visit increases, then decreases. There is exactly one sign change. With one tree the gain always decreases.
- **CHECKED** For the draft forest of 10 trees of height 13, the last positive second difference is at $r=18860$.
- **NUMERICAL** Grouping increases coverage for every forest in the table. The dominant terms vary.

## What a signature opens

Every tree must supply a match, possibly from a different signature.

**CITED** Ren, Zhang and Yu, [ePrint 2026/1328](https://eprint.iacr.org/2026/1328.pdf#page=9), §3.1, PDF p. 9, describe FORS. “A digest selects one leaf in each tree. The signature reveals one secret and one authentication path per tree.” There is no rejection. Their §2.4, PDF pp. 7–8, defines the fixed-key few-time signature probability $p_{\rm FTS}(r)=\Pr[\mathrm{Acc}(J)\land\mathrm{Leaf}(J)\subseteq I_r]$. Here $J$ is a fresh encoding, $\mathrm{Acc}$ denotes acceptance, $\mathrm{Leaf}$ gives its required leaves and $I_r$ is the union opened in $r$ signatures.

**DESIGN** Fix one bottom key. In each of $k\ge1$ trees with $t\ge2$ leaves, draw one uniform index for each earlier signature and one for the target. All draws are independent. Write $C(r)$ for the probability above.

**PROVED** Put $q=1-1/t$. All $r$ draws miss a given leaf with probability $q^r$. A match includes its path. Independence across trees gives

$$
C(r)=(1-q^r)^k.
$$

**CITED** For their bucketed scheme with forced pruning (BPORS+FP), Ren, Zhang and Yu, §4.2, PDF p. 14, use $\Pr[\mathrm{Acc}(X)\land\mathrm{Cover}(X)]\le\Pr[\mathrm{Cover}(X)]$ for a raw candidate $X$.

**PROVED** Every candidate passes, so this step gives equality. The “paper bound” column coincides with the exact and raw-history curves.

## Where the gain starts to fall

The second difference $D(r)=C(r+2)-2C(r+1)+C(r)$ compares successive gains.

**PROVED** For $k=1$, $D(r)=-(1-q)^2q^r$. For $k\ge2$ put $u=(1-q)q^r/(1-q^{r+1})$. Dividing both neighboring values by $C(r+1)$ gives

$$
D(r)/C(r+1)=(1+qu)^k+(1-u)^k-2.
$$

The right side is strictly convex on $[0,1]$ since the first summand has positive second derivative and the second is convex. It vanishes at zero with slope $k(q-1)<0$. At one it is positive since $(1+q)^k\ge(3/2)^2>2$. Thus there is exactly one other root. As $r$ increases, $u$ decreases strictly from one toward zero. No integer $r$ gives equality. After multiplication by $t^{k(r+2)}$, only the first term of $D(r)$ survives modulo $t$, with residue $1$ or $-1$. For $t=2^a$ this is the odd-numerator test.

**CHECKED** [The sign test](curve.py) encloses $q^r$ by repeated squaring with integer rounding down and up. It doubles precision until the sign is determined. Binary search checks both sides of the last positive index $L$. Convexity ends at $L$. Concavity starts at $L+1$.

## Coverage at the draft routing

Grouping redistributes visits.

**DESIGN** Route $2^{40}$ signatures to $45$-bit addresses independently or in groups of $20$ sharing $9$ prefix bits, with a final group of $16$. Group prefixes and individual suffixes are independent and uniform. Both policies average $1/32$ visits.

**PROVED** Write $R$ for the visit count and $\sigma_j=\mathbb E_j[C(R)]$ for independent ($i$) and grouped ($g$) routing. With $G_j(z)=\mathbb E_j[z^R]$, the [weights](../../weights/) are the coefficients $w_r$ of $(G_g-G_i)/(1-z)^2$. The [identity in §3](../../../shared-certificate/second-difference/) gives $\delta=\sigma_g-\sigma_i=\sum_r w_r D(r)$. The signed shares $s_r=w_rD(r)/\delta$ divide up the change alone. The weights are nonnegative with positive sum here, so grouping lowers coverage for a single tree.

**CITED** The numbered profiles use only the “FORS tree counts and heights” $(k_F,a_F)$ from Ren and Yu, [ePrint 2026/2502](https://eprint.iacr.org/2026/2502.pdf#page=24), §6, Table 4, PDF p. 24. The table below writes these as $k,a$ with $t=2^a$. Ren, Zhang and Yu, §1, Table 1, PDF p. 4, separately list “For FORS, $(t,k)=(7168,12)$.” This lies outside their power-of-two description. The component row assumes uniform indices over those leaves.

**DESIGN** The draft row follows [the note, §4](../../../shared-certificate/second-difference/).

For a direct check, expand $C(r)$ and average each $(q^d)^r$ as $G_j(q^d)$.

**NUMERICAL** The routing columns use 220 and 280 decimal digits and agree within $10^{-70}$ relative error between runs. Direct evaluation of both generating functions gives the same displayed totals.

| Forest | $k$ | $a$ or leaf count | $L$ | $C(1)$ | $C(2)$ | $D(0)$ | $\sigma_i$ | $\delta$ | $\log_2(\sigma_g/\sigma_i)$ | $s_0,s_1,s_2,s_3$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| draft | 10 | 13 | 18860 | 7.34684e-40 | 7.51857e-37 | 7.50388e-37 | 6.23075e-40 | 1.01176e-47 | 2.34266e-8 | 3.09944e-1<br>5.39882e-1<br>1.37760e-1<br>1.18962e-2 |
| toy | 2 | 1 | 0 | 2.50000e-1 | 5.62500e-1 | 6.25000e-2 | 7.84215e-3 | 2.46720e-13 | 4.53882e-11 | 1.05864e+0<br>-5.78945e-2<br>-7.43066e-4<br>-4.62733e-6 |
| 128s | 14 | 12 | 10807 | 2.67276e-51 | 4.37158e-47 | 4.37105e-47 | 1.15238e-49 | 3.58468e-57 | 4.48777e-8 | 5.09575e-2<br>4.60953e-1<br>3.91839e-1<br>8.76819e-2 |
| 192s | 17 | 14 | 46416 | 2.26392e-72 | 2.96583e-67 | 2.96578e-67 | 3.54171e-69 | 1.58616e-76 | 6.46112e-8 | 7.81385e-3<br>2.39974e-1<br>4.92065e-1<br>2.20611e-1 |
| 256s | 22 | 14 | 50641 | 1.91761e-93 | 8.03766e-87 | 8.03766e-87 | 3.05468e-87 | 2.20041e-94 | 1.03923e-7 | 1.52651e-4<br>3.56574e-2<br>3.11095e-1<br>4.33959e-1 |
| 128f | 33 | 6 | 221 | 2.48921e-60 | 1.65061e-50 | 1.65061e-50 | 9.88625e-47 | 1.36005e-53 | 1.98472e-7 | 5.07179e-9<br>7.92339e-5<br>1.27003e-2<br>1.61223e-1 |
| 192f | 33 | 8 | 892 | 3.37350e-80 | 2.71676e-70 | 2.71676e-70 | 3.61543e-66 | 5.30854e-73 | 2.11831e-7 | 2.13870e-9<br>4.05517e-5<br>7.88419e-3<br>1.21348e-1 |
| 256f | 35 | 9 | 1817 | 1.49814e-95 | 4.97451e-85 | 4.97451e-85 | 7.57741e-80 | 1.24962e-86 | 2.37920e-7 | 1.66358e-10<br>7.31546e-6<br>2.60638e-3<br>6.46330e-2 |
| 128-24 | 6 | 24 | 30060733 | 4.48416e-44 | 2.86986e-42 | 2.78018e-42 | 2.88477e-45 | 1.53989e-53 | 7.70110e-9 | 7.54495e-1<br>2.28935e-1<br>1.60554e-2<br>5.05196e-4 |
| 192-24 | 9 | 25 | 73726620 | 1.85460e-68 | 9.49557e-66 | 9.45847e-66 | 7.05136e-69 | 9.37629e-77 | 1.91837e-8 | 4.21564e-1<br>4.82008e-1<br>9.01223e-2<br>6.08998e-3 |
| 256-24 | 12 | 25 | 83379628 | 4.90909e-91 | 2.01076e-87 | 2.00978e-87 | 2.60004e-90 | 6.00367e-98 | 3.33129e-8 | 1.39896e-1<br>5.58749e-1<br>2.62263e-1<br>3.66928e-2 |
| component | 12 | t = 7168 (not a power of two) | 17809 | 5.43531e-47 | 2.22444e-43 | 2.22335e-43 | 2.87448e-46 | 6.63479e-54 | 3.32998e-8 | 1.40041e-1<br>5.58851e-1<br>2.62080e-1<br>3.66339e-2 |

## Exact checks and scope

We enumerate all histories and targets for the toy forest and a single tree.

**CHECKED** The [record](selfcheck.out) gives $C(0)$ through $C(6)$ and $D(0)$ through $D(4)$ for every row. The [data](summary.json) use all three labels. Draft and toy results follow.

```text
draft exact  C[0..6]       0 7.34683969263930e-40 7.51857333141811e-37 4.33294279594593e-35 7.68962660861405e-34 7.15715327130989e-33 4.42881683628756e-32
draft exact  second[0..4]  7.50387965203283e-37 4.18264479771450e-35 6.83055662275629e-34 5.66255737754654e-33 3.07428244811173e-32
r  exact  raw histories  paper bound
0  0  0  0
1  1/4  1/4  1/4
2  9/16  9/16  9/16
3  49/64  49/64  49/64
4  225/256  225/256  225/256
5  961/1024  961/1024  961/1024
6  3969/4096  3969/4096  3969/4096
```

**CHECKED** The absolute truncation error for each sum is at most $2\times10^{-155}$, below $10^{-6}$ of every reported magnitude. This excludes decimal rounding.

**PROVED** Keep $r=0$ through $59$ for coverage and through $57$ for the weighted change. Monotonicity gives $|D(r)|\le1$. Markov’s inequality and the [weight tail estimate, §4](../../../shared-certificate/second-difference/) bound either remainder by $\max_j G_j(512)/512^{60}$. Write $G_j(512)=\prod_\ell(1+x_\ell)$ with one factor per independent signature or group. Rational evaluation gives $\sum_\ell x_\ell<16$ for both policies, hence $G_j(512)<e^{16}<3^{16}$.

**OPEN** Other disclosure laws and a full security reduction need separate arguments.

**DESIGN** Run `python3 -B check.py --verify` with assertions enabled to compare this page, record and data. Omit `--verify` for the record or use `--json` for the data.
