# Congruent numbers in three residue classes under weak BSD in Lean 4

**Jacob Sussman** · December 20, 2026

## Abstract

Let $n$ be a positive squarefree integer congruent to $5$, $6$ or $7$ modulo $8$. We formalize in Lean 4 the implication from weak Birch–Swinnerton-Dyer (BSD) for $E_n\colon y^2=x^3-n^2x$ to the existence of a rational right triangle of area $n$. We identify Gaussian integer sums with the coefficients of Mathlib's Hasse–Weil series, including the factor at $2$. Finite Fourier transforms and Poisson summation give a theta transformation with sign $-1$. The Mellin transform then gives an entire function vanishing at $1$. Agreement with the BSD witness on a common half-plane suffices to transfer the order of vanishing. Weak BSD for the given curve remains an explicit hypothesis.

## 1 What the theorem assumes

A natural number $n$ is congruent if there are $a,b,c\in\mathbb{Q}$, all strictly positive, with

<a id="eq-area"></a>

```math
a^2+b^2=c^2,\qquad ab/2=n.\tag{1}
```

These are the two equalities in `IsCongruentNumber`, with $n$ cast to $\mathbb{Q}$. Write $E_n$ for the Weierstrass model $y^2=x^3-n^2x$ over $\mathbb{Q}$. Its coefficients in order are $(0,0,0,-n^2,0)$. For $n>0$ its discriminant $64n^6$ is nonzero.

<a id="thm-main"></a>

**Theorem 1.1 (Conditional congruence).**

Let $n\in\mathbb{N}$ satisfy $0<n$, $\operatorname{Squarefree}(n)$ and $n\bmod 8\in\{5,6,7\}$. Suppose there exists a meromorphic function $L\colon\mathbb{C}\to\mathbb{C}$ satisfying both

<a id="eq-bsd"></a>

```math
L(s)=E_n.\mathrm{LSeries}(s)\quad(\operatorname{Re}s>3/2),\qquad \operatorname{ord}_1 L=\operatorname{finrank}_{\mathbb{Z}} E_n(\mathbb{Q}).\tag{2}
```

Then $n$ is congruent in the sense of [(1)](#eq-area).

Here squarefree means that $d^2\mid n$ implies $d$ is a unit in $\mathbb N$. In [(2)](#eq-bsd), the first condition together with meromorphicity is `HasseWeil.HasMeromorphicContinuation`. The order is `meromorphicOrderAt` in $\mathbb{Z}\cup\{+\infty\}$. Lean coerces the natural number `Module.finrank` of the point group into this ordered type. Together these conditions on a single witness define `WeakBSD` in the namespace `WeierstrassCurve.Affine.NumberField`.

The declaration `congruent_of_mod_eight_of_weakBSD` in namespace `CongruentNumbers` takes this assertion as its final argument, `hbsd`. All results about the coefficients and the theta transformation below are independent of that argument.

## 2 Historical context

Tenth-century Arabic tables include $5$ and $6$ among congruent numbers. Fibonacci's *Book of Squares* (1225) studies the related problem of three squares in arithmetic progression. Fermat later used descent to exclude square area [ref. 1](#ref-1), [ref. 2](#ref-2). The connection is elementary. For a triangle in [(1)](#eq-area),

```math
(c/2)^2\pm n=((a\pm b)/2)^2.
```

Conversely, if $u^2,x^2,v^2$ have common difference $n>0$, take nonnegative square roots. The sides $v-u,v+u,2x$ then give the desired triangle. For example, $x=41/12$ and $n=5$ give the sides $3/2,20/3,41/6$.

The rank prediction of Birch and Swinnerton-Dyer [ref. 3](#ref-3) connects this geometric question with the order of an analytic function. The sign calculation underlying the three classes is classical [ref. 4](#ref-4), [ref. 5](#ref-5). Tunnell related congruence to counts of representations by ternary quadratic forms, with a converse conditional on BSD [ref. 6](#ref-6). The present proof follows the sign calculation and does not formalize that counting criterion.

The history of the cases with one odd prime factor involves Heegner, Birch, Stephens and Monsky, as Tian explains in Remark 1.2 of [ref. 5](#ref-5). Tian's Theorem 1.1 gives infinitely many squarefree congruent numbers in each of the three classes with any prescribed positive number of *odd* prime divisors. In the class $6$ modulo $8$ one must also count the prime $2$ when counting all distinct prime factors. Theorem [1.1](#thm-main) addresses every squarefree member of the three classes under the stated curve-specific hypothesis.

## 3 From positive rank to a triangle

<a id="prop-triangle"></a>

**Proposition 3.1 (Algebraic step).**

For $n>0$, positive $\mathbb{Z}$-finrank of $E_n(\mathbb{Q})$ implies [(1)](#eq-area) for some positive rational side lengths.

*Proof.*

Every element of a finite abelian group is killed by a positive integer. Thus a group with positive $\mathbb{Z}$-finrank is infinite. Apart from the point at infinity, at most three points of $E_n$ have to be excluded, namely those with $y=0$ and $x=0,n,-n$. Choose a remaining point $(x,y)$. Since $y^2=x(x^2-n^2)>0$, the numbers

```math
a=\frac{|x^2-n^2|}{|y|},\qquad b=\frac{2n|x|}{|y|},\qquad c=\frac{x^2+n^2}{|y|}
```

are positive. The curve equation gives $ab/2=n$, and expanding $(x^2-n^2)^2+4n^2x^2=(x^2+n^2)^2$ gives the other equality. □

This is the direction used in `congruent_of_finrank_pos`. The construction gives sides from coordinates. The theorem supplies neither an algorithm to find such coordinates nor a bijection of triangles with rational points.

## 4 Gaussian coefficients and the Euler factors

From now on $n$ is positive and squarefree. Write $m=n$ for odd $n$ and $m=n/2$ otherwise. Then $m$ is odd and squarefree. For $z=a+bi\in\mathbb{Z}[i]$ put $N(z)=a^2+b^2$. The use of Gaussian integers reflects the symmetry $(x,y)\mapsto(-x,iy)$ over $\mathbb{Q}(i)$. The formalization works directly with sums over elements.

### 4.1 Normalization and multiplicativity

Call $z$ primary when $a$ is odd, $b$ is even and $a+b\equiv1\pmod4$. For odd norm, $U(z)$ is the unique unit for which $U(z)z$ is primary. Set $U(z)=0$ for even norm. Write $J_m$ for the Jacobi symbol with denominator $m$. In the formula below $\eta(q)=1$ for $q\equiv1\pmod8$ and $\eta(q)=-1$ otherwise.

```math
\chi_n(a,b)=U(z)J_m(N(z))\begin{cases}1& n\text{ odd},\\ \eta(N(z))& n\text{ even}.\end{cases}
```

We write $\chi_n(z)$ for the same value. The definitions `psiN` and `heckeCoeff` give

<a id="eq-coeff"></a>

```math
\psi_n(z)=\chi_n(z)z,\qquad A_n(k)=\frac14\sum_{N(z)=k}\psi_n(z)\quad(k\in\mathbb N).\tag{3}
```

The weight is completely multiplicative and invariant under multiplication by units. Hence $A_n(k)$ vanishes for even $k$, including $0$, and is the sum over primary representatives for odd $k$. In particular $A_n(1)=1$.

For coprime odd $k_1,k_2$, multiplication gives a bijection from pairs of primary elements of the two norms to primary elements of norm $k_1k_2$. To see surjectivity, set $d=\gcd(z,k_1)$ in $\mathbb{Z}[i]$ and write $z=dw$. Then $N(d)$ divides both $k_1k_2$ and $k_1^2$, hence divides $k_1$. Write $k_1=N(d)h$, so $N(w)=hk_2$. Dividing a Bézout identity by $d$ gives $wA+h\overline d B=1$. After multiplication by its conjugate every term on the left is divisible by $h$, including $N(w)N(A)$. Thus $h=1$. Multiplying the two factors by inverse units gives primary factors.

For injectivity, if $z_1z_2=w_1w_2$, the norm of a common divisor of $z_1$ and $w_2$ divides both $k_1$ and $k_2$. Thus $z_1$ divides $w_1$. Equal norms make them associates and primarity makes them equal. Cancellation finishes the argument. With the even case this proves coprime multiplicativity of $A_n$.

### 4.2 Point counts at good primes

For an odd prime $p\nmid n$, let $\lambda$ be the quadratic character on $\mathbb{F}_p$, extended by zero. Counting the point at infinity and the fibers of the $x$-coordinate, then substituting $x=nt$, gives the trace

```math
a_p=p+1-\#E_n(\mathbb{F}_p)=-\lambda(n)\sum_{t\in\mathbb{F}_p}\lambda(t^3-t).
```

If $p\equiv3\pmod4$, negating $t$ makes the sum its own negative. If $p\equiv1\pmod4$, choose a quartic character $\rho$ with $\rho^2=\lambda$ and $\rho(0)=0$. The Jacobi sum

```math
J=\sum_{u\in\mathbb{F}_p}\rho(u)\lambda(u-1)
```

has norm $p$ by the Gauss sum product and norm identities. Grouping terms by $u=t^2$ gives $\sum_t\lambda(t^3-t)=2\operatorname{Re}J$. For $S=\mathbb{F}_p\setminus\{0,1\}$ one has

```math
J+p=\sum_{u\in S}(\rho(u)-1)(\lambda(u-1)-1)\in(2+2i)\mathbb{Z}[i].
```

Thus $\varpi=-J$ is primary and $a_p=2\lambda(n)\operatorname{Re}\varpi$. This constructs a choice of $\varpi$ for the split-prime calculation.

### 4.3 Local models, including the prime two

The local calculation ranges over the height-one primes of the ring of integers of $\mathbb{Q}$. The residue field at the place above $p$ is identified with $\mathbb{Z}/p\mathbb{Z}$. We use additive valuations $v_p(p)=1$, so $v_p(x)=e$ corresponds to the multiplicative value `WithZero.exp` of $-e$ for nonzero $x$.

For the given model $\Delta=64n^6$ and $c_4=48n^2$. A change to a minimal model with scale of valuation $e$ lowers their valuations by $12e$ and $4e$, respectively. Minimality and integrality imply $0\le12e\le v_p(\Delta)$. At a good prime $p\nmid 2n$, this forces $e=0$. An integral change of coordinates preserves the count on reduction. For an odd $p\mid n$, or for $p=2$ with odd $n$, we have $v_p(\Delta)=6$, again forcing $e=0$.

For even $n$ at $2$ the original valuations are $12$ and $6$. If $e=1$, the new $c_4$ would have valuation $2$. For any integral model over this valuation ring,

```math
c_4=(a_1^2+4a_2)^2-24b_4.
```

An odd $a_1$ gives a unit. An even $a_1$ makes the first term divisible by $16$ and the second by $8$. Neither case allows valuation $2$. Hence $e=0$ here as well. At every $p\mid2n$ both invariants have positive valuation on the minimal model, giving additive reduction.

<a id="thm-euler"></a>

**Theorem 4.1 (Coefficient identity).**

At the place above $p$ the local polynomial is

```math
P_p(X)=\begin{cases}1 & p\mid 2n,\\1-a_pX+pX^2 & p\nmid 2n.\end{cases}
```

For each $k\in\mathbb{N}$ we have $A_n(k)=E_n.\mathrm{LFunction}(k)$ after coercion to $\mathbb{C}$.

*Proof.*

The local assertion is `localPolynomial_congruentCurve`. We compare the coefficients of $P_p(X)^{-1}$ as formal power series. When $p\mid2n$ all positive powers have coefficient zero. At a good inert prime $A_n(p^{2r})=(-p)^r$ and $A_n(p^{2r+1})=0$ for $r\ge0$. At a good split prime put $\alpha=\psi_n(\varpi)$ and $\beta=\psi_n(\overline\varpi)$. Reciprocity, including the supplementary law for $2$, gives $\chi_n(\varpi)=\chi_n(\overline\varpi)=\lambda(n)$. Hence

```math
\alpha+\beta=a_p,\qquad \alpha\beta=p,\qquad A_n(p^e)=\sum_{j=0}^{e}\alpha^j\beta^{e-j}.
```

This is precisely the coefficient of $X^e$ in the inverse of $(1-\alpha X)(1-\beta X)$. Coprime multiplicativity and the cases $k=0,1$ give the result by strong induction, as in `heckeCoeff_eq_LFunction`. □

## 5 The sign from finite Fourier transforms

Put $C_n=2\sqrt{2}\,n$ for odd $n$ and $C_n=2n$ for even $n$. The function `thetaN` and its expansion by norm for $t>0$ are

<a id="eq-theta"></a>

```math
\Theta_n(t)=\frac14\sum_{z\in\mathbb{Z}[i]}\psi_n(z)\exp(-\pi N(z)t/C_n)=\sum_{k\ge1}A_n(k)\exp(-\pi kt/C_n).\tag{4}
```

Write $e_M(x)=\exp(2\pi i x/M)$ and $M=4m$. The two coordinates of $\chi_n$ are periodic modulo $M$. Define $w(n)=-1$ if $n\bmod8\in\{5,6,7\}$ and $w(n)=1$ otherwise, as in `rootSign`.

<a id="thm-theta"></a>

**Theorem 5.1 (Theta transformation).**

For every positive squarefree $n$ and every real $t>0$ one has

```math
\Theta_n(1/t)=w(n)t^2\Theta_n(t).
```

*Proof.*

For odd primes, completing the square in a quadratic Gauss sum yields a two-dimensional transform. The Chinese remainder theorem extends it to odd squarefree $m$ and integral $u,v$ as follows.

```math
\sum_{a,b\bmod m}J_m(a^2+b^2)e_m(au+bv)=mJ_m(u^2+v^2).
```

Both transforms for the part at $2$ are sums over $4$ residues per coordinate. The dependence of $\eta$ on norms modulo $8$ is compatible with this period because adding $4$ to either coordinate preserves the norm modulo $8$. Put

```math
D_n(u,v)=\sum_{r,s\bmod M}\chi_n(r,s)e_M(ru+sv).
```

Combining the two parts in `DFT2D_Full` gives

```math
D_{2m}(u,v)=4im\,w(2m)\chi_{2m}(u,v),
```

```math
D_m(u,v)=\begin{cases}4m(1+i)w(m)\chi_m((u+v)/2,(v-u)/2)& u+v\text{ even},\\0&u+v\text{ odd}.\end{cases}
```

For $\delta=t/C_n$, apply weighted Poisson summation to each coset modulo $M$. Mathlib's Jacobi theta transformation and its derivative give the one-dimensional identities used in `poisson2D_coset`. Summing over the cosets gives

```math
\Theta_n(t)=\frac{-i}{4M^3\delta^2}\sum_{u,v\in\mathbb{Z}}(u+iv)D_n(u,v)\exp\left(-\frac{\pi(u^2+v^2)}{M^2\delta}\right).
```

For even $n$, $C_n=M$. For odd $n$, $C_n^2=M^2/2$ and the substitution $(u,v)=(a-b,a+b)$ parametrizes exactly the even-sum sublattice. It gives $u+iv=(1+i)(a+ib)$ and $u^2+v^2=2(a^2+b^2)$. In either case substitution yields $\Theta_n(t)=w(n)t^{-2}\Theta_n(1/t)$. Now use $w(n)^2=1$. □

## 6 The two half-planes and the order at one

*Proof of Theorem [1.1](#thm-main).*

The coefficient bound $|A_n(k)|\le(2k+1)^2k$ gives a summable majorant in [(4)](#eq-theta) on each interval $t\ge t_0>0$. This proves continuity and local integrability. For $k,t\ge1$, the inequality $2kt\ge k+t$ separates off an exponential in $t$. In particular $\Theta_n(t)=O(t^r)$ at infinity for every real $r$.

By Theorem [5.1](#thm-theta) these facts define a `WeakFEPair` of weight $2$ with both functions equal to $\Theta_n$ and both constant terms zero. The latter condition gives `IsStrongFEPair`. Its completed Mellin transform $\Lambda_n$ is entire and satisfies

<a id="eq-fe"></a>

```math
\Lambda_n(2-s)=w(n)\Lambda_n(s).\tag{5}
```

The residue assumption gives $w(n)=-1$. Setting $s=1$ in [(5)](#eq-fe) forces $\Lambda_n(1)=0$.

For $k\ge1$ the bound is at most $9k^3$. Thus for $\operatorname{Re}s>4$ the absolute convergence needed for `hasSum_mellin` follows by comparison with $\sum_{k\ge1}k^{3-\operatorname{Re}s}$. Theorem [4.1](#thm-euler) gives

<a id="eq-mellin"></a>

```math
\Lambda_n(s)=(C_n/\pi)^s\Gamma(s)E_n.\mathrm{LSeries}(s)\qquad(\operatorname{Re}s>4).\tag{6}
```

This is the lemma $\Lambda$`_eq_LSeries`. Define

```math
F_n(s)=(\pi/C_n)^s\Gamma(s)^{-1}\Lambda_n(s).
```

The reciprocal gamma function is entire, so $F_n$ is entire and $F_n(1)=0$. By [(6)](#eq-mellin) this function agrees with the series for $\operatorname{Re}s>4$. The proof also bounds $|F_n(20)-1|$ by $(9/2^{15})\sum_{k\ge2}k^{-2}\le9/2^{15}<1$, using $1/k^2\le1/(k-1)-1/k$. This extra nonvanishing estimate is unnecessary for the subsequent comparison.

Let $L$ witness [(2)](#eq-bsd). Its agreement with the series for $\operatorname{Re}s>3/2$ gives $L=F_n$ on the common half-plane $\operatorname{Re}s>4$. Hence $L-F_n$ has order $+\infty$ at $20$. The identity theorem for meromorphic functions on the connected plane gives the same order for the difference at $1$. Thus the functions agree in a punctured neighborhood of $1$. Equality there suffices for

```math
\operatorname{ord}_1 L=\operatorname{ord}_1 F_n>0.
```

The inequality follows from analyticity and vanishing of $F_n$ at $1$. No value of the arbitrary representative $L$ at $1$ is needed. The rank equality in [(2)](#eq-bsd) now gives positive finrank, and Proposition [3.1](#prop-triangle) supplies the triangle. □

The proof does not establish agreement of $F_n$ with the series throughout $\operatorname{Re}s>3/2$. In particular the local construction of $F_n$ by itself does not supply the continuation predicate used in [(2)](#eq-bsd). The two half-planes need only overlap.

## 7 Source and verification record

The development uses Lean `v4.34.1` and Mathlib revision `d13f23b7`. Table [1](#tab-modules) gives the inventory of the reviewed snapshot, counting blank lines and comments. The last row above the total is the root import. The other modules are under `CongruentNumbers/`.

<a id="tab-modules"></a>

**Table 1. Lean modules in the reviewed source snapshot.**

| **Module** | **Lines** | **Role** |
| --- | ---: | --- |
| `Basic` | 57 | Triangle, curve and BSD definitions |
| `Algebraic` | 132 | Positive finrank implies congruence |
| `GaussSum2D` | 387 | Quadratic Gauss sums at odd primes |
| `DFT2D` | 321 | Unit normalization and transforms modulo four |
| `DFT2D_Full` | 406 | Composite moduli and both parity cases |
| `PoissonTheta` | 188 | Theta series and one-dimensional identities |
| `ThetaFuncEq` | 257 | Weighted Poisson summation on cosets |
| `ThetaGlobalFE` | 411 | Global theta transformation |
| `HeckePointCount` | 203 | Point counts, twists and inert primes |
| `QuarticPointCount` | 222 | Quartic character and Gauss sum norms |
| `QuarticJacobi` | 365 | Jacobi sum and split-prime trace |
| `HeckeCoeff` | 274 | Gaussian weight and unit invariance |
| `HeckeDirichlet` | 450 | Coefficients, coprime products and growth |
| `HeckePrimePowers` | 371 | Prime powers and quadratic reciprocity |
| `LocalReduction` | 486 | Minimal models and local polynomials |
| `EulerMatch` | 346 | Prime powers and global coefficient equality |
| `MellinMain` | 456 | Mellin transform, order transfer and theorem |
| `CongruentNumbers` | 12 | Root import of the proof development |
| **Total** | **5,344** | 18 Lean source files |

### 7.1 What the checks establish

The author's Colab run compiled these 18 modules with `-DautoImplicit=false` and `-DwarningAsError=true`. The source scan reported no proof placeholders or custom axioms. For the main theorem, `#print axioms` returned `propext`, `Classical.choice` and `Quot.sound`. The command `leanchecker --verbose --fresh CongruentNumbers` exited with status zero. The BSD assumption is a theorem argument and therefore does not appear in the axiom list.

The author reports a byte-for-byte match for the `WeakBSD` definition with the challenge interface in `openai/math` at `25d68c07` [ref. 7](#ref-7). This comparison concerns a definition. The development has not been compiled together with an unconditional proof of that assertion. The formal conclusion here remains Theorem [1.1](#thm-main) with all its hypotheses.

## References

<a id="ref-1"></a>

**[1]** K. Conrad, *The congruent number problem*, Harvard College Mathematics Review **2** (2008), no. 2, 58–74. [Author's copy](https://kconrad.math.uconn.edu/articles/congruentnumber.pdf).

<a id="ref-2"></a>

**[2]** Leonardo of Pisa, *The Book of Squares*, translated and annotated by L. E. Sigler, Academic Press, 1987. Original work dated 1225.

<a id="ref-3"></a>

**[3]** B. J. Birch and H. P. F. Swinnerton-Dyer, *Notes on elliptic curves. II*, J. Reine Angew. Math. **218** (1965), 79–108. [doi 10.1515/crll.1965.218.79](https://doi.org/10.1515/crll.1965.218.79).

<a id="ref-4"></a>

**[4]** N. M. Stephens, *Congruence properties of congruent numbers*, Bull. London Math. Soc. **7** (1975), 182–184. [doi 10.1112/blms/7.2.182](https://doi.org/10.1112/blms/7.2.182).

<a id="ref-5"></a>

**[5]** Y. Tian, *Congruent numbers and Heegner points*, Cambridge J. Math. **2** (2014), no. 1, 117–161. [Theorem 1.1 and Remark 1.2](https://intlpress.com/site/pub/files/_fulltext/journals/cjm/2014/0002/0001/CJM-2014-0002-0001-a004.pdf).

<a id="ref-6"></a>

**[6]** J. B. Tunnell, *A classical Diophantine problem and modular forms of weight $3/2$*, Invent. Math. **72** (1983), 323–334. [doi 10.1007/BF01389327](https://doi.org/10.1007/BF01389327).

<a id="ref-7"></a>

**[7]** OpenAI, *BSD challenge interface*, `openai/math`, revision `25d68c07`, [BSD.lean](https://github.com/openai/math/blob/25d68c07/lean/ComparatorChallenges/BSD.lean). The author supplied the revision and the path `lean/ComparatorChallenges/`.
