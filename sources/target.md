# Target Statement: Exact Spectral Phase Transition, Generalized Hermite Law, and Supercritical Collapse of Depth-Mixed Random-Forest Variance

## Setup and Definitions

Fix an integer $d \ge 1$ and a Borel probability measure $\nu$ on the open interval $(0, 1)$, called the **split law**, with Lebesgue decomposition
$$\nu = \nu_s + f\,dv,$$
where $\nu_s$ is a finite positive Borel measure on $(0, 1)$ singular with respect to Lebesgue measure and $f \in L^1(0, 1)$ is nonnegative.

1. **Random-forest projection operator $T_D$ and depth-shift polynomials.** On $[0, 1]^d$ with Lebesgue measure, construct for each integer $D \ge 0$ a random binary partition tree $\mathcal{T}_D$ of $[0, 1]^d$ into $2^D$ axis-aligned subboxes (leaves) by starting at $[0, 1]^d$ and splitting every path to depth $D$ as follows: independently at every internal node, draw a coordinate $J$ uniformly from $\{1, \dots, d\}$ and an independent relative cut position $V \in (0, 1)$ with law $\nu$, and split the node's box $[a_1, b_1] \times \cdots \times [a_d, b_d]$ along coordinate $J$ at $a_J + V(b_J - a_J)$ into two child boxes. Let $\Pi_{\mathcal{T}_D}$ be the orthogonal projection on $L^2([0, 1]^d)$ onto functions constant on each leaf of $\mathcal{T}_D$, and set
   $$T_D := \mathbb{E}[\Pi_{\mathcal{T}_D}] : L^2([0, 1]^d) \to L^2([0, 1]^d),$$
   with $T_0$ the orthogonal projection onto constant functions. Each $T_D$ is a Hilbert–Schmidt integral operator on $L^2([0, 1]^d)$ with $\|T_D\|_{\mathrm{HS}}^2 \le 2^D$. For any real polynomial $P(z) = \sum_{j=0}^m p_j z^j \in \mathbb{R}[z]$, define
   $$P(S) T_D := \sum_{j=0}^m p_j T_{D+j}.$$
   Under the shared Gaussian white-noise observation model $dY = f_{\mathrm{true}}\,dx + (\sigma / \sqrt{n})\,dW$ with finite $n > 0$ and $\sigma \ge 0$, the integrated variance of $P(S) T_D Y$ equals $(\sigma^2 / n)\|P(S) T_D\|_{\mathrm{HS}}^2$.

2. **Transfer operators on $L^2(0, 1)$ and $L^2(\Omega)$.** For any finite positive Borel measure $m$ on $(0, 1)$ and any $t \in \mathbb{R}$, define the bounded linear operator $U_t[m] : L^2(0, 1) \to L^2(0, 1)$ by
   $$(U_t[m] h)(x) := \int_{(0, 1)} \left( v^{-1/2 + i t}\, h\!\left(\frac{x}{v}\right)\mathbf{1}_{x < v} + (1 - v)^{-1/2 + i t}\, h\!\left(\frac{x - v}{1 - v}\right)\mathbf{1}_{x > v} \right) m(dv).$$
   Let $r_{L^2}(T)$ and $r_{\mathrm{ess}}(T)$ denote the spectral radius and essential spectral radius (spectral radius in the Calkin algebra) of a bounded operator $T$ on $L^2(0, 1)$. For $\nu = \nu_s + f\,dv$, set
   $$r_s := r_{L^2}(U_0[\nu_s]).$$
   On the log-gap half-strip $\Omega := (0, 1) \times \mathbb{R}$ with Lebesgue measure, define $g_0(x, s) := \sqrt{2}\,e^{-s/2}\mathbf{1}_{s > 0,\; x + e^{-s} < 1} \in L^2(\Omega)$ and, for each $v \in (0, 1)$, the bounded operator $U_v : L^2(\Omega) \to L^2(\Omega)$ by
   $$(U_v g)(x, s) := v^{-1/2} g\!\left(\frac{x}{v},\, s + \log v\right)\mathbf{1}_{x < v} + (1 - v)^{-1/2} g\!\left(\frac{x - v}{1 - v},\, s + \log(1 - v)\right)\mathbf{1}_{x > v},$$
   and set $U := \int_{(0, 1)} U_v\,\nu(dv)$ on $L^2(\Omega)$.

3. **Tilted law, moments, covariance, and stationary distribution.** Put
   $$A := \int_{(0, 1)} \left(\sqrt{v} + \sqrt{1 - v}\right)\nu(dv) \in (1, \sqrt{2}].$$
   Define the tilted probability law $\mathbb{P}_*$ (expectation $\mathbb{E}_*$) of a random pair $(B, L) \in [0, 1) \times (0, 1)$ by
   $$\mathbb{E}_*[g(B, L)] := \frac{1}{A}\int_{(0, 1)} \left(\sqrt{v}\,g(0, v) + \sqrt{1 - v}\,g(v, 1 - v)\right)\nu(dv)$$
   for bounded Borel $g : [0, 1) \times (0, 1) \to \mathbb{R}$. Using natural logarithms, define
   $$\mu := \mathbb{E}_*[-\log L] \in (0, \infty), \qquad v := \mathrm{Var}_*(-\log L) \in [0, \infty), \qquad \Sigma := \mathrm{Cov}_*\!\left((-\log L) e_J\right) \in \mathbb{R}^{d \times d},$$
   where $J$ is uniform on $\{1, \dots, d\}$ independent of $(B, L)$ and $e_1, \dots, e_d$ are the standard basis vectors of $\mathbb{R}^d$. Whenever $\nu \neq \delta_{1/2}$, one has $v > 0$, $\det\Sigma = \frac{v}{d}\left(\frac{v + \mu^2}{d}\right)^{d-1} > 0$, and we define
   $$C := \frac{A^2 \mu^2}{2 v (A - 1)^2} \in (0, \infty).$$
   Let $\mu_*$ denote the unique Borel probability measure on $[0, 1]$ solving the affine distributional fixed-point equation $X \stackrel{d}{=} B + L X'$ ($X'$ an independent copy of $X$), and let $\rho$ denote its Lebesgue density when $\mu_*$ is absolutely continuous.

4. **Optimal depth-mixing variance.** For integers $d \ge 1$, $D \ge 0$, $k \ge 0$, and any real polynomial $H \in \mathbb{R}[z]$ with $H(1) = 1$, define
   $$V_{D, k}(H) := \min\left\{ \|(Hq)(S) T_D\|_{\mathrm{HS}}^2 : q \in \mathbb{R}[z],\; \deg q \le k,\; q(1) = 1 \right\},$$
   where the signed real coefficients of $q$ may depend on $D, d, k, H, \nu$ (independently of the noise $W$).

5. **Generalized Hermite constants and polynomials.** For integers $k \ge 0$ and $m \ge 0$, define
   $$\gamma_{k, m} := \frac{2^{k + m}}{\sqrt{\pi}}\,\lfloor k/2 \rfloor!\,\Gamma\!\left(\left\lceil \frac{k}{2} \right\rceil + m + \frac{1}{2}\right),$$
   and let $P_{k, m} \in \mathbb{R}[x]$ be the unique monic polynomial of degree $k$ orthogonal on $\mathbb{R}$ to all polynomials of degree $< k$ with respect to the weight $x^{2m} e^{-x^2/2}$, given explicitly in terms of the generalized Laguerre polynomials $L_r^{(\alpha)}(u) := \sum_{s=0}^r (-1)^s \binom{r + \alpha}{r - s}\frac{u^s}{s!}$ by
   $$P_{2r, m}(x) = (-2)^r r!\, L_r^{(m - 1/2)}\!\left(\frac{x^2}{2}\right), \qquad P_{2r+1, m}(x) = (-2)^r r!\, x\, L_r^{(m + 1/2)}\!\left(\frac{x^2}{2}\right).$$
   Use the double-factorial convention $(-1)!! := 1$ and $(2n - 1)!! := \prod_{j=1}^n (2j - 1)$ for integers $n \ge 1$.

---

## Theorem 1 (Exact $L^2$ Spectral Radius Identity, Generalized Hermite Law in the Spectral-Gap Phase, and Strict Extension Beyond $\sqrt{2}\nu_s((0,1)) < A$)

1. **Exact $L^2$ spectral radius and universal exponential upper bound.** For every Borel probability measure $\nu = \nu_s + f\,dv$ on $(0, 1)$,
   $$r_{L^2}(U_0[\nu]) = \max(A,\, r_s), \qquad r_{\mathrm{ess}}(U_t[\nu]) \le \max(1,\, r_s), \qquad r_{L^2}(U_t[\nu]) \le \max(A,\, r_s) \qquad (\forall t \in \mathbb{R}),$$
   and for every integer $d \ge 1$,
   $$\limsup_{D \to \infty} \left(\|T_D\|_{\mathrm{HS}}^2\right)^{1/D} \le \max(A,\, r_s)^2.$$

2. **Universal Generalized Hermite Law in the spectral-gap phase ($f \neq 0$ and $r_s < A$).** Assume $\int_0^1 f(v)\,dv > 0$ and $r_s < A$. Then $\nu \neq \delta_{1/2}$, the stationary law $\mu_*$ admits a Lebesgue density $\rho \in L^2(0, 1)$ (so $1 \le \|\rho\|_2^2 < \infty$), and for every integer $d \ge 1$, every integer $k \ge 0$, and every real polynomial $H \in \mathbb{R}[z]$ with $H(1) = 1$:
   Let $m \ge 0$ be the multiplicity of $A$ as a root of $H$, and write $H(z) = \left(\frac{z - A}{1 - A}\right)^m \widetilde{H}(z)$ so that $\widetilde{H}(A) = \frac{(1 - A)^m H^{(m)}(A)}{m!} \neq 0$. Then:
   - **(a) Generalized asymptotic variance law.** As integer $D \to \infty$,
     $$V_{D, k}(H) \sim \left(\frac{32 \|\rho\|_2^2}{9}\right)^d \widetilde{H}(A)^2\, A^{2D}\, \gamma_{k, m} \left(\frac{C}{D}\right)^{k + m} \frac{1}{(4\pi D)^{d/2}\sqrt{\det\Sigma}}.$$
     (When $m = 0$, $\widetilde{H}(A) = H(A)$ and $\gamma_{k, 0} = k!$.)
   - **(b) Uniqueness and exact scaling limit of the optimal polynomial.** For every integer $D \ge 0$, the minimum $V_{D, k}(H)$ is strictly positive and uniquely attained by a real polynomial $q^*_{D, k}$ with $\deg q^*_{D, k} \le k$ and $q^*_{D, k}(1) = 1$. Expanding $q^*_{D, k}$ for $D \ge 1$ in the rescaled basis $e_{D, j}(z) := \left(\frac{\sqrt{D}(z - A)}{1 - A}\right)^j$ as $q^*_{D, k}(z) = D^{-k/2}\sum_{j=0}^k a_{D, j}\, e_{D, j}(z)$, we have $\lim_{D \to \infty} a_{D, j} = a_{\infty, j}$ for every $j \in \{0, \dots, k\}$, where
     $$a_{\infty, j} := \begin{cases} (-1)^{(k - j)/2}\, C^{(k - j)/2}\, [x^j] P_{k, m}(x), & j \equiv k \pmod{2}, \\ 0, & j \not\equiv k \pmod{2}. \end{cases}$$
     In particular, in the unrescaled variable $z$, $q^*_{D, k}(z) \to \left(\frac{z - A}{1 - A}\right)^k$ coefficientwise as $D \to \infty$.
   - **(c) Universal penalty of depth-independent weights.** Over all $D$-independent real polynomials $q \in \mathbb{R}[z]$ with $\deg q \le k$ and $q(1) = 1$, $\|(Hq)(S) T_D\|_{\mathrm{HS}}^2 = O\!\left(A^{2D} D^{-d/2 - k - m}\right)$ holds if and only if $q(z) = q_{\mathrm{mon}}(z) := \left(\frac{z - A}{1 - A}\right)^k$, and for this unique optimal fixed polynomial,
     $$\lim_{D \to \infty} \frac{\|(H q_{\mathrm{mon}})(S) T_D\|_{\mathrm{HS}}^2}{V_{D, k}(H)} = \frac{(2k + 2m - 1)!!}{\gamma_{k, m}} = \frac{1}{\lfloor k/2 \rfloor!}\prod_{j=1}^{\lfloor k/2 \rfloor}\left(\left\lceil \frac{k}{2} \right\rceil + m + j - \frac{1}{2}\right),$$
     which equals $1$ for $k \in \{0, 1\}$, is strictly greater than $1$ for every $k \ge 2$ and every $m \ge 0$, and is strictly increasing in $m$ for every $k \ge 2$.

3. **Strict transcendence of the singular-mass criterion $\sqrt{2}\,\nu_s((0, 1)) < A$.** For every $a \in (0, 1/3]$,
   $$\left\|U_0\!\left[\frac{1}{2}(\delta_a + \delta_{1 - a})\right]\right\|_{L^2(0, 1) \to L^2(0, 1)} \le \sqrt{\frac{5 + 2\sqrt{2}}{4}} < \sqrt{2}.$$
   Consequently, for every $a \in (0, 1/3]$, every probability density $g$ on $(0, 1)$, and every $\varepsilon \in (0, 1)$ satisfying $\varepsilon \sqrt{\frac{5 + 2\sqrt{2}}{4}} < A$, the split law $\nu = \frac{\varepsilon}{2}(\delta_a + \delta_{1 - a}) + (1 - \varepsilon) g\,dv$ satisfies $r_s < A$ and obeys all conclusions of Part 2. In particular, for $a = \frac{1}{3}$, $g \equiv 1$, and $\varepsilon = \frac{99}{100}$, one has
   $$r_s \le \frac{99}{100}\sqrt{\frac{5 + 2\sqrt{2}}{4}} < A = \frac{99}{100}\cdot\frac{1 + \sqrt{2}}{\sqrt{3}} + \frac{1}{75} < \frac{99\sqrt{2}}{100} = \sqrt{2}\,\nu_s((0, 1)),$$
   so Part 2 holds for all $(d, k, H)$ strictly above the total-singular-mass threshold $\sqrt{2}\,\nu_s((0, 1)) = A$.

---

## Theorem 2 (Exact Supercritical Phase Law and Collapse of Depth-Mixing Reduction for Single-Atom Mixtures)

Let $\nu = \varepsilon \delta_a + (1 - \varepsilon) g\,dv$ with $a \in (0, 1)$, $\varepsilon \in (0, 1)$, and $g$ a probability density on $(0, 1)$ belonging to $L^p(0, 1)$ for some $p > 1$. Assume the **supercritical** regime $\sqrt{2}\,\varepsilon > A$ (equivalently $a \neq 1/2$ and $\varepsilon \in (\varepsilon_c, 1)$, where $\varepsilon_c := \frac{A_g}{A_g + \sqrt{2} - \sqrt{a} - \sqrt{1 - a}}$ with $A_g := \int_0^1 (\sqrt{v} + \sqrt{1 - v}) g(v)\,dv$).

On $L^2(\Omega)$, define the pure unilateral shift isometry $V_a := U_a / \sqrt{2}$ (satisfying $V_a^* V_a = I$ and $\bigcap_{n \ge 0} \mathrm{ran}(V_a^n) = \{0\}$), its wandering subspace $\mathcal{W} := (\mathrm{ran}\,V_a)^\perp$ with orthogonal projection $W_\perp := I - V_a V_a^*$, the normalized transfer operator $\widetilde{U} := U / (\sqrt{2}\,\varepsilon) = V_a + \widetilde{F}$ (where $\widetilde{F} := \frac{1 - \varepsilon}{\sqrt{2}\,\varepsilon}\int_0^1 U_v g(v)\,dv$), and for $h \in L^2(\Omega)$ its Wold representation $\widehat{h}(e^{i\theta}) := \sum_{r=0}^\infty e^{i r \theta} W_\perp V_a^{*r} h \in H^2(\mathbb{T}; \mathcal{W})$. Then:

1. **Exponential scattering convergence and continuous Wold profile.** There exists $\theta_* \in (0, 1)$ such that $\|\widetilde{F}\widetilde{U}^n g_0\|_{L^2(\Omega)} = O(\theta_*^n)$ as $n \to \infty$, and the Wold scattering profile
   $$\Phi_\infty(e^{i\theta}) := \widehat{g}_0(e^{i\theta}) + \sum_{m=0}^\infty e^{-i(m+1)\theta}\,\widehat{\widetilde{F}\widetilde{U}^m g_0}(e^{i\theta})$$
   converges absolutely in the Wiener space of $\mathcal{W}$-valued Fourier series on $\mathbb{T}$, hence defines a continuous map $\Phi_\infty \in C(\mathbb{T}; \mathcal{W})$. The scalar function $\theta \mapsto \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^2$ is continuous, nonnegative, even on $[-\pi, \pi]$, and satisfies
   $$c_{\mathrm{sup}} := \int_{-\pi}^{\pi} \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^2\,\frac{d\theta}{2\pi} = \lim_{n \to \infty} \frac{\|T_n^{(1)}\|_{\mathrm{HS}}^2}{(2\varepsilon^2)^n} \in (1, \infty),$$
   where $T_n^{(1)}$ denotes the one-dimensional depth-$n$ forest operator for $\nu$.

2. **Exact supercritical variance law in every dimension $d \ge 1$.** For every integer $d \ge 1$ and every real polynomial $P \in \mathbb{R}[z]$,
   $$\lim_{D \to \infty} \frac{\|P(S) T_D\|_{\mathrm{HS}}^2}{(2\varepsilon^2)^D D^{-(d - 1)/2}} = \frac{d^{d/2}}{(4\pi)^{(d - 1)/2}} \int_{-\pi}^{\pi} \left|P\!\left(\sqrt{2}\,\varepsilon e^{i\theta}\right)\right|^2 \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^{2d}\,\frac{d\theta}{2\pi}.$$

3. **Collapse of polynomial depth-mixing variance reduction.** For every integer $d \ge 1$, every integer $k \ge 0$, and every real polynomial $H \in \mathbb{R}[z]$ with $H(1) = 1$,
   $$\lim_{D \to \infty} \frac{V_{D, k}(H)}{(2\varepsilon^2)^D D^{-(d - 1)/2}} = \frac{d^{d/2}}{(4\pi)^{(d - 1)/2}}\, c^{\mathrm{sup}}_{d, k}(H) > 0,$$
   where
   $$c^{\mathrm{sup}}_{d, k}(H) := \min_{\substack{q \in \mathbb{R}[z],\; \deg q \le k \\ q(1) = 1}} \int_{-\pi}^{\pi} \left|H\!\left(\sqrt{2}\,\varepsilon e^{i\theta}\right) q\!\left(\sqrt{2}\,\varepsilon e^{i\theta}\right)\right|^2 \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^{2d}\,\frac{d\theta}{2\pi} > 0$$
   is uniquely attained by a real polynomial $q^{\mathrm{sup}}_{d, k, H}$, and the depth-$D$ optimal polynomials satisfy $q^*_{D, k} \to q^{\mathrm{sup}}_{d, k, H}$ coefficientwise as $D \to \infty$. In particular, $V_{D, k}(H) / V_{D, 0}(H) \to c^{\mathrm{sup}}_{d, k}(H) / c^{\mathrm{sup}}_{d, 0}(H) \in (0, 1]$ as $D \to \infty$: in contrast to the subcritical phase—where Theorem 1(2) gives $V_{D, k}(H) / V_{D, 0}(H) \sim (\gamma_{k, m}/\gamma_{0, m})(C/D)^k$ and $V_{D, k}(H) / V_{D, 0}(1) = \Theta(D^{-(k + m)})$ with $m$ the multiplicity of the subcritical $A$ as a root of $H$—extra depths achieve no asymptotic polynomial variance reduction, while the dimensional prefactor jumps from $D^{-d/2}$ to $D^{-(d - 1)/2}$.

---

## Theorem 3 (Exact Closed-Form Law and Finite-Degree Saturation at $k = d - 1$ for Pure-Atom Splits $\nu = \delta_a$)

Let $\nu = \delta_a$ for any fixed $a \in (0, 1)$ (including deterministic midpoint splits $a = 1/2$). Then for every integer $d \ge 1$:

1. **Exact asymptotic variance law.** The Hilbert–Schmidt inner product $\langle T_{D_1}, T_{D_2} \rangle_{\mathrm{HS}}$ is independent of $a \in (0, 1)$, and for every real polynomial $P \in \mathbb{R}[z]$,
   $$\lim_{D \to \infty} \frac{\|P(S) T_D\|_{\mathrm{HS}}^2}{2^D D^{-(d - 1)/2}} = \frac{d^{d/2}}{(4\pi)^{(d - 1)/2}} \int_{-\pi}^{\pi} \frac{\left|P\!\left(\sqrt{2}\,e^{i\theta}\right)\right|^2}{(3 - 2\sqrt{2}\cos\theta)^d}\,\frac{d\theta}{2\pi}.$$

2. **Exact plain-forest asymptotic constant.** Taking $P \equiv 1$, as integer $D \to \infty$,
   $$\|T_D\|_{\mathrm{HS}}^2 \sim \frac{d^{d/2}\, P_{d - 1}(3)}{(4\pi D)^{(d - 1)/2}}\, 2^D,$$
   where $P_n$ is the $n$-th Legendre polynomial ($P_0(3) = 1$, $P_1(3) = 3$, $P_2(3) = 13$, $P_3(3) = 63$, $\dots$).

3. **Exact finite-degree saturation for $H \equiv 1$.** For every integer $k \ge 0$, as integer $D \to \infty$,
   $$V_{D, k}(1) \sim \frac{d^{d/2}\, c^{\mathrm{atom}}_{d, k}}{(4\pi D)^{(d - 1)/2}}\, 2^D, \qquad c^{\mathrm{atom}}_{d, k} := \min_{\substack{q \in \mathbb{R}[z],\; \deg q \le k \\ q(1) = 1}} \int_{-\pi}^{\pi} \frac{\left|q\!\left(\sqrt{2}\,e^{i\theta}\right)\right|^2}{(3 - 2\sqrt{2}\cos\theta)^d}\,\frac{d\theta}{2\pi},$$
   with $c^{\mathrm{atom}}_{d, 0} = P_{d - 1}(3)$ and, for every integer $k \ge d - 1$,
   $$c^{\mathrm{atom}}_{d, k} = 2^{d - 1},$$
   uniquely attained in the limit by the fixed degree-$(d - 1)$ polynomial $q^*(z) = (2 - z)^{d - 1}$. In particular, for $d = 1$ one has $P_0(3) = 2^0 = 1$ with $q^*(z) = 1$ (no extra depths reduce the asymptotic constant), whereas for every $d \ge 2$ mixing $d - 1$ extra depths strictly lowers the asymptotic variance constant from $P_{d - 1}(3)$ to $2^{d - 1}$, and for all $d \ge 1$ mixing any further depths $k \ge d$ gives zero additional asymptotic variance reduction.
