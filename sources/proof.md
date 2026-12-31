# Complete Proof of Theorems 1–3

Notation matches `target.md`. Throughout, complex $L^2$ spaces carry the inner product $\langle f, g \rangle := \int \overline{f}\,g$ (conjugate-linear in the first slot, linear in the second), and $\|\cdot\|$ denotes the operator norm on $L^2(0, 1)$ or $L^2([0, 1]^d)$ unless indicated otherwise. All arguments are completely self-contained.

The proof is organized into seven sections:
1. Elementary properties of $(A, \mu, v, \Sigma, C)$, the stationary law $\mu_*$, and the log-gap / Fourier reformulation;
2. Operator properties of $U_t[m]$ and proof of Theorem 1(1) (exact $L^2$ spectral radius identity and universal exponential upper bound);
3. Uniform spectral gap in the phase $f \neq 0$, $r_s < A$ (existence of $\rho \in L^2(0, 1)$, peripheral spectrum, and $d$-dimensional tensor decomposition);
4. Proof of Theorem 1(2) (Generalized Hermite law for arbitrary vanishing multiplicity $m \ge 0$, exact scaling limit of $q^*_{D, k}$, and universal depth-independent penalty);
5. Proof of Theorem 1(3) (three-interval $L^2$ bound for symmetric two-atom laws and explicit witness above $\sqrt{2}\,\nu_s((0,1)) = A$);
6. Proof of Theorem 2 (supercritical exponential scattering, Wiener-algebra Wold profile, $d$-dimensional Laplace limit, and collapse of depth-mixing variance reduction);
7. Proof of Theorem 3 (exact closed-form law, Legendre constant $P_{d-1}(3)$, and finite-degree saturation at $k = d - 1$ for pure-atom splits).

---

## 1. Preliminaries and Log-Gap Fourier Reformulation

### Lemma 1.1 (Moments, covariance, and unique stationary law)
For every Borel probability measure $\nu$ on $(0, 1)$ and every integer $d \ge 1$:
1. $A = \int_{(0,1)}(\sqrt{v} + \sqrt{1-v})\,\nu(dv) \in (1, \sqrt{2}]$.
2. For every integer $r \ge 1$, $\mathbb{E}_*[(-\log L)^r] < \infty$, so $\phi_1(t) := \mathbb{E}_*[L^{i t}] = \mathbb{E}_*[e^{-i t(-\log L)}]$ is in $C^\infty(\mathbb{R})$ and $\phi(\xi) := \frac{1}{d}\sum_{j=1}^d \phi_1(\xi_j) = \mathbb{E}_*[e^{-i \xi \cdot (-\log L) e_J}]$ is in $C^\infty(\mathbb{R}^d)$.
3. $\mu = \mathbb{E}_*[-\log L] \in (0, \infty)$. Moreover, $v = \mathrm{Var}_*(-\log L) = 0$ if and only if $\nu = \delta_{1/2}$.
4. Writing $Y := (-\log L) e_J$ and $m_0 := \mathbb{E}_*[Y] = \frac{\mu}{d}\mathbf{1}$ (where $\mathbf{1} = (1, \dots, 1)^T \in \mathbb{R}^d$), we have
   $$\Sigma = \mathrm{Cov}_*(Y) = \frac{v + \mu^2}{d} I_d - \frac{\mu^2}{d^2}\mathbf{1}\mathbf{1}^T.$$
   The vector $\mathbf{1}$ satisfies $\Sigma \mathbf{1} = \frac{v}{d}\mathbf{1}$, and on the $(d - 1)$-dimensional orthogonal complement $\mathbf{1}^\perp$ (which is nontrivial for $d \ge 2$) $\Sigma$ acts as scalar multiplication by $\frac{v + \mu^2}{d}$. Consequently, whenever $\nu \neq \delta_{1/2}$, $\Sigma$ is strictly positive definite with
   $$\det\Sigma = \frac{v}{d}\left(\frac{v + \mu^2}{d}\right)^{d - 1} > 0, \qquad \Sigma^{-1} m_0 = \frac{\mu}{v}\mathbf{1}, \qquad m_0^T \Sigma^{-1} m_0 = \frac{\mu^2}{v},$$
   and $C = \frac{A^2 \mu^2}{2 v (A - 1)^2} \in (0, \infty)$.
5. The affine distributional fixed-point equation $X \stackrel{d}{=} B + L X'$ admits a unique Borel probability measure $\mu_*$ on $[0, 1]$.

**Proof.**
1. For every $v \in (0, 1)$, $(\sqrt{v} + \sqrt{1 - v})^2 = 1 + 2\sqrt{v(1 - v)} \in (1, 2]$, so $1 < \sqrt{v} + \sqrt{1 - v} \le \sqrt{2}$, and integrating against $\nu$ yields $A \in (1, \sqrt{2}]$.
2. For each $r \ge 1$, the continuous function $v \mapsto \sqrt{v}(-\log v)^r$ on $(0, 1)$ extends continuously to $0$ at both endpoints, hence is bounded by $M_r := (2r/e)^r < \infty$. Thus $\mathbb{E}_*[(-\log L)^r] \le 2 M_r / A < \infty$. Dominated convergence gives $\phi_1 \in C^\infty(\mathbb{R})$ and $\phi \in C^\infty(\mathbb{R}^d)$.
3. Since $L \in (0, 1)$ $\mathbb{P}_*$-almost surely, $-\log L > 0$ almost surely, so $\mu > 0$. If $v = 0$, then $L$ is $\mathbb{P}_*$-a.s. equal to a constant $c \in (0, 1)$. Because both $\sqrt{v} > 0$ and $\sqrt{1 - v} > 0$ everywhere on $(0, 1)$, $\mathbb{P}_*(L = c) = 1$ requires both $v = c$ and $1 - v = c$ for $\nu$-a.e. $v$, forcing $c = 1/2$ and $\nu = \delta_{1/2}$. Conversely, $\nu = \delta_{1/2}$ gives $L \equiv 1/2$ and $v = 0$.
4. Since $J$ is uniform on $\{1, \dots, d\}$ independent of $L$, $\mathbb{E}_*[Y] = \frac{\mu}{d}\mathbf{1}$ and $\mathbb{E}_*[Y Y^T] = \frac{\mathbb{E}_*[(-\log L)^2]}{d} I_d = \frac{v + \mu^2}{d} I_d$, yielding the stated formula for $\Sigma$. Applying $\Sigma$ to $\mathbf{1}$ gives $\left(\frac{v + \mu^2}{d} - \frac{\mu^2}{d}\right)\mathbf{1} = \frac{v}{d}\mathbf{1}$, and applying $\Sigma$ to any $w \in \mathbf{1}^\perp$ gives $\frac{v + \mu^2}{d} w$. For $\nu \neq \delta_{1/2}$, $v > 0$, so $\Sigma \succ 0$, $\det\Sigma = \frac{v}{d}\left(\frac{v + \mu^2}{d}\right)^{d-1} > 0$, $\Sigma^{-1} m_0 = \frac{\mu}{d}\cdot\frac{d}{v}\mathbf{1} = \frac{\mu}{v}\mathbf{1}$, and $m_0^T \Sigma^{-1} m_0 = \frac{\mu^2}{v}$.
5. Let $(B_j, L_j)_{j \ge 1}$ be i.i.d. copies of $(B, L) \sim \mathbb{P}_*$, and put $\psi_j(u) := B_j + L_j u$. Since $0 < L_j < 1$ a.s., $\lambda := \mathbb{E}_*[L] \in (0, 1)$. For any $1 \le m \le n$ and $x \in [0, 1]$, since $\psi_{m+1}\circ\cdots\circ\psi_n(x) \in [0, 1]$,
   $$|\psi_1\circ\cdots\circ\psi_n(x) - \psi_1\circ\cdots\circ\psi_m(0)| \le L_1 \cdots L_m.$$
   Since $\mathbb{E}[L_1\cdots L_m] = \lambda^m \to 0$, the random variable $X_\infty := \lim_{n \to \infty} \psi_1\circ\cdots\circ\psi_n(0)$ exists a.s. in $[0, 1]$ and satisfies $X_\infty \stackrel{d}{=} B + L X_\infty'$. Conversely, if $\mu_1, \mu_2$ are stationary laws on $[0, 1]$, then for every $1$-Lipschitz $\varphi : [0, 1] \to \mathbb{R}$ and every $n \ge 1$, $|\int \varphi\,d\mu_1 - \int \varphi\,d\mu_2| \le \lambda^n \to 0$, so $\mu_1 = \mu_2$. $\square$

---

### Lemma 1.2 (Log-gap isometry and Fourier representation)
For each integer $D \ge 0$, using open leaf interiors $\mathrm{int}(L)$ (which discard all split boundaries; since leaf boundaries have Lebesgue measure zero, any boundary-assignment convention defines the same $L^2([0,1]^d \times [0,1]^d)$ kernel class and the same operator $T_D$), the kernel representative $K_D(x, y) := \mathbb{E}\!\left[\sum_{L \in \mathrm{leaves}(\mathcal{T}_D)} |L|^{-1}\mathbf{1}_{\mathrm{int}(L)}(x)\mathbf{1}_{\mathrm{int}(L)}(y)\right]$ of $T_D$ is symmetric under exchanging $x_j$ and $y_j$ in any coordinate $j$, and $\|T_D\|_{\mathrm{HS}}^2 = \|K_D\|_{L^2([0,1]^d \times [0,1]^d)}^2 \le 2^D$. Define $g_D : \Omega^d \to [0, \infty)$ by
$$g_D(x, s) := 2^{d/2}\left(\prod_{j=1}^d e^{-s_j/2}\mathbf{1}_{s_j > 0,\; 0 < x_j < 1 - e^{-s_j}}\right) K_D(x,\, x + e^{-s}),$$
extended by $0$ outside $\{s_j > 0,\; 0 < x_j < 1 - e^{-s_j}\;\forall j\}$. Define $\bar{U} := \frac{1}{d}\sum_{j=1}^d U^{[j]}$ on $L^2(\Omega^d)$ (where $U^{[j]}$ acts as $U$ in $(x_j, s_j)$) and, for $\xi = (\xi_1, \dots, \xi_d) \in \mathbb{R}^d$, define $\bar{U}_\xi := \frac{1}{d}\sum_{j=1}^d U_{\xi_j}^{[j]}[\nu]$ on $L^2([0, 1]^d)$ (where $U_{\xi_j}^{[j]}[\nu]$ acts as $U_{\xi_j}[\nu]$ in $x_j$). Then:
1. For all integers $D \ge 0$, $g_D = \bar{U}^D g_0^{\otimes d}$ in $L^2(\Omega^d)$ and $g_D \in L^1(\Omega^d) \cap L^2(\Omega^d)$ with $\|g_D\|_{L^1(\Omega^d)} = A^D (4\sqrt{2}/3)^d$.
2. For every $D \ge 0$ and every $\xi \in \mathbb{R}^d$, the partial Fourier transform $\widehat{g}_D(x, \xi) := \int_{\mathbb{R}^d} e^{-i \xi \cdot s} g_D(x, s)\,ds$ satisfies
   $$\widehat{g}_D(\cdot, \xi) = \bar{U}_\xi^D \widehat{g}_0^{\otimes}(\cdot, \xi) \quad \text{in } L^2([0, 1]^d),$$
   where $\widehat{g}_0^{\otimes}(x, \xi) = \prod_{j=1}^d \widehat{g}_0(x_j, \xi_j)$ with
   $$\widehat{g}_0(u, t) := \frac{\sqrt{2}\,(1 - u)^{1/2 + i t}}{1/2 + i t}, \qquad c_0(\xi) := \int_{[0, 1]^d} \widehat{g}_0^{\otimes}(x, \xi)\,dx = \prod_{j=1}^d \frac{\sqrt{2}}{(1/2 + i \xi_j)(3/2 + i \xi_j)},$$
   and $c_0(0) = (4\sqrt{2}/3)^d$, so $|c_0(0)|^2 = (32/9)^d$.
3. For every integer $D \ge 0$ and all real polynomials $P_1, P_2 \in \mathbb{R}[z]$,
   $$\langle P_1(S) T_D,\, P_2(S) T_D \rangle_{\mathrm{HS}} = \langle P_1(\bar{U}) \bar{U}^D g_0^{\otimes d},\, P_2(\bar{U}) \bar{U}^D g_0^{\otimes d} \rangle_{L^2(\Omega^d)} = \frac{1}{(2\pi)^d}\int_{\mathbb{R}^d} \left\langle P_1(\bar{U}_\xi) \bar{U}_\xi^D \widehat{g}_0^{\otimes}(\cdot, \xi),\, P_2(\bar{U}_\xi) \bar{U}_\xi^D \widehat{g}_0^{\otimes}(\cdot, \xi) \right\rangle_{L^2([0, 1]^d)} d\xi.$$

**Proof.**
For each realization of $\mathcal{T}_D$, its leaf projection $\Pi_{\mathcal{T}_D}$ has kernel $K_{\mathcal{T}_D}$ with $\|K_{\mathcal{T}_D}\|_{L^2}^2 = \mathrm{tr}(\Pi_{\mathcal{T}_D}) = 2^D$, so $\|K_D\|_{L^2}^2 \le \mathbb{E}[\|K_{\mathcal{T}_D}\|_{L^2}^2] = 2^D$ by Jensen's inequality. Since membership of both $x$ and $y$ in an open axis-aligned box depends only on $(\min(x_j, y_j), \max(x_j, y_j))$ for each $j$, $K_D$ is symmetric under swapping $x_j$ and $y_j$ independently in each coordinate. Partitioning $\{x_j \neq y_j\;\forall j\}$ into $2^d$ orthants and substituting $y_j = x_j + e^{-s_j}$ ($dy_j = -e^{-s_j}\,ds_j$) on $\{0 < x_j < y_j < 1\;\forall j\}$ gives an $L^2$-isometry $K \mapsto g$, hence $\langle T_{D_1}, T_{D_2} \rangle_{\mathrm{HS}} = \langle g_{D_1}, g_{D_2} \rangle_{L^2(\Omega^d)}$.

At $D = 0$, $K_0 = 1$ on $(0, 1)^d \times (0, 1)^d$, so $g_0^{\otimes d}(x, s) = \prod_{j=1}^d (\sqrt{2}\,e^{-s_j/2}\mathbf{1}_{s_j > 0,\; 0 < x_j < 1 - e^{-s_j}})$. Direct integration gives
$$\widehat{g}_0(u, t) = \sqrt{2}\int_{-\log(1 - u)}^\infty e^{-(1/2 + i t) s}\,ds = \frac{\sqrt{2}\,(1 - u)^{1/2 + i t}}{1/2 + i t}, \qquad \int_0^1 \widehat{g}_0(u, t)\,du = \frac{\sqrt{2}}{(1/2 + i t)(3/2 + i t)},$$
and $\|g_0\|_{L^1(\Omega)} = \int_0^1 \widehat{g}_0(u, 0)\,du = 4\sqrt{2}/3$.

Conditioning on the root split $(J, V)$ yields, for every $(x, y)$ with $0 < x_j < y_j < 1$ ($\forall j$) under the open-leaf representative $K_D$ (and hence for Lebesgue-almost every ordered pair $(x, y)$ under any boundary-assignment convention),
$$K_{D + 1}(x, y) = \frac{1}{d}\sum_{j=1}^d \int_{(0, 1)} \left[ \frac{\mathbf{1}_{y_j < v}}{v} K_D(x^{(j \leftarrow x_j/v)},\, y^{(j \leftarrow y_j/v)}) + \frac{\mathbf{1}_{x_j > v}}{1 - v} K_D\!\left(x^{(j \leftarrow \frac{x_j - v}{1 - v})},\, y^{(j \leftarrow \frac{y_j - v}{1 - v})}\right) \right] \nu(dv).$$
Indeed, with open leaf interiors, whenever $x_j \le v \le y_j$ (including boundary ties $x_j = v$ or $y_j = v$ at atoms of $\nu$) no leaf interior of either child subtree can contain both $x$ and $y$, whereas $y_j < v$ (resp. $x_j > v$) places both points inside the open left (resp. right) child box, whose rescaling onto $(0, 1)^d$ preserves open leaf interiors and scales leaf volumes by $v$ (resp. $1 - v$). Setting $y_j = x_j + e^{-s_j}$ and multiplying by $2^{d/2}\prod_j e^{-s_j/2}$, we observe that $e^{-s_j/2}/v = v^{-1/2} e^{-(s_j + \log v)/2}$ and $0 < x_j/v < 1 - e^{-(s_j + \log v)}$ holds iff $0 < x_j < x_j + e^{-s_j} < v$ (and similarly for the right branch). Hence $g_{D+1} = \bar{U} g_D = \bar{U}^{D+1} g_0^{\otimes d}$. Integrating over $\Omega^d$ via Tonelli's theorem and substituting $(x_j', s_j') = (x_j/v, s_j + \log v)$ (Jacobian $v$) and $((x_j - v)/(1 - v), s_j + \log(1 - v))$ (Jacobian $1 - v$) yields $\|g_{D+1}\|_{L^1} = A \|g_D\|_{L^1} = A^{D+1}(4\sqrt{2}/3)^d$.

Because $g_D \in L^1(\Omega^d)$ is nonnegative, Fubini's theorem applies to $\int_{\mathbb{R}^d} e^{-i\xi \cdot s} g_{D+1}(x, s)\,ds$; shifting $s_j' = s_j + \log v$ produces $e^{i\xi_j \log v} = v^{i\xi_j}$ (and similarly $(1 - v)^{i\xi_j}$), giving $\widehat{g}_{D+1}(\cdot, \xi) = \bar{U}_\xi \widehat{g}_D(\cdot, \xi)$ and hence $\widehat{g}_D(\cdot, \xi) = \bar{U}_\xi^D \widehat{g}_0^{\otimes}(\cdot, \xi)$ by induction. By linearity and Plancherel's theorem in $s \in \mathbb{R}^d$, identity (3) follows. $\square$

---

## 2. Operator Bounds and Proof of Theorem 1(1)

For any $v \in (0, 1)$ and $t \in \mathbb{R}$, define the left and right branch operators on $L^2(0, 1)$:
$$(B_{L, v, t} h)(x) := v^{-1/2 + i t} h\!\left(\frac{x}{v}\right)\mathbf{1}_{x < v}, \qquad (B_{R, v, t} h)(x) := (1 - v)^{-1/2 + i t} h\!\left(\frac{x - v}{1 - v}\right)\mathbf{1}_{x > v}.$$
For any finite positive Borel measure $m$ on $(0, 1)$, define
$$U_t^L[m] := \int_{(0, 1)} B_{L, v, t}\,m(dv), \qquad U_t^R[m] := \int_{(0, 1)} B_{R, v, t}\,m(dv), \qquad U_t[m] := U_t^L[m] + U_t^R[m].$$

### Lemma 2.1 (Basic properties of $U_t[m]$ for finite positive measures $m$)
Let $m$ be any finite positive Borel measure on $(0, 1)$. Then:
1. For every $v \in (0, 1)$ and $t \in \mathbb{R}$, $B_{L, v, t}$ and $B_{R, v, t}$ are isometries on $L^2(0, 1)$ with orthogonal ranges, so $\|(B_{L, v, t} + B_{R, v, t}) h\|_2 = \sqrt{2}\|h\|_2$. Consequently,
   $$\|U_t^L[m]\| \le m((0, 1)), \qquad \|U_t^R[m]\| \le m((0, 1)), \qquad \|U_t[m]\| \le \sqrt{2}\, m((0, 1)).$$
2. The map $t \mapsto U_t[m]$ is norm-continuous from $\mathbb{R}$ to $\mathcal{B}(L^2(0, 1))$.
3. For every $h \in L^2(0, 1)$ and every $n \ge 0$, $|(U_t[m]^n h)(x)| \le (U_0[m]^n |h|)(x)$ for a.e. $x \in (0, 1)$; hence $\|U_t[m]^n\| \le \|U_0[m]^n\|$ and $r_{L^2}(U_t[m]) \le r_{L^2}(U_0[m])$.
4. For the probability measure $\nu$, every $h \in L^2(0, 1)$, every $\varphi \in L^\infty(0, 1)$, and every $t \in \mathbb{R}$:
   $$\int_0^1 \varphi(x) (U_t[\nu] h)(x)\,dx = A\,\mathbb{E}_*\!\left[L^{i t}\int_0^1 \varphi(B + L u) h(u)\,du\right].$$
   In particular, $\int_0^1 U_t[\nu] h = A\phi_1(t)\int_0^1 h$, so $U_t[\nu]^* \mathbf{1} = A\overline{\phi_1(t)}\,\mathbf{1}$, and for every $n \ge 1$,
   $$\int_0^1 \varphi(x) (U_t[\nu]^n h)(x)\,dx = A^n\int_0^1 h(u)\,\mathbb{E}_*\!\left[\varphi(\psi_1\circ\cdots\circ\psi_n(u))(L_1\cdots L_n)^{i t}\right] du.$$
5. The defining branch integral extends $U_0[\nu]$ to a bounded linear operator on $L^1(0, 1)$ with $\|U_0[\nu] h\|_1 \le A\|h\|_1$. A nonnegative function $h \in L^1(0, 1)$ with $\int_0^1 h = 1$ satisfies $U_0[\nu] h = A h$ a.e. if and only if $h$ is the Lebesgue density of the stationary law $\mu_*$.

**Proof.**
1. Direct change of variables gives $\|B_{L, v, t} h\|_2 = \|B_{R, v, t} h\|_2 = \|h\|_2$, and their supports $(0, v)$ and $(v, 1)$ are disjoint. Minkowski's integral inequality (Bochner integration, valid since $v \mapsto B_{a, v, t} h$ is strongly continuous on $(0, 1)$ by density of $C_c(0, 1)$) gives the three norm bounds.
2. For any $t, t' \in \mathbb{R}$ and any $h \in L^2(0, 1)$ with $\|h\|_2 \le 1$,
   $$\|(U_t[m] - U_{t'}[m]) h\|_2 \le \int_{(0, 1)} \left(|v^{i t} - v^{i t'}| + |(1 - v)^{i t} - (1 - v)^{i t'}|\right) m(dv).$$
   Taking the supremum over $\|h\|_2 \le 1$, the integrand is bounded by $4$ against the finite measure $m$ and tends to $0$ pointwise as $t' \to t$, so dominated convergence gives $\|U_t[m] - U_{t'}[m]\| \to 0$.
3. Pointwise triangle inequality gives $|U_t[m] h| \le U_0[m] |h|$ a.e. Since $U_0[m]$ preserves nonnegativity, induction yields $|U_t[m]^n h| \le U_0[m]^n |h|$ a.e., hence $\|U_t[m]^n h\|_2 \le \|U_0[m]^n |h|\|_2 \le \|U_0[m]^n\|\,\|h\|_2$. Taking $n$-th roots and letting $n \to \infty$ gives $r_{L^2}(U_t[m]) \le r_{L^2}(U_0[m])$.
4. Changing variables $x = v u$ in the left term and $x = v + (1 - v) u$ in the right term yields the $n = 1$ identity; induction gives the $n$-step identity. Taking $\varphi \equiv 1$ gives $\langle \mathbf{1}, U_t[\nu] h \rangle = A\phi_1(t)\langle \mathbf{1}, h \rangle$, hence $U_t[\nu]^* \mathbf{1} = A\overline{\phi_1(t)}\,\mathbf{1}$.
5. For any Borel measurable $h \in L^1(0, 1)$, Tonelli's theorem and the substitutions $x = v u$ and $x = v + (1 - v) u$ give
   $$\int_0^1 \int_{(0, 1)} \left(v^{-1/2}\left|h\!\left(\frac{x}{v}\right)\right|\mathbf{1}_{x < v} + (1 - v)^{-1/2}\left|h\!\left(\frac{x - v}{1 - v}\right)\right|\mathbf{1}_{x > v}\right)\nu(dv)\,dx = A\|h\|_{L^1(0, 1)} < \infty,$$
   so the branch integral converges absolutely for a.e. $x \in (0, 1)$ and extends $U_0[\nu]$ to a bounded linear operator on $L^1(0, 1)$ with $\|U_0[\nu] h\|_1 \le A\|h\|_1$. Approximating $h \in L^1(0, 1)$ in $L^1(0, 1)$ by the bounded truncations $h_M := h\mathbf{1}_{\{|h| \le M\}} \in L^2(0, 1)$ (so $\|U_0[\nu] h_M - U_0[\nu] h\|_1 \le A\|h_M - h\|_1 \to 0$) extends the identity in (4) at $t = 0$ to every $h \in L^1(0, 1)$ and $\varphi \in L^\infty(0, 1)$. Thus a nonnegative $h \in L^1(0, 1)$ with $\int_0^1 h = 1$ satisfies $U_0[\nu] h = A h$ a.e. iff $\int_0^1 \varphi h = \mathbb{E}_*[\int_0^1 \varphi(B + L u) h(u)\,du]$ for all $\varphi \in C([0, 1])$, iff $h\,dx$ solves the stationary equation $X \stackrel{d}{=} B + L X'$, iff $h\,dx = \mu_*$ by Lemma 1.1(5). $\square$

---

### Lemma 2.2 (Essential spectral radius bound for arbitrary $\nu = \nu_s + f\,dv$)
For every Borel probability measure $\nu = \nu_s + f\,dv$ on $(0, 1)$ and every $t \in \mathbb{R}$,
$$r_{\mathrm{ess}}(U_t[\nu]) \le \max(1,\, r_s).$$

**Proof.**
If $f = 0$, then $U_t[\nu] = U_t[\nu_s]$, so $r_{\mathrm{ess}}(U_t[\nu]) \le r_{L^2}(U_t[\nu_s]) \le r_{L^2}(U_0[\nu_s]) = r_s$ by Lemma 2.1(3). Assume henceforth $f \neq 0$, and fix any $r > \max(1, r_s)$. By Gelfand's formula and Lemma 2.1(3), there exists a constant $C_r \ge 1$ such that
$$\|U_t[\nu_s]^n\| \le \|U_0[\nu_s]^n\| \le C_r r^n \qquad \forall t \in \mathbb{R},\; \forall n \ge 0.$$

Fix an integer $p \ge 1$ and $\delta > 0$. Choose $M < \infty$ and $\kappa \in (0, 1/2)$ so that $f_1 := f \cdot \mathbf{1}_{\{f \le M\}} \mathbf{1}_{[\kappa, 1 - \kappa]}$ satisfies $\int_0^1 (f - f_1)\,dv \le \delta$. Put $W_t := U_t[\nu_s]$ and $F_t := U_t[f_1\,dv]$, with left and right parts $W_t^L, W_t^R, F_t^L, F_t^R$. By Lemma 2.1(1), $\|U_t[\nu] - (W_t + F_t)\| \le \sqrt{2}\,\delta$, and both $U_t[\nu]$ and $W_t + F_t$ have norm $\le \sqrt{2}$, so
$$\|U_t[\nu]^p - (W_t + F_t)^p\| \le p 2^{p/2} \delta \qquad \forall t \in \mathbb{R}. \tag{2.1}$$

**Step 1 (Hilbert–Schmidt cutoff for $F_t$).** For $h \in L^2(0, 1)$, substituting $u = x / v$ ($v = x/u$, $dv = (x/u^2)\,du$) gives
$$(F_t^L h)(x) = \int_x^1 f_1\!\left(\frac{x}{u}\right)\left(\frac{x}{u}\right)^{-1/2 + i t} \frac{x}{u^2}\,h(u)\,du.$$
For any $c \in (0, 1/2)$ and $u \in (c, 1)$, since $f_1 \le M$ vanishes off $[\kappa, 1 - \kappa]$, the kernel is bounded in modulus by $M \kappa^{-1/2} c^{-2}$ uniformly in $t$. Hence $F_t^L \mathbf{1}_{(c, 1)}$ is Hilbert–Schmidt (thus compact), and for any measurable $I \subset (c, 1)$, $\|F_t^L \mathbf{1}_I\|_{\mathrm{HS}} \le C_c |I|^{1/2}$ uniformly in $t$. By reflection $x \mapsto 1 - x$, $F_t^R \mathbf{1}_{(0, 1 - c)}$ is compact and $\|F_t^R \mathbf{1}_I\|_{\mathrm{HS}} \le C_c |I|^{1/2}$ for $I \subset (0, 1 - c)$.

**Step 2 (Corner isolation).** Write $(W_t + F_t)^p = W_t^p + \sum_{b=0}^{p-1} W_t^b F_t (W_t + F_t)^{p - 1 - b}$. By Step 1, for every $c \in (0, \kappa^2)$, $F_t = F_t^L \mathbf{1}_{(0, c)} + F_t^R \mathbf{1}_{(1 - c, 1)} + K_{t, c}$ with $K_{t, c}$ compact. Consider $\mathbf{1}_{(0, c)}(W_t + F_t)$ with $\sqrt{c} < \kappa$:
- Since $f_1$ vanishes on $(0, \kappa)$, $\mathbf{1}_{(0, c)} F_t^R = 0$, while $\|\mathbf{1}_{(0, c)} W_t^R\| \le \nu_s((0, c))$.
- In the left branch, if $v \ge \sqrt{c}$ and $x < c$, then $x / v < \sqrt{c}$. For $v < \sqrt{c}$, $F_t^L$ vanishes (as $\sqrt{c} < \kappa$), while the contribution of $v < \sqrt{c}$ to $W_t^L$ has norm $\le \nu_s((0, \sqrt{c}))$.
Therefore,
$$\mathbf{1}_{(0, c)}(W_t + F_t) = \mathbf{1}_{(0, c)}(W_t^L + F_t^L)\mathbf{1}_{(0, \sqrt{c})} + E_c, \qquad \|E_c\| \le \nu_s((0, c)) + \nu_s((0, \sqrt{c})).$$
Note that $\|W_t^L + F_t^L\| \le \nu_s((0, 1)) + \int f_1 \le 1$ by Lemma 2.1(1). Iterating this identity $a \le p - 1$ times with cutoffs $c, c^{1/2}, c^{1/4}, \dots, c^{2^{-a}}$ (choosing $c$ small enough that $c^{2^{-a}} < \kappa$) and using $\lim_{\eta \to 0^+} \nu_s((0, \eta)) = 0$ gives
$$\|\mathbf{1}_{(0, c)}(W_t + F_t)^a\| \le 1 + o_{c \to 0}(1) \qquad (0 \le a \le p - 1),$$
and symmetrically $\|\mathbf{1}_{(1 - c, 1)}(W_t + F_t)^a\| \le 1 + o_{c \to 0}(1)$.

Since $\|F_t^L\| \le 1$ and $\|F_t^R\| \le 1$, choosing $c > 0$ small enough yields a compact operator $\widetilde{K}$ such that
$$\|(W_t + F_t)^p - \widetilde{K}\| \le \|W_t^p\| + \sum_{b=0}^{p-1} \|W_t^b\|\cdot 2\left(1 + \frac{1}{2}\right) \le C_r r^p + 3 C_r p r^p = C_r(3p + 1) r^p.$$
Combining with (2.1) and letting $\delta \to 0$, the distance in $\mathcal{B}(L^2(0, 1))$ from $U_t[\nu]^p$ to the compact operators is at most $C_r(3p + 1) r^p$. Therefore
$$r_{\mathrm{ess}}(U_t[\nu]) \le \left(C_r(3p + 1)\right)^{1/p} r.$$
Letting $p \to \infty$ gives $r_{\mathrm{ess}}(U_t[\nu]) \le r$, and letting $r \downarrow \max(1, r_s)$ completes the proof. $\square$

---

### Proof of Theorem 1(1)
Let $\nu = \nu_s + f\,dv$ be any Borel probability measure on $(0, 1)$.
1. **Point-spectrum bound:** Suppose $U_t[\nu] h = \lambda h$ for some $t \in \mathbb{R}$, $\lambda \in \mathbb{C}$, and nonzero $h \in L^2(0, 1) \subset L^1(0, 1)$. By Lemma 2.1(3), $|\lambda||h| \le U_0[\nu] |h|$ a.e. Integrating over $(0, 1)$ and applying Lemma 2.1(4) at $t = 0$ gives $|\lambda|\|h\|_1 \le A\|h\|_1$. Since $h \neq 0$, $\|h\|_1 > 0$, forcing $|\lambda| \le A$.
2. **Upper bound on $r_{L^2}(U_t[\nu])$:** Every point $\lambda \in \sigma(U_t[\nu])$ with $|\lambda| > r_{\mathrm{ess}}(U_t[\nu])$ is an isolated eigenvalue of $U_t[\nu]$ (hence satisfies $|\lambda| \le A$ by step 1). By Lemma 2.2 and $A > 1$,
   $$r_{L^2}(U_t[\nu]) \le \max\big(A,\, r_{\mathrm{ess}}(U_t[\nu])\big) \le \max(A,\, r_s) \qquad \forall t \in \mathbb{R}.$$
3. **Lower bound on $r_{L^2}(U_0[\nu])$:** By Lemma 2.1(4), $U_0[\nu]^* \mathbf{1} = A\mathbf{1}$, so $A \in \sigma(U_0[\nu])$ and $r_{L^2}(U_0[\nu]) \ge A$. Moreover, since $0 \le U_0[\nu_s] h \le U_0[\nu] h$ for every $h \ge 0$ in $L^2(0, 1)$, induction gives $0 \le U_0[\nu_s]^n h \le U_0[\nu]^n h$ for all $h \ge 0$. For any $h \in L^2(0, 1)$, $\|U_0[\nu_s]^n h\|_2 \le \|U_0[\nu_s]^n |h|\|_2 \le \|U_0[\nu]^n |h|\|_2 \le \|U_0[\nu]^n\|\,\|h\|_2$, so $\|U_0[\nu_s]^n\| \le \|U_0[\nu]^n\|$ and thus $r_{L^2}(U_0[\nu]) \ge r_s$. Combining the upper and lower bounds yields $r_{L^2}(U_0[\nu]) = \max(A, r_s)$.
4. **Universal exponential upper bound for $\|T_D\|_{\mathrm{HS}}^2$:** Fix any $R > \max(A, r_s) = r_{L^2}(U_0[\nu])$. By Gelfand's formula and Lemma 2.1(3), there exists $C_R < \infty$ such that $\|U_t[\nu]^n\| \le \|U_0[\nu]^n\| \le C_R R^n$ for all $t \in \mathbb{R}$ and $n \ge 0$. In dimension $d \ge 1$, the operators $U_{\xi_1}^{[1]}[\nu], \dots, U_{\xi_d}^{[d]}[\nu]$ pairwise commute, so the multinomial expansion gives
   $$\|\bar{U}_\xi^D\|_{L^2([0, 1]^d) \to L^2([0, 1]^d)} \le \sum_{n_1 + \cdots + n_d = D} \frac{D!}{n_1!\cdots n_d!} d^{-D} \prod_{j=1}^d \|U_{\xi_j}[\nu]^{n_j}\| \le C_R^d R^D \qquad \forall \xi \in \mathbb{R}^d.$$
   Substituting into Lemma 1.2(3) with $P_1 = P_2 = 1$ and using $(2\pi)^{-d}\int_{\mathbb{R}^d} \|\widehat{g}_0^{\otimes}(\cdot, \xi)\|_2^2\,d\xi = \|T_0\|_{\mathrm{HS}}^2 = 1$ gives $\|T_D\|_{\mathrm{HS}}^2 \le C_R^{2d} R^{2D}$. Taking $D$-th roots, letting $D \to \infty$, and then $R \downarrow \max(A, r_s)$ proves $\limsup_{D \to \infty} (\|T_D\|_{\mathrm{HS}}^2)^{1/D} \le \max(A, r_s)^2$. $\square$

---

## 3. Uniform Spectral Gap in the Phase $f \neq 0$, $r_s < A$

Throughout Sections 3 and 4, assume $\int_0^1 f(v)\,dv > 0$ and $r_s < A$. In particular $\nu \neq \delta_{1/2}$ (since $\nu$ has a nonzero absolutely continuous part), so $v > 0$, $\det\Sigma > 0$, and $C \in (0, \infty)$ by Lemma 1.1. Write $U_t := U_t[\nu]$.

### Lemma 3.1 (High-frequency contraction)
Fix any $r \in (\max(1, r_s), A)$ and $C_r \ge 1$ such that $\|U_t[\nu_s]^n\| \le C_r r^n$ for all $t \in \mathbb{R}$ and $n \ge 0$. Then for every integer $p \ge 1$,
$$\limsup_{|t| \to \infty} \|U_t^p\| \le \left(C_r + 2 p^2 C_r^2\right) r^p.$$

**Proof.**
Let $\delta > 0$, $f_1 = f \cdot \mathbf{1}_{\{f \le M\}}\mathbf{1}_{[\kappa, 1 - \kappa]}$ with $\int (f - f_1) \le \delta$, $W_t = U_t[\nu_s]$, and $F_t = U_t[f_1\,dv]$ as in Lemma 2.2. Expand $(W_t + F_t)^p$ into words in $\{W_t^L, W_t^R, F_t^L, F_t^R\}$. Words with no $F$ letter sum to $W_t^p$. Group all words containing at least one $F$ letter by the positions $1 \le i \le j \le p$ of the first and last $F$ letter (reading right-to-left as operator products):
$$(W_t + F_t)^p = W_t^p + \sum_{1 \le i \le j \le p} W_t^{p - j} Z_{i, j}(t) W_t^{i - 1},$$
where $Z_{i, j}(t)$ is the sum of all words of length $j - i + 1$ beginning and ending with an $F$ letter. In $Z_{i, j}(t)$, the words whose sides are all $L$ sum to an operator of norm $\le 1$ (it is a sub-sum of $(W_t^L + F_t^L)^{j-i+1}$ with nonnegative weights, and $\|W_t^L + F_t^L\| \le 1$); similarly, the words whose sides are all $R$ sum to norm $\le 1$. Every remaining word in $Z_{i, j}(t)$ contains a contiguous block $F_t^a W_t^w F_t^b$ ($a, b \in \{L, R\}$, $w \in \{L, R\}^m$, $m \ge 0$) whose side sequence $(a, w, b)$ is not constant. We claim that for every such non-constant $(a, w, b)$,
$$\lim_{|t| \to \infty} \|F_t^a W_t^w F_t^b\| = 0. \tag{3.1}$$

To prove (3.1), interpret $W_t^w$ as a strong ($L^2(0, 1)$-valued) Bochner integral as in Lemma 2.1(1): for each $h \in L^2(0, 1)$, iterating the strongly continuous single-step integrals yields
$$W_t^w h = \int_{(0, 1)^m} B_{\vartheta, t} h\,\nu_s^{\otimes m}(d\vartheta)$$
in $L^2(0, 1)$, where for each cut tuple $\vartheta = (v_1, \dots, v_m) \in (0, 1)^m$ the composed branch is $B_{\vartheta, t} h(x) = \ell^{-1/2 + i t} h(\psi^{-1}(x))\mathbf{1}_{\mathrm{im}(\psi)}(x)$ with $\psi(y) = \beta + \ell y$ ($\beta \ge 0$, $\ell > 0$, $\beta + \ell \le 1$; for $m = 0$, $W_t^{\emptyset} = I$, corresponding to $\psi = \mathrm{id}$, $\ell = 1$). Since the bounded operators $F_t^a$ and $F_t^b$ commute with $L^2(0, 1)$-valued Bochner integration, for every $h \in L^2(0, 1)$ with $\|h\|_2 \le 1$,
$$\|F_t^a W_t^w F_t^b h\|_2 = \left\|\int_{(0, 1)^m} F_t^a B_{\vartheta, t} F_t^b h\,\nu_s^{\otimes m}(d\vartheta)\right\|_2 \le \int_{(0, 1)^m} \|F_t^a B_{\vartheta, t} F_t^b\|\,\nu_s^{\otimes m}(d\vartheta).$$
Taking the supremum over $\|h\|_2 \le 1$ gives $\|F_t^a W_t^w F_t^b\| \le \int_{(0, 1)^m} \|F_t^a B_{\vartheta, t} F_t^b\|\,\nu_s^{\otimes m}(d\vartheta)$. Because $\|F_t^a B_{\vartheta, t} F_t^b\| \le 1$ and $\vartheta \mapsto \|F_t^a B_{\vartheta, t} F_t^b\|$ is Borel measurable (as the supremum of the continuous functions $\vartheta \mapsto \|F_t^a B_{\vartheta, t} F_t^b h_n\|_2$ over a countable dense subset $\{h_n\}$ of the unit ball of $L^2(0, 1)$), by dominated convergence it suffices to show $\|F_t^a B_{\vartheta, t} F_t^b\| \to 0$ as $|t| \to \infty$ for each fixed $\vartheta$.

Drop $\vartheta$ from the subscript and write $B_t = B_{\vartheta, t}$. Define the multiplication operators $X_L(x) := x$ and $X_R(x) := 1 - x$. Because $X_L(v y) = v X_L(y)$ and $X_R(v + (1 - v) y) = (1 - v) X_R(y)$, direct inspection gives $F_t^a = X_a^{i t} F_0^a X_a^{-i t}$ for $a \in \{L, R\}$, and therefore
$$F_t^a B_t F_t^b = X_a^{i t}\, F_0^a\, M_t\, B_0\, F_0^b\, X_b^{-i t},$$
where $M_t$ is multiplication on $\mathrm{im}(\psi)$ by $e^{i t \omega(x)}$ with
$$\omega(\psi(y)) := \log\!\left(\frac{\ell X_b(y)}{X_a(\psi(y))}\right), \qquad y \in (0, 1).$$
Differentiating $y \mapsto \omega(\psi(y))$ on $(0, 1)$ shows that $\omega'$ is nowhere zero on $\mathrm{im}(\psi)$ in all four cases:
- If $a = b = L$, $\omega(\psi(y)) = \log\!\left(\frac{\ell y}{\beta + \ell y}\right)$ with $\beta > 0$ (since $(a, w, b)$ is not all $L$), so $\frac{d}{dy}\omega(\psi(y)) = \frac{\beta}{y(\beta + \ell y)} > 0$.
- If $a = b = R$, $\omega(\psi(y)) = \log\!\left(\frac{\ell(1 - y)}{1 - \beta - \ell y}\right)$ with $1 - \beta - \ell > 0$ (since $(a, w, b)$ is not all $R$), so $\frac{d}{dy}\omega(\psi(y)) = -\frac{1 - \beta - \ell}{(1 - y)(1 - \beta - \ell y)} < 0$.
- If $a = L, b = R$, $\omega(\psi(y)) = \log\!\left(\frac{\ell(1 - y)}{\beta + \ell y}\right)$ with $\beta + \ell > 0$, so $\frac{d}{dy}\omega(\psi(y)) = -\frac{\beta + \ell}{(1 - y)(\beta + \ell y)} < 0$.
- If $a = R, b = L$, $\omega(\psi(y)) = \log\!\left(\frac{\ell y}{1 - \beta - \ell y}\right)$ with $1 - \beta \ge \ell > 0$, so $\frac{d}{dy}\omega(\psi(y)) = \frac{1 - \beta}{y(1 - \beta - \ell y)} > 0$.

Since $\psi'(y) = \ell > 0$, $\omega$ is a $C^\infty$ diffeomorphism from the open interval $\mathrm{im}(\psi)$ onto an open interval $J := \omega(\mathrm{im}(\psi)) \subset \mathbb{R}$. Substituting $s = \omega(x)$ maps any $u \in L^1(\mathrm{im}(\psi))$ to $s \mapsto u(\omega^{-1}(s))|(\omega^{-1})'(s)| \in L^1(J)$, so the Riemann–Lebesgue lemma gives $\int_{\mathrm{im}(\psi)} e^{i t \omega(x)} u(x)\,dx = \int_J e^{i t s} u(\omega^{-1}(s))|(\omega^{-1})'(s)|\,ds \to 0$ as $|t| \to \infty$; hence $M_t \to 0$ in the weak operator topology on $L^2(0, 1)$. Approximating compact operators by finite-rank operators yields $\|K_1 M_t K_2\| \to 0$ as $|t| \to \infty$ for all compact $K_1, K_2$.

Now apply corner cutoffs $I_L(c) := (0, c)$, $I_R(c) := (1 - c, 1)$ for $c \in (0, 1/2)$. First, $F_0^b \mathbf{1}_{I_b(c)}$ has range supported in $I_b(c)$, so $B_0 F_0^b \mathbf{1}_{I_b(c)}$ is supported in the interval $I'$ of length $\ell c$ adjacent to $\psi(0) = \beta$ (if $b = L$) or $\psi(1) = \beta + \ell$ (if $b = R$). This endpoint is strictly separated from the corner of side $a$: for $a = L$ we need $\psi(0) > 0$ when $b = L$ (true as $w$ is not all $L$) and $\psi(1) > 0$ when $b = R$ (clear); for $a = R$ we need $\psi(1) < 1$ when $b = R$ (true as $w$ is not all $R$) and $\psi(0) < 1$ when $b = L$ (clear). Hence for small $c > 0$, $I'$ stays bounded away from the corner of side $a$, so Step 1 of Lemma 2.2 gives $\|F_0^a \mathbf{1}_{I'}\| \le C' |I'|^{1/2} \to 0$ as $c \to 0$, uniformly in $t$. The remainder $K_2 := F_0^b(I - \mathbf{1}_{I_b(c)})$ is compact (Step 1 of Lemma 2.2). Second, since $B_0 K_2$ is compact and $\|\mathbf{1}_{I_a(c')} v\|_2 \to 0$ as $c' \to 0$ for each $v$, compactness of the unit-ball image gives $\|F_0^a \mathbf{1}_{I_a(c')} M_t B_0 K_2\| \le \|\mathbf{1}_{I_a(c')} B_0 K_2\| \to 0$ as $c' \to 0$, uniformly in $t$. Finally, with $K_1 := F_0^a(I - \mathbf{1}_{I_a(c')})$ compact, $\|K_1 M_t B_0 K_2\| \to 0$ as $|t| \to \infty$. Choosing $c$, then $c'$, then $|t|$ large proves (3.1).

Since $Z_{i, j}(t)$ consists of the all-$L$ sum (norm $\le 1$), the all-$R$ sum (norm $\le 1$), and finitely many words containing a non-constant block (each tending to $0$ in norm by (3.1)), we have $\limsup_{|t| \to \infty} \|Z_{i, j}(t)\| \le 2$ for each of the $\binom{p+1}{2} \le p^2$ pairs $(i, j)$. Therefore
$$\limsup_{|t| \to \infty} \|(W_t + F_t)^p\| \le C_r r^p + \sum_{1 \le i \le j \le p} C_r r^{p - j} \cdot 2 \cdot C_r r^{i - 1} \le \left(C_r + 2 p^2 C_r^2\right) r^p.$$
Using (2.1) and letting $\delta \to 0$ proves the lemma. $\square$

---

### Proposition 3.2 (Existence of $\rho \in L^2(0, 1)$ and peripheral spectrum of $U_t$)
Assume $\int_0^1 f > 0$ and $r_s < A$. Then:
1. If $t \in \mathbb{R}$, $\lambda \in \mathbb{C}$ with $|\lambda| \ge A$, and $h \in L^2(0, 1) \setminus \{0\}$ satisfy $U_t h = \lambda h$, then $t = 0$, $\lambda = A$, and $h = (\int_0^1 h)\rho$, where $\rho \in L^2(0, 1)$ is the Lebesgue density of $\mu_*$.
2. The density $\rho \in L^2(0, 1)$ of $\mu_*$ exists (with $1 \le \|\rho\|_2^2 < \infty$), $\sigma(U_0) \cap \{|z| \ge A\} = \{A\}$, and $A$ is an algebraically simple isolated eigenvalue of $U_0$ with eigenspace $\mathbb{C}\rho$.
3. For every $t \neq 0$, $r_{L^2}(U_t) < A$.

**Proof.**
1. Suppose $U_t h = \lambda h$ with $|\lambda| \ge A$ and $h \in L^2(0, 1) \setminus \{0\}$. By Theorem 1(1)'s point-spectrum bound, $|\lambda| \le A$, so $|\lambda| = A$; write $\lambda = A e^{i\alpha}$ ($\alpha \in \mathbb{R}$). Since $A|h| = |U_t h| \le U_0 |h|$ a.e. and $\int_0^1 U_0 |h| = A \int_0^1 |h|$, we have $U_0 |h| = A|h|$ a.e. By Lemma 2.1(5), $|h| / \|h\|_1$ is the Lebesgue density $\rho$ of $\mu_*$, so $\rho \in L^2(0, 1)$.

   Let $\Theta(x) := h(x) / |h(x)|$ where $h(x) \neq 0$. Equality $|U_t h(x)| = (U_0 |h|)(x)$ a.e. implies that at a.e. $x$ with $h(x) \neq 0$, the integrand in $(U_t h)(x)$ has constant phase $e^{i\alpha} \Theta(x)$ almost everywhere with respect to $\nu$. Restricting to the absolutely continuous part $f\,dv$ (with $E := \{v \in (0, 1) : f(v) > 0\}$ having positive Lebesgue measure) and changing variables $x = \psi_{a, v}(y)$ ($a \in \{L, R\}$) yields: for a.e. $y$ with $h(y) \neq 0$ and a.e. $v \in E$, we have $h(\psi_{a, v}(y)) \neq 0$ and
   $$\Theta(\psi_{a, v}(y)) = e^{-i\alpha} \ell_{a, v}^{i t} \Theta(y),$$
   where $\ell_{L, v} = v$ and $\ell_{R, v} = 1 - v$. Applying this first with $a = L, v = v_1$ and then at $v_1 y$ with $a = R, v = v_2$ gives: for a.e. $y$ with $h(y) \neq 0$ and a.e. $(v_1, v_2) \in E^2$,
   $$\Theta(x') = e^{-2 i \alpha} \ell^{i t} \Theta(y), \qquad \ell := (1 - v_2) v_1, \quad x' := v_2 + (1 - v_2) v_1 y = v_2 + \ell y.$$
   Fix such a $y \in (0, 1)$. The smooth map $\Phi(v_1, v_2) = (\ell, x')$ is a $C^\infty$ diffeomorphism of $(0, 1)^2$ onto an open subset of $(0, 1)^2$ with inverse $v_2 = x' - \ell y$, $v_1 = \ell / (1 - x' + \ell y)$ and absolute Jacobian determinant $|\det D\Phi(v_1, v_2)| = 1 - v_2 > 0$. Hence $\Phi(E^2)$ has positive two-dimensional Lebesgue measure, and on $\Phi(E^2)$ we have $\ell^{i t} = e^{2 i \alpha} \Theta(y)^{-1} \Theta(x')$ a.e. By Fubini's theorem, there exists $x'$ for which $\ell^{i t}$ is constant on a set of $\ell \in (0, 1)$ of positive one-dimensional Lebesgue measure, which forces $t = 0$.

   At $t = 0$, $A^{-n} U_0^n h = e^{i n \alpha} h$ for all $n \ge 1$. For any $\varphi \in C([0, 1])$, Lemma 2.1(4) and Lemma 1.1(5) give $\int_0^1 \varphi (A^{-n} U_0^n h) \to (\int_0^1 h) \int_0^1 \varphi\,d\mu_*$ as $n \to \infty$. If $\int_0^1 h = 0$, then $e^{i n \alpha} \int_0^1 \varphi h \to 0$, so $\int_0^1 \varphi h = 0$ for all $\varphi \in C([0, 1])$, contradicting $h \neq 0$. Thus $\int_0^1 h \neq 0$, Lemma 2.1(4) forces $\lambda = A$ (i.e., $e^{i\alpha} = 1$), and $\int_0^1 \varphi h = (\int_0^1 h)\int_0^1 \varphi\,\rho$ for all $\varphi \in C([0, 1])$, so $h = (\int_0^1 h)\rho$.

2. By Theorem 1(1), $r_{L^2}(U_0) = A > \max(1, r_s) \ge r_{\mathrm{ess}}(U_0)$. Since the spectral radius is attained on $\sigma(U_0)$ and every spectral point of modulus $> r_{\mathrm{ess}}(U_0)$ is an isolated eigenvalue of finite algebraic multiplicity, $U_0$ has an eigenvalue of modulus $A$. By part (1), this eigenvalue is $A$, $\rho \in L^2(0, 1)$ exists (with $\|\rho\|_2 \ge \|\rho\|_1 = 1$ by Cauchy–Schwarz), and the geometric eigenspace is $\mathbb{C}\rho$. It is algebraically simple because $(U_0 - A) g = \rho$ integrates to $0 = \int_0^1 \rho = 1$ by Lemma 2.1(4), a contradiction.
3. For $t \neq 0$, $r_{\mathrm{ess}}(U_t) \le \max(1, r_s) < A$ by Lemma 2.2, and by part (1) $U_t$ has no eigenvalues of modulus $\ge A$, hence $r_{L^2}(U_t) < A$. $\square$

---

### Proposition 3.3 (Uniform $1$-dimensional and $d$-dimensional spectral gap)
Assume $\int_0^1 f > 0$ and $r_s < A$. Then there exist constants $t_0 > 0$, $\theta \in (0, A)$, $M_* > 0$, $B > 0$, and a norm-continuous map $t \mapsto \rho_t \in L^2(0, 1)$ on $[-t_0, t_0]$ with $\rho_0 = \rho$ and $\int_0^1 \rho_t = 1$ such that:
1. For all $|t| \le t_0$, the rank-one projection $\Pi_t h := \left(\int_0^1 h\right)\rho_t$ commutes with $U_t$, satisfies $U_t \Pi_t = A\phi_1(t)\Pi_t$, and with $Q_t := I - \Pi_t$, $\|U_t^n Q_t\| \le M_* \theta^n$ for all integers $n \ge 0$.
2. For all $|t| \ge t_0$ and all integers $n \ge 0$, $\|U_t^n\| \le M_* \theta^n$.
3. For all $t \in \mathbb{R}$ and all integers $n \ge 0$, $\|U_t^n\| \le B A^n$.
4. In dimension $d \ge 1$, put $\theta_d := \frac{(d - 1) A + \theta}{d} \in (0, A)$ and $\Omega_\delta := [-\delta, \delta]^d$ for any $\delta \in (0, t_0]$. Then for every $\xi \in \Omega_{t_0}$, $\Pi_\xi := \bigotimes_{j=1}^d \Pi_{\xi_j}$ and $Q_\xi := I - \Pi_\xi$ commute with $\bar{U}_\xi$,
   $$\bar{U}_\xi \Pi_\xi = A\phi(\xi)\Pi_\xi, \qquad \Pi_\xi \widehat{g}_0^{\otimes}(\cdot, \xi) = c_0(\xi) \rho_\xi, \qquad \rho_\xi := \bigotimes_{j=1}^d \rho_{\xi_j},$$
   with $\|\rho_\xi\|_{L^2([0, 1]^d)}^2 = \prod_{j=1}^d \|\rho_{\xi_j}\|_2^2 \to \|\rho\|_2^{2d}$ as $\xi \to 0$, and for every integer $D \ge 0$,
   $$\|\bar{U}_\xi^D Q_\xi\| \le (2^d - 1) M_* B^{d - 1} \theta_d^D \quad (\xi \in \Omega_{t_0}), \qquad \|\bar{U}_\xi^D\| \le M_* B^{d - 1} \theta_d^D \quad (\xi \in \mathbb{R}^d \setminus \Omega_{t_0}).$$
   (Shrinking $t_0$ to any smaller $\delta \in (0, t_0]$ preserves all assertions with constants depending only on $\delta$.)

**Proof.**
By Proposition 3.2(2) and Lemma 2.2, there exists $\theta_0 \in (\max(1, r_s), A)$ such that $\sigma(U_0) \setminus \{A\} \subset \{|z| < \theta_0\}$. Choose $\theta_1 \in (\theta_0, A)$ and $\varepsilon_0 \in (0, (A - \theta_1)/2)$. The compact set $K := \{z \in \mathbb{C} : \theta_1 \le |z| \le \sqrt{2} + 1,\; |z - A| \ge \varepsilon_0\}$ lies in the resolvent set of $U_0$, so $M_K := \sup_{z \in K} \|(z I - U_0)^{-1}\| < \infty$.

By norm-continuity of $t \mapsto U_t$ (Lemma 2.1(2)) and continuity of $\phi_1$, choose $t_0 > 0$ small enough that for all $|t| \le t_0$:
$$\|U_t - U_0\| < \min\!\left(\frac{1}{2 M_K},\; \frac{1}{2 \varepsilon_0 M_K^2}\right), \qquad |A\phi_1(t) - A| < \varepsilon_0.$$
By Neumann series, $K$ lies in the resolvent set of $U_t$ with $\|(z I - U_t)^{-1}\| \le 2 M_K$ for all $z \in K$ and $|t| \le t_0$. Defining the Riesz projections
$$\Pi_t := \frac{1}{2\pi i}\oint_{|z - A| = \varepsilon_0} (z I - U_t)^{-1}\,dz, \qquad Q_t := \frac{1}{2\pi i}\oint_{|z| = \theta_1} (z I - U_t)^{-1}\,dz,$$
we have $\Pi_t + Q_t = I$, both commute with $U_t$, and $\|\Pi_t - \Pi_0\| \le 2\varepsilon_0 M_K^2 \|U_t - U_0\| < 1$, whence $\mathrm{rank}(\Pi_t) = \mathrm{rank}(\Pi_0) = 1$. Since $U_t^* \mathbf{1} = A\overline{\phi_1(t)}\,\mathbf{1}$ (Lemma 2.1(4)), $A\phi_1(t) \in \sigma(U_t) \cap \{|z - A| < \varepsilon_0\}$ must be the unique eigenvalue on $\mathrm{ran}(\Pi_t)$, so $U_t \Pi_t = A\phi_1(t)\Pi_t$, and $(\bar{z} I - U_t^*)^{-1}\mathbf{1} = (\bar{z} - A\overline{\phi_1(t)})^{-1}\mathbf{1}$ implies $\int_0^1 \Pi_t h = \langle \mathbf{1}, \Pi_t h \rangle = \int_0^1 h$. Setting $\rho_t := \Pi_t \rho$ gives $\int_0^1 \rho_t = 1$, $\Pi_t h = (\int_0^1 h)\rho_t$, and $\rho_t \to \rho$ in $L^2(0, 1)$ as $t \to 0$. Holomorphic functional calculus on $|z| = \theta_1$ yields $\|U_t^n Q_t\| \le (2\theta_1 M_K)\,\theta_1^n$ for all $|t| \le t_0$ and $n \ge 0$, proving (1).

For (2), fix $r \in (\max(1, r_s), \theta_1)$ and choose an integer $p \ge 1$ such that $(C_r + 2 p^2 C_r^2) r^p < \theta_1^p / 2$. By Lemma 3.1, there exists $T_0 > 0$ such that $\|U_t^p\| \le \theta_1^p$ for all $|t| \ge T_0$. Set $T := \max(T_0, 2 t_0) > t_0$, so the compact set $J_0 := \{t \in \mathbb{R} : t_0 \le |t| \le T\}$ is nonempty.
- For $|t| \ge T$, writing $n = q p + s$ ($0 \le s < p$) and using $\|U_t\| \le \sqrt{2}$ gives $\|U_t^n\| \le (\sqrt{2}/\theta_1)^p \theta_1^n$.
- For each $t_* \in J_0$, Proposition 3.2(3) gives $r_{L^2}(U_{t_*}) < A$, so by Gelfand's formula there exist an integer $m(t_*) \ge 1$ and $\vartheta(t_*) \in (0, A)$ with $\|U_{t_*}^{m(t_*)}\| < \vartheta(t_*)^{m(t_*)}$. By norm-continuity, this inequality persists on an open neighborhood $O_{t_*}$ of $t_*$. Covering the compact set $J_0$ by finitely many neighborhoods $O_{t_1}, \dots, O_{t_N}$, let $\theta_2 := \max_{1 \le j \le N} \vartheta(t_j) < A$ and $m_{\max} := \max_{1 \le j \le N} m(t_j)$; then $\|U_t^n\| \le (\sqrt{2}/\theta_2)^{m_{\max}} \theta_2^n$ for all $t \in J_0$ and $n \ge 0$.

Taking $\theta := \max(\theta_1, \theta_2) \in (0, A)$ and $M_* := \max(2\theta_1 M_K,\, (\sqrt{2}/\theta_1)^p,\, (\sqrt{2}/\theta_2)^{m_{\max}})$ proves (1) and (2). For (3), on $|t| \le t_0$ we have $\|U_t^n\| \le A^n |\phi_1(t)|^n \|\Pi_t\| + M_* \theta^n \le (\sup_{|\zeta| \le t_0} \|\Pi_\zeta\| + M_*) A^n$, and on $|t| \ge t_0$, $\|U_t^n\| \le M_* \theta^n \le M_* A^n$, so $B := \sup_{|\zeta| \le t_0} \|\Pi_\zeta\| + M_* < \infty$ works.

For (4), expand $\bar{U}_\xi^D = \sum_{n_1 + \cdots + n_d = D} \frac{D!}{n_1!\cdots n_d!} d^{-D} \bigotimes_{j=1}^d U_{\xi_j}^{n_j}$. If $\xi \notin \Omega_{t_0}$, pick $j_0$ with $|\xi_{j_0}| > t_0$; bounding factor $j_0$ by $M_* \theta^{n_{j_0}}$ and all $j \neq j_0$ by $B A^{n_j}$ yields $\|\bar{U}_\xi^D\| \le M_* B^{d - 1} \theta_d^D$. For $\xi \in \Omega_{t_0}$, write
$$Q_\xi = I - \bigotimes_{j=1}^d \Pi_{\xi_j} = \sum_{\emptyset \neq S \subseteq \{1, \dots, d\}} \left(\bigotimes_{j \notin S} \Pi_{\xi_j}\right) \otimes \left(\bigotimes_{j \in S} Q_{\xi_j}\right).$$
On each nonempty $S$, pick $j_0 \in S$, bound factor $j_0$ by $M_* \theta^{n_{j_0}}$ via (1), and bound every $j \neq j_0$ by $B A^{n_j}$; summing over all $2^d - 1$ nonempty subsets $S$ yields $\|\bar{U}_\xi^D Q_\xi\| \le (2^d - 1) M_* B^{d - 1} \theta_d^D$. The remaining identities on $\Omega_{t_0}$ follow immediately from factorizing $\Pi_\xi$ and $\widehat{g}_0^{\otimes}$. $\square$

---

## 4. Proof of Theorem 1(2) (Generalized Hermite Law, Optimal Polynomial Limit, and Fixed-Weight Penalty)

### Lemma 4.1 (Linear independence at every depth for every split law)
For every Borel probability measure $\nu$ on $(0, 1)$, every integer $d \ge 1$, every integer $D \ge 0$, and every nonzero real polynomial $P \in \mathbb{R}[z]$, we have $\|P(S) T_D\|_{\mathrm{HS}}^2 > 0$. Consequently, for every integer $k \ge 0$ and every $H \in \mathbb{R}[z]$ with $H(1) = 1$, $V_{D, k}(H)$ is strictly positive and uniquely attained.

**Proof.**
If $P(S) T_D = 0$, then Lemma 1.2(3) gives $P(\bar{U}_\xi)\bar{U}_\xi^D \widehat{g}_0^{\otimes}(\cdot, \xi) = 0$ in $L^2([0, 1]^d)$ for a.e. $\xi \in \mathbb{R}^d$, hence for all $\xi \in \mathbb{R}^d$ by norm-continuity of $\xi \mapsto \bar{U}_\xi$ (Lemma 2.1(2)) and continuity of $\xi \mapsto \widehat{g}_0^{\otimes}(\cdot, \xi)$. Integrating over $x \in [0, 1]^d$ and applying Lemma 2.1(4) coordinatewise yields
$$P(A\phi(\xi)) (A\phi(\xi))^D c_0(\xi) = 0 \qquad \forall \xi \in \mathbb{R}^d.$$
Since $c_0(\xi) \neq 0$ everywhere on $\mathbb{R}^d$, $P(A\phi(\xi)) \phi(\xi)^D = 0$ for all $\xi \in \mathbb{R}^d$. Since $\phi(0) = 1$ and $\partial_{\xi_1}\phi(0) = -i\mu/d \neq 0$ (Lemma 1.1(3)), $\{A\phi(s e_1) : |s| < \tau\}$ is an infinite subset of $\mathbb{C} \setminus \{0\}$ for small $\tau > 0$. Thus the polynomial $P$ vanishes on an infinite set, forcing $P \equiv 0$. Hence $\{(H z^j)(S) T_D\}_{j=0}^k$ are linearly independent, so the quadratic form $q \mapsto \|(Hq)(S) T_D\|_{\mathrm{HS}}^2$ is strictly positive definite on $\{q \in \mathbb{R}[z] : \deg q \le k\}$ and attains a unique strictly positive minimum on the affine hyperplane $\{q(1) = 1\}$. $\square$

---

### Proposition 4.2 (Convergence of the rescaled Gram matrix for arbitrary vanishing order $m \ge 0$)
Assume $\int_0^1 f > 0$ and $r_s < A$. Fix integers $d \ge 1$, $k \ge 0$, and $H \in \mathbb{R}[z]$ with $H(1) = 1$. Let $m \ge 0$ be the multiplicity of $A$ as a root of $H$, and write $H(z) = \left(\frac{z - A}{1 - A}\right)^m \widetilde{H}(z)$ with $\widetilde{H}(A) = \frac{(1 - A)^m H^{(m)}(A)}{m!} \neq 0$. For integers $D \ge 1$ and $r \in \{0, \dots, k\}$, set $e_{D, r}(z) := \left(\frac{\sqrt{D}(z - A)}{1 - A}\right)^r$, and define the real symmetric $(k + 1) \times (k + 1)$ matrix $M_D^{(m)}$ by
$$(M_D^{(m)})_{r, s} := \frac{\langle (H e_{D, r})(S) T_D,\, (H e_{D, s})(S) T_D \rangle_{\mathrm{HS}}}{c_*\, \widetilde{H}(A)^2 A^{2D} D^{-d/2 - m}}, \qquad c_* := \left(\frac{32 \|\rho\|_2^2}{9}\right)^d \frac{1}{(4\pi)^{d/2}\sqrt{\det\Sigma}}.$$
Then as $D \to \infty$, $M_D^{(m)} \to M_\infty^{(m)}$ entrywise, where with $G \sim \mathcal{N}(0, 1)$,
$$(M_\infty^{(m)})_{r, s} := C^m \mathbb{E}\!\left[G^{2m}\, \overline{(i\sqrt{C} G)^r}\, (i\sqrt{C} G)^s\right] = \begin{cases} (-1)^{(s - r)/2} C^{m + (r + s)/2} \mathbb{E}[G^{2m + r + s}], & r \equiv s \pmod{2}, \\ 0, & r \not\equiv s \pmod{2}. \end{cases}$$

**Proof.**
By Lemma 1.1(2) and (4), $\phi \in C^\infty(\mathbb{R}^d)$ satisfies
$$\phi(\xi) = 1 - i (m_0 \cdot \xi) - \frac{1}{2}\xi^T \mathbb{E}_*[Y Y^T]\xi + O(|\xi|^3), \qquad |\phi(\xi)|^2 = 1 - \xi^T \Sigma \xi + O(|\xi|^3)$$
as $\xi \to 0$, with $\Sigma \succ 0$. Choose $\delta \in (0, t_0]$ small enough that for all $\xi \in \Omega_\delta = [-\delta, \delta]^d$,
$$|\phi(\xi)|^2 \le 1 - \frac{1}{2}\xi^T \Sigma \xi \le \exp\!\left(-\frac{1}{2}\xi^T \Sigma \xi\right) \qquad \text{and} \qquad |\phi(\xi) - 1| \le L_1 |\xi|$$
for a constant $L_1 > 0$. Applying Proposition 3.3(4) with $t_0$ shrunk to $\delta$ yields $\theta_d \in (0, A)$ and $K_1 > 0$ such that $\|\bar{U}_\xi^D\| \le K_1 \theta_d^D$ on $\mathbb{R}^d \setminus \Omega_\delta$ and $\|\bar{U}_\xi^D Q_\xi\| \le K_1 \theta_d^D$ on $\Omega_\delta$.

Since $\|\bar{U}_\xi\| \le \sqrt{2}$ uniformly in $\xi \in \mathbb{R}^d$, we have $\|(H e_{D, r})(\bar{U}_\xi)\| \le K_2 D^{k/2}$ uniformly in $\xi$ and $D \ge 1$ for a constant $K_2$ depending only on $H, k, A$. By Lemma 1.2(3),
$$\langle (H e_{D, r})(S) T_D,\, (H e_{D, s})(S) T_D \rangle_{\mathrm{HS}} = \frac{1}{(2\pi)^d}\int_{\mathbb{R}^d} \left\langle (H e_{D, r})(\bar{U}_\xi) \bar{U}_\xi^D \widehat{g}_0^{\otimes},\, (H e_{D, s})(\bar{U}_\xi) \bar{U}_\xi^D \widehat{g}_0^{\otimes} \right\rangle d\xi.$$
Recall $(2\pi)^{-d}\int_{\mathbb{R}^d} \|\widehat{g}_0^{\otimes}(\cdot, \xi)\|_2^2\,d\xi = 1$.

- **Tail $\mathbb{R}^d \setminus \Omega_\delta$:** By Cauchy–Schwarz and $\|\bar{U}_\xi^D\| \le K_1 \theta_d^D$, the contribution of $\mathbb{R}^d \setminus \Omega_\delta$ is bounded in modulus by $K_1^2 K_2^2 D^k \theta_d^{2D} = o(A^{2D} D^{-d/2 - m})$ since $\theta_d < A$.
- **Non-dominant terms on $\Omega_\delta$:** Split $\widehat{g}_0^{\otimes} = \Pi_\xi \widehat{g}_0^{\otimes} + Q_\xi \widehat{g}_0^{\otimes}$. Since $\Pi_\xi, Q_\xi$ commute with $\bar{U}_\xi$, $\|\bar{U}_\xi^D \Pi_\xi\| \le B^d A^D$, and $\|\bar{U}_\xi^D Q_\xi\| \le K_1 \theta_d^D$, the two cross terms and the $Q_\xi \times Q_\xi$ term contribute at most $(2 B^d K_1 + K_1^2) K_2^2 D^k (A \theta_d)^D = o(A^{2D} D^{-d/2 - m})$.
- **Dominant term on $\Omega_\delta$:** Using $(H e_{D, r})(z) = D^{-m/2} \widetilde{H}(z) e_{D, m + r}(z)$ and $\bar{U}_\xi^D \Pi_\xi \widehat{g}_0^{\otimes} = (A\phi(\xi))^D c_0(\xi) \rho_\xi$, the dominant integral equals $A^{2D} D^{-m} I_{D, r, s}$, where
  $$I_{D, r, s} := \frac{1}{(2\pi)^d}\int_{\Omega_\delta} |\phi(\xi)|^{2D} |\widetilde{H}(A\phi(\xi))|^2\, \overline{e_{D, m + r}(A\phi(\xi))}\, e_{D, m + s}(A\phi(\xi))\, |c_0(\xi)|^2 \|\rho_\xi\|_2^2\,d\xi.$$
  Substitute $\xi = \eta / \sqrt{D}$ ($d\xi = D^{-d/2}\,d\eta$). On $\Omega_{\delta\sqrt{D}}$, $|\phi(\eta/\sqrt{D})|^{2D} \le \exp(-\frac{1}{2}\eta^T \Sigma \eta)$,
  $$\left|e_{D, m + r}(A\phi(\eta/\sqrt{D}))\right| = \left|\frac{A\sqrt{D}(\phi(\eta/\sqrt{D}) - 1)}{1 - A}\right|^{m + r} \le \left(\frac{A L_1}{A - 1}\right)^{m + r} |\eta|^{m + r},$$
  and $|\widetilde{H}(A\phi(\xi))|^2 |c_0(\xi)|^2 \|\rho_\xi\|_2^2$ is continuous and bounded on the compact cube $\Omega_\delta$. Thus the integrand of $D^{d/2} I_{D, r, s}$ is dominated by an integrable multiple of $|\eta|^{2m + r + s} \exp(-\frac{1}{2}\eta^T \Sigma \eta)$.

  For each fixed $\eta \in \mathbb{R}^d$, as $D \to \infty$: $|\phi(\eta/\sqrt{D})|^{2D} \to e^{-\eta^T \Sigma \eta}$, $|\widetilde{H}(A\phi(\eta/\sqrt{D}))|^2 \to \widetilde{H}(A)^2$, $|c_0(\eta/\sqrt{D})|^2 \|\rho_{\eta/\sqrt{D}}\|_2^2 \to (32\|\rho\|_2^2/9)^d$, and
  $$e_{D, m + r}(A\phi(\eta/\sqrt{D})) = \left(\frac{A(-i(m_0 \cdot \eta) + O(D^{-1/2}))}{1 - A}\right)^{m + r} \longrightarrow \left(\frac{i A (m_0 \cdot \eta)}{A - 1}\right)^{m + r}.$$
  By dominated convergence,
  $$\lim_{D \to \infty} D^{d/2} I_{D, r, s} = \left(\frac{32\|\rho\|_2^2}{9}\right)^d \widetilde{H}(A)^2 \cdot \frac{1}{(2\pi)^d}\int_{\mathbb{R}^d} e^{-\eta^T \Sigma \eta}\, \overline{\left(\frac{i A(m_0 \cdot \eta)}{A - 1}\right)^{m + r}}\,\left(\frac{i A(m_0 \cdot \eta)}{A - 1}\right)^{m + s}\,d\eta.$$
  Since $(2\pi)^{-d}\int_{\mathbb{R}^d} e^{-\eta^T \Sigma \eta}\,d\eta = (4\pi)^{-d/2}(\det\Sigma)^{-1/2}$, under $\eta \sim \mathcal{N}(0, \frac{1}{2}\Sigma^{-1})$ the scalar $Z := \frac{A(m_0 \cdot \eta)}{A - 1}$ is centered Gaussian with variance $\left(\frac{A}{A - 1}\right)^2 m_0^T\left(\frac{1}{2}\Sigma^{-1}\right) m_0 = \frac{A^2 \mu^2}{2 v (A - 1)^2} = C$ (Lemma 1.1(4)). Writing $Z = \sqrt{C}\,G$ with $G \sim \mathcal{N}(0, 1)$ gives $\lim_{D \to \infty} (M_D^{(m)})_{r, s} = (M_\infty^{(m)})_{r, s}$. $\square$

---

### Proof of Theorem 1(2)
**Part (a) and Part (b).**
Uniqueness and strict positivity of $V_{D, k}(H)$ for all $D \ge 0$ follow from Lemma 4.1. For $D \ge 1$, every $q \in \mathbb{R}[z]$ of degree $\le k$ expands uniquely as $q(z) = D^{-k/2}\sum_{j=0}^k a_j e_{D, j}(z)$ ($a \in \mathbb{R}^{k+1}$). Since $e_{D, j}(1) = D^{j/2}$, the constraint $q(1) = 1$ reads $v_D^T a = 1$ with $v_D := (D^{-k/2}, D^{-(k-1)/2}, \dots, D^{-1/2}, 1)^T \to e_k := (0, \dots, 0, 1)^T$. By definition of $M_D^{(m)}$,
$$\frac{\|(Hq)(S) T_D\|_{\mathrm{HS}}^2}{c_*\, \widetilde{H}(A)^2 A^{2D} D^{-d/2 - m - k}} = a^T M_D^{(m)} a.$$
Since $M_D^{(m)}$ is real symmetric and strictly positive definite (Lemma 4.1), Cauchy–Schwarz yields the unique minimizer and minimum:
$$a_D^* = \frac{(M_D^{(m)})^{-1} v_D}{v_D^T (M_D^{(m)})^{-1} v_D}, \qquad \frac{V_{D, k}(H)}{c_*\, \widetilde{H}(A)^2 A^{2D} D^{-d/2 - m - k}} = \frac{1}{v_D^T (M_D^{(m)})^{-1} v_D}.$$

Next, for any $a \in \mathbb{R}^{k+1}$, separating even and odd indices gives
$$a^T M_\infty^{(m)} a = C^m \mathbb{E}\!\left[G^{2m}\left(\sum_{\substack{0 \le j \le k \\ j\text{ even}}} (-1)^{j/2} C^{j/2} a_j G^j\right)^2\right] + C^m \mathbb{E}\!\left[G^{2m}\left(\sum_{\substack{0 \le j \le k \\ j\text{ odd}}} (-1)^{(j-1)/2} C^{j/2} a_j G^j\right)^2\right]. \tag{4.1}$$
Because $C > 0$ and $G^{2m} e^{-G^2/2} > 0$ on $\mathbb{R} \setminus \{0\}$, $a^T M_\infty^{(m)} a = 0$ forces $a = 0$; thus $M_\infty^{(m)}$ is strictly positive definite. By Proposition 4.2, $(M_D^{(m)})^{-1} \to (M_\infty^{(m)})^{-1}$, hence
$$a_D^* \longrightarrow a_\infty := \frac{(M_\infty^{(m)})^{-1} e_k}{e_k^T (M_\infty^{(m)})^{-1} e_k}, \qquad \lim_{D \to \infty} \frac{V_{D, k}(H)}{c_*\, \widetilde{H}(A)^2 A^{2D} D^{-d/2 - m - k}} = \frac{1}{e_k^T (M_\infty^{(m)})^{-1} e_k} = \min_{\substack{a \in \mathbb{R}^{k+1} \\ a_k = 1}} a^T M_\infty^{(m)} a,$$
with $a_\infty$ the unique minimizer on $\{a_k = 1\}$.

In (4.1), minimizing over $\{a_k = 1\}$ sets $a_j = 0$ for all $j \not\equiv k \pmod{2}$. For $j \equiv k \pmod{2}$, write $b_j := (-1)^{(j - k)/2} C^{(j - k)/2} a_j$ (so $b_k = 1$) and $p(x) := \sum_{j \equiv k \pmod 2} b_j x^j$, which is monic of degree $k$ with parity $k$. Then $a^T M_\infty^{(m)} a = C^{k + m} \mathbb{E}[G^{2m} p(G)^2]$. Since $w_m(x) := (2\pi)^{-1/2} x^{2m} e^{-x^2/2}$ is an even positive weight on $\mathbb{R}$, its unique monic $k$-th orthogonal polynomial $P_{k, m}$ has parity $k$ and uniquely minimizes $\mathbb{E}[G^{2m} p(G)^2]$ over all monic polynomials $p$ of degree $k$.

To evaluate $P_{k, m}$ and $\gamma_{k, m} := \mathbb{E}[G^{2m} P_{k, m}(G)^2]$ explicitly, recall that the generalized Laguerre polynomials $L_r^{(\alpha)}(u) = \sum_{s=0}^r (-1)^s \binom{r + \alpha}{r - s}\frac{u^s}{s!}$ ($\alpha > -1$) have leading coefficient $(-1)^r / r!$ and satisfy $\int_0^\infty L_r^{(\alpha)}(u) L_s^{(\alpha)}(u) u^\alpha e^{-u}\,du = \frac{\Gamma(r + \alpha + 1)}{r!}\,\delta_{r, s}$. Substituting $u = x^2 / 2$ ($x = \sqrt{2 u}$, $dx = (2u)^{-1/2}\,du$):
- For even $k = 2r$: with $P_{2r, m}(x) := (-2)^r r!\, L_r^{(m - 1/2)}(x^2 / 2)$ (monic of degree $2r$ and even), for every $0 \le j < r$,
  $$\mathbb{E}\!\left[G^{2m} P_{2r, m}(G) G^{2j}\right] = \frac{2}{\sqrt{2\pi}}\int_0^\infty (2u)^{m + j} (-2)^r r!\, L_r^{(m - 1/2)}(u) e^{-u} (2u)^{-1/2}\,du = 0$$
  by Laguerre orthogonality (and odd powers integrate to $0$ by symmetry), while
  $$\gamma_{2r, m} = \frac{2^m}{\sqrt{\pi}}\int_0^\infty \left((-2)^r r!\, L_r^{(m - 1/2)}(u)\right)^2 u^{m - 1/2} e^{-u}\,du = \frac{2^{2r + m}}{\sqrt{\pi}}\, r!\, \Gamma\!\left(r + m + \frac{1}{2}\right).$$
- For odd $k = 2r + 1$: with $P_{2r+1, m}(x) := (-2)^r r!\, x\, L_r^{(m + 1/2)}(x^2 / 2)$ (monic of degree $2r + 1$ and odd), for every $0 \le j < r$,
  $$\mathbb{E}\!\left[G^{2m} P_{2r+1, m}(G) G^{2j + 1}\right] = \frac{2}{\sqrt{2\pi}}\int_0^\infty (2u)^{m + 1 + j} (-2)^r r!\, L_r^{(m + 1/2)}(u) e^{-u} (2u)^{-1/2}\,du = 0,$$
  and
  $$\gamma_{2r + 1, m} = \frac{2^{m + 1}}{\sqrt{\pi}}\int_0^\infty \left((-2)^r r!\, L_r^{(m + 1/2)}(u)\right)^2 u^{m + 1/2} e^{-u}\,du = \frac{2^{2r + 1 + m}}{\sqrt{\pi}}\, r!\, \Gamma\!\left(r + m + \frac{3}{2}\right).$$

Both parities unify into $\gamma_{k, m} = \frac{2^{k + m}}{\sqrt{\pi}}\,\lfloor k/2 \rfloor!\,\Gamma(\lceil k/2 \rceil + m + 1/2)$, establishing Part (a). Matching $b_j = [x^j] P_{k, m}(x)$ yields $a_{\infty, j} = (-1)^{(k - j)/2} C^{(k - j)/2} [x^j] P_{k, m}(x)$ for $j \equiv k \pmod 2$ (and $0$ otherwise). Finally, writing $q^*_{D, k}(z) = \sum_{j=0}^k a_{D, j} D^{-(k - j)/2} \left(\frac{z - A}{1 - A}\right)^j$ and letting $D \to \infty$ (with $a_{D, k} \to 1$ and $a_{D, j} D^{-(k - j)/2} \to 0$ for $j < k$) gives $q^*_{D, k}(z) \to \left(\frac{z - A}{1 - A}\right)^k$ coefficientwise, proving Part (b).

**Part (c).**
Let $q \in \mathbb{R}[z]$ be any $D$-independent polynomial with $\deg q \le k$ and $q(1) = 1$, and let $r \in \{0, \dots, k\}$ be the multiplicity of $A$ as a root of $q$. Then $H q$ has multiplicity $m + r$ at $A$, with leading factor $\widetilde{H}(A)\widetilde{q}(A) \neq 0$ (where $q(z) = \left(\frac{z - A}{1 - A}\right)^r \widetilde{q}(z)$). Applying Part (a) with $k_{\mathrm{extra}} = 0$ and polynomial $H q$ (noting $\gamma_{0, m + r} = \frac{2^{m + r}}{\sqrt{\pi}}\Gamma(m + r + 1/2) = (2m + 2r - 1)!!$) gives
$$\|(Hq)(S) T_D\|_{\mathrm{HS}}^2 = V_{D, 0}(H q) \sim c_*\, \widetilde{H}(A)^2 \widetilde{q}(A)^2 A^{2D} (2m + 2r - 1)!! \left(\frac{C}{D}\right)^{m + r} D^{-d/2}.$$
If $r < k$, this is $\Theta(A^{2D} D^{-d/2 - m - r})$, which is not $O(A^{2D} D^{-d/2 - m - k})$. If $r = k$, then $\deg q \le k$, $(z - A)^k \mid q(z)$, and $q(1) = 1$ force $q = q_{\mathrm{mon}}$ and $\widetilde{q}(A) = 1$, yielding the limiting ratio
$$\frac{(2k + 2m - 1)!!}{\gamma_{k, m}} = \frac{\frac{2^{k + m}}{\sqrt{\pi}}\Gamma(k + m + 1/2)}{\frac{2^{k + m}}{\sqrt{\pi}}\lfloor k/2 \rfloor!\,\Gamma(\lceil k/2 \rceil + m + 1/2)} = \frac{1}{\lfloor k/2 \rfloor!}\prod_{j=1}^{\lfloor k/2 \rfloor}\left(\left\lceil \frac{k}{2} \right\rceil + m + j - \frac{1}{2}\right),$$
using $k = \lfloor k/2 \rfloor + \lceil k/2 \rceil$ and the Gamma recurrence $\Gamma(z + 1) = z\Gamma(z)$. For $k \in \{0, 1\}$, $\lfloor k/2 \rfloor = 0$ so the empty product equals $1$. For $k \ge 2$, $\lfloor k/2 \rfloor \ge 1$ and $\lceil k/2 \rceil \ge 1$, so every factor $\frac{\lceil k/2 \rceil + m + j - 1/2}{j} \ge \frac{j + 1/2}{j} > 1$ is strictly greater than $1$ and strictly increasing in $m$. $\square$

---

## 5. Proof of Theorem 1(3) (Symmetric Two-Atom Bound Beyond $\sqrt{2}\,\nu_s((0, 1)) = A$)

Fix $a \in (0, 1/3]$ and put $b := 1 - a \in [2/3, 1)$, $U_a := U_0[\delta_a]$, $U_b := U_0[\delta_b]$. For any $h \in L^2(0, 1)$ with $\|h\|_2 = 1$, since $|(U_a + U_b) h| \le (U_a + U_b) |h|$, we may assume $h \ge 0$. Because $\|U_a h\|_2^2 = \|U_b h\|_2^2 = 2\|h\|_2^2 = 2$,
$$\left\|\frac{1}{2}(U_a + U_b) h\right\|_2^2 = 1 + \frac{1}{2}\langle U_a h,\, U_b h \rangle.$$
Split $\langle U_a h, U_b h \rangle = \int_0^1 (U_a h)(x)(U_b h)(x)\,dx$ over $(0, a)$, $(a, b)$, and $(b, 1)$, and set $\alpha := \frac{a}{1 - a} = \frac{a}{b}$ and $\beta := \frac{1 - 2a}{1 - a} = \frac{b - a}{1 - a}$. Since $0 < a \le 1/3$, we have $0 < \alpha \le \beta < 1$.
1. **On $(0, a)$:** Substituting $u = x / a$ and applying Cauchy–Schwarz gives
   $$\int_0^a \frac{1}{\sqrt{a b}} h\!\left(\frac{x}{a}\right) h\!\left(\frac{x}{b}\right) dx = \sqrt{\frac{a}{b}}\int_0^1 h(u) h(\alpha u)\,du \le \|h\|_{L^2(0, 1)} \left(\alpha\int_0^1 h(\alpha u)^2\,du\right)^{1/2} = \|h\|_{L^2(0, \alpha)}.$$
2. **On $(b, 1)$:** Substituting $v = (x - b)/(1 - b)$ (so $(x - a)/(1 - a) = \beta + \alpha v$) and applying Cauchy–Schwarz gives
   $$\int_b^1 \frac{1}{\sqrt{(1 - a)(1 - b)}} h\!\left(\frac{x - a}{1 - a}\right) h\!\left(\frac{x - b}{1 - b}\right) dx = \sqrt{\alpha}\int_0^1 h(\beta + \alpha v) h(v)\,dv \le \|h\|_{L^2(\beta, 1)}.$$
3. **On $(a, b)$:** Applying Cauchy–Schwarz directly and substituting $u_1 = (x - a)/(1 - a) \in (0, \beta)$ and $u_2 = x / b \in (\alpha, 1)$ gives
   $$\int_a^b \frac{1}{\sqrt{(1 - a) b}} h\!\left(\frac{x - a}{1 - a}\right) h\!\left(\frac{x}{b}\right) dx \le \|h\|_{L^2(0, \beta)} \|h\|_{L^2(\alpha, 1)}.$$

Define the three disjoint interval energies $p := \|h\|_{L^2(0, \alpha)}^2$, $q := \|h\|_{L^2(\alpha, \beta)}^2$, $r := \|h\|_{L^2(\beta, 1)}^2$, so $p, q, r \ge 0$ and $p + q + r = 1$. Then
$$\langle U_a h, U_b h \rangle \le \sqrt{p} + \sqrt{r} + \sqrt{(p + q)(q + r)}.$$
By Cauchy–Schwarz and AM–GM, $\sqrt{p} + \sqrt{r} \le \sqrt{2(p + r)} = \sqrt{2(1 - q)}$, and
$$(p + q)(q + r) = q(p + q + r) + p r \le q + \frac{(p + r)^2}{4} = q + \frac{(1 - q)^2}{4} = \frac{(1 + q)^2}{4}.$$
Hence
$$\langle U_a h, U_b h \rangle \le \sqrt{2(1 - q)} + \frac{1 + q}{2} = \sqrt{2} + \frac{1}{2} - \left(\sqrt{2} - \sqrt{2(1 - q)} - \frac{q}{2}\right).$$
For every $q \in [0, 1]$, rationalizing gives
$$\sqrt{2} - \sqrt{2(1 - q)} = \frac{2 q}{\sqrt{2} + \sqrt{2(1 - q)}} \ge \frac{2 q}{2\sqrt{2}} = \frac{q}{\sqrt{2}} \ge \frac{q}{2},$$
so $\langle U_a h, U_b h \rangle \le \sqrt{2} + \frac{1}{2}$. Therefore
$$\left\|\frac{1}{2}(U_a + U_b)\right\|^2 \le 1 + \frac{1}{2}\left(\sqrt{2} + \frac{1}{2}\right) = \frac{5 + 2\sqrt{2}}{4} < 2,$$
since $5 + 2\sqrt{2} < 5 + 2(1.5) = 8$. For $\nu = \frac{\varepsilon}{2}(\delta_a + \delta_{1 - a}) + (1 - \varepsilon) g\,dv$, we have $r_s = r_{L^2}(U_0[\nu_s]) \le \|U_0[\nu_s]\| \le \varepsilon\sqrt{\frac{5 + 2\sqrt{2}}{4}}$; whenever this is strictly less than $A$, Theorem 1(2) applies.

For the explicit witness $a = 1/3$, $g \equiv 1$, $\varepsilon = 99/100$: $A_{\mathrm{atom}} = \sqrt{1/3} + \sqrt{2/3} = \frac{1 + \sqrt{2}}{\sqrt{3}}$, $A_g = 4/3$, so $A = \frac{99}{100}\frac{1 + \sqrt{2}}{\sqrt{3}} + \frac{1}{100}\cdot\frac{4}{3} = \frac{99}{100}\frac{1 + \sqrt{2}}{\sqrt{3}} + \frac{1}{75}$. Using the exact integer squares $14142^2 = 199996164 < 2 \cdot 10^8 < 200024449 = 14143^2$ and $17320^2 = 299982400 < 3 \cdot 10^8 < 300017041 = 17321^2$, we have $1.4142 < \sqrt{2} < 1.4143$ and $1.7320 < \sqrt{3} < 1.7321$. Consequently:
- $\frac{5 + 2\sqrt{2}}{4} < \frac{5 + 2.8286}{4} = 1.95715 < 1.957201 = (1.399)^2$, so $\frac{99}{100}\sqrt{\frac{5 + 2\sqrt{2}}{4}} < \frac{99}{100}(1.399) = 1.38501$;
- $A > \frac{99}{100}\cdot\frac{2.4142}{1.7321} + \frac{1}{75} > 1.37986 + 0.01333 = 1.39319 > 1.38501$;
- $A < \frac{99}{100}\cdot\frac{2.4143}{1.7320} + \frac{1}{75} < 1.38000 + 0.01334 = 1.39334 < 1.400058 = \frac{99}{100}(1.4142) < \frac{99\sqrt{2}}{100}$.

This certifies $r_s \le \frac{99}{100}\sqrt{\frac{5 + 2\sqrt{2}}{4}} < A < \sqrt{2}\,\nu_s((0, 1))$. $\square$

---

## 6. Proof of Theorem 2 (Supercritical Scattering Law and Depth-Mixing Collapse)

Assume $\nu = \varepsilon \delta_a + (1 - \varepsilon) g\,dv$ with $a \in (0, 1)$, $\varepsilon \in (0, 1)$, $g \in L^p(0, 1)$ for some $p > 1$, and $\sqrt{2}\,\varepsilon > A$. Without loss of generality assume $p \in (1, 2]$ (since $L^p(0, 1) \subset L^2(0, 1)$ for $p > 2$), and let $p' := p / (p - 1) \in [2, \infty)$. Note that $\sqrt{2}\,\varepsilon > A = \varepsilon(\sqrt{a} + \sqrt{1 - a}) + (1 - \varepsilon) A_g$ rearranges to $\varepsilon(A_g + \sqrt{2} - \sqrt{a} - \sqrt{1 - a}) > A_g$, which for $\varepsilon < 1$ holds iff $a \neq 1/2$ and $\varepsilon \in (\varepsilon_c, 1)$.

On $L^2(0, 1)$, set $\widetilde{U}_0 := (\sqrt{2}\,\varepsilon)^{-1} U_0[\nu] = V_{a, 0} + \widetilde{F}_0$ with $V_{a, 0} := 2^{-1/2} U_0[\delta_a]$ and $\widetilde{F}_0 := \frac{1 - \varepsilon}{\sqrt{2}\,\varepsilon} U_0[g\,dv]$.

### Lemma 6.1 (Exponential scattering decay in $L^2(0, 1)$ and $L^2(\Omega)$)
There exist constants $C_0 < \infty$ and $\theta_* \in (0, 1)$ such that for all integers $n \ge 0$,
$$\|\widetilde{F}_0 \widetilde{U}_0^n \mathbf{1}\|_{L^2(0, 1)} \le C_0 \theta_*^n \qquad \text{and} \qquad \|\widetilde{F} \widetilde{U}^n g_0\|_{L^2(\Omega)} \le \sqrt{2}\, C_0 \theta_*^n.$$

**Proof.**
Put $h_n := \widetilde{U}_0^n \mathbf{1} \ge 0$ and $\gamma := \frac{A}{\sqrt{2}\,\varepsilon} \in (0, 1)$.

**Step 1 ($L^1$ decay and sub-exponential $L^2$ growth).** By Lemma 2.1(4) at $t = 0$, $\|h_n\|_{L^1(0, 1)} = \gamma^n$ for every $n \ge 0$. By Theorem 1(1), since $U_0[\nu_s] = \varepsilon U_0[\delta_a]$ is $\sqrt{2}\,\varepsilon$ times an isometry, $r_s = \sqrt{2}\,\varepsilon > A$, so $r_{L^2}(U_0[\nu]) = \sqrt{2}\,\varepsilon$ and $r_{L^2}(\widetilde{U}_0) = 1$. By Gelfand's formula, for every $\eta > 0$ there exists $C_\eta < \infty$ such that
$$\|h_n\|_{L^2(0, 1)} \le \|\widetilde{U}_0^n\| \le C_\eta (1 + \eta)^n \qquad \forall n \ge 0. \tag{6.1}$$

**Step 2 (Weighted $L^2$ boundary control near $0$ and $1$).** For $\alpha \in (0, \min(1, 2 / p'))$, define $\|h\|_{w_\alpha} := \left(\int_0^1 x^{-\alpha} |h(x)|^2\,dx\right)^{1/2}$. For any $v \in (0, 1)$ and $h \ge 0$:
$$\|B_{L, v, 0} h\|_{w_\alpha}^2 = \int_0^v x^{-\alpha} v^{-1} h(x/v)^2\,dx = v^{-\alpha} \|h\|_{w_\alpha}^2,$$
$$\|B_{R, v, 0} h\|_{w_\alpha}^2 = \int_0^1 (v + (1 - v) u)^{-\alpha} h(u)^2\,du \le v^{-\alpha} \|h\|_{L^2(0, 1)}^2.$$
Applying Minkowski's integral inequality to $\widetilde{U}_0 = \frac{1}{\sqrt{2}}(B_{L, a, 0} + B_{R, a, 0}) + \frac{1 - \varepsilon}{\sqrt{2}\,\varepsilon}\int_0^1 (B_{L, v, 0} + B_{R, v, 0}) g(v)\,dv$ yields
$$\|\widetilde{U}_0 h\|_{w_\alpha} \le \rho_L(\alpha)\left(\|h\|_{w_\alpha} + \|h\|_{L^2(0, 1)}\right), \qquad \rho_L(\alpha) := \frac{a^{-\alpha/2}}{\sqrt{2}} + \frac{1 - \varepsilon}{\sqrt{2}\,\varepsilon}\int_0^1 v^{-\alpha/2} g(v)\,dv.$$
Because $\alpha < 2 / p'$, $v^{-\alpha/2} \in L^{p'}(0, 1)$ and $g \in L^p(0, 1)$, so $\rho_L(\alpha) < \infty$ by Hölder's inequality. As $\alpha \to 0^+$, dominated convergence gives $\rho_L(\alpha) \to \frac{1}{\sqrt{2}} + \frac{1 - \varepsilon}{\sqrt{2}\,\varepsilon} = \frac{1}{\sqrt{2}\,\varepsilon} < \frac{1}{A} < 1$. The reflected quantity $\rho_R(\alpha) := \frac{(1 - a)^{-\alpha/2}}{\sqrt{2}} + \frac{1 - \varepsilon}{\sqrt{2}\,\varepsilon}\int_0^1 (1 - v)^{-\alpha/2} g(v)\,dv$ has the same limit. Fix $\alpha \in (0, \min(1, 2/p'))$ so that $\rho_0 := \max(\rho_L(\alpha), \rho_R(\alpha)) < 1$. Since $\|h_0\|_{w_\alpha} = (1 - \alpha)^{-1/2} < \infty$, induction on $\|h_{n+1}\|_{w_\alpha} \le \rho_0(\|h_n\|_{w_\alpha} + \|h_n\|_{L^2})$ combined with (6.1) yields
$$\|h_n\|_{w_\alpha} \le \|h_0\|_{w_\alpha} + \frac{\rho_0}{1 - \rho_0}\max_{0 \le j \le n} \|h_j\|_{L^2} \le C'_\eta (1 + \eta)^n \qquad \forall n \ge 0,$$
and by reflection $x \mapsto 1 - x$, $\left(\int_0^1 (1 - x)^{-\alpha} h_n(x)^2\,dx\right)^{1/2} \le C'_\eta (1 + \eta)^n$. Hence for every $c \in (0, 1/2)$,
$$\|\mathbf{1}_{(0, c)} h_n\|_{L^2} \le c^{\alpha/2} C'_\eta (1 + \eta)^n, \qquad \|\mathbf{1}_{(1 - c, 1)} h_n\|_{L^2} \le c^{\alpha/2} C'_\eta (1 + \eta)^n. \tag{6.2}$$

**Step 3 (Multiplicative Young convolution bound on $(c, 1)$).** Set $q := \frac{2 p}{3 p - 2} \in [1, 2)$, so $\frac{1}{p} + \frac{1}{q} = \frac{3}{2}$ and $\frac{1}{2} - \frac{1}{q} = \frac{1}{p} - 1 \in (-1, 0)$. For any $c \in (0, 1/2)$ and $h \in L^2(0, 1)$, substituting $u = x / v$ gives
$$(U_0^L[g\,dv](\mathbf{1}_{(c, 1)} h))(x) = \int_c^1 \mathbf{1}_{x < u} \sqrt{\frac{x}{u}}\, g\!\left(\frac{x}{u}\right)\frac{1}{u} h(u)\,du.$$
Changing variables $x = e^{-s}$ ($s > 0$) and $u = e^{-y}$ ($0 < y < L_c := -\log c$), and setting $\widetilde{G}(w) := e^{-w} g(e^{-w})\mathbf{1}_{w > 0}$ and $\widetilde{H}(y) := e^{-y/2} h(e^{-y})\mathbf{1}_{0 < y < L_c}$, we obtain the exact additive convolution identity
$$e^{-s/2}\left(U_0^L[g\,dv](\mathbf{1}_{(c, 1)} h)\right)(e^{-s}) = (\widetilde{G} * \widetilde{H})(s) \qquad (s > 0).$$
Here $\|\widetilde{G}\|_{L^p(\mathbb{R})}^p = \int_0^1 v^{p - 1} g(v)^p\,dv \le \|g\|_{L^p(0, 1)}^p$ (since $p > 1$), and
$$\|\widetilde{H}\|_{L^q(\mathbb{R})}^q = \int_c^1 u^{q/2 - 1} |h(u)|^q\,du \le c^{q/2 - 1} \|h\|_{L^q(0, 1)}^q$$
(since $q < 2$). By Young's convolution inequality on $\mathbb{R}$,
$$\|U_0^L[g\,dv](\mathbf{1}_{(c, 1)} h)\|_{L^2(0, 1)} = \|\widetilde{G} * \widetilde{H}\|_{L^2(\mathbb{R})} \le c^{\frac{1}{p} - 1} \|g\|_{L^p(0, 1)} \|h\|_{L^q(0, 1)}.$$
With $\beta := \frac{2}{q} - 1 = 2\left(1 - \frac{1}{p}\right) \in (0, 1]$, Hölder interpolation between $L^1$ and $L^2$ gives
$$\|h_n\|_{L^q} \le \|h_n\|_{L^1}^\beta \|h_n\|_{L^2}^{1 - \beta} \le \gamma^{\beta n} \left(C_\eta (1 + \eta)^n\right)^{1 - \beta}.$$

**Step 4 (Combining Steps 2 and 3).** Using $\|U_0^L[g\,dv]\| \le 1$, (6.2), and Step 3 with $c := \frac{1}{3}\gamma^n \in (0, 1/2)$,
$$\|U_0^L[g\,dv] h_n\|_{L^2} \le \|\mathbf{1}_{(0, c)} h_n\|_{L^2} + \|U_0^L[g\,dv](\mathbf{1}_{(c, 1)} h_n)\|_{L^2}$$
$$\le 3^{-\alpha/2} C'_\eta \left(\gamma^{\alpha/2}(1 + \eta)\right)^n + 3^{1 - 1/p} \|g\|_{L^p} C_\eta^{1 - \beta} \left(\gamma^{1 - 1/p} (1 + \eta)^{1 - \beta}\right)^n.$$
Choose $\eta > 0$ small enough that $\theta_* := \max\!\left(\gamma^{\alpha/2}(1 + \eta),\, \gamma^{1 - 1/p}(1 + \eta)^{1 - \beta}\right) < 1$. By reflection $x \mapsto 1 - x$, the exact same bound holds for $\|U_0^R[g\,dv] h_n\|_{L^2}$, establishing $\|\widetilde{F}_0 \widetilde{U}_0^n \mathbf{1}\|_{L^2(0, 1)} \le C_0 \theta_*^n$.

**Step 5 (Lift to $L^2(\Omega)$).** Under the partial Fourier transform in $s$, $|\widehat{g}_0(x, t)| = \frac{\sqrt{2}(1 - x)^{1/2}}{\sqrt{1/4 + t^2}} \le \frac{\sqrt{2}}{\sqrt{1/4 + t^2}}\mathbf{1}(x)$. By Lemma 2.1(3),
$$\left|(\widetilde{F} \widetilde{U}^n g_0)^{\wedge}(x, t)\right| = \left|(\widetilde{F}_t \widetilde{U}_t^n \widehat{g}_0(\cdot, t))(x)\right| \le \frac{\sqrt{2}}{\sqrt{1/4 + t^2}} (\widetilde{F}_0 \widetilde{U}_0^n \mathbf{1})(x) \quad \text{a.e.}$$
By Plancherel's theorem and $\frac{1}{2\pi}\int_{\mathbb{R}} \frac{2}{1/4 + t^2}\,dt = 2$, we obtain $\|\widetilde{F}\widetilde{U}^n g_0\|_{L^2(\Omega)} \le \sqrt{2}\,\|\widetilde{F}_0 \widetilde{U}_0^n \mathbf{1}\|_{L^2(0, 1)} \le \sqrt{2}\, C_0 \theta_*^n$. $\square$

---

### Proof of Theorem 2(1)
On $L^2(\Omega)$, $(V_a g)(x, s) = 2^{-1/2}(B_{L, a} g + B_{R, a} g)(x, s)$, where $B_{L, a}$ and $B_{R, a}$ are $L^2(\Omega)$-isometries with disjoint supports in $x$, so $V_a^* V_a = I$. To establish purity of $V_a$ and exponential decay of its Wold coefficients, we use a mixed-norm bound on $L^2(\Omega)$. For any exponent $q \in [1, \infty]$, define the mixed norm $\|h\|_{L^q_x(L^2_s)} := \big\|\,x \mapsto \|h(x, \cdot)\|_{L^2(\mathbb{R})}\,\big\|_{L^q(0, 1)}$. For every integer $r \ge 0$ and every $u \in L^2(\Omega)$,
$$(V_a^r u)(x, s) = 2^{-r/2} \sum_{w \in \{L, R\}^r} \ell_w^{-1/2} u\!\left(\psi_w^{-1}(x),\, s + \log \ell_w\right)\mathbf{1}_{I_w}(x),$$
where the $2^r$ open intervals $I_w = \psi_w((0, 1))$ partition $(0, 1)$ up to finitely many points and each affine map $\psi_w$ has slope $\ell_w = |I_w| = a^{n_L(w)}(1 - a)^{n_R(w)}$. By translation invariance of Lebesgue measure in $s \in \mathbb{R}$, for a.e. $x \in I_w$ we have $\|(V_a^r u)(x, \cdot)\|_{L^2(\mathbb{R})} = 2^{-r/2}\ell_w^{-1/2}\|u(\psi_w^{-1}(x), \cdot)\|_{L^2(\mathbb{R})}$. For any $q' \in [1, 2)$, raising to the power $q'$, integrating over $x \in (0, 1)$, and substituting $y = \psi_w^{-1}(x)$ ($dx = \ell_w\,dy$) on each $I_w$ yields
$$\|V_a^r u\|_{L^{q'}_x(L^2_s)}^{q'} = 2^{-r q'/2}\left(\sum_{w \in \{L, R\}^r} \ell_w^{1 - q'/2}\right)\|u\|_{L^{q'}_x(L^2_s)}^{q'} = \alpha_{a, q'}^{r q'} \|u\|_{L^{q'}_x(L^2_s)}^{q'} \le \alpha_{a, q'}^{r q'} \|u\|_{L^2(\Omega)}^{q'},$$
where $\alpha_{a, q'} := 2^{-1/2}\big(a^{1 - q'/2} + (1 - a)^{1 - q'/2}\big)^{1/q'}$ and the last step uses Hölder's inequality on $(0, 1)$ since $q' < 2$. Because $1 - q'/2 \in (0, 1/2]$ and $a \neq 1/2$, strict concavity of $t \mapsto t^{1 - q'/2}$ gives $a^{1 - q'/2} + (1 - a)^{1 - q'/2} < 2\cdot 2^{-(1 - q'/2)} = 2^{q'/2}$, hence $\alpha_{a, q'} \in (0, 1)$. For the conjugate exponent $q_* := q' / (q' - 1) \in (2, \infty]$ (with $q_* = \infty$ when $q' = 1$) and any $h \in L^2(\Omega)$ with $\|h\|_{L^{q_*}_x(L^2_s)} < \infty$, Cauchy–Schwarz in $s$ and Hölder in $x$ give
$$\|W_\perp V_a^{*r} h\|_{\mathcal{W}} \le \|V_a^{*r} h\|_{L^2(\Omega)} = \sup_{\|u\|_2 = 1} |\langle V_a^r u, h \rangle_{L^2(\Omega)}| \le \alpha_{a, q'}^r \|h\|_{L^{q_*}_x(L^2_s)} \qquad (\forall r \ge 0). \tag{6.2b}$$
Taking $q' = 1$, $q_* = \infty$ shows that $\|V_a^{*r} h\|_{L^2(\Omega)} \le \alpha_{a, 1}^r \|h\|_{L^\infty_x(L^2_s)} \to 0$ as $r \to \infty$ for every $h$ in the dense subspace $L^\infty_x(L^2_s) \cap L^2(\Omega)$ of $L^2(\Omega)$. Since $\|V_a^{*r}\| \le 1$ for all $r \ge 0$, it follows that $\lim_{r \to \infty} \|V_a^{*r} h\|_{L^2(\Omega)} = 0$ for every $h \in L^2(\Omega)$. If $h \in \bigcap_{r \ge 0} \mathrm{ran}(V_a^r)$, then $h = V_a^r u_r$ for each $r$ and $\|h\|_{L^2(\Omega)} = \|V_a^{*r} V_a^r u_r\|_{L^2(\Omega)} = \|V_a^{*r} h\|_{L^2(\Omega)} \to 0$, forcing $h = 0$. Thus $\bigcap_{r \ge 0} \mathrm{ran}(V_a^r) = \{0\}$, so $V_a$ is a pure unilateral shift isometry on $L^2(\Omega)$.

By the Wold decomposition, $L^2(\Omega) = \bigoplus_{r=0}^\infty V_a^r \mathcal{W}$ (orthogonal direct sum, $\mathcal{W} = (\mathrm{ran}\,V_a)^\perp$, $W_\perp = I - V_a V_a^*$), and the map $\mathcal{I} : L^2(\Omega) \to H^2(\mathbb{T}; \mathcal{W})$ given by $\mathcal{I}(h)(e^{i\theta}) = \widehat{h}(e^{i\theta}) = \sum_{r=0}^\infty e^{i r \theta} W_\perp V_a^{*r} h$ is a unitary isomorphism intertwining $V_a$ with multiplication by $e^{i\theta}$: $\widehat{V_a h}(e^{i\theta}) = e^{i\theta}\widehat{h}(e^{i\theta})$.

Writing $\widetilde{U}^{m+1} g_0 = V_a \widetilde{U}^m g_0 + \widetilde{F}\widetilde{U}^m g_0$, applying $\mathcal{I}$, dividing by $e^{i(m+1)\theta}$, and telescoping over $m = 0, \dots, n - 1$ gives
$$\widehat{\widetilde{U}^n g_0}(e^{i\theta}) = e^{i n \theta} \Phi_n(e^{i\theta}), \qquad \Phi_n(e^{i\theta}) := \widehat{g}_0(e^{i\theta}) + \sum_{m=0}^{n-1} e^{-i(m+1)\theta}\,\widehat{w_m}(e^{i\theta}), \tag{6.3}$$
where $w_m := \widetilde{F}\widetilde{U}^m g_0 \in L^2(\Omega)$.

**Exponential Wiener-algebra convergence.** For $g_0$, we have $\|g_0(x, \cdot)\|_{L^2(\mathbb{R})}^2 = \int_{-\log(1 - x)}^\infty 2 e^{-s}\,ds = 2(1 - x) \le 2$ for every $x \in (0, 1)$, so $\|g_0\|_{L^\infty_x(L^2_s)} = \sqrt{2}$ and (6.2b) with $q' = 1$ gives $\|W_\perp V_a^{*r} g_0\|_{\mathcal{W}} \le \sqrt{2}\,\alpha_{a, 1}^r$, which is summable in $r \ge 0$.

For $w_m = \widetilde{F}\widetilde{U}^m g_0$, let $\alpha \in (0, \min(1, 2/p'))$, $\eta > 0$, $C'_\eta < \infty$, and $\theta_* \in (0, 1)$ be the constants from the proof of Lemma 6.1, so that $h_m = \widetilde{U}_0^m \mathbf{1} \ge 0$ satisfies $\|h_m\|_{w_\alpha} \le C'_\eta (1 + \eta)^m$ and $\|h_m\|_{w_{\alpha, R}} := \left(\int_0^1 (1 - x)^{-\alpha} h_m(x)^2\,dx\right)^{1/2} \le C'_\eta (1 + \eta)^m$ for all $m \ge 0$. Set $\beta := \alpha / 2 \in (0, \min(1/2, 1/p'))$, $r_1 := (1 - \beta)^{-1}$, $q_* := (1/2 - \beta)^{-1}$, and $q' := q_* / (q_* - 1)$. Since $\beta < 1/p' = 1 - 1/p$, we have $1 < r_1 < p \le 2$ (hence $\|g\|_{L^{r_1}(0, 1)} \le \|g\|_{L^p(0, 1)}$), $q_* \in (2, \infty)$, $q' \in (1, 2)$, and $\frac{1}{r_1} + \frac{1}{2} = 1 + \frac{1}{q_*}$. In log coordinates $x = e^{-s}$ ($s > 0$) and $u = e^{-y}$ ($y > 0$), setting $G_\beta(w) := e^{(\beta - 1) w} g(e^{-w})\mathbf{1}_{w > 0}$ and $H_\beta(y) := e^{(\beta - 1/2) y} h_m(e^{-y})\mathbf{1}_{y > 0}$ gives the nonnegative convolution identity $e^{(\beta - 1/2) s}(U_0^L[g\,dv] h_m)(e^{-s}) = (G_\beta * H_\beta)(s)$ for $s > 0$. Because $(\beta - 1/2) q_* = -1$, $(\beta - 1) r_1 = -1$, and $2(\beta - 1/2) = \alpha - 1$, changing variables back to $(0, 1)$ and applying Young's convolution inequality yields
$$\|U_0^L[g\,dv] h_m\|_{L^{q_*}(0, 1)} = \|G_\beta * H_\beta\|_{L^{q_*}(\mathbb{R})} \le \|G_\beta\|_{L^{r_1}(\mathbb{R})}\|H_\beta\|_{L^2(\mathbb{R})} = \|g\|_{L^{r_1}(0, 1)}\|h_m\|_{w_\alpha} \le \|g\|_{L^p(0, 1)}\|h_m\|_{w_\alpha}.$$
By reflection $x \mapsto 1 - x$, the same argument gives $\|U_0^R[g\,dv] h_m\|_{L^{q_*}(0, 1)} \le \|g\|_{L^p(0, 1)}\|h_m\|_{w_{\alpha, R}}$. Since $0 \le w_m \in L^1(\Omega) \cap L^2(\Omega)$ (as $\|U_v h\|_{L^1(\Omega)} = (\sqrt{v} + \sqrt{1 - v})\|h\|_{L^1(\Omega)}$ for $h \ge 0$), Fubini's theorem implies $w_m(x, \cdot) \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ for a.e. $x \in (0, 1)$. Applying Plancherel's theorem in $s \in \mathbb{R}$ for a.e. $x \in (0, 1)$ together with the pointwise bound $|\widehat{w_m}(x, t)| \le \frac{\sqrt{2}}{\sqrt{1/4 + t^2}}(\widetilde{F}_0 h_m)(x)$ from Step 5 of Lemma 6.1 gives
$$\|w_m(x, \cdot)\|_{L^2(\mathbb{R})} = \left(\frac{1}{2\pi}\int_{\mathbb{R}} |\widehat{w_m}(x, t)|^2\,dt\right)^{1/2} \le \sqrt{2}\,(\widetilde{F}_0 h_m)(x) \qquad \text{for a.e. } x \in (0, 1).$$
Taking $L^{q_*}(0, 1)$ norms in $x$ yields
$$\|w_m\|_{L^{q_*}_x(L^2_s)} \le \sqrt{2}\,\|\widetilde{F}_0 h_m\|_{L^{q_*}(0, 1)} \le \frac{1 - \varepsilon}{\varepsilon}\|g\|_{L^p(0, 1)}\left(\|h_m\|_{w_\alpha} + \|h_m\|_{w_{\alpha, R}}\right) \le C_3 (1 + \eta)^m,$$
with $C_3 := \frac{2(1 - \varepsilon)}{\varepsilon}\|g\|_{L^p(0, 1)} C'_\eta < \infty$. By (6.2b) and Lemma 6.1, for all $m, r \ge 0$ we have both
$$\|W_\perp V_a^{*r} w_m\|_{\mathcal{W}} \le \|w_m\|_{L^2(\Omega)} \le \sqrt{2}\,C_0 \theta_*^m \qquad \text{and} \qquad \|W_\perp V_a^{*r} w_m\|_{\mathcal{W}} \le C_3 (1 + \eta)^m \alpha_{a, q'}^r.$$
Choose $\sigma \in (0, 1)$ small enough that $\tau := \theta_*^{1 - \sigma}(1 + \eta)^\sigma \in (0, 1)$. Taking the weighted geometric mean of the two bounds yields $\|W_\perp V_a^{*r} w_m\|_{\mathcal{W}} \le (\sqrt{2}\,C_0)^{1 - \sigma} C_3^\sigma\,\tau^m \alpha_{a, q'}^{\sigma r}$, and summing over $r \ge 0$ gives $\sum_{r=0}^\infty \|W_\perp V_a^{*r} w_m\|_{\mathcal{W}} \le C_2 \tau^m$ for all $m \ge 0$, where $C_2 := (\sqrt{2}\,C_0)^{1 - \sigma} C_3^\sigma / (1 - \alpha_{a, q'}^\sigma) < \infty$. Consequently, the Fourier series defining $\Phi_\infty(e^{i\theta})$ converges absolutely in the Wiener norm, $\Phi_\infty \in C(\mathbb{T}; \mathcal{W})$, and uniformly in $\theta \in \mathbb{T}$,
$$\sup_{\theta \in \mathbb{T}} \|\Phi_n(e^{i\theta}) - \Phi_\infty(e^{i\theta})\|_{\mathcal{W}} \le \frac{C_2}{1 - \tau}\,\tau^n, \qquad \sup_{n \ge 0,\; \theta \in \mathbb{T}} \|\Phi_n(e^{i\theta})\|_{\mathcal{W}} \le M_\Phi < \infty. \tag{6.4}$$

By unitarity of $\mathcal{I}$, $\|T_n^{(1)}\|_{\mathrm{HS}}^2 / (2\varepsilon^2)^n = \|\widetilde{U}^n g_0\|_{L^2(\Omega)}^2 = \int_{-\pi}^{\pi} \|\Phi_n(e^{i\theta})\|_{\mathcal{W}}^2\,\frac{d\theta}{2\pi} \to \int_{-\pi}^{\pi} \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^2\,\frac{d\theta}{2\pi} = c_{\mathrm{sup}} < \infty$. Because $g_0, V_a, \widetilde{F}$ are nonnegative and $\widetilde{F} g_0 \not\equiv 0$, we have $\|\widetilde{U}^{n+1} g_0\|^2 = \|\widetilde{U}^n g_0\|^2 + 2\langle V_a \widetilde{U}^n g_0, \widetilde{F}\widetilde{U}^n g_0 \rangle + \|\widetilde{F}\widetilde{U}^n g_0\|^2 \ge \|\widetilde{U}^n g_0\|^2$ for all $n \ge 0$, with strict inequality at $n = 0$ where $\|g_0\|^2 = 1$, so $c_{\mathrm{sup}} \ge \|\widetilde{U} g_0\|^2 > 1$. Finally, for every integer $k \ge 0$, the $k$-th Fourier coefficient of $\|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^2$ satisfies
$$\int_{-\pi}^{\pi} e^{i k \theta} \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^2\,\frac{d\theta}{2\pi} = \langle \Phi_\infty,\, e^{i k \theta}\Phi_\infty \rangle_{L^2(\mathbb{T}; \mathcal{W})} = \lim_{n \to \infty} \langle \widetilde{U}^n g_0,\, \widetilde{U}^{n + k} g_0 \rangle_{L^2(\Omega)} \in \mathbb{R},$$
because $\widetilde{U}^n g_0$ is real-valued. Since $\|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^2$ is real-valued, its $(-k)$-th Fourier coefficient is the complex conjugate of its $k$-th Fourier coefficient, hence also equals its $k$-th Fourier coefficient; thus $\theta \mapsto \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^2$ is even on $[-\pi, \pi]$. This proves Theorem 2(1). $\square$

---

### Proof of Theorem 2(2) and 2(3)
Fix an integer $d \ge 1$ and a real polynomial $P(z) = \sum_{j=0}^m p_j z^j$. By Lemma 1.2(3),
$$\frac{\|P(S) T_D\|_{\mathrm{HS}}^2}{(2\varepsilon^2)^D} = \|\Psi_{D, P}\|_{L^2(\Omega^d)}^2, \qquad \Psi_{D, P} := \sum_{j=0}^m p_j (\sqrt{2}\,\varepsilon)^j \sum_{n_1 + \cdots + n_d = D + j} \frac{(D + j)!}{n_1!\cdots n_d!} d^{-(D + j)} \bigotimes_{\ell=1}^d \widetilde{U}^{n_\ell} g_0.$$
Apply the unitary $d$-fold tensor Wold isomorphism $\mathcal{I}^{\otimes d} : L^2(\Omega^d) \to H^2(\mathbb{T}^d; \mathcal{W}^{\otimes d})$. By (6.3),
$$(\mathcal{I}^{\otimes d}\Psi_{D, P})(e^{i\theta_1}, \dots, e^{i\theta_d}) = \sum_{j=0}^m p_j (\sqrt{2}\,\varepsilon)^j \sum_{n_1 + \cdots + n_d = D + j} \frac{(D + j)!}{n_1!\cdots n_d!} d^{-(D + j)} \left(\prod_{\ell=1}^d e^{i n_\ell \theta_\ell}\right) \bigotimes_{\ell=1}^d \Phi_{n_\ell}(e^{i\theta_\ell}).$$
Define the asymptotic main term by replacing each $\Phi_{n_\ell}$ with $\Phi_\infty$: by the multinomial theorem,
$$\Psi^{\mathrm{main}}_{D, P}(e^{i\theta_1}, \dots, e^{i\theta_d}) := P\!\left(\frac{\sqrt{2}\,\varepsilon}{d}\sum_{\ell=1}^d e^{i\theta_\ell}\right)\left(\frac{1}{d}\sum_{\ell=1}^d e^{i\theta_\ell}\right)^D \bigotimes_{\ell=1}^d \Phi_\infty(e^{i\theta_\ell}).$$
By (6.4) and telescoping the $d$-fold tensor product, uniformly in $(\theta_1, \dots, \theta_d) \in \mathbb{T}^d$,
$$\left\|\bigotimes_{\ell=1}^d \Phi_{n_\ell}(e^{i\theta_\ell}) - \bigotimes_{\ell=1}^d \Phi_\infty(e^{i\theta_\ell})\right\|_{\mathcal{W}^{\otimes d}} \le M_\Phi^{d - 1} \frac{C_2}{1 - \tau}\sum_{\ell=1}^d \tau^{n_\ell}.$$
Averaging against the multinomial probabilities gives
$$\left\|\mathcal{I}^{\otimes d}\Psi_{D, P} - \Psi^{\mathrm{main}}_{D, P}\right\|_{L^2(\mathbb{T}^d; \mathcal{W}^{\otimes d})} \le C_P \left(\frac{d - 1 + \tau}{d}\right)^D = o\!\left(D^{-(d - 1)/4}\right), \tag{6.5}$$
since $\tau \in (0, 1)$ implies $\frac{d - 1 + \tau}{d} \in (0, 1)$.

Now compute $D^{(d - 1)/2} \|\Psi^{\mathrm{main}}_{D, P}\|_{L^2(\mathbb{T}^d; \mathcal{W}^{\otimes d})}^2$. If $d = 1$, there are no transverse coordinates and $\|\Psi^{\mathrm{main}}_{D, P}\|^2 = \int_{-\pi}^{\pi} |P(\sqrt{2}\,\varepsilon e^{i\theta})|^2 \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^2\,\frac{d\theta}{2\pi}$ immediately. For $d \ge 2$, change variables on $\mathbb{T}^d$ to $\theta := \theta_d \in [-\pi, \pi]$ and $\phi_\ell := \theta_\ell - \theta_d \in [-\pi, \pi]$ ($1 \le \ell \le d - 1$), which has unit Jacobian by periodicity. Setting $S(\phi) := \frac{1}{d}\left(1 + \sum_{\ell=1}^{d-1} e^{i\phi_\ell}\right)$, we have $\frac{1}{d}\sum_{\ell=1}^d e^{i\theta_\ell} = e^{i\theta} S(\phi)$ and
$$\|\Psi^{\mathrm{main}}_{D, P}\|^2 = \int_{[-\pi, \pi]^{d - 1}} |S(\phi)|^{2D} \left(\int_{-\pi}^{\pi} \left|P(\sqrt{2}\,\varepsilon e^{i\theta} S(\phi))\right|^2 \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^2 \prod_{\ell=1}^{d - 1} \|\Phi_\infty(e^{i(\theta + \phi_\ell)})\|_{\mathcal{W}}^2\,\frac{d\theta}{2\pi}\right) \frac{d\phi}{(2\pi)^{d - 1}}.$$
Expanding $|S(\phi)|^2$ directly gives the exact identity
$$|S(\phi)|^2 = 1 - \frac{2}{d^2}\left[\sum_{\ell=1}^{d - 1}(1 - \cos\phi_\ell) + \sum_{1 \le j < \ell \le d - 1}(1 - \cos(\phi_j - \phi_\ell))\right].$$
On $[-\pi, \pi]$, $1 - \cos u \ge \frac{2}{\pi^2} u^2$, so for every $\phi \in [-\pi, \pi]^{d - 1}$,
$$|S(\phi)|^2 \le 1 - \frac{4}{\pi^2 d^2}|\phi|^2 \le \exp\!\left(-\frac{4}{\pi^2 d^2}|\phi|^2\right).$$
Near $\phi = 0$, $1 - \cos u = \frac{1}{2} u^2 + O(u^4)$ yields
$$|S(\phi)|^2 = 1 - \frac{1}{d^2}\left[d\sum_{\ell=1}^{d-1} \phi_\ell^2 - \left(\sum_{\ell=1}^{d-1} \phi_\ell\right)^2\right] + O(|\phi|^4) = 1 - \phi^T Q_d \phi + O(|\phi|^4), \qquad Q_d := \frac{1}{d}\left(I_{d - 1} - \frac{1}{d}\mathbf{1}\mathbf{1}^T\right).$$
Here $Q_d \mathbf{1} = \frac{1}{d^2}\mathbf{1}$ and on $\mathbf{1}^\perp \subset \mathbb{R}^{d - 1}$ (of dimension $d - 2$, nontrivial for $d \ge 3$) $Q_d$ acts as multiplication by $\frac{1}{d}$, so $Q_d \succ 0$ and $\det Q_d = \frac{1}{d^2}\cdot\frac{1}{d^{d - 2}} = d^{-d}$. Substituting $\phi = u / \sqrt{D}$ ($d\phi = D^{-(d - 1)/2}\,du$), the integrand is dominated on $[-\pi\sqrt{D}, \pi\sqrt{D}]^{d - 1}$ by a constant multiple of $\exp(-\frac{4}{\pi^2 d^2}|u|^2)$ (using continuity and boundedness of $P$ and $\Phi_\infty$) and converges pointwise for every $u \in \mathbb{R}^{d - 1}$ to
$$e^{-u^T Q_d u}\int_{-\pi}^{\pi} \left|P(\sqrt{2}\,\varepsilon e^{i\theta})\right|^2 \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^{2d}\,\frac{d\theta}{2\pi}.$$
By dominated convergence,
$$\lim_{D \to \infty} D^{(d - 1)/2}\|\Psi^{\mathrm{main}}_{D, P}\|^2 = \left(\frac{1}{(2\pi)^{d - 1}}\int_{\mathbb{R}^{d - 1}} e^{-u^T Q_d u}\,du\right)\int_{-\pi}^{\pi} \left|P(\sqrt{2}\,\varepsilon e^{i\theta})\right|^2 \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^{2d}\,\frac{d\theta}{2\pi}.$$
Since $(2\pi)^{-(d - 1)}\int_{\mathbb{R}^{d - 1}} e^{-u^T Q_d u}\,du = (2\pi)^{-(d - 1)} \pi^{(d - 1)/2} (\det Q_d)^{-1/2} = \frac{d^{d/2}}{(4\pi)^{(d - 1)/2}}$, combining with (6.5) proves Theorem 2(2).

**Proof of Theorem 2(3).** Fix $d \ge 1$, $k \ge 0$, and $H \in \mathbb{R}[z]$ with $H(1) = 1$. For $0 \le r, s \le k$, define the $(k + 1) \times (k + 1)$ Gram matrices
$$(G_D)_{r, s} := \frac{\langle (H z^r)(S) T_D,\, (H z^s)(S) T_D \rangle_{\mathrm{HS}}}{(2\varepsilon^2)^D D^{-(d - 1)/2}\cdot \frac{d^{d/2}}{(4\pi)^{(d - 1)/2}}}, \qquad (G_\infty)_{r, s} := \int_{-\pi}^{\pi} |H(\sqrt{2}\,\varepsilon e^{i\theta})|^2 (\sqrt{2}\,\varepsilon e^{-i\theta})^r (\sqrt{2}\,\varepsilon e^{i\theta})^s \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^{2d}\,\frac{d\theta}{2\pi}.$$
By Part 2 and polarization, $G_D \to G_\infty$ entrywise as $D \to \infty$. Because $H \in \mathbb{R}[z]$ and $\theta \mapsto \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^2$ is even (Part 1), $|H(\sqrt{2}\,\varepsilon e^{i\theta})|^2 \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^{2d}$ is an even function of $\theta$, so $G_\infty$ is real symmetric. For any nonzero real vector $a = (a_0, \dots, a_k)^T$, letting $q(z) = \sum_{j=0}^k a_j z^j$,
$$a^T G_\infty a = \int_{-\pi}^{\pi} \left|H(\sqrt{2}\,\varepsilon e^{i\theta}) q(\sqrt{2}\,\varepsilon e^{i\theta})\right|^2 \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^{2d}\,\frac{d\theta}{2\pi}.$$
Since $\theta \mapsto \|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^2$ is continuous, nonnegative, and has integral $c_{\mathrm{sup}} > 1 > 0$, it is strictly positive on a nonempty open arc of $\mathbb{T}$, whereas the nonzero polynomial $w \mapsto H(\sqrt{2}\,\varepsilon w) q(\sqrt{2}\,\varepsilon w)$ has only finitely many zeros on $\mathbb{T}$. Hence $a^T G_\infty a > 0$, so $G_\infty$ is strictly positive definite.

By Lemma 4.1, $G_D$ is strictly positive definite for all $D \ge 1$. Minimizing $a^T G_D a$ subject to $\mathbf{1}^T a = 1$ gives $q^*_{D, k}$ with coefficient vector $a^*_D = \frac{G_D^{-1}\mathbf{1}}{\mathbf{1}^T G_D^{-1}\mathbf{1}} \to \frac{G_\infty^{-1}\mathbf{1}}{\mathbf{1}^T G_\infty^{-1}\mathbf{1}}$ and
$$\frac{V_{D, k}(H)}{(2\varepsilon^2)^D D^{-(d - 1)/2}\cdot \frac{d^{d/2}}{(4\pi)^{(d - 1)/2}}} = \frac{1}{\mathbf{1}^T G_D^{-1}\mathbf{1}} \longrightarrow \frac{1}{\mathbf{1}^T G_\infty^{-1}\mathbf{1}} = c^{\mathrm{sup}}_{d, k}(H) > 0.$$
Since $q \equiv 1$ is feasible for $\deg q \le k$, we have $0 < c^{\mathrm{sup}}_{d, k}(H) \le c^{\mathrm{sup}}_{d, 0}(H)$ and hence $V_{D, k}(H) / V_{D, 0}(H) \to c^{\mathrm{sup}}_{d, k}(H) / c^{\mathrm{sup}}_{d, 0}(H) \in (0, 1]$ as $D \to \infty$, whereas in the subcritical phase Theorem 1(2)(a) yields $V_{D, k}(H) / V_{D, 0}(H) \sim (\gamma_{k, m}/\gamma_{0, m})(C/D)^k$ and $V_{D, k}(H) / V_{D, 0}(1) = \Theta(D^{-(k + m)})$ with $m$ the multiplicity of the subcritical $A$ as a root of $H$. This proves Theorem 2(3). $\square$

---

## 7. Proof of Theorem 3 (Pure-Atom Splits $\nu = \delta_a$)

Fix any $a \in (0, 1)$ and let $\nu = \delta_a$.

**Part 1 (Exact asymptotic variance law).** In one dimension, the depth-$n$ partition tree $\mathcal{T}_n^{(1)}$ is deterministic with $2^n$ leaves, and $\mathcal{T}_{n+1}^{(1)}$ refines $\mathcal{T}_n^{(1)}$. Hence $T_n^{(1)} = \Pi_{\mathcal{T}_n^{(1)}}$ is an orthogonal projection of rank $2^n$ with $T_m^{(1)} T_n^{(1)} = T_{\min(m, n)}^{(1)}$, so
$$\langle T_m^{(1)},\, T_n^{(1)} \rangle_{\mathrm{HS}} = \mathrm{tr}\!\left(T_{\min(m, n)}^{(1)}\right) = 2^{\min(m, n)} \qquad \forall m, n \ge 0,$$
independent of $a \in (0, 1)$. In general dimension $d \ge 1$, the multinomial factorization of Lemma 1.2 gives
$$\langle T_{D_1}, T_{D_2} \rangle_{\mathrm{HS}} = \sum_{n_1 + \cdots + n_d = D_1}\sum_{n_1' + \cdots + n_d' = D_2} p_{D_1, N}\, p_{D_2, N'} \prod_{\ell=1}^d 2^{\min(n_\ell, n_\ell')}, \tag{7.1}$$
where $p_{D, N} := \frac{D!}{n_1!\cdots n_d!} d^{-D}$, which is manifestly independent of $a \in (0, 1)$.

Notice that $2^{\min(m, n)} = 2^{(m + n)/2}\cdot 2^{-|m - n|/2}$, and for all $k \in \mathbb{Z}$ the Poisson kernel identity at $r = 1/\sqrt{2}$ gives
$$2^{-|k|/2} = \int_{-\pi}^{\pi} e^{i k \theta} \frac{1 - 1/2}{|1 - e^{i\theta}/\sqrt{2}|^2}\,\frac{d\theta}{2\pi} = \int_{-\pi}^{\pi} \frac{e^{i k \theta}}{3 - 2\sqrt{2}\cos\theta}\,\frac{d\theta}{2\pi},$$
since $2|1 - e^{i\theta}/\sqrt{2}|^2 = 2(1 - \sqrt{2}\cos\theta + 1/2) = 3 - 2\sqrt{2}\cos\theta$. Substituting $2^{\min(n_\ell, n_\ell')} = 2^{(n_\ell + n_\ell')/2}\int_{-\pi}^{\pi} \frac{e^{i(n_\ell - n_\ell')\theta_\ell}}{3 - 2\sqrt{2}\cos\theta_\ell}\,\frac{d\theta_\ell}{2\pi}$ into (7.1) and summing over $N, N'$ via the multinomial theorem yields, for every real polynomial $P \in \mathbb{R}[z]$ and every integer $D \ge 0$, the exact identity
$$\frac{\|P(S) T_D\|_{\mathrm{HS}}^2}{2^D} = \int_{\mathbb{T}^d} \left|P\!\left(\frac{\sqrt{2}}{d}\sum_{\ell=1}^d e^{i\theta_\ell}\right)\right|^2 \left|\frac{1}{d}\sum_{\ell=1}^d e^{i\theta_\ell}\right|^{2D} \left(\prod_{\ell=1}^d \frac{1}{3 - 2\sqrt{2}\cos\theta_\ell}\right)\frac{d\theta}{(2\pi)^d}. \tag{7.2}$$
Applying the exact transverse-variable Laplace evaluation from the proof of Theorem 2(2) (with continuous positive weight $(3 - 2\sqrt{2}\cos\theta)^{-1}$ in place of $\|\Phi_\infty(e^{i\theta})\|_{\mathcal{W}}^2$ and $\varepsilon = 1$) gives
$$\lim_{D \to \infty} \frac{\|P(S) T_D\|_{\mathrm{HS}}^2}{2^D D^{-(d - 1)/2}} = \frac{d^{d/2}}{(4\pi)^{(d - 1)/2}} \int_{-\pi}^{\pi} \frac{\left|P(\sqrt{2}\,e^{i\theta})\right|^2}{(3 - 2\sqrt{2}\cos\theta)^d}\,\frac{d\theta}{2\pi},$$
proving Part 1.

**Part 2 (Exact Legendre-polynomial constant).** For any real $x > 1$ and integer $d \ge 1$, put $I_d(x) := \frac{1}{2\pi}\int_{-\pi}^{\pi} (x - \sqrt{x^2 - 1}\cos\theta)^{-d}\,d\theta$. For $|u| < x - \sqrt{x^2 - 1}$, summing the geometric series inside the integral (justified by uniform convergence) and applying the elementary contour integral $\frac{1}{2\pi}\int_{-\pi}^{\pi} (\alpha - \beta\cos\theta)^{-1}\,d\theta = (\alpha^2 - \beta^2)^{-1/2}$ for $\alpha > |\beta|$ gives
$$\sum_{d=1}^\infty I_d(x) u^{d - 1} = \frac{1}{2\pi}\int_{-\pi}^{\pi} \frac{d\theta}{(x - u) - \sqrt{x^2 - 1}\cos\theta} = \frac{1}{\sqrt{(x - u)^2 - (x^2 - 1)}} = \frac{1}{\sqrt{1 - 2 x u + u^2}} = \sum_{d=1}^\infty P_{d - 1}(x) u^{d - 1},$$
the standard generating function of the Legendre polynomials $P_n$. Comparing coefficients of $u^{d - 1}$ gives $I_d(x) = P_{d - 1}(x)$ for all $d \ge 1$. At $x = 3$, $\sqrt{x^2 - 1} = 2\sqrt{2}$, so
$$\int_{-\pi}^{\pi} \frac{1}{(3 - 2\sqrt{2}\cos\theta)^d}\,\frac{d\theta}{2\pi} = P_{d - 1}(3).$$
Direct evaluation gives $P_0(3) = 1$, $P_1(3) = 3$, $P_2(3) = \frac{1}{2}(3\cdot 3^2 - 1) = 13$, $P_3(3) = \frac{1}{2}(5\cdot 3^3 - 3\cdot 3) = 63$. Combining with Part 1 at $P \equiv 1$ proves Part 2.

**Part 3 (Exact finite-degree saturation at $k = d - 1$).** By the exact Gram-matrix convergence argument of Theorem 2(3) (with the strictly positive even weight $(3 - 2\sqrt{2}\cos\theta)^{-d}$), for every $k \ge 0$ we have $V_{D, k}(1) \sim \frac{d^{d/2}\, c^{\mathrm{atom}}_{d, k}}{(4\pi D)^{(d - 1)/2}}\, 2^D$, where $c^{\mathrm{atom}}_{d, 0} = P_{d - 1}(3)$ and $c^{\mathrm{atom}}_{d, k}$ is uniquely attained.

To evaluate $c^{\mathrm{atom}}_{d, k}$ for $k \ge d - 1$, let $q \in \mathbb{R}[z]$ be any polynomial of arbitrary degree with $q(1) = 1$, and define
$$f(w) := \frac{q(\sqrt{2}\,w)}{2^{d/2}(1 - w/\sqrt{2})^d}.$$
Since $1/\sqrt{2} < 1$, $f$ is holomorphic on a neighborhood of the closed unit disk $\overline{\mathbb{D}}$, so $f \in H^2(\mathbb{D})$ with squared Hardy norm
$$\|f\|_{H^2(\mathbb{D})}^2 = \int_{-\pi}^{\pi} |f(e^{i\theta})|^2\,\frac{d\theta}{2\pi} = \int_{-\pi}^{\pi} \frac{|q(\sqrt{2}\,e^{i\theta})|^2}{(3 - 2\sqrt{2}\cos\theta)^d}\,\frac{d\theta}{2\pi}.$$
Let $K(w) := \sum_{n=0}^\infty 2^{-n/2} w^n = (1 - w/\sqrt{2})^{-1} \in H^2(\mathbb{D})$. By Parseval's identity on $H^2(\mathbb{D})$, $\|K\|_{H^2(\mathbb{D})}^2 = \sum_{n=0}^\infty 2^{-n} = 2$ and $\langle K, f \rangle_{H^2(\mathbb{D})} = f(1/\sqrt{2}) = \frac{q(1)}{2^{d/2}(1 - 1/2)^d} = 2^{d/2}$. By the Cauchy–Schwarz inequality in $H^2(\mathbb{D})$,
$$\|f\|_{H^2(\mathbb{D})}^2 \ge \frac{|f(1/\sqrt{2})|^2}{\|K\|_{H^2(\mathbb{D})}^2} = \frac{2^d}{2} = 2^{d - 1},$$
with equality if and only if $f(w) = \frac{f(1/\sqrt{2})}{\|K\|^2} K(w) = 2^{d/2 - 1} (1 - w/\sqrt{2})^{-1}$, i.e., if and only if
$$q(\sqrt{2}\,w) = 2^{d - 1}(1 - w/\sqrt{2})^{d - 1} = (2 - \sqrt{2}\,w)^{d - 1},$$
which is equivalent to $q(z) = (2 - z)^{d - 1}$. Because $q^*(z) := (2 - z)^{d - 1}$ is a real polynomial of degree $d - 1$ with $q^*(1) = 1$, it is feasible whenever $k \ge d - 1$, yielding $c^{\mathrm{atom}}_{d, k} = 2^{d - 1}$ with unique limiting minimizer $q^*$ for every $k \ge d - 1$. In particular, for $d = 1$ we have $q^* \equiv 1$ and equality $P_0(3) = 2^0 = 1$, whereas for every $d \ge 2$ we have $\deg q^* = d - 1 \ge 1$ so $q^* \not\equiv 1$, and uniqueness of the $H^2(\mathbb{D})$ minimizer yields the strict inequality $P_{d - 1}(3) = c^{\mathrm{atom}}_{d, 0} > c^{\mathrm{atom}}_{d, d - 1} = 2^{d - 1}$. $\square$

---

## 8. Companion Computational Verification (`verify.py`)

Sections 1–7 establish Theorems 1–3 analytically and independently of any computation. The standalone script `verify.py` provides supplementary symbolic identities and finite-precision numerical diagnostics organized into four sections:

1. **Exact symbolic and rational algebra (Section 1 of `verify.py`).** Using SymPy and exact rational arithmetic, the script verifies the generalized Hermite polynomials $P_{k, m}$, their orthogonality and squared norms $\gamma_{k, m}$, the exact symbolic inversion of the limiting Gram matrix $M_\infty^{(m)}$ and optimal rescaled coefficients $a_{\infty, j}$, and the depth-independent penalty ratio $(2k + 2m - 1)!! / \gamma_{k, m}$ across all $m \in \{0, 1, 2, 3\}$ and $k \in \{0, \dots, 5\}$ (Theorem 1(2)); the covariance determinant $\det\Sigma$ and $m_0^T \Sigma^{-1} m_0 = \mu^2 / v$ for $d \in \{1, \dots, 5\}$ (Lemma 1.1); the transverse determinant $\det Q_d = d^{-d}$ for $d \in \{2, \dots, 6\}$ (Theorem 2(2)); the exact rational brackets and symbolic inequalities for the two-atom witness $a = 1/3$, $g \equiv 1$, $\varepsilon = 99/100$ (Theorem 1(3)); and the exact residue evaluation of the pure-atom Legendre constants $P_{d - 1}(3)$ and Hardy-space saturation $c^{\mathrm{atom}}_{d, k} = 2^{d - 1}$ at $q^*(z) = (2 - z)^{d - 1}$ for $d \in \{1, \dots, 4\}$ and $k \in \{d - 1, d, d + 1\}$ (Theorem 3).
2. **Scalar dominant-eigenvalue quadrature and Galerkin compression diagnostics (Section 2 of `verify.py`).** For Theorem 1(2), Gauss–Legendre quadratures evaluate the scalar dominant-eigenvalue integral obtained by omitting the nonconstant eigenfunction factor $\|\rho_\xi\|_2^2$ and the matching prefactor $\|\rho\|_2^{2d}$ (for uniform splits, $U_0 \mathbf{1}(x) = 4 - 2\sqrt{x} - 2\sqrt{1 - x}$ is nonconstant so $\|\rho\|_2^2 > 1$); these scalar diagnostics verify the asymptotic factor $\gamma_{k, m} C^{k + m}$ and the rescaled polynomial coefficients $a_{\infty, j}$ for $d = 1$ uniform splits ($m \in \{0, 1, 2\}$, $k \in \{0, 1, 2, 3\}$, $D = 10^7$) and for $d = 2$ asymmetric $\mathrm{Beta}(2, 5)$ splits ($m = 1$, $k \in \{0, 1, 2\}$, $D = 2 \times 10^6$). For Theorem 1(3), a piecewise-constant Galerkin compression on $N = 200$ uniform subintervals computes a lower-bound norm diagnostic for $\|U_0[\frac{1}{2}(\delta_{1/3} + \delta_{2/3})]\|$ consistent with the proved upper bound $\sqrt{(5 + 2\sqrt{2})/4}$ (without computing normalized iterates $A^{-n} U_0^n \mathbf{1}$).
3. **Finite-depth supercritical Monte Carlo diagnostic (Section 3 of `verify.py`).** For Theorem 2 in $d = 1$ with $a = 1/500$, $\varepsilon = 0.9$, and $g \equiv 1$, the depth-$9$ atom width $a^9 = 5.12 \times 10^{-25}$ is below the binary64 spacing $2^{-53}$ immediately below $1$ (and below $2^{-52}$). Tree-pair Monte Carlo at depths $D \in \{2, 4, 6, 8\}$ therefore represents every leaf endpoint through depth $D + 1$ as an exact rational numerator over the common denominator $(125 \cdot 2^{53})^{D + 1}$ (since $\mathrm{lcm}(500, 2^{53}) = 125 \cdot 2^{53}$), so every atom cut $1/500$ and dyadic uniform grid cut $u / 2^{53}$ ($1 \le u \le 2^{53} - 1$) is an exact zero-remainder division; this guarantees strictly positive leaf widths and zero rounding degeneracy for every possible draw at every tested depth (with leaf-pair overlaps accumulated in binary64). This finite-depth diagnostic illustrates values above $1$ and $V_{D, 1}(1)/V_{D, 0}(1) > 0.90$ without testing Wold or Wiener convergence, which are established analytically by Lemma 6.1 and Section 6.
4. **Finite-$D$ pure-atom numerical diagnostics (Section 4 of `verify.py`).** Distinct from the exact symbolic algebra of Section 1, this section runs finite-$D$ numerical diagnostics for Theorem 3: exact rational verification in $d = 1$ that $\langle T_{D_1}, T_{D_2} \rangle_{\mathrm{HS}} = 2^{\min(D_1, D_2)}$ for $a \in \{1/2, 1/3, 1/7\}$ and $0 \le D_1, D_2 \le 4$; floating-point binomial evaluation in $d = 2$ at $D = 200$ illustrating approach to $P_1(3) = 3$, saturation at $c^{\mathrm{atom}}_{2, 1} = c^{\mathrm{atom}}_{2, 2} = 2$, and $q^*_{D, k}(z) \to 2 - z$; and a finite Fourier-grid ($M = 128$) floating-point evaluation of (7.2) in $d = 3$ at $D = 80$ illustrating approach to $P_2(3) = 13$ and saturation at $c^{\mathrm{atom}}_{3, 2} = c^{\mathrm{atom}}_{3, 3} = 4$ with $q^*_{D, 2}, q^*_{D, 3} \to (2 - z)^2$.
