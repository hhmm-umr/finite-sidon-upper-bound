# An Exact Closed-Form Upper Bound for Finite Sidon Sets (Ben Green's Open Problem #31)

[![Palomar Registry](https://img.shields.io/badge/Palomar-PALOMAR--2026--12--05--000029-brightgreen)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000029&version=1)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24852846.svg)](https://doi.org/10.5281/zenodo.24852846)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-lightgrey)](LICENSE)

## Abstract & Main Result

A subset $`A \subseteq \{1, \dots, N\}`$ is a **Sidon set** (or $`B_2`$-sequence) if all pairwise sums $`a + b`$ ($`a, b \in A`$, $`a \le b`$) are distinct. Let $`F(N)`$ denote the maximum cardinality of a Sidon subset of $`\{1, \dots, N\}`$.

Classical work of Erdős and Turán (1941) and Lindström (1969) established $`F(N) \le N^{1/2} + N^{1/4} + 1`$. Ben Green's Open Problem #31 (closely related to Erdős Problem #30) asks for improvements to the lower-order $`N^{1/4}`$ term. Over the past few years, the leading coefficient $`\gamma`$ in $`F(N) \le N^{1/2} + \gamma N^{1/4} + O(1)`$ was lowered to $`0.998`$ by Balogh, Füredi, and Roy (2023), to $`0.98183`$ by Carter, Hunter, and O'Bryant (2025), and most recently to $`0.94349\ldots`$ by Hou and Zhao (2026) via computer-assisted 8-component vector-valued smoothing.

We give an **independent, completely elementary, closed-form analytic proof using no computer-assisted finite certificates** that attains the exact constant $`\frac{2\sqrt{2}}{3} = \sqrt{\frac{8}{9}} = 0.94280904\ldots < 0.94349`$ directly for all $`N \ge 10^7`$:

> **Theorem 1 (Explicit Closed-Form Upper Bound).**
> For every integer $`N \ge 10^7`$, the largest Sidon subset of $`\{1, \dots, N\}`$ satisfies $`F(N) \le N^{1/2} + \frac{2\sqrt{2}}{3}\,N^{1/4} + \frac{4}{9}`$.

```math
F(N) \le N^{1/2} + \frac{2\sqrt{2}}{3}\,N^{1/4} + \frac{4}{9} \qquad (N \ge 10^7).
```

Since $`8 \cdot 10^{10} < 9 \cdot 94349^2 = 80{,}115{,}604{,}209`$, we have $`\frac{2\sqrt{2}}{3} < 0.94349`$, so taking the explicit closed-form answer function

```math
a(N) := \sqrt{N} + \frac{2\sqrt{2}}{3}\,N^{1/4} + \frac{4}{9}
```

resolves both `Green31.green_31.variants.upper_eventually` and `Green31.green_31.upper` affirmatively. Lean 4 mechanically verifies Theorem 1 (`sidon_upper_bound`) together with all three asymptotic formulations (`Green31.green_31.variants.upper_eventually`, `Green31.green_31_upper_eventually_exists`, and `Green31.green_31.upper`). Separately, an informal remark below (not mechanized in Lean) argues that $`\frac{2\sqrt{2}}{3}`$ is the continuous infimum of the vector-valued smoothing framework over $`L^2([0, 1])`$ kernel families $`\{f_j\}`$ normalized by $`\sum_j (\int_0^1 f_j)^2 = 1`$ with admissible boundary weights satisfying $`\Phi(s) \ge 1`$ for all $`s \ge 0`$.

The proof uses only first-year calculus and Cauchy–Schwarz, combining:

1. The uniform renewal function $`U(x)`$ solving the differential-delay equation $`U'(x) = U(x) - U(x - 1)`$, together with two exact conserved integral identities and an elementary contraction proof of $`\lvert U(x) - (2x + 2/3) \rvert \le 3 \cdot 2^{-x}`$;
2. A continuous family of symmetric boxcar kernels $`f_r(t) = \mathbf{1}_{[(1-r)/2, (1+r)/2]}(t)`$ weighted by $`4r\,dr`$ and paired with the renewal boundary weight $`\psi_r(u) = \frac{1}{2}(U(u - \frac{1-r}{2}) - U(u - \frac{1+r}{2}))`$, yielding the exact constant boundary overlap identity $`\Phi(s) \equiv 1`$ for all $`s \ge 0`$ and exact boundary $`L^2`$-energy $`\alpha = \frac{2}{3} + O(2^{-R})`$;
3. Exact autocorrelation kernel $`G(u) = \frac{2}{3}(2 - 3\lvert u \rvert + \lvert u \rvert^3)\mathbf{1}_{\lvert u \rvert \le 1}`$ whose discrete sum over $`1 \le d \le M`$ evaluates in closed form;
4. Cauchy–Schwarz on $`[0, 1] \times [0, T]`$ with weight $`4r\,dr\,dx`$, the elementary Erdős–Turán bound $`\lvert A \rvert - 1 \le \sqrt{2N}`$, and completing the square.

Every step of the proof is formally verified in **Lean 4 (`v4.36.0`)** with **Mathlib (`v4.36.0`)**, with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero compiler warnings** (`lake --wfail build`), no heartbeat or recursion-depth overrides, and strictly the three standard axioms `[propext, Classical.choice, Quot.sound]`.

### Headline Formalized Theorems

| Theorem | Module | Mathematical Statement |
| :--- | :--- | :--- |
| `sidon_upper_bound` | [`SidonUpperBound.lean`](SidonUpperBound.lean) | For every integer $`N \ge 10^7`$, $`F(N) \le \sqrt{N} + \frac{2\sqrt{2}}{3} N^{1/4} + \frac{4}{9}`$. |
| `Green31.green_31.variants.upper_eventually` | [`SidonUpperBound.lean`](SidonUpperBound.lean) | **Ben Green's Open Problem #31 (eventual form):** $`F(N) \le a(N)`$ eventually, with $`a(N) - \sqrt{N} \le c N^{1/4} + C`$ for $`c = \frac{2\sqrt{2}}{3} < 0.94349`$ and $`C = \frac{4}{9}`$. |
| `Green31.green_31.upper` | [`SidonUpperBound.lean`](SidonUpperBound.lean) | **Ben Green's Open Problem #31 (infinitely-often form):** implied directly by the eventual bound. |
| `Green31.green_31_upper_eventually_exists` | [`SidonUpperBound.lean`](SidonUpperBound.lean) | Existential formulation asserting existence of an explicit bound $`a : \mathbb{N} \to \mathbb{R}`$ beating $`0.94349`$. |
| `SidonUpperBound.hasDerivAt_U` | [`Renewal.lean`](SidonUpperBound/Renewal.lean) | **Lemma 1:** $`U'(x) = U(x) - U(x - 1)`$ for all $`x > 0, x \ne 1`$. |
| `SidonUpperBound.renewal_F1`, `renewal_F2` | [`Renewal.lean`](SidonUpperBound/Renewal.lean) | **Lemma 2(1):** Exact conserved quantities $`U(x) - \int_{x-1}^x U(u)\,du = 1`$ and $`\int_0^1 t\,U(x - 1 + t)\,dt = x`$ for all $`x \ge 1`$. |
| `SidonUpperBound.abs_U'_sub_two_le`, `abs_U_sub_linear_le` | [`Renewal.lean`](SidonUpperBound/Renewal.lean) | **Lemma 2(2–3):** $`\lvert U'(x) - 2 \rvert \le 2 \cdot 2^{-x}`$, $`U'(x) > 0`$, and $`\lvert U(x) - (2x + 2/3) \rvert \le 3 \cdot 2^{-x}`$ for all $`x \ge 0`$. |
| `SidonUpperBound.Phi_eq_one` | [`Kernel.lean`](SidonUpperBound/Kernel.lean) | **Lemma 3:** $`\Phi(s) = \int_0^1 4r \left(\int_0^1 \psi_r(s + t) f_r(t)\,dt\right) dr = 1`$ for all $`s \ge 0`$. |
| `SidonUpperBound.boundary_L2_bound` | [`Kernel.lean`](SidonUpperBound/Kernel.lean) | **Lemma 4:** $`2 \int_0^1 4r \left(\int_0^R \psi_r(u)^2\,du\right) dr - (2R - 1) \le \frac{2}{3} + 61 \cdot 2^{-R}`$ for all $`R \ge 4`$. |
| `SidonUpperBound.erdos_turan_bound` | [`SidonL2.lean`](SidonUpperBound/SidonL2.lean) | Elementary Erdős–Turán estimate $`\lvert A \rvert - 1 \le \sqrt{2N}`$ for Sidon $`A \subseteq \{1, \dots, N\}`$. |
| `SidonUpperBound.innerNu_w_S` | [`SidonL2.lean`](SidonUpperBound/SidonL2.lean) | **Step 1:** Exact weighted inner product $`\langle w, S \rangle_\nu = \lvert A \rvert M`$. |
| `SidonUpperBound.innerNu_S_S_le` | [`SidonL2.lean`](SidonUpperBound/SidonL2.lean) | **Step 2:** Exact upper bound $`\lVert S \rVert_\nu^2 \le M^2 + \frac{4}{3}(\lvert A \rvert - 1)M + \frac{1}{3}`$. |
| `SidonUpperBound.innerNu_w_w_le` | [`SidonL2.lean`](SidonUpperBound/SidonL2.lean) | **Step 3:** Exact upper bound $`\lVert w \rVert_\nu^2 \le N - 1 + \frac{2}{3}M + 205\,T \cdot 2^{-R}`$. |
| `SidonUpperBound.algebraic_sidon_bound` | [`Algebra.lean`](SidonUpperBound/Algebra.lean) | **Step 4:** Finite-$`N`$ tail estimate $`\varepsilon_N < 0.003`$ and completing the square for all $`N \ge 10^7`$. |

---

## Context & Historical Progression

The following table summarizes the progression of upper bounds $`F(N) \le N^{1/2} + \gamma N^{1/4} + O(1)`$ for finite Sidon sets in $`\{1, \dots, N\}`$:

| Reference | Constant $`\gamma`$ | Method |
| :--- | :--- | :--- |
| Erdős–Turán (1941) / Lindström (1969) | $`1.00000`$ | Single boxcar smoothing ($`L^2`$ / double counting) |
| Balogh–Füredi–Roy (2023) | $`0.99800`$ | Asymmetric edge weighting of intervals |
| Carter–Hunter–O'Bryant (2025) | $`0.98183`$ | Optimized scalar smoothing + boundary weights |
| Hou–Zhao (Jul 2026, arXiv) | $`0.94349\ldots`$ | 8-component vector-valued smoothing (computer-assisted) |
| Madeiros (Aug 2026, forum note) | $`0.943244\ldots`$ | Finite rational certificate ($`m = 32`$, $`L = 5`$) in the Hou–Zhao framework |
| Akwei (Oct 2026, forum note) | $`0.942809522\ldots`$ | Finite rational certificate ($`m = 512`$, $`L = 8`$) + note on the $`\frac{2\sqrt{2}}{3}`$ limit |
| **This repository** | $`\frac{2\sqrt{2}}{3} = 0.94280904\ldots`$ | **Exact continuous boxcar family + uniform renewal weight (elementary, attains sharp constant directly for all $`N \ge 10^7`$, full Lean 4 proof)** |

---

## Mathematical Proof Overview

### 1. The Uniform Renewal Function (Lemmas 1–2)

Define $`U : \mathbb{R} \to \mathbb{R}`$ by $`U(x) = 0`$ for $`x < 0`$ and, for $`x \ge 0`$,

```math
U(x) := \sum_{k=0}^{\lfloor x \rfloor} \frac{(-1)^k (x - k)^k}{k!} e^{x - k}.
```

Writing $`U(x)`$ locally on $`(-\infty, M)`$ as a finite sum of truncated terms $`u_k(x)`$ supported on $`[k, \infty)`$ immediately shows that $`U`$ is continuous on $`[0, \infty)`$, $`C^1`$ on $`(0, 1) \cup (1, \infty)`$, and satisfies the differential-delay equation

```math
U'(x) = U(x) - U(x - 1) \qquad (x > 0,\; x \neq 1),
```

where we extend the notation $`U'(x) := U(x) - U(x - 1)`$ to all $`x \in \mathbb{R}`$.

> **Lemma 2 (Conserved Quantities & Exponential Convergence).**
> 1. For all $`x \ge 1`$, $`U(x) - \int_{x - 1}^x U(u)\,du = 1`$ and $`\int_0^1 t\,U(x - 1 + t)\,dt = x`$.
> 2. For all $`x \ge 0`$, $`\lvert U'(x) - 2 \rvert \le 2^{-\lfloor x \rfloor} \le 2 \cdot 2^{-x}`$, and in particular $`U'(x) > 0`$ (so $`U`$ is monotone increasing on $`\mathbb{R}`$).
> 3. For all $`x \ge 0`$, $`\lvert U(x) - (2x + \frac{2}{3}) \rvert \le 3 \cdot 2^{-x}`$.

*Proof sketch.* Differentiating $`F_1(x) = U(x) - \int_{x-1}^x U(u)\,du`$ gives $`F_1'(x) = 0`$ with $`F_1(1) = e - (e - 1) = 1`$, and differentiating $`F_2(x) = \int_{x-1}^x (u - x + 1) U(u)\,du`$ gives $`F_2'(x) = F_1(x) = 1`$ with $`F_2(1) = \int_0^1 t e^t\,dt = 1`$. Setting $`v(x) := U'(x) - 2`$, FTC and integration by parts yield $`\int_0^1 v(x - 1 + t)\,dt = v(x)`$ and $`\int_0^1 t\,v(x - 1 + t)\,dt = 0`$ for all $`x \ge 1`$, hence

```math
v(x) = \int_0^1 (1 - 2t)\,v(x - 1 + t)\,dt.
```

Since $`\int_0^1 \lvert 1 - 2t \rvert\,dt = \frac{1}{2}`$, taking the maximum $`M_n = \max_{x \in [n, n + 1]} \lvert v(x) \rvert`$ gives $`M_n \le \frac{1}{2}\max(M_{n-1}, M_n) \implies M_n \le \frac{1}{2}M_{n-1}`$. Starting from $`M_0 = 1`$ yields $`M_n \le 2^{-n}`$ by induction. Integrating $`v(u)`$ from $`x`$ to $`y`$ and substituting into $`F_2(y) = y`$ forces $`\lvert U(y) - (2y + \frac{2}{3}) \rvert \le 6 \cdot 2^{-y}`$; letting $`y \to \infty`$ with $`2 / \ln 2 < 3`$ (from $`e^2 < 8`$) gives Lemma 2(3).

### 2. Boxcar Kernel, Boundary Identity, and Energy (Lemmas 3–4)

For $`r \in [0, 1]`$ and $`u \in \mathbb{R}`$, define the symmetric boxcar kernel and boundary weight

```math
f_r(t) := \mathbf{1}_{[(1 - r)/2,\, (1 + r)/2]}(t), \qquad \psi_r(u) := \frac{1}{2}\left(U\Bigl(u - \frac{1 - r}{2}\Bigr) - U\Bigl(u - \frac{1 + r}{2}\Bigr)\right).
```

> **Lemma 3 (Exact Boundary Constant Identity).**
> For every real $`s \ge 0`$, $`\Phi(s) = 1`$, where

```math
\Phi(s) := \int_0^1 4r \left(\int_0^1 \psi_r(s + t)\,f_r(t)\,dt\right) dr = 1.
```

Writing $`A(r) = \int_s^{s+r} U(y)\,dy`$ and $`B(r) = \int_{s-r}^s U(z)\,dz`$, 1D integration by parts on $`(r^2 - 1)A(r)`$ and $`(r^2 - 1)B(r)`$ (avoiding any 2D Fubini swap) reduces $`\Phi(s)`$ to

```math
\Phi(s) = \int_0^1 (1 - 2t)\,U(s + t)\,dt + \int_0^1 (2t - t^2)\,U'(s + t)\,dt = U(s + 1) - \int_s^{s + 1} U(u)\,du = 1
```

after a second 1D integration by parts and Lemma 2(1).

> **Lemma 4 (Exact Boundary $`L^2`$-Energy).**
> For every real $`R \ge 4`$,

```math
2 \int_0^1 4r \left(\int_0^R \psi_r(u)^2\,du\right) dr - (2R - 1) \le \frac{2}{3} + 61 \cdot 2^{-R}.
```

Integrating $`\Phi(s) \equiv 1`$ against $`\delta_0 + U'(s)\,ds`$ on $`[0, R]`$ gives $`U(R) = \Phi(0) + \int_0^R U'(s)\Phi(s)\,ds`$. Swapping the outer $`s`$ and $`r`$ integrals on $`[0, 1] \times [0, 1]`$ and $`[1, R] \times [0, 1]`$, and differentiating the inner identity in $`R`$ for each fixed $`r \in [0, 1]`$, yields

```math
U(R) = 2 \int_0^1 4r \left(\int_0^R \psi_r(u)^2\,du\right) dr + \mathrm{Tail}(R),
```

where the boundary tail satisfies $`\mathrm{Tail}(R) = 1 + O(2^{-R})`$ with explicit error bound $`\lvert \mathrm{Tail}(R) - 1 \rvert \le 58 \cdot 2^{-R}`$ for $`R \ge 4`$. Combining with $`U(R) \le 2R + \frac{2}{3} + 3 \cdot 2^{-R}`$ establishes Lemma 4.

### 3. Sidon $`L^2(\Omega, \nu)`$ Bounds and Completing the Square (Steps 1–4)

Given a Sidon set $`A \subseteq \{1, \dots, N\}`$ of size $`k = \lvert A \rvert`$, set $`M := \lfloor \sqrt{2}\,N^{3/4} \rfloor`$, $`T := N - 1 + M`$, and $`R := T / M`$. On $`\Omega = [0, 1] \times [0, T]`$ with weighted inner product $`\langle g, h \rangle_\nu = \int_0^1 4r \left(\int_0^T g_r(x) h_r(x)\,dx\right) dr`$, define

```math
S_r(x) := \sum_{a \in A} f_r\Bigl(\frac{x - (a - 1)}{M}\Bigr), \qquad w_r(x) := \psi_r\Bigl(\frac{x}{M}\Bigr) + \psi_r\Bigl(\frac{T - x}{M}\Bigr) - r.
```

- **Step 1 (Exact inner product):** By symmetry $`f_r(1 - t) = f_r(t)`$ and Lemma 3, every atom $`a \in A`$ contributes $`M(\Phi(\frac{a-1}{M}) + \Phi(\frac{N-a}{M}) - 1) = M`$, so $`\langle w, S \rangle_\nu = k M`$ with zero error.
- **Step 2 (Exact $`\lVert S \rVert_\nu^2`$ bound):** Pairwise overlaps integrate to $`M \cdot G(\frac{b - a}{M})`$ where $`G(u) = \frac{2}{3}(2 - 3\lvert u \rvert + \lvert u \rvert^3)\mathbf{1}_{\lvert u \rvert \le 1} \ge 0`$. Since $`A`$ is Sidon, positive differences are distinct, giving

```math
\lVert S \rVert_\nu^2 \le M\left(\frac{4}{3}k + 2\sum_{d=1}^{M} G\Bigl(\frac{d}{M}\Bigr)\right) = M^2 + \frac{4}{3}(k - 1)M + \frac{1}{3}.
```

- **Step 3 (Exact $`\lVert w \rVert_\nu^2`$ bound):** Expanding $`w_r(x)^2 = \psi_r(\frac{x}{M})^2 + \psi_r(\frac{T - x}{M})^2 - r^2 + 2\,\delta_r(\frac{x}{M})\delta_r(\frac{T - x}{M})`$ with $`\lvert \delta_r(u) \rvert \le 6 \cdot 2^{-u}`$ and applying Lemma 4 gives

```math
\lVert w \rVert_\nu^2 \le N - 1 + \frac{2}{3}M + 205\,T \cdot 2^{-R}.
```

- **Step 4 (Cauchy–Schwarz & completing the square):** For $`N \ge 10^7`$, setting $`q := N^{1/4} \ge 56.2`$, the monotonicity of $`x \mapsto x^4 \cdot 2^{-x/\sqrt{2}}`$ gives $`\varepsilon_N := 205\,T \cdot 2^{-R} < 0.003`$. Applying $`\langle w, S \rangle_\nu^2 \le \lVert w \rVert_\nu^2 \lVert S \rVert_\nu^2`$ together with the elementary Erdős–Turán bound $`k - 1 \le \sqrt{2N}`$ and completing the square yields

```math
\left(k - \frac{\sqrt{2}}{3}q - \frac{4}{9}\right)^2 < \left(q^2 + \frac{\sqrt{2}}{3}q\right)^2,
```

whence $`k < q^2 + \frac{2\sqrt{2}}{3}q + \frac{4}{9} = \sqrt{N} + \frac{2\sqrt{2}}{3}N^{1/4} + \frac{4}{9}`$.

### Informal Remark: Sharpness Within Vector-Valued Smoothing (Not Mechanized in Lean)

The constant $`\frac{2\sqrt{2}}{3}`$ is the **exact sharp continuous infimum** of the entire vector-valued smoothing method. For any family of smoothing kernels $`\{f_j\}`$ supported on $`[0, 1]`$ normalized by $`\sum_j (\int_0^1 f_j)^2 = 1`$ with diagonal energy $`E_0 = \sum_j \int_0^1 f_j^2`$ and boundary weights $`\{\psi_j\}`$ satisfying $`\Phi(s) = \sum_j \int_0^1 \psi_j(s + t) f_j(t)\,dt \ge 1`$ for all $`s \ge 0`$, integrating $`\Phi(s) \ge 1`$ against the nonnegative renewal measure $`dU(s) = \delta_0(s) + U'(s)\,ds`$ and applying Cauchy–Schwarz shows that the symmetrized dual operator has exact diagonal cancellation and reduces identically to the constant kernel $`\frac{2\sqrt{2}}{3}`$, forcing $`\gamma = \sqrt{\alpha E_0} \ge \frac{2\sqrt{2}}{3}`$.

---

## Formalization Architecture & Verification

### Module Dependency Structure

The Mermaid diagram below matches the exact direct `public import` graph of the Lean 4 library:

```mermaid
flowchart LR
    Defs["SidonUpperBound.Defs"] --> SidonL2["SidonUpperBound.SidonL2"]
    Defs --> Root["SidonUpperBound"]
    Renewal["SidonUpperBound.Renewal"] --> Kernel["SidonUpperBound.Kernel"]
    Renewal --> Algebra["SidonUpperBound.Algebra"]
    Renewal --> Root
    Kernel --> SidonL2
    Kernel --> Root
    Algebra --> Root
    SidonL2 --> Root
```

| Module | Lines | Contents |
| :--- | ---: | :--- |
| [`SidonUpperBound/Defs.lean`](SidonUpperBound/Defs.lean) | 68 | Verbatim definitions of `IsSidon`, `Finset.maxSidonSubsetCard`, `Green31.F`, `Green31.green_31.upper.answer`, and `Green31.green_31.variants.upper_eventually.answer`. |
| [`SidonUpperBound/Renewal.lean`](SidonUpperBound/Renewal.lean) | 1048 | Piecewise FTC helpers (`integral_eq_sub_of_hasDerivAt_except`, `eq_of_hasDerivAt_zero_except₂`), uniform renewal function `U` and delay difference `U'`, Lemma 1 (`hasDerivAt_U`), and Lemma 2 (`renewal_F1`, `renewal_F2`, `abs_U'_sub_two_le`, `U'_pos`, `monotone_U`, `abs_U_sub_linear_le`). |
| [`SidonUpperBound/Kernel.lean`](SidonUpperBound/Kernel.lean) | 1148 | Boxcar kernel `f`, boundary weight `psi`, deviation `delta`, overlap functional `Phi`, Lemma 3 (`Phi_eq_one` via 1D integration by parts), Lemma 4 (`boundary_L2_bound` via differentiation in `R` and compact-rectangle Fubini), and global decay bound (`abs_delta_le`). |
| [`SidonUpperBound/SidonL2.lean`](SidonUpperBound/SidonL2.lean) | 1439 | Elementary Erdős–Turán bound (`erdos_turan_bound`), 5-line discriminant Cauchy–Schwarz (`innerNu_cauchy_schwarz`), Step 1 (`innerNu_w_S`), exact autocorrelation kernel `kernelG` and Step 2 (`innerNu_S_S_le`), Step 3 (`innerNu_w_w_le`), and combined inequality (`sidon_L2_inequality`). |
| [`SidonUpperBound/Algebra.lean`](SidonUpperBound/Algebra.lean) | 461 | Scale bounds (`scale_bounds`), exponential tail estimate (`eps_lt`: $`205\,T \cdot 2^{-R} < 0.003`$), Step 4 completing-the-square deduction (`algebraic_sidon_bound`), and exact inequality `two_sqrt_two_div_three_lt` ($`\frac{2\sqrt{2}}{3} < 0.94349`$). |
| [`SidonUpperBound.lean`](SidonUpperBound.lean) | 104 | Root library barrel exporting `sidon_upper_bound`, `Green31.green_31_upper_eventually_exists`, `Green31.green_31.variants.upper_eventually`, and `Green31.green_31.upper`. |

### Lean 4 Verification Guarantees

- **Zero `sorry` / `admit`**: Every definition, lemma, and theorem is completely proved (97 declarations across 6 modules, 4,268 total lines).
- **Zero `native_decide`**: No external evaluator or compiler trust assumptions.
- **Zero option overrides**: Compiles with default `maxHeartbeats` and `maxRecDepth` and zero linter suppressions; every file uses `module` and `@[expose] public section` with targeted Mathlib submodule imports only.
- **Zero warnings**: Passes `lake --wfail build` cleanly with `autoImplicit = false` and `relaxedAutoImplicit = false`.
- **Standard axioms only**: Exact `#print axioms` output for all headline declarations (and programmatically verified across all 97 declarations in the library):

```text
'SidonUpperBound.hasDerivAt_U' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonUpperBound.renewal_F1' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonUpperBound.renewal_F2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonUpperBound.abs_U'_sub_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonUpperBound.abs_U_sub_linear_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonUpperBound.Phi_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonUpperBound.boundary_L2_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonUpperBound.erdos_turan_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonUpperBound.innerNu_w_S' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonUpperBound.innerNu_S_S_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonUpperBound.innerNu_w_w_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonUpperBound.sidon_L2_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonUpperBound.algebraic_sidon_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'sidon_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green31.green_31_upper_eventually_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green31.green_31.variants.upper_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green31.green_31.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Building & Reproducing Locally

Requires [elan](https://github.com/leanprover/elan) with Lean `v4.36.0` (configured automatically via `lean-toolchain`) and Mathlib `v4.36.0`:

```bash
lake exe cache get
lake --wfail build
```

To verify axioms directly after building:

```bash
lake env lean --stdin <<'EOF'
import SidonUpperBound
#print axioms sidon_upper_bound
#print axioms Green31.green_31_upper_eventually_exists
#print axioms Green31.green_31.variants.upper_eventually
#print axioms Green31.green_31.upper
EOF
```

---

## References

- J. Balogh, Z. Füredi, and S. Roy, "An upper bound on the size of Sidon sets," *The American Mathematical Monthly* **130** (2023), no. 5, 437–445.
- T. F. Bloom, "Erdős Problems — Problem #30," [erdosproblems.com/30](https://www.erdosproblems.com/30), and [Discussion Thread #30](https://www.erdosproblems.com/forum/thread/30) (including unrefereed finite-certificate notes by J. Madeiros, Aug 2026, and J. Akwei, Oct 2026).
- D. Carter, Z. Hunter, and K. O'Bryant, "On the diameter of finite Sidon sets," *Acta Mathematica Hungarica* **175** (2025), no. 1, 108–126.
- G. D. Cohen, S. Litsyn, and G. Zémor, "Binary $`B_2`$-sequences: a new upper bound," *Journal of Combinatorial Theory, Series A* **94** (2001), 152–155.
- P. Erdős and P. Turán, "On a problem of Sidon in additive number theory, and on some related problems," *Journal of the London Mathematical Society* **16** (1941), no. 4, 212–215.
- B. Green, "The number of squares and $`B_h[g]`$ sets," *Acta Arithmetica* **100** (2001), no. 4, 365–390.
- B. Green, "100 Open Problems — Problem #31," [people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf).
- J. Hou and H. Zhao, "An Improved Upper Bound for Finite Sidon Sets via Vector-Valued Smoothing," [arXiv:2607.01169](https://arxiv.org/abs/2607.01169) (2026).
- B. Lindström, "An inequality for $`B_2`$-sequences," *Journal of Combinatorial Theory* **6** (1969), 211–212.
- The Mathlib Community, *Mathlib4* (`v4.36.0`), [github.com/leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4).

## License

Apache License 2.0 — see [LICENSE](LICENSE).
