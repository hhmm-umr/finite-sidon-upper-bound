/-
Copyright 2026 The SidonUpperBound Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Cast
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The Uniform Renewal Function $U$

This file establishes Lemmas 1 and 2 of the proof:
- Definition of the uniform renewal function $U(x)$ and its delay-difference $U'(x) = U(x) - U(x-1)$.
- Continuity of $U$ on $[0, \infty)$ and the differential-delay identity $U'(x) = U(x) - U(x-1)$
  for all $x > 0, x \neq 1$.
- Two exact conserved quantities for $x \ge 1$:
  $U(x) - \int_{x-1}^x U(u)\,du = 1$ and $\int_0^1 t\,U(x - 1 + t)\,dt = x$.
- Exponential convergence $|U'(x) - 2| \le 2^{-\lfloor x \rfloor} \le 2 \cdot 2^{-x}$,
  positivity $U'(x) > 0$, monotonicity of $U$, and $|U(x) - (2x + 2/3)| \le 3 \cdot 2^{-x}$
  for all $x \ge 0$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace SidonUpperBound

/-! ### Piecewise Fundamental Theorem of Calculus helpers -/

/-- FTC on `[a, b]` when `HasDerivAt` holds on `(a, b) \ {c}`. -/
theorem integral_eq_sub_of_hasDerivAt_except {f f' : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, x ≠ c → HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ x in a..b, f' x = f b - f a := by
  by_cases hc : c ∈ Ioo a b
  · have hac : a ≤ c := le_of_lt hc.1
    have hcb : c ≤ b := le_of_lt hc.2
    have h1 : ∫ x in a..c, f' x = f c - f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac
        (hcont.mono (Icc_subset_Icc_right hcb))
        (fun x hx ↦ hderiv x ⟨hx.1, lt_trans hx.2 hc.2⟩ (ne_of_lt hx.2))
        (hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hac hcb)))
    have h2 : ∫ x in c..b, f' x = f b - f c :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcb
        (hcont.mono (Icc_subset_Icc_left hac))
        (fun x hx ↦ hderiv x ⟨lt_trans hc.1 hx.1, hx.2⟩ (ne_of_gt hx.1))
        (hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hac hcb)))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hac hcb)))
      (hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hac hcb)))
    linarith
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
      (fun x hx ↦ hderiv x hx (fun hxc ↦ hc (hxc ▸ hx))) hint

/-- FTC on `[a, b]` when `HasDerivAt` holds on `(a, b) \ {c₁, c₂}`. -/
theorem integral_eq_sub_of_hasDerivAt_except₂ {f f' : ℝ → ℝ} {a b c₁ c₂ : ℝ}
    (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, x ≠ c₁ → x ≠ c₂ → HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ x in a..b, f' x = f b - f a := by
  by_cases hc₁ : c₁ ∈ Ioo a b
  · have hac : a ≤ c₁ := le_of_lt hc₁.1
    have hcb : c₁ ≤ b := le_of_lt hc₁.2
    have h1 : ∫ x in a..c₁, f' x = f c₁ - f a :=
      integral_eq_sub_of_hasDerivAt_except (c := c₂) hac
        (hcont.mono (Icc_subset_Icc_right hcb))
        (fun x hx hxc₂ ↦ hderiv x ⟨hx.1, lt_trans hx.2 hc₁.2⟩ (ne_of_lt hx.2) hxc₂)
        (hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hac hcb)))
    have h2 : ∫ x in c₁..b, f' x = f b - f c₁ :=
      integral_eq_sub_of_hasDerivAt_except (c := c₂) hcb
        (hcont.mono (Icc_subset_Icc_left hac))
        (fun x hx hxc₂ ↦ hderiv x ⟨lt_trans hc₁.1 hx.1, hx.2⟩ (ne_of_gt hx.1) hxc₂)
        (hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hac hcb)))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hac hcb)))
      (hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hac hcb)))
    linarith
  · exact integral_eq_sub_of_hasDerivAt_except (c := c₂) hab hcont
      (fun x hx hxc₂ ↦ hderiv x hx (fun hxc₁ ↦ hc₁ (hxc₁ ▸ hx)) hxc₂) hint

/-- If `f` is continuous on `[a, b]` with zero derivative on `(a, b) \ {c₁, c₂}`, then `f b = f a`. -/
theorem eq_of_hasDerivAt_zero_except₂ {f : ℝ → ℝ} {a b c₁ c₂ : ℝ}
    (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, x ≠ c₁ → x ≠ c₂ → HasDerivAt f 0 x) :
    f b = f a := by
  have h := integral_eq_sub_of_hasDerivAt_except₂ (f' := fun _ ↦ (0 : ℝ)) hab hcont hderiv
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at h
  linarith

/-! ### Definition and Lemma 1: Uniform Renewal Function $U$ -/

/-- The `k`-th summand of the uniform renewal function, supported on `[k, ∞)`. -/
noncomputable def uTerm (k : ℕ) (x : ℝ) : ℝ :=
  if (k : ℝ) ≤ x then
    (-1 : ℝ) ^ k * (x - k) ^ k / (k.factorial : ℝ) * Real.exp (x - k)
  else 0

/-- The uniform renewal function `U(x)` on `ℝ`: zero for `x < 0` and
`∑_{k=0}^{⌊x⌋} ((-1)^k (x - k)^k / k!) e^{x - k}` for `x ≥ 0`. -/
noncomputable def U (x : ℝ) : ℝ :=
  if x < 0 then 0
  else ∑ k ∈ Finset.range (Nat.floor x + 1),
    (-1 : ℝ) ^ k * (x - k) ^ k / (k.factorial : ℝ) * Real.exp (x - k)

/-- The delay-difference `U'(x) := U(x) - U(x - 1)`, which agrees with the derivative of `U`
for all `x > 0, x ≠ 1`. -/
noncomputable def U' (x : ℝ) : ℝ := U x - U (x - 1)

theorem uTerm_of_lt {k : ℕ} {x : ℝ} (hx : x < k) : uTerm k x = 0 := by
  simp [uTerm, not_le.mpr hx]

theorem uTerm_of_le {k : ℕ} {x : ℝ} (hx : (k : ℝ) ≤ x) :
    uTerm k x = (-1 : ℝ) ^ k * (x - k) ^ k / (k.factorial : ℝ) * Real.exp (x - k) := by
  simp [uTerm, hx]

theorem uTerm_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) : uTerm 0 x = Real.exp x := by
  simp [uTerm, hx]

theorem uTerm_self_of_pos {k : ℕ} (hk : 0 < k) : uTerm k (k : ℝ) = 0 := by
  simp [uTerm, zero_pow (Nat.ne_of_gt hk)]

theorem U_of_neg {x : ℝ} (hx : x < 0) : U x = 0 := by
  simp [U, hx]

theorem U_eq_sum_uTerm {M : ℕ} {x : ℝ} (hx : x < M) :
    U x = ∑ k ∈ Finset.range M, uTerm k x := by
  by_cases hx0 : x < 0
  · rw [U_of_neg hx0]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ uTerm_of_lt (lt_of_lt_of_le hx0 (Nat.cast_nonneg k))
  · push Not at hx0
    rw [U, ite_eq_right (fun h ↦ absurd hx0 (not_le.mpr h))]
    have hle : Nat.floor x + 1 ≤ M := by
      have h1 : Nat.floor x < M := (Nat.floor_lt hx0).mpr hx
      omega
    rw [← Finset.sum_subset (Finset.range_mono hle)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkf : k ≤ Nat.floor x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkx : (k : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hkf) (Nat.floor_le hx0)
      rw [uTerm_of_le hkx]
    · intro k _ hk
      have hkf : Nat.floor x + 1 ≤ k := Nat.not_lt.mp (by simpa [Finset.mem_range] using hk)
      have hxk : x < (k : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hkf)
      exact uTerm_of_lt hxk

theorem U_of_mem_Icc_zero_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : U x = Real.exp x := by
  have hx2 : x < ((2 : ℕ) : ℝ) := by norm_num; linarith
  rw [U_eq_sum_uTerm hx2, Finset.sum_range_succ, Finset.sum_range_one]
  rw [uTerm_zero_of_nonneg hx0]
  have h1 : uTerm 1 x = 0 := by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · simpa using uTerm_self_of_pos Nat.one_pos
    · exact uTerm_of_lt (show x < ((1 : ℕ) : ℝ) by norm_num; exact hlt)
  rw [h1, add_zero]

theorem U_zero : U 0 = 1 := by
  rw [U_of_mem_Icc_zero_one le_rfl (by norm_num), Real.exp_zero]

theorem U_one : U 1 = Real.exp 1 :=
  U_of_mem_Icc_zero_one (by norm_num) le_rfl

theorem U_of_mem_Icc_one_two {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    U x = Real.exp x - (x - 1) * Real.exp (x - 1) := by
  have hx3 : x < ((3 : ℕ) : ℝ) := by norm_num; linarith
  rw [U_eq_sum_uTerm hx3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [uTerm_zero_of_nonneg (by linarith), uTerm_of_le (show ((1 : ℕ) : ℝ) ≤ x by norm_num; exact hx1)]
  have h2 : uTerm 2 x = 0 := by
    rcases eq_or_lt_of_le hx2 with rfl | hlt
    · simpa using uTerm_self_of_pos (by norm_num : 0 < 2)
    · exact uTerm_of_lt (show x < ((2 : ℕ) : ℝ) by norm_num; exact hlt)
  rw [h2]
  simp
  ring

theorem continuous_uTerm_of_pos {k : ℕ} (hk : 0 < k) : Continuous (uTerm k) := by
  let p : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ k * (x - k) ^ k / (k.factorial : ℝ) * Real.exp (x - k)
  have hp_cont : Continuous p := by fun_prop
  have h_eq : uTerm k = fun x ↦ if (k : ℝ) ≤ x then p x else 0 := rfl
  rw [h_eq]
  refine Continuous.if_le hp_cont continuous_const continuous_const continuous_id ?_
  intro x hx
  have hxk : x = (k : ℝ) := hx.symm
  simp [p, hxk, zero_pow (Nat.ne_of_gt hk)]

theorem continuousOn_U_Ici : ContinuousOn U (Ici 0) := by
  intro x hx
  have hxM : x < ((Nat.floor x + 2 : ℕ) : ℝ) := by
    have : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    push_cast
    linarith
  have h_ev : U =ᶠ[𝓝[Ici 0] x] fun y ↦ ∑ k ∈ Finset.range (Nat.floor x + 2), uTerm k y := by
    have hmem : Iio ((Nat.floor x + 2 : ℕ) : ℝ) ∈ 𝓝[Ici 0] x :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hxM)
    filter_upwards [hmem] with y hy
    exact U_eq_sum_uTerm hy
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ h_ev (U_eq_sum_uTerm hxM)
  have hterm : ∀ k : ℕ, ContinuousWithinAt (uTerm k) (Ici 0) x := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : uTerm 0 =ᶠ[𝓝[Ici 0] x] Real.exp := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact uTerm_zero_of_nonneg hy
      exact Real.continuous_exp.continuousWithinAt.congr_of_eventuallyEq h0
        (uTerm_zero_of_nonneg hx)
    · exact (continuous_uTerm_of_pos hk).continuousWithinAt
  have hsum_cont : ∀ s : Finset ℕ, ContinuousWithinAt (fun y ↦ ∑ k ∈ s, uTerm k y) (Ici 0) x := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuousWithinAt_const
    | cons a s has ih =>
      simp_rw [Finset.sum_cons]
      exact (hterm a).add ih
  exact hsum_cont _

theorem continuousAt_U {x : ℝ} (hx : x ≠ 0) : ContinuousAt U x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have h_ev : U =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
      exact U_of_neg hy
    exact continuousAt_const.congr h_ev.symm
  · exact continuousOn_U_Ici.continuousAt (Ici_mem_nhds hgt)

theorem measurable_U : Measurable U := by
  refine measurable_of_isOpen fun s hs ↦ ?_
  have h1 : U ⁻¹' s = (Iio (0 : ℝ) ∩ (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' s) ∪ (Ici (0 : ℝ) ∩ U ⁻¹' s) := by
    ext x
    by_cases hx : x < 0
    · simp [hx, not_le.mpr hx, U_of_neg hx]
    · simp [hx, not_lt.mp hx]
  rw [h1]
  refine MeasurableSet.union (measurableSet_Iio.inter (measurable_const hs.measurableSet)) ?_
  obtain ⟨u, hu, heq⟩ := continuousOn_iff'.mp continuousOn_U_Ici s hs
  rw [Set.inter_comm, heq]
  exact hu.measurableSet.inter measurableSet_Ici

theorem measurable_U' : Measurable U' :=
  measurable_U.sub (measurable_U.comp (measurable_id.sub measurable_const))

theorem continuousOn_U'_Ici : ContinuousOn U' (Ici 1) := by
  refine (continuousOn_U_Ici.mono (Ici_subset_Ici.mpr (by norm_num))).sub ?_
  exact continuousOn_U_Ici.comp (continuous_id.sub continuous_const).continuousOn
    (fun x hx ↦ by simp only [mem_Ici] at hx ⊢; linarith)

theorem U'_of_mem_Ico_zero_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : U' x = Real.exp x := by
  rw [U', U_of_mem_Icc_zero_one hx0 (le_of_lt hx1), U_of_neg (by linarith), sub_zero]

theorem continuousAt_U' {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) : ContinuousAt U' x := by
  refine (continuousAt_U hx0).sub ?_
  exact (continuousAt_U (sub_ne_zero.mpr hx1)).comp (f := fun y : ℝ ↦ y - 1)
    (continuousAt_id.sub continuousAt_const)

/-- Auxiliary polynomial-exponential factor for the `k`-th term of `U`. -/
private noncomputable def uPoly (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (x - k) ^ k / (k.factorial : ℝ) * Real.exp (x - k)

private theorem hasDerivAt_uPoly_succ (j : ℕ) (x : ℝ) :
    HasDerivAt (uPoly (j + 1)) (uPoly (j + 1) x - uPoly j (x - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y - ((j + 1 : ℕ) : ℝ)) 1 x :=
    (hasDerivAt_id x).sub_const _
  have hpow : HasDerivAt (fun y : ℝ ↦ (y - ((j + 1 : ℕ) : ℝ)) ^ (j + 1))
      (((j + 1 : ℕ) : ℝ) * (x - ((j + 1 : ℕ) : ℝ)) ^ j * 1) x := h1.pow (j + 1)
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (y - ((j + 1 : ℕ) : ℝ)))
      (Real.exp (x - ((j + 1 : ℕ) : ℝ)) * 1) x := h1.exp
  have hmul := ((hpow.const_mul ((-1 : ℝ) ^ (j + 1))).div_const ((j + 1).factorial : ℝ)).mul hexp
  refine hmul.congr_deriv ?_
  have hfac : (((j + 1).factorial : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hsub : x - ((j + 1 : ℕ) : ℝ) = x - 1 - (j : ℝ) := by
    push_cast
    ring
  have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp only [uPoly, pow_succ, hfac, hsub]
  field_simp [hne, hfac_ne]
  ring

private theorem hasDerivAt_uTerm_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (uTerm 0) (uTerm 0 x) x := by
  have h_ev : uTerm 0 =ᶠ[𝓝 x] Real.exp := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact uTerm_zero_of_nonneg (le_of_lt hy)
  rw [uTerm_zero_of_nonneg (le_of_lt hx)]
  exact (Real.hasDerivAt_exp x).congr_of_eventuallyEq h_ev

private theorem hasDerivAt_uTerm_one {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt (uTerm 1) (uTerm 1 x - uTerm 0 (x - 1)) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have h_ev : uTerm 1 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
      exact uTerm_of_lt (show y < ((1 : ℕ) : ℝ) by norm_num; exact hy)
    rw [uTerm_of_lt (show x < ((1 : ℕ) : ℝ) by norm_num; exact hlt),
      uTerm_of_lt (show x - 1 < ((0 : ℕ) : ℝ) by norm_num; linarith), sub_self]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev
  · have h_ev : uTerm 1 =ᶠ[𝓝 x] uPoly 1 := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
      exact uTerm_of_le (show ((1 : ℕ) : ℝ) ≤ y by norm_num; exact le_of_lt hy)
    have hderiv := hasDerivAt_uPoly_succ 0 x
    rw [uTerm_of_le (show ((1 : ℕ) : ℝ) ≤ x by norm_num; exact le_of_lt hgt),
      uTerm_of_le (show ((0 : ℕ) : ℝ) ≤ x - 1 by norm_num; linarith)]
    exact hderiv.congr_of_eventuallyEq h_ev

private theorem hasDerivAt_uTerm_ge_two {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    HasDerivAt (uTerm (j + 1)) (uTerm (j + 1) x - uTerm j (x - 1)) x := by
  rcases lt_trichotomy x ((j + 1 : ℕ) : ℝ) with hlt | rfl | hgt
  · have h_ev : uTerm (j + 1) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
      exact uTerm_of_lt hy
    have hlt' : x - 1 < (j : ℝ) := by push_cast at hlt; linarith
    rw [uTerm_of_lt hlt, uTerm_of_lt hlt', sub_self]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev
  · have hval : uTerm (j + 1) ((j + 1 : ℕ) : ℝ) - uTerm j (((j + 1 : ℕ) : ℝ) - 1) = 0 := by
      have hsub : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
      rw [hsub, uTerm_self_of_pos (Nat.succ_pos j), uTerm_self_of_pos hj, sub_self]
    rw [hval]
    have hL : HasDerivWithinAt (uTerm (j + 1)) 0 (Iic ((j + 1 : ℕ) : ℝ)) ((j + 1 : ℕ) : ℝ) := by
      refine (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
      · rcases eq_or_lt_of_le hy with rfl | hlt
        · exact uTerm_self_of_pos (Nat.succ_pos j)
        · exact uTerm_of_lt hlt
      · exact uTerm_self_of_pos (Nat.succ_pos j)
    have hR : HasDerivWithinAt (uTerm (j + 1)) 0 (Ici ((j + 1 : ℕ) : ℝ)) ((j + 1 : ℕ) : ℝ) := by
      have hp0 := hasDerivAt_uPoly_succ j ((j + 1 : ℕ) : ℝ)
      have hderiv0 : uPoly (j + 1) ((j + 1 : ℕ) : ℝ) - uPoly j (((j + 1 : ℕ) : ℝ) - 1) = 0 := by
        simp [uPoly, zero_pow (Nat.succ_ne_zero j), zero_pow (Nat.ne_of_gt hj)]
      rw [hderiv0] at hp0
      refine hp0.hasDerivWithinAt.congr (fun y hy ↦ uTerm_of_le hy) (uTerm_of_le le_rfl)
    have hU := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hU
    exact hU
  · have h_ev : uTerm (j + 1) =ᶠ[𝓝 x] uPoly (j + 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
      exact uTerm_of_le (le_of_lt hy)
    have hge' : (j : ℝ) ≤ x - 1 := by push_cast at hgt; linarith
    rw [uTerm_of_le (le_of_lt hgt), uTerm_of_le hge']
    exact (hasDerivAt_uPoly_succ j x).congr_of_eventuallyEq h_ev

/-- **Lemma 1 (Differential-delay equation).** For all `x > 0` with `x ≠ 1`,
`U` has derivative `U'(x) = U(x) - U(x - 1)` at `x`. -/
theorem hasDerivAt_U {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    HasDerivAt U (U' x) x := by
  let M : ℕ := Nat.floor x + 2
  have hxM : x < (M : ℝ) := by
    have : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    simp only [M]
    push_cast
    linarith
  have h_ev : U =ᶠ[𝓝 x] fun y ↦ ∑ k ∈ Finset.range M, uTerm k y := by
    filter_upwards [isOpen_Iio.mem_nhds hxM] with y hy
    exact U_eq_sum_uTerm hy
  have hsum : HasDerivAt (fun y ↦ ∑ k ∈ Finset.range M, uTerm k y)
      (∑ k ∈ Finset.range M,
        (uTerm k x - if k = 0 then 0 else uTerm (k - 1) (x - 1))) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    match k with
    | 0 =>
      simpa using hasDerivAt_uTerm_zero hx0
    | 1 =>
      simpa using hasDerivAt_uTerm_one hx1
    | j + 2 =>
      simpa using hasDerivAt_uTerm_ge_two (j := j + 1) (Nat.succ_pos j) x
  refine (hsum.congr_of_eventuallyEq h_ev).congr_deriv ?_
  rw [Finset.sum_sub_distrib, ← U_eq_sum_uTerm hxM]
  have hM_pos : 1 ≤ M := by omega
  have hM_eq : M = (M - 1) + 1 := by omega
  have hshift :
      (∑ k ∈ Finset.range M, if k = 0 then (0 : ℝ) else uTerm (k - 1) (x - 1)) =
      ∑ j ∈ Finset.range (M - 1), uTerm j (x - 1) := by
    rw [hM_eq, Finset.sum_range_succ']
    simp
  rw [hshift]
  have hx1M : x - 1 < ((M - 1 : ℕ) : ℝ) := by
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub hM_pos]
      norm_num
    linarith
  rw [← U_eq_sum_uTerm hx1M, U']

/-! ### Interval integrability and FTC for `U` and `U'` -/

theorem intervalIntegrable_U (a b : ℝ) : IntervalIntegrable U volume a b := by
  have h_le : ∀ p q : ℝ, p ≤ q → IntervalIntegrable U volume p q := by
    intro p q hpq
    by_cases h0p : 0 ≤ p
    · exact (continuousOn_U_Ici.mono
        (fun x hx ↦ le_trans h0p (Set.mem_Icc.mp hx).1)).intervalIntegrable_of_Icc hpq
    · by_cases hq0 : q ≤ 0
      · have hne : ∀ᵐ x ∂volume, x ≠ q := by
          rw [ae_iff]
          simp
        exact intervalIntegrable_const.congr_ae <| by
          filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with x hx hxq
          rw [uIoc_of_le hpq] at hx
          exact (U_of_neg (lt_of_lt_of_le (lt_of_le_of_ne hx.2 hxq) hq0)).symm
      · push Not at h0p hq0
        have h1 : IntervalIntegrable U volume p 0 := by
          have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
            rw [ae_iff]
            simp
          exact intervalIntegrable_const.congr_ae <| by
            filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with x hx hx0
            rw [uIoc_of_le (le_of_lt h0p)] at hx
            exact (U_of_neg (lt_of_le_of_ne hx.2 hx0)).symm
        have h2 : IntervalIntegrable U volume 0 q :=
          (continuousOn_U_Ici.mono (fun x hx ↦ (Set.mem_Icc.mp hx).1)).intervalIntegrable_of_Icc
            (le_of_lt hq0)
        exact h1.trans h2
  rcases le_total a b with hab | hba
  · exact h_le a b hab
  · exact (h_le b a hba).symm

theorem intervalIntegrable_U' (a b : ℝ) : IntervalIntegrable U' volume a b := by
  refine (intervalIntegrable_U a b).sub ?_
  simpa using (intervalIntegrable_U (a - 1) (b - 1)).comp_sub_right 1

theorem integral_U'_eq_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, U' t = U b - U a :=
  integral_eq_sub_of_hasDerivAt_except (c := 1) hab
    (continuousOn_U_Ici.mono (fun _ hx ↦ le_trans ha (mem_Icc.mp hx).1))
    (fun _ hx hx1 ↦ hasDerivAt_U (lt_of_le_of_lt ha hx.1) hx1)
    (intervalIntegrable_U' a b)

/-! ### Lemma 2: Conserved Quantities and Exponential Convergence -/

/-- **Lemma 2(1a).** For all `x ≥ 1`, `U(x) - ∫_{x-1}^x U(u) du = 1`. -/
theorem renewal_F1 {x : ℝ} (hx : 1 ≤ x) : U x - ∫ u in (x - 1)..x, U u = 1 := by
  let F1 : ℝ → ℝ := fun y ↦ U y - ((∫ u in (0 : ℝ)..y, U u) - ∫ u in (0 : ℝ)..(y - 1), U u)
  have hF1_eq : ∀ y : ℝ, F1 y = U y - ∫ u in (y - 1)..y, U u := by
    intro y
    simp only [F1]
    rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_U 0 y)
      (intervalIntegrable_U 0 (y - 1))]
  have hcont : ContinuousOn F1 (Icc 1 x) := by
    refine (continuousOn_U_Ici.mono (fun y hy ↦ show (0 : ℝ) ≤ y by linarith [hy.1])).sub ?_
    refine (intervalIntegral.continuous_primitive
      (fun a b ↦ intervalIntegrable_U a b) 0).continuousOn.sub ?_
    exact ((intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_U a b) 0).comp
      (continuous_id.sub continuous_const)).continuousOn
  have hderiv : ∀ y ∈ Ioo 1 x, y ≠ 1 → y ≠ 1 → HasDerivAt F1 0 y := by
    intro y hy _ _
    have hy1 : 1 < y := hy.1
    have hU : HasDerivAt U (U y - U (y - 1)) y := hasDerivAt_U (by linarith) (ne_of_gt hy1)
    have hI1 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, U u) (U y) y :=
      intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_U 0 y)
        measurable_U.stronglyMeasurable.stronglyMeasurableAtFilter
        (continuousAt_U (by linarith))
    have hI2 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..(t - 1), U u) (U (y - 1)) y := by
      have hbase : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, U u) (U (y - 1)) (y - 1) :=
        intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_U 0 (y - 1))
          measurable_U.stronglyMeasurable.stronglyMeasurableAtFilter
          (continuousAt_U (by linarith))
      simpa [Function.comp_def] using hbase.comp y ((hasDerivAt_id y).sub_const 1)
    have htot := hU.fun_sub (hI1.fun_sub hI2)
    refine htot.congr_deriv ?_
    ring
  have hconst := eq_of_hasDerivAt_zero_except₂ hx hcont hderiv
  rw [← hF1_eq x, hconst, hF1_eq 1]
  have hInt : ∫ u in ((1 : ℝ) - 1)..1, U u = Real.exp 1 - 1 := by
    have hsub : (1 : ℝ) - 1 = 0 := by norm_num
    rw [hsub]
    have hcongr : ∫ u in (0 : ℝ)..1, U u = ∫ u in (0 : ℝ)..1, Real.exp u :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le (by norm_num)] at hu
        exact U_of_mem_Icc_zero_one hu.1 hu.2
    rw [hcongr, integral_exp, Real.exp_zero]
  rw [U_one, hInt]
  ring

/-- **Lemma 2(1b).** For all `x ≥ 1`, `∫_0^1 t * U(x - 1 + t) dt = x`. -/
theorem renewal_F2 {x : ℝ} (hx : 1 ≤ x) : ∫ t in (0 : ℝ)..1, t * U (x - 1 + t) = x := by
  have hint_idU : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ u * U u) volume a b := by
    intro a b
    exact (intervalIntegrable_U a b).continuousOn_mul continuousOn_id
  let H1 : ℝ → ℝ := fun y ↦ ∫ u in (0 : ℝ)..y, U u
  let H2 : ℝ → ℝ := fun y ↦ ∫ u in (0 : ℝ)..y, u * U u
  let F2 : ℝ → ℝ := fun y ↦ (H2 y - H2 (y - 1)) - (y - 1) * (H1 y - H1 (y - 1))
  have hF2_eq : ∀ y : ℝ, F2 y = ∫ t in (0 : ℝ)..1, t * U (y - 1 + t) := by
    intro y
    have h1 : H1 y - H1 (y - 1) = ∫ u in (y - 1)..y, U u :=
      intervalIntegral.integral_interval_sub_left (intervalIntegrable_U 0 y)
        (intervalIntegrable_U 0 (y - 1))
    have h2 : H2 y - H2 (y - 1) = ∫ u in (y - 1)..y, u * U u :=
      intervalIntegral.integral_interval_sub_left (hint_idU 0 y) (hint_idU 0 (y - 1))
    have hlin : (∫ u in (y - 1)..y, u * U u) - (y - 1) * (∫ u in (y - 1)..y, U u) =
        ∫ u in (y - 1)..y, (u - (y - 1)) * U u := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hint_idU (y - 1) y)
          ((intervalIntegrable_U (y - 1) y).const_mul (y - 1))]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    have hcomp : ∫ t in (0 : ℝ)..1, t * U (y - 1 + t) =
        ∫ u in (y - 1)..y, (u - (y - 1)) * U u := by
      have hc := intervalIntegral.integral_comp_add_left
        (fun u ↦ (u - (y - 1)) * U u) (y - 1) (a := (0 : ℝ)) (b := 1)
      have h0 : y - 1 + 0 = y - 1 := by ring
      have h1' : y - 1 + 1 = y := by ring
      rw [h0, h1'] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [show F2 y = (H2 y - H2 (y - 1)) - (y - 1) * (H1 y - H1 (y - 1)) from rfl, h1, h2, hlin,
      hcomp]
  have hcont_H1 : Continuous H1 :=
    intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_U a b) 0
  have hcont_H2 : Continuous H2 :=
    intervalIntegral.continuous_primitive hint_idU 0
  have hcont : ContinuousOn (fun y ↦ F2 y - y) (Icc 1 x) := by
    have : Continuous (fun y ↦ F2 y - y) :=
      (((hcont_H2.sub (hcont_H2.comp (continuous_id.sub continuous_const))).sub
        ((continuous_id.sub continuous_const).mul
          (hcont_H1.sub (hcont_H1.comp (continuous_id.sub continuous_const))))).sub
        continuous_id)
    exact this.continuousOn
  have hderiv : ∀ y ∈ Ioo 1 x, y ≠ 1 → y ≠ 1 → HasDerivAt (fun y ↦ F2 y - y) 0 y := by
    intro y hy _ _
    have hy1 : 1 < y := hy.1
    have hH1_y : HasDerivAt H1 (U y) y :=
      intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_U 0 y)
        measurable_U.stronglyMeasurable.stronglyMeasurableAtFilter
        (continuousAt_U (by linarith))
    have hH1_y1 : HasDerivAt (fun t ↦ H1 (t - 1)) (U (y - 1)) y := by
      have hb : HasDerivAt H1 (U (y - 1)) (y - 1) :=
        intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_U 0 (y - 1))
          measurable_U.stronglyMeasurable.stronglyMeasurableAtFilter
          (continuousAt_U (by linarith))
      simpa [Function.comp_def] using hb.comp y ((hasDerivAt_id y).sub_const 1)
    have hmeas2 : StronglyMeasurable (fun u ↦ u * U u) :=
      (measurable_id.mul measurable_U).stronglyMeasurable
    have hH2_y : HasDerivAt H2 (y * U y) y :=
      intervalIntegral.integral_hasDerivAt_right (hint_idU 0 y)
        hmeas2.stronglyMeasurableAtFilter
        (continuousAt_id.mul (continuousAt_U (by linarith)))
    have hH2_y1 : HasDerivAt (fun t ↦ H2 (t - 1)) ((y - 1) * U (y - 1)) y := by
      have hb : HasDerivAt H2 ((y - 1) * U (y - 1)) (y - 1) :=
        intervalIntegral.integral_hasDerivAt_right (hint_idU 0 (y - 1))
          hmeas2.stronglyMeasurableAtFilter
          (continuousAt_id.mul (continuousAt_U (by linarith)))
      simpa [Function.comp_def] using hb.comp y ((hasDerivAt_id y).sub_const 1)
    have hF2d := ((hH2_y.fun_sub hH2_y1).fun_sub
      (((hasDerivAt_id y).sub_const 1).fun_mul (hH1_y.fun_sub hH1_y1))).fun_sub (hasDerivAt_id y)
    refine hF2d.congr_deriv ?_
    have hdiff : H1 y - H1 (y - 1) = ∫ u in (y - 1)..y, U u :=
      intervalIntegral.integral_interval_sub_left (intervalIntegrable_U 0 y)
        (intervalIntegrable_U 0 (y - 1))
    have hF1 := renewal_F1 (le_of_lt hy1)
    simp only [id_eq]
    rw [hdiff]
    linarith
  have hconst := eq_of_hasDerivAt_zero_except₂ hx hcont hderiv
  have hF2_1 : F2 1 = 1 := by
    rw [hF2_eq 1]
    have hcongr : ∫ t in (0 : ℝ)..1, t * U (1 - 1 + t) = ∫ t in (0 : ℝ)..1, t * Real.exp t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht
        have harg : (1 : ℝ) - 1 + t = t := by ring
        rw [harg, U_of_mem_Icc_zero_one ht.1 ht.2]
    rw [hcongr]
    have hftc : ∫ t in (0 : ℝ)..1, t * Real.exp t =
        ((1 : ℝ) - 1) * Real.exp 1 - ((0 : ℝ) - 1) * Real.exp 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ (t - 1) * Real.exp t) (fun t _ ↦ ?_) ?_
      · have hd := ((hasDerivAt_id t).sub_const 1).fun_mul (Real.hasDerivAt_exp t)
        refine hd.congr_deriv ?_
        simp only [id_eq]
        ring
      · exact (by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp t).intervalIntegrable 0 1
    rw [hftc, Real.exp_zero]
    ring
  rw [← hF2_eq x]
  linarith

/-- Integration-by-parts identity `∫_0^1 t * U'(x - 1 + t) dt = 1` for all `x ≥ 1`. -/
theorem integral_mul_U'_eq_one {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (0 : ℝ)..1, t * U' (x - 1 + t) = 1 := by
  have hint_prod : IntervalIntegrable (fun u ↦ (u - (x - 1)) * U' u) volume (x - 1) x :=
    (intervalIntegrable_U' (x - 1) x).continuousOn_mul
      (continuous_id.sub continuous_const).continuousOn
  have hftc : ∫ u in (x - 1)..x, (U u + (u - (x - 1)) * U' u) =
      (x - (x - 1)) * U x - ((x - 1) - (x - 1)) * U (x - 1) := by
    refine integral_eq_sub_of_hasDerivAt_except (f := fun u ↦ (u - (x - 1)) * U u) (c := 1)
      (by linarith) ?_ ?_ ((intervalIntegrable_U (x - 1) x).add hint_prod)
    · exact (continuous_id.sub continuous_const).continuousOn.mul
        (continuousOn_U_Ici.mono (fun u hu ↦ show (0 : ℝ) ≤ u by linarith [hu.1]))
    · intro u hu hu1
      have hd := ((hasDerivAt_id u).sub_const (x - 1)).fun_mul
        (hasDerivAt_U (by linarith [hu.1]) hu1)
      refine hd.congr_deriv ?_
      simp only [id_eq]
      ring
  rw [intervalIntegral.integral_add (intervalIntegrable_U (x - 1) x) hint_prod] at hftc
  have hF1 := renewal_F1 hx
  have hcomp : ∫ t in (0 : ℝ)..1, t * U' (x - 1 + t) =
      ∫ u in (x - 1)..x, (u - (x - 1)) * U' u := by
    have hc := intervalIntegral.integral_comp_add_left
      (fun u ↦ (u - (x - 1)) * U' u) (x - 1) (a := (0 : ℝ)) (b := 1)
    have h0 : x - 1 + 0 = x - 1 := by ring
    have h1 : x - 1 + 1 = x := by ring
    rw [h0, h1] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hcomp]
  linarith

/-- Self-reproducing integral identity for `v(x) = U'(x) - 2` when `x ≥ 1`. -/
theorem U'_sub_two_eq_integral {x : ℝ} (hx : 1 ≤ x) :
    U' x - 2 = ∫ t in (0 : ℝ)..1, (1 - 2 * t) * (U' (x - 1 + t) - 2) := by
  have hint_shift : IntervalIntegrable (fun t ↦ U' (x - 1 + t)) volume 0 1 := by
    have h := (intervalIntegrable_U' (x - 1 + 0) (x - 1 + 1)).comp_add_left (x - 1)
    simpa using h
  have havg : ∫ t in (0 : ℝ)..1, U' (x - 1 + t) = U' x := by
    have hc := intervalIntegral.integral_comp_add_left U' (x - 1) (a := (0 : ℝ)) (b := 1)
    have h0 : x - 1 + 0 = x - 1 := by ring
    have h1 : x - 1 + 1 = x := by ring
    rw [h0, h1] at hc
    rw [hc, integral_U'_eq_sub (by linarith) (by linarith), U']
  have hmom := integral_mul_U'_eq_one hx
  have h_one : ∫ _t in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  have h_t : ∫ t in (0 : ℝ)..1, (t : ℝ) = 1 / 2 := by
    rw [integral_id]
    norm_num
  have h_congr : ∫ t in (0 : ℝ)..1, (1 - 2 * t) * (U' (x - 1 + t) - 2) =
      ∫ t in (0 : ℝ)..1, (U' (x - 1 + t) - 2 * (t * U' (x - 1 + t)) - 2 * (1 : ℝ) + 4 * t) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h_congr]
  have hint_tU : IntervalIntegrable (fun t ↦ t * U' (x - 1 + t)) volume 0 1 :=
    hint_shift.continuousOn_mul continuousOn_id
  have hint_4t : IntervalIntegrable (fun t : ℝ ↦ 4 * t) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ 4 * t).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add
      (((hint_shift.sub (hint_tU.const_mul 2)).sub intervalIntegrable_const)) hint_4t,
    intervalIntegral.integral_sub
      (hint_shift.sub (hint_tU.const_mul 2)) intervalIntegrable_const,
    intervalIntegral.integral_sub hint_shift (hint_tU.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    havg, hmom, h_one, h_t]
  ring

private theorem integral_abs_one_sub_two_mul :
    ∫ t in (0 : ℝ)..1, |1 - 2 * t| = 1 / 2 := by
  have hcont : Continuous (fun t : ℝ ↦ |1 - 2 * t|) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
    (hcont.intervalIntegrable (μ := volume) 0 (1 / 2))
    (hcont.intervalIntegrable (μ := volume) (1 / 2) 1)
  rw [← hsplit]
  have h1 : ∫ t in (0 : ℝ)..(1 / 2), |1 - 2 * t| = ∫ t in (0 : ℝ)..(1 / 2), (1 - 2 * t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      exact abs_of_nonneg (by linarith [ht.2])
  have h2 : ∫ t in (1 / 2 : ℝ)..1, |1 - 2 * t| = ∫ t in (1 / 2 : ℝ)..1, (2 * t - 1) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      rw [abs_of_nonpos (by linarith [ht.1])]
      ring
  rw [h1, h2]
  have hv1 : ∫ t in (0 : ℝ)..(1 / 2), (1 - 2 * t) = 1 / 4 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t).intervalIntegrable 0 (1 / 2)),
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hv2 : ∫ t in (1 / 2 : ℝ)..1, (2 * t - 1) = 1 / 4 := by
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t).intervalIntegrable (1 / 2) 1)
      intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  rw [hv1, hv2]
  norm_num

/-- **Lemma 2(2a).** On each unit interval `[n, n + 1]`, `|U'(x) - 2| ≤ 2^(-n)`. -/
theorem abs_U'_sub_two_le_zpow :
    ∀ (n : ℕ) (x : ℝ), (n : ℝ) ≤ x → x ≤ (n : ℝ) + 1 → |U' x - 2| ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  intro n
  induction n with
  | zero =>
    intro x hx0 hx1
    simp only [Nat.cast_zero, zero_add, neg_zero, zpow_zero] at hx0 hx1 ⊢
    have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he_gt2 : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · rw [U', U_one, sub_self, U_zero]
      rw [abs_le]
      constructor <;> linarith
    · rw [U'_of_mem_Ico_zero_one hx0 hlt]
      have hge1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
      have hlt3 : Real.exp x < 3 := lt_trans (Real.exp_lt_exp.mpr hlt) he_lt
      rw [abs_le]
      constructor <;> linarith
  | succ n ih =>
    have hcomp : IsCompact (Icc ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1)) := isCompact_Icc
    have hne : (Icc ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1)).Nonempty :=
      nonempty_Icc.mpr (by linarith)
    have hcont : ContinuousOn (fun y ↦ |U' y - 2|)
        (Icc ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1)) := by
      refine ((continuousOn_U'_Ici.mono (fun y hy ↦ ?_)).sub continuousOn_const).abs
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact le_trans h1 hy.1
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hcomp.exists_isMaxOn hne hcont
    set M := |U' x₀ - 2|
    have hx₀_ge1 : 1 ≤ x₀ := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact le_trans h1 hx₀_mem.1
    have hB_bound : ∀ t ∈ Icc (0 : ℝ) 1,
        |U' (x₀ - 1 + t) - 2| ≤ max ((2 : ℝ) ^ (-(n : ℤ))) M := by
      intro t ht
      have hu_lo : (n : ℝ) ≤ x₀ - 1 + t := by
        have h1 := hx₀_mem.1
        push_cast at h1
        linarith [ht.1]
      have hu_hi : x₀ - 1 + t ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
        have h2 := hx₀_mem.2
        linarith [ht.2]
      by_cases hle : x₀ - 1 + t ≤ (n : ℝ) + 1
      · exact le_trans (ih (x₀ - 1 + t) hu_lo hle) (le_max_left _ _)
      · push Not at hle
        have hmem : x₀ - 1 + t ∈ Icc ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1) := by
          refine ⟨?_, hu_hi⟩
          push_cast
          linarith
        exact le_trans (hx₀_max hmem) (le_max_right _ _)
    have hint_f : IntervalIntegrable
        (fun t ↦ (1 - 2 * t) * (U' (x₀ - 1 + t) - 2)) volume 0 1 := by
      have h1 : IntervalIntegrable (fun t ↦ U' (x₀ - 1 + t)) volume 0 1 := by
        have h := (intervalIntegrable_U' (x₀ - 1 + 0) (x₀ - 1 + 1)).comp_add_left (x₀ - 1)
        simpa using h
      exact (h1.sub intervalIntegrable_const).continuousOn_mul
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
    have hint_g : IntervalIntegrable
        (fun t ↦ |1 - 2 * t| * max ((2 : ℝ) ^ (-(n : ℤ))) M) volume 0 1 :=
      (Continuous.mul (by fun_prop) continuous_const).intervalIntegrable 0 1
    have hM_le : M ≤ (1 / 2) * max ((2 : ℝ) ^ (-(n : ℤ))) M := by
      calc M = |∫ t in (0 : ℝ)..1, (1 - 2 * t) * (U' (x₀ - 1 + t) - 2)| := by
            rw [← U'_sub_two_eq_integral hx₀_ge1]
        _ ≤ ∫ t in (0 : ℝ)..1, |(1 - 2 * t) * (U' (x₀ - 1 + t) - 2)| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ t in (0 : ℝ)..1, |1 - 2 * t| * max ((2 : ℝ) ^ (-(n : ℤ))) M := by
            refine intervalIntegral.integral_mono_on (by norm_num) hint_f.abs hint_g fun t ht ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hB_bound t ht) (abs_nonneg _)
        _ = (∫ t in (0 : ℝ)..1, |1 - 2 * t|) * max ((2 : ℝ) ^ (-(n : ℤ))) M :=
            intervalIntegral.integral_mul_const _ _
        _ = (1 / 2) * max ((2 : ℝ) ^ (-(n : ℤ))) M := by
            rw [integral_abs_one_sub_two_mul]
    have hM_final : M ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
      have hpow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (1 / 2) * (2 : ℝ) ^ (-(n : ℤ)) := by
        have : (-((n + 1 : ℕ) : ℤ)) = -1 + (-(n : ℤ)) := by omega
        rw [this, zpow_add₀ (by norm_num)]
        norm_num
      rw [hpow]
      rcases le_total M ((2 : ℝ) ^ (-(n : ℤ))) with hle | hge
      · rw [max_eq_left hle] at hM_le
        exact hM_le
      · rw [max_eq_right hge] at hM_le
        have hM0 : M ≤ 0 := by linarith
        have hpos : (0 : ℝ) ≤ (1 / 2) * (2 : ℝ) ^ (-(n : ℤ)) := by positivity
        linarith
    intro x hx1 hx2
    exact le_trans (hx₀_max ⟨hx1, hx2⟩) hM_final

/-- **Lemma 2(2b).** For all `x ≥ 0`, `|U'(x) - 2| ≤ 2 * 2^(-x)`. -/
theorem abs_U'_sub_two_le {x : ℝ} (hx : 0 ≤ x) : |U' x - 2| ≤ 2 * (2 : ℝ) ^ (-x) := by
  let n := Nat.floor x
  have h1 : (n : ℝ) ≤ x := Nat.floor_le hx
  have h2 : x ≤ (n : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one x)
  have hbound := abs_U'_sub_two_le_zpow n x h1 h2
  refine le_trans hbound ?_
  have hrz : (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_intCast]
    simp
  rw [hrz]
  have hmul : 2 * (2 : ℝ) ^ (-x) = (2 : ℝ) ^ (1 - x) := by
    calc (2 : ℝ) * (2 : ℝ) ^ (-x)
        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-x) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + (-x)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (-x)).symm
      _ = (2 : ℝ) ^ (1 - x) := by ring_nf
  rw [hmul]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- `U'(x) > 0` for all `x ≥ 0`. -/
theorem U'_pos {x : ℝ} (hx : 0 ≤ x) : 0 < U' x := by
  by_cases h1 : x < 1
  · rw [U'_of_mem_Ico_zero_one hx h1]
    exact Real.exp_pos x
  · push Not at h1
    by_cases h2 : x ≤ 2
    · rw [U', U_of_mem_Icc_one_two h1 h2, U_of_mem_Icc_zero_one (by linarith) (by linarith)]
      have hfactor : Real.exp x - (x - 1) * Real.exp (x - 1) - Real.exp (x - 1) =
          (Real.exp 1 - x) * Real.exp (x - 1) := by
        have hexp : Real.exp x = Real.exp 1 * Real.exp (x - 1) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      rw [hfactor]
      have he_gt2 : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      exact mul_pos (by linarith) (Real.exp_pos _)
    · push Not at h2
      have hbound := abs_U'_sub_two_le_zpow (Nat.floor x) x (Nat.floor_le hx)
        (le_of_lt (Nat.lt_floor_add_one x))
      have hfl : 2 ≤ Nat.floor x := (Nat.le_floor_iff hx).mpr (by exact_mod_cast le_of_lt h2)
      have hpow : (2 : ℝ) ^ (-(Nat.floor x : ℤ)) ≤ (2 : ℝ) ^ (-(2 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hq : (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
      rw [hq] at hpow
      have habs : |U' x - 2| ≤ 1 / 4 := le_trans hbound hpow
      linarith [(abs_le.mp habs).1]

/-- `U` is monotone increasing on all of `ℝ`. -/
theorem monotone_U : Monotone U := by
  intro a b hab
  by_cases ha : a < 0
  · rw [U_of_neg ha]
    by_cases hb : b < 0
    · rw [U_of_neg hb]
    · push Not at hb
      have hint : 0 ≤ ∫ t in (0 : ℝ)..b, U' t :=
        intervalIntegral.integral_nonneg hb (fun t ht ↦ le_of_lt (U'_pos ht.1))
      rw [integral_U'_eq_sub le_rfl hb, U_zero] at hint
      linarith
  · push Not at ha
    have hint : 0 ≤ ∫ t in a..b, U' t :=
      intervalIntegral.integral_nonneg hab (fun t ht ↦ le_of_lt (U'_pos (le_trans ha ht.1)))
    rw [integral_U'_eq_sub ha hab] at hint
    linarith

theorem U_nonneg (x : ℝ) : 0 ≤ U x := by
  by_cases hx : x < 0
  · rw [U_of_neg hx]
  · push Not at hx
    have h := monotone_U hx
    rw [U_zero] at h
    linarith

/-- Elementary numerical bound `2 / log 2 < 3`, from `e < 2.8` giving `e^2 < 8 = 2^3`. -/
theorem two_div_log_two_lt_three : 2 / Real.log 2 < 3 := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog_pos]
  have he : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 < 8 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  have h8 : (8 : ℝ) = Real.exp (3 * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [h8, Real.exp_lt_exp] at he2
  exact he2

/-- Difference bound for `E(x) = U(x) - 2x`. -/
private theorem abs_E_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |(U y - 2 * y) - (U x - 2 * x)| ≤ (2 / Real.log 2) * (2 : ℝ) ^ (-x) := by
  have hdiff : (U y - 2 * y) - (U x - 2 * x) = ∫ u in x..y, (U' u - 2) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_U' x y) intervalIntegrable_const,
      integral_U'_eq_sub hx hxy]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hdiff]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrpow_eq : ∀ u : ℝ, (2 : ℝ) ^ (-u) = Real.exp (-(Real.log 2 * u)) := fun u ↦ by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hint_exp : ∫ u in x..y, 2 * (2 : ℝ) ^ (-u) =
      (2 / Real.log 2) * ((2 : ℝ) ^ (-x) - (2 : ℝ) ^ (-y)) := by
    have hcongr : ∫ u in x..y, 2 * (2 : ℝ) ^ (-u) =
        ∫ u in x..y, 2 * Real.exp (-(Real.log 2 * u)) :=
      intervalIntegral.integral_congr fun u _ ↦ by rw [hrpow_eq]
    rw [hcongr]
    have hftc : ∫ u in x..y, 2 * Real.exp (-(Real.log 2 * u)) =
        (-(2 / Real.log 2) * Real.exp (-(Real.log 2 * y))) -
        (-(2 / Real.log 2) * Real.exp (-(Real.log 2 * x))) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ -(2 / Real.log 2) * Real.exp (-(Real.log 2 * u))) (fun u _ ↦ ?_) ?_
      · have hlin : HasDerivAt (fun t : ℝ ↦ -(Real.log 2 * t)) (-Real.log 2) u := by
          simpa using ((hasDerivAt_id u).const_mul (Real.log 2)).fun_neg
        have hd := hlin.exp.const_mul (-(2 / Real.log 2))
        refine hd.congr_deriv ?_
        field_simp [ne_of_gt hlog_pos]
      · exact (by fun_prop : Continuous fun u : ℝ ↦ 2 * Real.exp (-(Real.log 2 * u))).intervalIntegrable x y
    rw [hftc, ← hrpow_eq y, ← hrpow_eq x]
    ring
  have h1 : |∫ u in x..y, (U' u - 2)| ≤ ∫ u in x..y, |U' u - 2| :=
    intervalIntegral.abs_integral_le_integral_abs hxy
  have h2 : ∫ u in x..y, |U' u - 2| ≤ ∫ u in x..y, 2 * (2 : ℝ) ^ (-u) := by
    refine intervalIntegral.integral_mono_on hxy
      ((intervalIntegrable_U' x y).sub intervalIntegrable_const).abs
      ((Continuous.const_mul (by fun_prop) 2).intervalIntegrable x y) fun u hu ↦ ?_
    exact abs_U'_sub_two_le (le_trans hx hu.1)
  have h3 : (2 / Real.log 2) * ((2 : ℝ) ^ (-x) - (2 : ℝ) ^ (-y)) ≤
      (2 / Real.log 2) * (2 : ℝ) ^ (-x) := by
    have hpy : (0 : ℝ) < (2 : ℝ) ^ (-y) := Real.rpow_pos_of_pos (by norm_num) (-y)
    have hcoeff : 0 < 2 / Real.log 2 := div_pos (by norm_num) hlog_pos
    nlinarith
  linarith

/-- **Lemma 2(3).** For all `x ≥ 0`, `|U(x) - (2x + 2/3)| ≤ 3 * 2^(-x)`. -/
theorem abs_U_sub_linear_le {x : ℝ} (hx : 0 ≤ x) :
    |U x - (2 * x + 2 / 3)| ≤ 3 * (2 : ℝ) ^ (-x) := by
  have hlog_lt := two_div_log_two_lt_three
  have hgap : 0 < (3 - 2 / Real.log 2) * (2 : ℝ) ^ (-x) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) (-x))
  have hEy : ∀ y : ℝ, 1 ≤ y → |(U y - 2 * y) - 2 / 3| ≤ 6 * (2 : ℝ) ^ (-y) := by
    intro y hy
    have hF2 := renewal_F2 hy
    have h_ident : ((U y - 2 * y) - 2 / 3) / 2 =
        ∫ t in (0 : ℝ)..1, t * ((U y - 2 * y) - (U (y - 1 + t) - 2 * (y - 1 + t))) := by
      have hint_shift : IntervalIntegrable (fun t ↦ U (y - 1 + t)) volume 0 1 := by
        have h := (intervalIntegrable_U (y - 1 + 0) (y - 1 + 1)).comp_add_left (y - 1)
        simpa using h
      have hint_tU : IntervalIntegrable (fun t ↦ t * U (y - 1 + t)) volume 0 1 :=
        hint_shift.continuousOn_mul continuousOn_id
      have h_t : ∫ t in (0 : ℝ)..1, (t : ℝ) = 1 / 2 := by
        rw [integral_id]
        norm_num
      have h_t2 : ∫ t in (0 : ℝ)..1, (t : ℝ) ^ 2 = 1 / 3 := by
        rw [integral_pow]
        norm_num
      have h_split :
          (∫ t in (0 : ℝ)..1, t * ((U y - 2 * y) - (U (y - 1 + t) - 2 * (y - 1 + t)))) =
          ∫ t in (0 : ℝ)..1, (((U y - 2) * t + 2 * t ^ 2) - t * U (y - 1 + t)) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      have hint_lin : IntervalIntegrable (fun t : ℝ ↦ (U y - 2) * t) volume 0 1 :=
        (by fun_prop : Continuous fun t : ℝ ↦ (U y - 2) * t).intervalIntegrable 0 1
      have hint_quad : IntervalIntegrable (fun t : ℝ ↦ 2 * t ^ 2) volume 0 1 :=
        (by fun_prop : Continuous fun t : ℝ ↦ 2 * t ^ 2).intervalIntegrable 0 1
      rw [h_split,
        intervalIntegral.integral_sub (hint_lin.add hint_quad) hint_tU,
        intervalIntegral.integral_add hint_lin hint_quad,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        h_t, h_t2, hF2]
      ring
    have hint_diff : IntervalIntegrable
        (fun t ↦ t * ((U y - 2 * y) - (U (y - 1 + t) - 2 * (y - 1 + t)))) volume 0 1 := by
      have h1 : IntervalIntegrable (fun t ↦ U (y - 1 + t)) volume 0 1 := by
        have h := (intervalIntegrable_U (y - 1 + 0) (y - 1 + 1)).comp_add_left (y - 1)
        simpa using h
      have hpoly : IntervalIntegrable (fun t : ℝ ↦ (U y - 2 * y) + 2 * (y - 1 + t)) volume 0 1 :=
        (by fun_prop : Continuous fun t : ℝ ↦ (U y - 2 * y) + 2 * (y - 1 + t)).intervalIntegrable 0 1
      have hsub : IntervalIntegrable
          (fun t ↦ (U y - 2 * y) - (U (y - 1 + t) - 2 * (y - 1 + t))) volume 0 1 := by
        convert hpoly.sub h1 using 1
        ext t
        ring
      exact hsub.continuousOn_mul continuousOn_id
    have hbound_int : |∫ t in (0 : ℝ)..1,
        t * ((U y - 2 * y) - (U (y - 1 + t) - 2 * (y - 1 + t)))| ≤ 3 * (2 : ℝ) ^ (-y) := by
      calc |∫ t in (0 : ℝ)..1, t * ((U y - 2 * y) - (U (y - 1 + t) - 2 * (y - 1 + t)))|
          ≤ ∫ t in (0 : ℝ)..1, |t * ((U y - 2 * y) - (U (y - 1 + t) - 2 * (y - 1 + t)))| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ t in (0 : ℝ)..1, t * (6 * (2 : ℝ) ^ (-y)) := by
            refine intervalIntegral.integral_mono_on (by norm_num) hint_diff.abs
              ((continuous_id.mul continuous_const).intervalIntegrable 0 1) fun t ht ↦ ?_
            rw [abs_mul, abs_of_nonneg ht.1]
            refine mul_le_mul_of_nonneg_left ?_ ht.1
            have hE := abs_E_sub_le (x := y - 1 + t) (y := y) (by linarith [ht.1]) (by linarith [ht.2])
            have hpow : (2 : ℝ) ^ (-(y - 1 + t)) ≤ 2 * (2 : ℝ) ^ (-y) := by
              have hmul : 2 * (2 : ℝ) ^ (-y) = (2 : ℝ) ^ (1 - y) := by
                calc (2 : ℝ) * (2 : ℝ) ^ (-y)
                    = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-y) := by rw [Real.rpow_one]
                  _ = (2 : ℝ) ^ (1 + (-y)) :=
                      (Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (-y)).symm
                  _ = (2 : ℝ) ^ (1 - y) := by ring_nf
              rw [hmul]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [ht.1])
            have hpos_pow : 0 ≤ (2 : ℝ) ^ (-(y - 1 + t)) :=
              le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
            nlinarith
        _ = (∫ t in (0 : ℝ)..1, (t : ℝ)) * (6 * (2 : ℝ) ^ (-y)) :=
            intervalIntegral.integral_mul_const _ _
        _ = 3 * (2 : ℝ) ^ (-y) := by
            rw [integral_id]
            norm_num
            ring
    rw [← h_ident, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbound_int
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hgap (by norm_num : (0 : ℝ) < 6))
    (show (1 / 2 : ℝ) < 1 by norm_num)
  let y : ℝ := max x 1 + n
  have hxy : x ≤ y := by
    have : x ≤ max x 1 := le_max_left x 1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hy1 : 1 ≤ y := by
    have : 1 ≤ max x 1 := le_max_right x 1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h2y : (2 : ℝ) ^ (-y) ≤ (1 / 2 : ℝ) ^ n := by
    have hpow : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hpow]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : 0 ≤ max x 1 := le_trans (by norm_num) (le_max_right x 1)
    linarith
  have h6 : 6 * (2 : ℝ) ^ (-y) ≤ (3 - 2 / Real.log 2) * (2 : ℝ) ^ (-x) := by
    have h6' : 6 * (1 / 2 : ℝ) ^ n < (3 - 2 / Real.log 2) * (2 : ℝ) ^ (-x) := by
      rwa [lt_div_iff₀ (by norm_num : (0 : ℝ) < 6), mul_comm] at hn
    linarith
  have htri : |U x - (2 * x + 2 / 3)| ≤
      |(U y - 2 * y) - (U x - 2 * x)| + |(U y - 2 * y) - 2 / 3| := by
    have heq : U x - (2 * x + 2 / 3) =
        -((U y - 2 * y) - (U x - 2 * x)) + ((U y - 2 * y) - 2 / 3) := by ring
    rw [heq]
    calc |-((U y - 2 * y) - (U x - 2 * x)) + ((U y - 2 * y) - 2 / 3)|
        ≤ |-((U y - 2 * y) - (U x - 2 * x))| + |(U y - 2 * y) - 2 / 3| := abs_add_le _ _
      _ = |(U y - 2 * y) - (U x - 2 * x)| + |(U y - 2 * y) - 2 / 3| := by rw [abs_neg]
  have h1 := abs_E_sub_le hx hxy
  have h2 := hEy y hy1
  linarith

end SidonUpperBound
