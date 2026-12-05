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

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import SidonUpperBound.Renewal

/-!
# Finite-$N$ Algebraic Bounds and Completing the Square

This file implements Step 4 of the proof of Theorem 1 for all integers $N \ge 10^7$:
- Scale bounds for $M = \lfloor \sqrt{2}\, N^{3/4} \rfloor$, $T = N - 1 + M$, and $R = T / M$.
- Exponential tail estimate $\varepsilon_N = 205\,T \cdot 2^{-R} < 0.003$.
- Algebraic reduction of the Cauchy–Schwarz inequality to the closed-form bound
  $k \le \sqrt{N} + \frac{2\sqrt{2}}{3} N^{1/4} + \frac{4}{9}$.
- Strict comparison $\frac{2\sqrt{2}}{3} < 0.94349$.
-/

@[expose] public section

open Set

namespace SidonUpperBound

/-- Exact numerical comparison `2 * √2 / 3 < 0.94349`. -/
theorem two_sqrt_two_div_three_lt : 2 * Real.sqrt 2 / 3 < (0.94349 : ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

theorem sqrt_two_bounds : (1.414 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1.415 : ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- Fourth-root identities for `q = N^(1/4)` when `0 < N`. -/
theorem fourth_root_pows {x : ℝ} (hx : 0 < x) :
    0 < x ^ (4⁻¹ : ℝ) ∧
    (x ^ (4⁻¹ : ℝ)) ^ 2 = Real.sqrt x ∧
    (x ^ (4⁻¹ : ℝ)) ^ 3 = x ^ (3 / 4 : ℝ) ∧
    (x ^ (4⁻¹ : ℝ)) ^ 4 = x := by
  refine ⟨Real.rpow_pos_of_pos hx _, ?_, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hx)]
    norm_num
  · rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (le_of_lt hx)]
    norm_num
  · rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (le_of_lt hx)]
    norm_num

theorem fourth_root_ge {N : ℕ} (hN : 10 ^ 7 ≤ N) : (56.2 : ℝ) ≤ (N : ℝ) ^ (4⁻¹ : ℝ) := by
  have hN_ge : (10 ^ 7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  obtain ⟨hq_pos, _, _, hq4⟩ := fourth_root_pows hN_pos
  by_contra hlt
  push Not at hlt
  have hpow : ((N : ℝ) ^ (4⁻¹ : ℝ)) ^ 4 < (56.2 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hlt (le_of_lt hq_pos) (by norm_num)
  rw [hq4] at hpow
  norm_num at hpow
  linarith

/-- Scale bounds for `M = ⌊√2 N^(3/4)⌋`, `T = N - 1 + M`, `R = T / M` when `N ≥ 10^7`. -/
theorem scale_bounds {N : ℕ} (hN : 10 ^ 7 ≤ N) :
    let q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
    let M : ℕ := Nat.floor (Real.sqrt 2 * (N : ℝ) ^ (3 / 4 : ℝ))
    let T : ℝ := (N : ℝ) - 1 + (M : ℝ)
    let R : ℝ := T / (M : ℝ)
    (1.4 : ℝ) * q ^ 3 < (M : ℝ) ∧
    (M : ℝ) ≤ Real.sqrt 2 * q ^ 3 ∧
    Real.sqrt 2 * q ^ 3 - 1 < (M : ℝ) ∧
    T < (1.03 : ℝ) * (N : ℝ) ∧
    q / Real.sqrt 2 + 1 / 2 < R ∧
    (4 : ℝ) ≤ R := by
  intro q M T R
  have hN_ge : (10 ^ 7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  obtain ⟨hq_pos, _, hq3, hq4⟩ := fourth_root_pows hN_pos
  change 0 < q at hq_pos
  change q ^ 3 = (N : ℝ) ^ (3 / 4 : ℝ) at hq3
  change q ^ 4 = (N : ℝ) at hq4
  have hq56 : (56.2 : ℝ) ≤ q := fourth_root_ge hN
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt_two_bounds
  have hs2_pos : 0 < Real.sqrt 2 := by linarith
  have harg_nn : 0 ≤ Real.sqrt 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hM_le : (M : ℝ) ≤ Real.sqrt 2 * q ^ 3 := by
    rw [hq3]
    exact Nat.floor_le harg_nn
  have hM_gt : Real.sqrt 2 * q ^ 3 - 1 < (M : ℝ) := by
    rw [hq3]
    linarith only [Nat.lt_floor_add_one (Real.sqrt 2 * (N : ℝ) ^ (3 / 4 : ℝ))]
  have hq3_ge : (56.2 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq56 3
  have hM_14 : (1.4 : ℝ) * q ^ 3 < (M : ℝ) := by
    have h1 : (1 : ℝ) < (0.014 : ℝ) * q ^ 3 := by nlinarith only [hq3_ge]
    nlinarith only [hM_gt, hs2_lo, h1, hq3_ge]
  have hq3_pos : 0 < q ^ 3 := pow_pos hq_pos 3
  have hM_pos : 0 < (M : ℝ) := by nlinarith only [hM_14, hq3_pos]
  have hT_lt : T < (1.03 : ℝ) * (N : ℝ) := by
    have h1 : T ≤ q ^ 4 - 1 + Real.sqrt 2 * q ^ 3 := by
      have : T = q ^ 4 - 1 + (M : ℝ) := by simp only [T, hq4]
      linarith only [this, hM_le]
    have h2 : Real.sqrt 2 * q ^ 3 < (0.03 : ℝ) * q ^ 4 := by
      have h3 : Real.sqrt 2 < (0.03 : ℝ) * q := by linarith only [hs2_hi, hq56]
      have h4 : Real.sqrt 2 * q ^ 3 < ((0.03 : ℝ) * q) * q ^ 3 :=
        mul_lt_mul_of_pos_right h3 hq3_pos
      linarith only [h4, show ((0.03 : ℝ) * q) * q ^ 3 = (0.03 : ℝ) * q ^ 4 by ring]
    linarith only [h1, h2, hq4]
  have hR_gt : q / Real.sqrt 2 + 1 / 2 < R := by
    have hR_eq : R = ((N : ℝ) - 1) / (M : ℝ) + 1 := by
      simp only [R, T]
      field_simp [ne_of_gt hM_pos]
    rw [hR_eq]
    have hs2q3_pos : 0 < Real.sqrt 2 * q ^ 3 := mul_pos hs2_pos hq3_pos
    have hdiv : ((N : ℝ) - 1) / (Real.sqrt 2 * q ^ 3) ≤ ((N : ℝ) - 1) / (M : ℝ) :=
      div_le_div_of_nonneg_left (by linarith only [hN_ge]) hM_pos hM_le
    have hsplit : ((N : ℝ) - 1) / (Real.sqrt 2 * q ^ 3) =
        q / Real.sqrt 2 - 1 / (Real.sqrt 2 * q ^ 3) := by
      rw [← hq4]
      field_simp [ne_of_gt hq_pos, ne_of_gt hs2_pos]
    have htiny : 1 / (Real.sqrt 2 * q ^ 3) < 1 / 2 := by
      rw [div_lt_div_iff₀ hs2q3_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hs2_lo, hq3_ge]
    linarith only [hdiv, hsplit, htiny]
  have hR4 : (4 : ℝ) ≤ R := by
    have hdiv39 : (39 : ℝ) < q / Real.sqrt 2 := by
      rw [lt_div_iff₀ hs2_pos]
      linarith only [hq56, hs2_hi]
    linarith only [hR_gt, hdiv39]
  exact ⟨hM_14, hM_le, hM_gt, hT_lt, hR_gt, hR4⟩

/-- The function `x ↦ x^4 * exp(-(log 2 / √2) * x)` is antitone on `[56.2, ∞)`. -/
private theorem antitoneOn_quartic_exp :
    AntitoneOn (fun x : ℝ ↦ x ^ 4 * Real.exp (-(Real.log 2 / Real.sqrt 2) * x)) (Ici 56.2) := by
  let c : ℝ := Real.log 2 / Real.sqrt 2
  have hc_gt : (4 / 9 : ℝ) < c := by
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_gt : (2 / 3 : ℝ) < Real.log 2 := by
      have h := two_div_log_two_lt_three
      rw [div_lt_iff₀ hlog_pos] at h
      linarith
    have hs2_lt : Real.sqrt 2 < (3 / 2 : ℝ) := lt_trans sqrt_two_bounds.2 (by norm_num)
    have hs2_pos : 0 < Real.sqrt 2 := lt_trans (by norm_num) sqrt_two_bounds.1
    rw [show c = Real.log 2 / Real.sqrt 2 from rfl, div_lt_div_iff₀ (by norm_num) hs2_pos]
    nlinarith
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 4 * Real.exp (-c * t))
      (x ^ 3 * Real.exp (-c * x) * (4 - c * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
      simpa using hasDerivAt_pow 4 x
    have h2 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have hd := h1.fun_mul h2.exp
    refine hd.congr_deriv ?_
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 56.2) ?_ ?_ ?_
  · exact ((continuous_id.pow 4).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  · exact fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hderiv x).deriv]
    have hx_pos : 0 < x := by linarith only [hx]
    have hexp_pos : 0 < Real.exp (-c * x) := Real.exp_pos _
    have hfac : 4 - c * x ≤ 0 := by nlinarith only [hc_gt, hx]
    have hpre : 0 ≤ x ^ 3 * Real.exp (-c * x) := by positivity
    nlinarith only [hpre, hfac]

/-- Exponential error bound `205 * T * 2^(-R) < 0.003` for all `N ≥ 10^7`. -/
theorem eps_lt {N : ℕ} (hN : 10 ^ 7 ≤ N) :
    let M : ℕ := Nat.floor (Real.sqrt 2 * (N : ℝ) ^ (3 / 4 : ℝ))
    let T : ℝ := (N : ℝ) - 1 + (M : ℝ)
    let R : ℝ := T / (M : ℝ)
    205 * T * (2 : ℝ) ^ (-R) < (0.003 : ℝ) := by
  intro M T R
  have hN_ge : (10 ^ 7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  set q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
  obtain ⟨hq_pos, _, _, hq4⟩ := fourth_root_pows hN_pos
  change 0 < q at hq_pos
  change q ^ 4 = (N : ℝ) at hq4
  have hq56 : (56.2 : ℝ) ≤ q := fourth_root_ge hN
  obtain ⟨_, _, _, hT_lt, hR_gt, _⟩ := scale_bounds hN
  change T < (1.03 : ℝ) * (N : ℝ) at hT_lt
  change q / Real.sqrt 2 + 1 / 2 < R at hR_gt
  have hrpow_exp : ∀ x : ℝ, (2 : ℝ) ^ (-(x / Real.sqrt 2)) =
      Real.exp (-(Real.log 2 / Real.sqrt 2) * x) := fun x ↦ by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hmono : q ^ 4 * (2 : ℝ) ^ (-(q / Real.sqrt 2)) ≤
      (56.2 : ℝ) ^ 4 * (2 : ℝ) ^ (-((56.2 : ℝ) / Real.sqrt 2)) := by
    rw [hrpow_exp q, hrpow_exp 56.2]
    exact antitoneOn_quartic_exp (by simp : (56.2 : ℝ) ∈ Ici 56.2) hq56 hq56
  have h2R : (2 : ℝ) ^ (-R) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2)) := by
    have hsplit : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2)) =
        (2 : ℝ) ^ (-(q / Real.sqrt 2 + 1 / 2)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    rw [hsplit]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hR_gt])
  have h40 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-((56.2 : ℝ) / Real.sqrt 2)) ≤
      (2 : ℝ) ^ (-(40 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hs2_hi := sqrt_two_bounds.2
    have hs2_pos : 0 < Real.sqrt 2 := lt_trans (by norm_num) sqrt_two_bounds.1
    have hdiv : (39.5 : ℝ) < 56.2 / Real.sqrt 2 := by
      rw [lt_div_iff₀ hs2_pos]
      linarith only [hs2_hi]
    linarith only [hdiv]
  have h2_40 : (2 : ℝ) ^ (-(40 : ℝ)) = ((2 : ℝ) ^ (40 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast]
    norm_num
  have hT_nn : 0 ≤ T := by
    simp only [T]
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith only [hN_ge, this]
  have hstep1 : 205 * T * (2 : ℝ) ^ (-R) <
      205 * ((1.03 : ℝ) * q ^ 4) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2))) := by
    have h1 : 205 * T * (2 : ℝ) ^ (-R) ≤
        205 * T * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2))) :=
      mul_le_mul_of_nonneg_left h2R (by linarith only [hT_nn])
    have h2 : 205 * T * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2))) <
        205 * ((1.03 : ℝ) * q ^ 4) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2))) := by
      have hpos : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2)) := by positivity
      rw [hq4]
      exact mul_lt_mul_of_pos_right (by linarith only [hT_lt]) hpos
    linarith only [h1, h2]
  have hstep2 :
      205 * ((1.03 : ℝ) * q ^ 4) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2))) ≤
      205 * (1.03 : ℝ) * (56.2 : ℝ) ^ 4 * ((2 : ℝ) ^ (40 : ℕ))⁻¹ := by
    have hrew1 :
        205 * ((1.03 : ℝ) * q ^ 4) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2))) =
        (205 * (1.03 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) * (q ^ 4 * (2 : ℝ) ^ (-(q / Real.sqrt 2))) := by
      ring
    have hrew2 :
        (205 * (1.03 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
          ((56.2 : ℝ) ^ 4 * (2 : ℝ) ^ (-((56.2 : ℝ) / Real.sqrt 2))) =
        (205 * (1.03 : ℝ) * (56.2 : ℝ) ^ 4) *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-((56.2 : ℝ) / Real.sqrt 2))) := by
      ring
    rw [hrew1]
    calc (205 * (1.03 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) * (q ^ 4 * (2 : ℝ) ^ (-(q / Real.sqrt 2)))
        ≤ (205 * (1.03 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
            ((56.2 : ℝ) ^ 4 * (2 : ℝ) ^ (-((56.2 : ℝ) / Real.sqrt 2))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = (205 * (1.03 : ℝ) * (56.2 : ℝ) ^ 4) *
            ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-((56.2 : ℝ) / Real.sqrt 2))) := hrew2
      _ ≤ (205 * (1.03 : ℝ) * (56.2 : ℝ) ^ 4) * (2 : ℝ) ^ (-(40 : ℝ)) :=
          mul_le_mul_of_nonneg_left h40 (by norm_num)
      _ = 205 * (1.03 : ℝ) * (56.2 : ℝ) ^ 4 * ((2 : ℝ) ^ (40 : ℕ))⁻¹ := by rw [h2_40]
  have hnum : 205 * (1.03 : ℝ) * (56.2 : ℝ) ^ 4 * ((2 : ℝ) ^ (40 : ℕ))⁻¹ < (0.003 : ℝ) := by
    norm_num
  linarith only [hstep1, hstep2, hnum]

/-- Step 4 completing-the-square algebraic deduction of the closed-form Sidon bound. -/
theorem algebraic_sidon_bound {N k : ℕ} (hN : 10 ^ 7 ≤ N)
    (hET : (k : ℝ) - 1 ≤ Real.sqrt (2 * (N : ℝ)))
    (hCS :
      let M : ℕ := Nat.floor (Real.sqrt 2 * (N : ℝ) ^ (3 / 4 : ℝ))
      let T : ℝ := (N : ℝ) - 1 + (M : ℝ)
      let R : ℝ := T / (M : ℝ)
      ((k : ℝ) * (M : ℝ)) ^ 2 ≤
        ((N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + 205 * T * (2 : ℝ) ^ (-R)) *
        ((M : ℝ) ^ 2 + (4 / 3 : ℝ) * ((k : ℝ) - 1) * (M : ℝ) + 1 / 3)) :
    (k : ℝ) ≤ Real.sqrt (N : ℝ) + (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (4⁻¹ : ℝ) + 4 / 9 := by
  have hN_ge : (10 ^ 7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge]
  set q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
  set M : ℕ := Nat.floor (Real.sqrt 2 * (N : ℝ) ^ (3 / 4 : ℝ))
  set T : ℝ := (N : ℝ) - 1 + (M : ℝ)
  set R : ℝ := T / (M : ℝ)
  set eps : ℝ := 205 * T * (2 : ℝ) ^ (-R)
  obtain ⟨hq_pos, hq2, hq3, hq4⟩ := fourth_root_pows hN_pos
  change 0 < q at hq_pos
  change q ^ 2 = Real.sqrt (N : ℝ) at hq2
  change q ^ 3 = (N : ℝ) ^ (3 / 4 : ℝ) at hq3
  change q ^ 4 = (N : ℝ) at hq4
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero]
    positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
  obtain ⟨hM_14, hM_le, hM_gt, hT_lt, _, _⟩ := scale_bounds hN
  change (1.4 : ℝ) * q ^ 3 < (M : ℝ) at hM_14
  change (M : ℝ) ≤ Real.sqrt 2 * q ^ 3 at hM_le
  change Real.sqrt 2 * q ^ 3 - 1 < (M : ℝ) at hM_gt
  change T < (1.03 : ℝ) * (N : ℝ) at hT_lt
  have heps : eps < (0.003 : ℝ) := eps_lt hN
  have hq56 : (56.2 : ℝ) ≤ q := fourth_root_ge hN
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt_two_bounds
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := by linarith only [hs2_lo]
  have hq3_pos : 0 < q ^ 3 := pow_pos hq_pos 3
  have hM_pos : 0 < (M : ℝ) := by nlinarith only [hM_14, hq3_pos]
  have hM2_pos : 0 < (M : ℝ) ^ 2 := sq_pos_of_pos hM_pos
  -- Divide Cauchy–Schwarz by `M^2`.
  have hCS_div : (k : ℝ) ^ 2 ≤
      ((N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + eps) *
      (1 + (4 / 3 : ℝ) * ((k : ℝ) - 1) / (M : ℝ) + 1 / (3 * (M : ℝ) ^ 2)) := by
    have h1 : ((k : ℝ) * (M : ℝ)) ^ 2 = (k : ℝ) ^ 2 * (M : ℝ) ^ 2 := by ring
    have h2 : (1 + (4 / 3 : ℝ) * ((k : ℝ) - 1) / (M : ℝ) + 1 / (3 * (M : ℝ) ^ 2)) * (M : ℝ) ^ 2 =
        (M : ℝ) ^ 2 + (4 / 3 : ℝ) * ((k : ℝ) - 1) * (M : ℝ) + 1 / 3 := by
      field_simp [ne_of_gt hM_pos]
    have hmul : (k : ℝ) ^ 2 * (M : ℝ) ^ 2 ≤
        (((N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + eps) *
          (1 + (4 / 3 : ℝ) * ((k : ℝ) - 1) / (M : ℝ) + 1 / (3 * (M : ℝ) ^ 2))) * (M : ℝ) ^ 2 := by
      calc (k : ℝ) ^ 2 * (M : ℝ) ^ 2
          = ((k : ℝ) * (M : ℝ)) ^ 2 := h1.symm
        _ ≤ ((N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + eps) *
              ((M : ℝ) ^ 2 + (4 / 3 : ℝ) * ((k : ℝ) - 1) * (M : ℝ) + 1 / 3) := hCS
        _ = ((N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + eps) *
              ((1 + (4 / 3 : ℝ) * ((k : ℝ) - 1) / (M : ℝ) + 1 / (3 * (M : ℝ) ^ 2)) * (M : ℝ) ^ 2) := by
            rw [h2]
        _ = (((N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + eps) *
              (1 + (4 / 3 : ℝ) * ((k : ℝ) - 1) / (M : ℝ) + 1 / (3 * (M : ℝ) ^ 2))) * (M : ℝ) ^ 2 := by
            ring
    exact le_of_mul_le_mul_right hmul hM2_pos
  -- Expand the RHS into 3 terms.
  have hRHS_expand :
      ((N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + eps) *
      (1 + (4 / 3 : ℝ) * ((k : ℝ) - 1) / (M : ℝ) + 1 / (3 * (M : ℝ) ^ 2)) =
      ((N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + eps) +
      (4 / 3 : ℝ) * ((k : ℝ) - 1) * (((N : ℝ) - 1 + eps) / (M : ℝ) + 2 / 3) +
      ((N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + eps) / (3 * (M : ℝ) ^ 2) := by
    field_simp [ne_of_gt hM_pos]
    ring
  -- Term 1 bound.
  have hterm1 : (N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + eps ≤
      q ^ 4 + (2 * Real.sqrt 2 / 3) * q ^ 3 - 0.997 := by
    linarith only [hq4, hM_le, heps]
  -- Term 2 bound via Erdős–Turán `k - 1 ≤ √2 q^2`.
  have hET_q : (k : ℝ) - 1 ≤ Real.sqrt 2 * q ^ 2 := by
    have hsqrt : Real.sqrt (2 * (N : ℝ)) = Real.sqrt 2 * q ^ 2 := by
      rw [Real.sqrt_mul (by norm_num), hq2]
    linarith only [hET, hsqrt]
  have hq3_ge : (56.2 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq56 3
  have hden_pos : 0 < Real.sqrt 2 * q ^ 3 - 1 := by
    nlinarith only [hs2_lo, hq3_ge]
  have hfrac_lt : ((N : ℝ) - 1 + eps) / (M : ℝ) ≤
      q / Real.sqrt 2 + q / (Real.sqrt 2 * (Real.sqrt 2 * q ^ 3 - 1)) := by
    have hnum_le : (N : ℝ) - 1 + eps ≤ q ^ 4 := by
      linarith only [hq4, heps]
    have h1 : ((N : ℝ) - 1 + eps) / (M : ℝ) ≤ q ^ 4 / (Real.sqrt 2 * q ^ 3 - 1) := by
      calc ((N : ℝ) - 1 + eps) / (M : ℝ)
          ≤ q ^ 4 / (M : ℝ) := div_le_div_of_nonneg_right hnum_le (le_of_lt hM_pos)
        _ ≤ q ^ 4 / (Real.sqrt 2 * q ^ 3 - 1) :=
            div_le_div_of_nonneg_left (pow_nonneg (le_of_lt hq_pos) 4) hden_pos (le_of_lt hM_gt)
    have h2 : q ^ 4 / (Real.sqrt 2 * q ^ 3 - 1) =
        q / Real.sqrt 2 + q / (Real.sqrt 2 * (Real.sqrt 2 * q ^ 3 - 1)) := by
      have hne1 : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
      have hne2 : Real.sqrt 2 * q ^ 3 - 1 ≠ 0 := ne_of_gt hden_pos
      have hmul : (q / Real.sqrt 2 + q / (Real.sqrt 2 * (Real.sqrt 2 * q ^ 3 - 1))) *
          (Real.sqrt 2 * q ^ 3 - 1) = q ^ 4 := by
        calc (q / Real.sqrt 2 + q / (Real.sqrt 2 * (Real.sqrt 2 * q ^ 3 - 1))) *
              (Real.sqrt 2 * q ^ 3 - 1)
            = q / Real.sqrt 2 * (Real.sqrt 2 * q ^ 3 - 1) +
              q / Real.sqrt 2 / (Real.sqrt 2 * q ^ 3 - 1) * (Real.sqrt 2 * q ^ 3 - 1) := by
              rw [div_mul_eq_div_div]; ring
          _ = q / Real.sqrt 2 * (Real.sqrt 2 * q ^ 3 - 1) + q / Real.sqrt 2 := by
              rw [div_mul_cancel₀ _ hne2]
          _ = q / Real.sqrt 2 * Real.sqrt 2 * q ^ 3 := by ring
          _ = q ^ 4 := by rw [div_mul_cancel₀ _ hne1]; ring
      rw [div_eq_iff hne2]
      exact hmul.symm
    linarith only [h1, h2]
  have hsmall2 : (4 / 3 : ℝ) * ((k : ℝ) - 1) *
      (q / (Real.sqrt 2 * (Real.sqrt 2 * q ^ 3 - 1))) ≤ 1 := by
    have hfrac_nn : 0 ≤ q / (Real.sqrt 2 * (Real.sqrt 2 * q ^ 3 - 1)) :=
      div_nonneg (le_of_lt hq_pos) (le_of_lt (mul_pos hs2_pos hden_pos))
    have h1 : (4 / 3 : ℝ) * ((k : ℝ) - 1) *
        (q / (Real.sqrt 2 * (Real.sqrt 2 * q ^ 3 - 1))) ≤
        (4 / 3 : ℝ) * (Real.sqrt 2 * q ^ 2) *
        (q / (Real.sqrt 2 * (Real.sqrt 2 * q ^ 3 - 1))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hET_q (by norm_num)) hfrac_nn
    have h2 : (4 / 3 : ℝ) * (Real.sqrt 2 * q ^ 2) *
        (q / (Real.sqrt 2 * (Real.sqrt 2 * q ^ 3 - 1))) =
        (4 / 3 : ℝ) * q ^ 3 / (Real.sqrt 2 * q ^ 3 - 1) := by
      have hne1 : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
      have hne2 : Real.sqrt 2 * q ^ 3 - 1 ≠ 0 := ne_of_gt hden_pos
      field_simp [hne1, hne2]
    have h3 : (4 / 3 : ℝ) * q ^ 3 / (Real.sqrt 2 * q ^ 3 - 1) ≤ 1 := by
      rw [div_le_one hden_pos]
      nlinarith only [hs2_lo, hq3_ge]
    linarith only [h1, h2, h3]
  have hterm2 : (4 / 3 : ℝ) * ((k : ℝ) - 1) * (((N : ℝ) - 1 + eps) / (M : ℝ) + 2 / 3) ≤
      (4 / 3 : ℝ) * ((k : ℝ) - 1) * (q / Real.sqrt 2 + 2 / 3) + 1 := by
    have hk_nn : 0 ≤ (4 / 3 : ℝ) * ((k : ℝ) - 1) := by linarith only [hk1]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hfrac_lt (2 / 3)) hk_nn
    linarith only [hmul, hsmall2]
  -- Term 3 bound.
  have hterm3 : ((N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + eps) / (3 * (M : ℝ) ^ 2) ≤ (0.001 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hnum : (N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + eps ≤ (1.04 : ℝ) * q ^ 4 := by
      have hT_def : T = (N : ℝ) - 1 + (M : ℝ) := rfl
      have h1 : (N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + eps ≤ T + 1 := by
        linarith only [hT_def, hM_pos, heps]
      linarith only [h1, hT_lt, hq4, hN_ge]
    have hM2_ge : (1.96 : ℝ) * q ^ 6 ≤ (M : ℝ) ^ 2 := by
      have h1 : ((1.4 : ℝ) * q ^ 3) ^ 2 ≤ (M : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_of_lt hM_14) 2
      have h2 : ((1.4 : ℝ) * q ^ 3) ^ 2 = (1.96 : ℝ) * q ^ 6 := by ring
      linarith only [h1, h2]
    have hq2_ge : (56.2 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq56 2
    have hq6 : q ^ 6 = q ^ 4 * q ^ 2 := by ring
    have hq4_pos : 0 < q ^ 4 := pow_pos hq_pos 4
    have hcmp : (1.04 : ℝ) * q ^ 4 ≤ (0.001 : ℝ) * (3 * ((1.96 : ℝ) * q ^ 6)) := by
      rw [hq6]
      nlinarith only [hq2_ge, hq4_pos]
    linarith only [hnum, hM2_ge, hcmp]
  -- Combine all 3 terms and complete the square!
  have h43_sqrt2 : (4 / 3 : ℝ) * (1 / Real.sqrt 2) = 2 * Real.sqrt 2 / 3 := by
    field_simp [ne_of_gt hs2_pos]
    linarith only [hs2_sq]
  have hk_sq : (k : ℝ) ^ 2 ≤
      q ^ 4 + (2 * Real.sqrt 2 / 3) * q ^ 3 +
      (2 * Real.sqrt 2 / 3) * (k : ℝ) * q + (8 / 9 : ℝ) * (k : ℝ) -
      (2 * Real.sqrt 2 / 3) * q - (8 / 9 : ℝ) + (0.004 : ℝ) := by
    have hcombine : (k : ℝ) ^ 2 ≤
        (q ^ 4 + (2 * Real.sqrt 2 / 3) * q ^ 3 - 0.997) +
        ((4 / 3 : ℝ) * ((k : ℝ) - 1) * (q / Real.sqrt 2 + 2 / 3) + 1) + 0.001 := by
      rw [hRHS_expand] at hCS_div
      linarith only [hCS_div, hterm1, hterm2, hterm3]
    have hrew : (4 / 3 : ℝ) * ((k : ℝ) - 1) * (q / Real.sqrt 2 + 2 / 3) =
        (2 * Real.sqrt 2 / 3) * (k : ℝ) * q + (8 / 9 : ℝ) * (k : ℝ) -
        (2 * Real.sqrt 2 / 3) * q - (8 / 9 : ℝ) := by
      have hdiv : q / Real.sqrt 2 = q * (1 / Real.sqrt 2) := by ring
      rw [hdiv]
      linear_combination ((k : ℝ) - 1) * q * h43_sqrt2
    linarith only [hcombine, hrew]
  have hcomplete : ((k : ℝ) - (Real.sqrt 2 / 3) * q - 4 / 9) ^ 2 <
      (q ^ 2 + (Real.sqrt 2 / 3) * q) ^ 2 := by
    have hL : ((k : ℝ) - (Real.sqrt 2 / 3) * q - 4 / 9) ^ 2 =
        (k : ℝ) ^ 2 - (2 * Real.sqrt 2 / 3) * (k : ℝ) * q - (8 / 9 : ℝ) * (k : ℝ) +
        (2 / 9 : ℝ) * q ^ 2 + (8 * Real.sqrt 2 / 27) * q + (16 / 81 : ℝ) := by
      linear_combination (q ^ 2 / 9) * hs2_sq
    have hR : (q ^ 2 + (Real.sqrt 2 / 3) * q) ^ 2 =
        q ^ 4 + (2 * Real.sqrt 2 / 3) * q ^ 3 + (2 / 9 : ℝ) * q ^ 2 := by
      linear_combination (q ^ 2 / 9) * hs2_sq
    rw [hL, hR]
    have hneg_q : -(10 * Real.sqrt 2 / 27) * q < 0 := by nlinarith only [hs2_pos, hq_pos]
    linarith only [hk_sq, hneg_q]
  have hB_pos : 0 < q ^ 2 + (Real.sqrt 2 / 3) * q := by positivity
  have hsqrt_ineq : (k : ℝ) - (Real.sqrt 2 / 3) * q - 4 / 9 < q ^ 2 + (Real.sqrt 2 / 3) * q := by
    nlinarith only [hcomplete, hB_pos]
  rw [← hq2]
  linarith only [hsqrt_ineq]

end SidonUpperBound
