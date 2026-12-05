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

public import Mathlib.MeasureTheory.Integral.Prod
public import SidonUpperBound.Renewal

/-!
# Symmetric Boxcar Kernel, Boundary Weight $\psi_r$, and Energy Bounds

This file establishes Lemmas 3 and 4 of the proof:
- Definition of the symmetric boxcar kernel $f_r(t) = \mathbf{1}_{[(1-r)/2, (1+r)/2]}(t)$
  and boundary weight $\psi_r(u) = \frac{1}{2}(U(u - (1-r)/2) - U(u - (1+r)/2))$.
- **Lemma 3**: $\Phi(s) = \int_0^1 4r \left(\int_0^1 \psi_r(s + t) f_r(t)\,dt\right) dr = 1$
  for all $s \ge 0$.
- **Lemma 4**: $2 \int_0^1 4r \left(\int_0^R \psi_r(u)^2\,du\right) dr - (2R - 1)
  \le \frac{2}{3} + 61 \cdot 2^{-R}$ for all $R \ge 4$.
- Global decay bound $|\psi_r(u) - r| \le 6 \cdot 2^{-u}$ for all $r \in [0, 1]$ and $u \ge 0$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace SidonUpperBound

/-! ### Reusable integration helpers -/

/-- Any measurable function bounded on `uIcc a b` is interval-integrable on `a..b`. -/
theorem intervalIntegrable_of_measurable_bounded {g : ℝ → ℝ} {a b C : ℝ}
    (hm : Measurable g) (hb : ∀ x ∈ uIcc a b, |g x| ≤ C) :
    IntervalIntegrable g volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  have hmem : x ∈ uIcc a b := uIoc_subset_uIcc hx
  have h1 : |g x| ≤ C := hb x hmem
  have hC : 0 ≤ C := le_trans (abs_nonneg _) h1
  simpa [Real.norm_eq_abs, abs_of_nonneg hC] using h1

/-- Fubini swap for an iterated interval integral of a function continuous on `[a, b] × [c, d]`. -/
theorem intervalIntegral_swap_continuousOn {a b c d : ℝ} {g : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, g x y) = ∫ y in c..d, ∫ x in a..b, g x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
    have hint_cc : IntegrableOn (Function.uncurry g) (Icc a b ×ˢ Icc c d)
        (volume.prod volume) :=
      hg.integrableOn_compact hcomp
    exact hint_cc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

/-! ### Definitions of $f_r$, $\psi_r$, $\delta_r$, and $\Phi$ -/

/-- The symmetric boxcar kernel `f_r(t) = 1_{[(1-r)/2, (1+r)/2]}(t)`. -/
noncomputable def f (r t : ℝ) : ℝ :=
  if (1 - r) / 2 ≤ t ∧ t ≤ (1 + r) / 2 then 1 else 0

/-- The boundary weight `ψ_r(u) = (U(u - (1 - r)/2) - U(u - (1 + r)/2)) / 2`. -/
noncomputable def psi (r u : ℝ) : ℝ :=
  (U (u - (1 - r) / 2) - U (u - (1 + r) / 2)) / 2

/-- The deviation `δ_r(u) = ψ_r(u) - r`. -/
noncomputable def delta (r u : ℝ) : ℝ := psi r u - r

/-- The boundary overlap functional `Φ(s) = ∫_0^1 4r (∫_0^1 ψ_r(s + t) f_r(t) dt) dr`. -/
noncomputable def Phi (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, 4 * r * (∫ t in (0 : ℝ)..1, psi r (s + t) * f r t)

theorem f_symm (r t : ℝ) : f r (1 - t) = f r t := by
  simp only [f]
  congr 1
  exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

theorem f_of_mem {r t : ℝ} (h1 : (1 - r) / 2 ≤ t) (h2 : t ≤ (1 + r) / 2) : f r t = 1 := by
  simp [f, h1, h2]

theorem f_of_lt {r t : ℝ} (h : t < (1 - r) / 2) : f r t = 0 := by
  simp [f, not_le.mpr h]

theorem f_of_gt {r t : ℝ} (h : (1 + r) / 2 < t) : f r t = 0 := by
  simp [f, not_le.mpr h]

theorem measurable_f (r : ℝ) : Measurable (f r) := by
  change Measurable (fun t ↦ if (1 - r) / 2 ≤ t ∧ t ≤ (1 + r) / 2 then (1 : ℝ) else 0)
  exact measurable_const.ite measurableSet_Icc measurable_const

theorem measurable_psi (r : ℝ) : Measurable (psi r) :=
  ((measurable_U.comp (measurable_id.sub measurable_const)).sub
    (measurable_U.comp (measurable_id.sub measurable_const))).div_const 2

theorem abs_U_le_of_le {x M : ℝ} (h : x ≤ M) : |U x| ≤ U M := by
  rw [abs_of_nonneg (U_nonneg x)]
  exact monotone_U h

theorem abs_psi_le_bound {r u M : ℝ} (hu : u ≤ M) :
    |psi r u| ≤ U (M - (1 - r) / 2) + U (M - (1 + r) / 2) := by
  have h1 : |U (u - (1 - r) / 2)| ≤ U (M - (1 - r) / 2) := abs_U_le_of_le (by linarith)
  have h2 : |U (u - (1 + r) / 2)| ≤ U (M - (1 + r) / 2) := abs_U_le_of_le (by linarith)
  rw [psi, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub (U (u - (1 - r) / 2)) (U (u - (1 + r) / 2))
  linarith [U_nonneg (M - (1 - r) / 2), U_nonneg (M - (1 + r) / 2)]

theorem intervalIntegrable_psi (r a b : ℝ) : IntervalIntegrable (psi r) volume a b := by
  refine intervalIntegrable_of_measurable_bounded (measurable_psi r)
    (C := U (max a b - (1 - r) / 2) + U (max a b - (1 + r) / 2)) fun u hu ↦ ?_
  have hle : u ≤ max a b := (mem_uIcc.mp hu).elim (fun h ↦ le_trans h.2 (le_max_right a b))
    (fun h ↦ le_trans h.2 (le_max_left a b))
  exact abs_psi_le_bound hle

theorem intervalIntegrable_psi_sq (r a b : ℝ) :
    IntervalIntegrable (fun u ↦ psi r u ^ 2) volume a b := by
  refine intervalIntegrable_of_measurable_bounded ((measurable_psi r).pow_const 2)
    (C := (U (max a b - (1 - r) / 2) + U (max a b - (1 + r) / 2)) ^ 2) fun u hu ↦ ?_
  have hle : u ≤ max a b := (mem_uIcc.mp hu).elim (fun h ↦ le_trans h.2 (le_max_right a b))
    (fun h ↦ le_trans h.2 (le_max_left a b))
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_psi_le_bound hle) 2

theorem continuousAt_psi {r u : ℝ} (h1 : u ≠ (1 - r) / 2) (h2 : u ≠ (1 + r) / 2) :
    ContinuousAt (psi r) u := by
  unfold psi
  refine ContinuousAt.div_const ?_ 2
  refine ContinuousAt.sub ?_ ?_
  · exact (continuousAt_U (sub_ne_zero.mpr h1)).comp (f := fun x : ℝ ↦ x - (1 - r) / 2)
      (continuousAt_id.sub continuousAt_const)
  · exact (continuousAt_U (sub_ne_zero.mpr h2)).comp (f := fun x : ℝ ↦ x - (1 + r) / 2)
      (continuousAt_id.sub continuousAt_const)

/-! ### Inner integral of $\psi_r(s + t) f_r(t)$ -/

/-- Auxiliary inner integral `H(s, r) = ∫_{(1-r)/2}^{(1+r)/2} ψ_r(s + t) dt`. -/
noncomputable def H (s r : ℝ) : ℝ :=
  ∫ t in ((1 - r) / 2)..((1 + r) / 2), psi r (s + t)

theorem integral_psi_mul_f {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) :
    ∫ t in (0 : ℝ)..1, psi r (s + t) * f r t = H s r := by
  set a : ℝ := (1 - r) / 2 with ha_def
  set b : ℝ := (1 + r) / 2 with hb_def
  have ha0 : 0 ≤ a := by linarith [ha_def]
  have hab : a ≤ b := by linarith [ha_def, hb_def]
  have hb1 : b ≤ 1 := by linarith [hb_def]
  have hint_prod : ∀ p q : ℝ, IntervalIntegrable (fun t ↦ psi r (s + t) * f r t) volume p q := by
    intro p q
    have hm : Measurable (fun t ↦ psi r (s + t) * f r t) :=
      ((measurable_psi r).comp (measurable_const.add measurable_id)).mul (measurable_f r)
    refine intervalIntegrable_of_measurable_bounded hm (C :=
        U (s + max p q - (1 - r) / 2) + U (s + max p q - (1 + r) / 2)) fun t ht ↦ ?_
    have hle : t ≤ max p q := (mem_uIcc.mp ht).elim (fun h ↦ le_trans h.2 (le_max_right p q))
      (fun h ↦ le_trans h.2 (le_max_left p q))
    have hf_le : |f r t| ≤ 1 := by
      unfold f
      split_ifs <;> norm_num
    rw [abs_mul]
    calc |psi r (s + t)| * |f r t| ≤ |psi r (s + t)| * 1 :=
          mul_le_mul_of_nonneg_left hf_le (abs_nonneg _)
      _ = |psi r (s + t)| := mul_one _
      _ ≤ _ := abs_psi_le_bound (by linarith)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint_prod 0 a) (hint_prod a 1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint_prod a b) (hint_prod b 1)
  rw [← hsplit1, ← hsplit2]
  have hleft : ∫ t in (0 : ℝ)..a, psi r (s + t) * f r t = 0 := by
    have hne : ∀ᵐ t ∂volume, t ≠ a := by rw [ae_iff]; simp
    have hcongr : ∫ t in (0 : ℝ)..a, psi r (s + t) * f r t = ∫ _t in (0 : ℝ)..a, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with t hta ht
      rw [uIoc_of_le ha0] at ht
      rw [f_of_lt (by linarith [lt_of_le_of_ne ht.2 hta, ha_def]), mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : ∫ t in b..1, psi r (s + t) * f r t = 0 := by
    have hcongr : ∫ t in b..1, psi r (s + t) * f r t = ∫ _t in b..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [uIoc_of_le hb1] at ht
      rw [f_of_gt (by linarith [ht.1, hb_def]), mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hmid : ∫ t in a..b, psi r (s + t) * f r t = ∫ t in a..b, psi r (s + t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    rw [f_of_mem (by linarith [ht.1, ha_def]) (by linarith [ht.2, hb_def]), mul_one]
  rw [hleft, hright, hmid, zero_add, add_zero, H]

theorem H_eq_sub_integrals (s r : ℝ) :
    H s r = ((∫ y in s..(s + r), U y) - (∫ z in (s - r)..s, U z)) / 2 := by
  unfold H psi
  rw [intervalIntegral.integral_div]
  have h1 : IntervalIntegrable (fun t ↦ U (s + t - (1 - r) / 2)) volume
      ((1 - r) / 2) ((1 + r) / 2) := by
    refine intervalIntegrable_of_measurable_bounded
      (measurable_U.comp ((measurable_const.add measurable_id).sub measurable_const))
      (C := U (s + max ((1 - r) / 2) ((1 + r) / 2) - (1 - r) / 2)) fun t ht ↦ ?_
    have hle : t ≤ max ((1 - r) / 2) ((1 + r) / 2) :=
      (mem_uIcc.mp ht).elim (fun h ↦ le_trans h.2 (le_max_right _ _))
        (fun h ↦ le_trans h.2 (le_max_left _ _))
    exact abs_U_le_of_le (by linarith)
  have h2 : IntervalIntegrable (fun t ↦ U (s + t - (1 + r) / 2)) volume
      ((1 - r) / 2) ((1 + r) / 2) := by
    refine intervalIntegrable_of_measurable_bounded
      (measurable_U.comp ((measurable_const.add measurable_id).sub measurable_const))
      (C := U (s + max ((1 - r) / 2) ((1 + r) / 2) - (1 + r) / 2)) fun t ht ↦ ?_
    have hle : t ≤ max ((1 - r) / 2) ((1 + r) / 2) :=
      (mem_uIcc.mp ht).elim (fun h ↦ le_trans h.2 (le_max_right _ _))
        (fun h ↦ le_trans h.2 (le_max_left _ _))
    exact abs_U_le_of_le (by linarith)
  rw [intervalIntegral.integral_sub h1 h2]
  have hc1 : ∫ t in ((1 - r) / 2)..((1 + r) / 2), U (s + t - (1 - r) / 2) =
      ∫ y in s..(s + r), U y := by
    have hc := intervalIntegral.integral_comp_add_left U (s - (1 - r) / 2)
      (a := (1 - r) / 2) (b := (1 + r) / 2)
    have ha : s - (1 - r) / 2 + (1 - r) / 2 = s := by ring
    have hb : s - (1 - r) / 2 + (1 + r) / 2 = s + r := by ring
    rw [ha, hb] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1
    ring
  have hc2 : ∫ t in ((1 - r) / 2)..((1 + r) / 2), U (s + t - (1 + r) / 2) =
      ∫ z in (s - r)..s, U z := by
    have hc := intervalIntegral.integral_comp_add_left U (s - (1 + r) / 2)
      (a := (1 - r) / 2) (b := (1 + r) / 2)
    have ha : s - (1 + r) / 2 + (1 - r) / 2 = s - r := by ring
    have hb : s - (1 + r) / 2 + (1 + r) / 2 = s := by ring
    rw [ha, hb] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1
    ring
  rw [hc1, hc2]

theorem continuous_H : Continuous (Function.uncurry H) := by
  let P : ℝ → ℝ := fun y ↦ ∫ u in (0 : ℝ)..y, U u
  have hP : Continuous P :=
    intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_U a b) 0
  have heq : Function.uncurry H = fun p : ℝ × ℝ ↦
      (P (p.1 + p.2) - 2 * P p.1 + P (p.1 - p.2)) / 2 := by
    ext ⟨s, r⟩
    simp only [Function.uncurry, H_eq_sub_integrals]
    have h1 : ∫ y in s..(s + r), U y = P (s + r) - P s :=
      (intervalIntegral.integral_interval_sub_left (intervalIntegrable_U 0 (s + r))
        (intervalIntegrable_U 0 s)).symm
    have h2 : ∫ z in (s - r)..s, U z = P s - P (s - r) :=
      (intervalIntegral.integral_interval_sub_left (intervalIntegrable_U 0 s)
        (intervalIntegrable_U 0 (s - r))).symm
    rw [h1, h2]
    ring
  rw [heq]
  exact (((hP.comp (continuous_fst.add continuous_snd)).sub
    (continuous_const.mul (hP.comp continuous_fst))).add
    (hP.comp (continuous_fst.sub continuous_snd))).div_const 2

/-! ### Lemma 3: Exact Boundary Constant Identity $\Phi(s) \equiv 1$ -/

/-- **Lemma 3.** For every real `s ≥ 0`, `Φ(s) = 1`. -/
theorem Phi_eq_one {s : ℝ} (hs : 0 ≤ s) : Phi s = 1 := by
  let A : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, U (s + u)
  let B : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, U (s - u)
  have hA_eq : ∀ r : ℝ, A r = ∫ y in s..(s + r), U y := fun r ↦ by
    have hc := intervalIntegral.integral_comp_add_left U s (a := (0 : ℝ)) (b := r)
    simp [A]
  have hB_eq : ∀ r : ℝ, B r = ∫ z in (s - r)..s, U z := fun r ↦ by
    have hc := intervalIntegral.integral_comp_sub_left U s (a := (0 : ℝ)) (b := r)
    simp [B]
  have hint_sadd : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ U (s + u)) volume a b := fun a b ↦ by
    have h := (intervalIntegrable_U (s + a) (s + b)).comp_add_left s
    simpa using h
  have hint_ssub : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ U (s - u)) volume a b := fun a b ↦ by
    have h := (intervalIntegrable_U (s - b) (s - a)).comp_sub_left s
    simpa using h.symm
  have hA_cont : Continuous A := intervalIntegral.continuous_primitive hint_sadd 0
  have hB_cont : Continuous B := intervalIntegral.continuous_primitive hint_ssub 0
  have hPhi_split : Phi s = (∫ r in (0 : ℝ)..1, 2 * r * A r) - ∫ r in (0 : ℝ)..1, 2 * r * B r := by
    unfold Phi
    have hcongr : ∫ r in (0 : ℝ)..1, 4 * r * (∫ t in (0 : ℝ)..1, psi r (s + t) * f r t) =
        ∫ r in (0 : ℝ)..1, (2 * r * A r - 2 * r * B r) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hr
      rw [integral_psi_mul_f hr.1 hr.2 s, H_eq_sub_integrals, ← hA_eq r, ← hB_eq r]
      ring
    rw [hcongr, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun r : ℝ ↦ 2 * r * A r).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun r : ℝ ↦ 2 * r * B r).intervalIntegrable 0 1)]
  -- Integration by parts on `A`: `∫_0^1 2r A(r) dr = ∫_0^1 (1 - r^2) U(s + r) dr`.
  have hIBP_A : ∫ r in (0 : ℝ)..1, 2 * r * A r = ∫ r in (0 : ℝ)..1, (1 - r ^ 2) * U (s + r) := by
    have hint1 : IntervalIntegrable (fun r ↦ 2 * r * A r) volume 0 1 :=
      (by fun_prop : Continuous fun r : ℝ ↦ 2 * r * A r).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun r ↦ (r ^ 2 - 1) * U (s + r)) volume 0 1 :=
      (hint_sadd 0 1).continuousOn_mul
        (by fun_prop : Continuous fun r : ℝ ↦ r ^ 2 - 1).continuousOn
    have hftc : ∫ r in (0 : ℝ)..1, (2 * r * A r + (r ^ 2 - 1) * U (s + r)) =
        ((1 : ℝ) ^ 2 - 1) * A 1 - ((0 : ℝ) ^ 2 - 1) * A 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r ↦ (r ^ 2 - 1) * A r)
        (by norm_num) ?_ ?_ (hint1.add hint2)
      · exact (by fun_prop : Continuous fun r : ℝ ↦ (r ^ 2 - 1) * A r).continuousOn
      · intro r hr
        have hAd : HasDerivAt A (U (s + r)) r := by
          refine intervalIntegral.integral_hasDerivAt_right (hint_sadd 0 r)
            (measurable_U.comp (measurable_const.add measurable_id)).stronglyMeasurable.stronglyMeasurableAtFilter
            ((continuousAt_U (by linarith [hr.1])).comp (f := fun u : ℝ ↦ s + u)
              (continuousAt_const.add continuousAt_id))
        have hd := (((hasDerivAt_id r).pow 2).sub_const 1).fun_mul hAd
        refine hd.congr_deriv ?_
        simp only [Pi.pow_apply, id_eq]
        ring
    have hA0 : A 0 = 0 := by simp [A]
    rw [hA0, intervalIntegral.integral_add hint1 hint2] at hftc
    have hneg : ∫ r in (0 : ℝ)..1, (r ^ 2 - 1) * U (s + r) =
        -(∫ r in (0 : ℝ)..1, (1 - r ^ 2) * U (s + r)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    rw [hneg] at hftc
    linarith
  -- Integration by parts on `B` (except at `r = s`): `∫_0^1 2r B(r) dr = ∫_0^1 (1 - r^2) U(s - r) dr`.
  have hIBP_B : ∫ r in (0 : ℝ)..1, 2 * r * B r =
      ∫ t in (0 : ℝ)..1, (2 * t - t ^ 2) * U (s + t - 1) := by
    have hint1 : IntervalIntegrable (fun r ↦ 2 * r * B r) volume 0 1 :=
      (by fun_prop : Continuous fun r : ℝ ↦ 2 * r * B r).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun r ↦ (r ^ 2 - 1) * U (s - r)) volume 0 1 :=
      (hint_ssub 0 1).continuousOn_mul
        (by fun_prop : Continuous fun r : ℝ ↦ r ^ 2 - 1).continuousOn
    have hftc : ∫ r in (0 : ℝ)..1, (2 * r * B r + (r ^ 2 - 1) * U (s - r)) =
        ((1 : ℝ) ^ 2 - 1) * B 1 - ((0 : ℝ) ^ 2 - 1) * B 0 := by
      refine integral_eq_sub_of_hasDerivAt_except (f := fun r ↦ (r ^ 2 - 1) * B r) (c := s)
        (by norm_num) ?_ ?_ (hint1.add hint2)
      · exact (by fun_prop : Continuous fun r : ℝ ↦ (r ^ 2 - 1) * B r).continuousOn
      · intro r hr hrs
        have hBd : HasDerivAt B (U (s - r)) r := by
          refine intervalIntegral.integral_hasDerivAt_right (hint_ssub 0 r)
            (measurable_U.comp (measurable_const.sub measurable_id)).stronglyMeasurable.stronglyMeasurableAtFilter
            ((continuousAt_U (sub_ne_zero.mpr hrs.symm)).comp (f := fun u : ℝ ↦ s - u)
              (continuousAt_const.sub continuousAt_id))
        have hd := (((hasDerivAt_id r).pow 2).sub_const 1).fun_mul hBd
        refine hd.congr_deriv ?_
        simp only [Pi.pow_apply, id_eq]
        ring
    have hB0 : B 0 = 0 := by simp [B]
    rw [hB0, intervalIntegral.integral_add hint1 hint2] at hftc
    have hneg : ∫ r in (0 : ℝ)..1, (r ^ 2 - 1) * U (s - r) =
        -(∫ r in (0 : ℝ)..1, (1 - r ^ 2) * U (s - r)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    rw [hneg] at hftc
    have hsub : ∫ r in (0 : ℝ)..1, (1 - r ^ 2) * U (s - r) =
        ∫ t in (0 : ℝ)..1, (2 * t - t ^ 2) * U (s + t - 1) := by
      have hc := intervalIntegral.integral_comp_sub_left
        (fun r ↦ (1 - r ^ 2) * U (s - r)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      have h0 : (1 : ℝ) - 1 = 0 := by norm_num
      have h1 : (1 : ℝ) - 0 = 1 := by norm_num
      rw [h0, h1] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : s - (1 - t) = s + t - 1 := by ring
      rw [harg]
      ring
    linarith
  -- Combine via `U(s + t) - U(s + t - 1) = U'(s + t)` and integrate `(2t - t^2) U'(s + t)` by parts.
  have hint_U's : IntervalIntegrable (fun t ↦ U' (s + t)) volume 0 1 := by
    have h := (intervalIntegrable_U' (s + 0) (s + 1)).comp_add_left s
    simpa using h
  have hint_p1 : IntervalIntegrable (fun t ↦ (1 - t ^ 2) * U (s + t)) volume 0 1 :=
    (hint_sadd 0 1).continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2).continuousOn
  have hint_p2 : IntervalIntegrable (fun t ↦ (2 * t - t ^ 2) * U (s + t - 1)) volume 0 1 := by
    have hU : IntervalIntegrable (fun t ↦ U (s + t - 1)) volume 0 1 := by
      refine intervalIntegrable_of_measurable_bounded
        (measurable_U.comp ((measurable_const.add measurable_id).sub measurable_const))
        (C := U (s + 1)) fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      exact abs_U_le_of_le (by linarith [ht.2])
    exact hU.continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦ 2 * t - t ^ 2).continuousOn
  have hint_12 : IntervalIntegrable (fun t ↦ (1 - 2 * t) * U (s + t)) volume 0 1 :=
    (hint_sadd 0 1).continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦ 1 - 2 * t).continuousOn
  have hint_22 : IntervalIntegrable (fun t ↦ (2 - 2 * t) * U (s + t)) volume 0 1 :=
    (hint_sadd 0 1).continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦ 2 - 2 * t).continuousOn
  have hint_q : IntervalIntegrable (fun t ↦ (2 * t - t ^ 2) * U' (s + t)) volume 0 1 :=
    hint_U's.continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦ 2 * t - t ^ 2).continuousOn
  have hcombine : (∫ t in (0 : ℝ)..1, (1 - t ^ 2) * U (s + t)) -
      (∫ t in (0 : ℝ)..1, (2 * t - t ^ 2) * U (s + t - 1)) =
      (∫ t in (0 : ℝ)..1, (1 - 2 * t) * U (s + t)) +
      (∫ t in (0 : ℝ)..1, (2 * t - t ^ 2) * U' (s + t)) := by
    rw [← intervalIntegral.integral_sub hint_p1 hint_p2,
      ← intervalIntegral.integral_add hint_12 hint_q]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    unfold U'
    ring
  have hIBP_U : ∫ t in (0 : ℝ)..1, ((2 - 2 * t) * U (s + t) + (2 * t - t ^ 2) * U' (s + t)) =
      U (s + 1) := by
    have hftc : ∫ t in (0 : ℝ)..1, ((2 - 2 * t) * U (s + t) + (2 * t - t ^ 2) * U' (s + t)) =
        (2 * (1 : ℝ) - 1 ^ 2) * U (s + 1) - (2 * (0 : ℝ) - 0 ^ 2) * U (s + 0) := by
      refine integral_eq_sub_of_hasDerivAt_except (f := fun t ↦ (2 * t - t ^ 2) * U (s + t))
        (c := 1 - s) (by norm_num) ?_ ?_ (hint_22.add hint_q)
      · exact (by fun_prop : Continuous fun t : ℝ ↦ 2 * t - t ^ 2).continuousOn.mul
          (continuousOn_U_Ici.comp (continuous_const.add continuous_id).continuousOn
            (fun t ht ↦ show (0 : ℝ) ≤ s + t by linarith [ht.1]))
      · intro t ht hts
        have hst1 : s + t ≠ 1 := fun h ↦ hts (by linarith)
        have hUd : HasDerivAt (fun u ↦ U (s + u)) (U' (s + t)) t := by
          have hb := hasDerivAt_U (by linarith [ht.1]) hst1
          simpa [Function.comp_def] using hb.comp t ((hasDerivAt_id t).const_add s)
        have hpoly : HasDerivAt (fun u : ℝ ↦ 2 * u - u ^ 2) (2 - 2 * t) t := by
          have hd := ((hasDerivAt_id t).const_mul 2).fun_sub ((hasDerivAt_id t).pow 2)
          refine hd.congr_deriv ?_
          simp only [id_eq]
          ring
        have hd := hpoly.fun_mul hUd
        refine hd.congr_deriv ?_
        ring
    linarith
  have hfinal_int : (∫ t in (0 : ℝ)..1, (1 - 2 * t) * U (s + t)) +
      (∫ t in (0 : ℝ)..1, (2 * t - t ^ 2) * U' (s + t)) =
      U (s + 1) - ∫ u in s..(s + 1), U u := by
    have hsplit : ∫ t in (0 : ℝ)..1, ((2 - 2 * t) * U (s + t) + (2 * t - t ^ 2) * U' (s + t)) =
        (∫ t in (0 : ℝ)..1, (2 - 2 * t) * U (s + t)) +
        (∫ t in (0 : ℝ)..1, (2 * t - t ^ 2) * U' (s + t)) :=
      intervalIntegral.integral_add hint_22 hint_q
    have hdiff : (∫ t in (0 : ℝ)..1, (2 - 2 * t) * U (s + t)) -
        (∫ t in (0 : ℝ)..1, (1 - 2 * t) * U (s + t)) = ∫ u in s..(s + 1), U u := by
      rw [← intervalIntegral.integral_sub hint_22 hint_12]
      have hcongr : ∫ t in (0 : ℝ)..1, ((2 - 2 * t) * U (s + t) - (1 - 2 * t) * U (s + t)) =
          ∫ t in (0 : ℝ)..1, U (s + t) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hcongr, ← hA_eq 1]
    linarith
  have hF1 := renewal_F1 (x := s + 1) (by linarith)
  have hsub : s + 1 - 1 = s := by ring
  rw [hsub] at hF1
  rw [hPhi_split, hIBP_A, hIBP_B, hcombine, hfinal_int, hF1]

/-! ### Lemma 4: Exact Boundary $L^2$-Energy Bound -/

/-- Fixed-`r` identity obtained by differentiating both sides in `R` (avoiding inner 2D Fubini). -/
private theorem fixed_r_energy_identity {r R : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hR : 0 ≤ R) :
    H 0 r + ∫ s in (0 : ℝ)..R, U' s * H s r =
      (∫ u in (0 : ℝ)..(R + (1 - r) / 2), 2 * psi r u ^ 2) +
      U R * (∫ u in (R + (1 - r) / 2)..(R + (1 + r) / 2), psi r u) -
      ∫ u in (R + (1 - r) / 2)..(R + (1 + r) / 2), psi r u * U (u - (1 + r) / 2) := by
  set a : ℝ := (1 - r) / 2 with ha_def
  set b : ℝ := (1 + r) / 2 with hb_def
  have ha0 : 0 ≤ a := by linarith [ha_def]
  have hab : a ≤ b := by linarith [ha_def, hb_def]
  have hint_prodU : ∀ p q : ℝ, IntervalIntegrable (fun u ↦ psi r u * U (u - b)) volume p q := by
    intro p q
    have hm : Measurable (fun u ↦ psi r u * U (u - b)) :=
      (measurable_psi r).mul (measurable_U.comp (measurable_id.sub measurable_const))
    refine intervalIntegrable_of_measurable_bounded hm (C :=
      (U (max p q - (1 - r) / 2) + U (max p q - (1 + r) / 2)) * U (max p q - b)) fun u hu ↦ ?_
    have hle : u ≤ max p q := (mem_uIcc.mp hu).elim (fun h ↦ le_trans h.2 (le_max_right p q))
      (fun h ↦ le_trans h.2 (le_max_left p q))
    have h2 : |U (u - b)| ≤ U (max p q - b) := abs_U_le_of_le (by linarith)
    rw [abs_mul]
    exact mul_le_mul (abs_psi_le_bound hle) h2 (abs_nonneg _)
      (add_nonneg (U_nonneg _) (U_nonneg _))
  have hint_U'H : ∀ p q : ℝ, IntervalIntegrable (fun s ↦ U' s * H s r) volume p q := by
    intro p q
    exact (intervalIntegrable_U' p q).mul_continuousOn
      ((continuous_H.comp (continuous_id.prodMk continuous_const)).continuousOn)
  let I1 : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, 2 * psi r u ^ 2
  let I2 : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, psi r u
  let I3 : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, psi r u * U (u - b)
  let L : ℝ → ℝ := fun x ↦ H 0 r + ∫ s in (0 : ℝ)..x, U' s * H s r
  let RHS : ℝ → ℝ := fun x ↦
    I1 (x + a) + U x * (I2 (x + b) - I2 (x + a)) - (I3 (x + b) - I3 (x + a))
  have hRHS_eq : ∀ x : ℝ, RHS x =
      (∫ u in (0 : ℝ)..(x + a), 2 * psi r u ^ 2) +
      U x * (∫ u in (x + a)..(x + b), psi r u) -
      ∫ u in (x + a)..(x + b), psi r u * U (u - b) := by
    intro x
    simp only [RHS, I1, I2, I3]
    rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_psi r 0 (x + b))
        (intervalIntegrable_psi r 0 (x + a)),
      intervalIntegral.integral_interval_sub_left (hint_prodU 0 (x + b))
        (hint_prodU 0 (x + a))]
  have hI1_cont : Continuous I1 :=
    intervalIntegral.continuous_primitive
      (fun p q ↦ (intervalIntegrable_psi_sq r p q).const_mul 2) 0
  have hI2_cont : Continuous I2 :=
    intervalIntegral.continuous_primitive (fun p q ↦ intervalIntegrable_psi r p q) 0
  have hI3_cont : Continuous I3 :=
    intervalIntegral.continuous_primitive hint_prodU 0
  have hL_cont : Continuous L :=
    continuous_const.add (intervalIntegral.continuous_primitive hint_U'H 0)
  have hD_cont : ContinuousOn (fun x ↦ RHS x - L x) (Icc 0 R) := by
    have hRHS_cont : ContinuousOn RHS (Icc 0 R) := by
      refine ((hI1_cont.comp (continuous_id.add continuous_const)).continuousOn.add
        ((continuousOn_U_Ici.mono (fun (x : ℝ) (hx : x ∈ Icc 0 R) ↦ hx.1)).mul
          (((hI2_cont.comp (continuous_id.add continuous_const)).sub
            (hI2_cont.comp (continuous_id.add continuous_const))).continuousOn))).sub
        (((hI3_cont.comp (continuous_id.add continuous_const)).sub
          (hI3_cont.comp (continuous_id.add continuous_const))).continuousOn)
    exact hRHS_cont.sub hL_cont.continuousOn
  have hD_deriv : ∀ x ∈ Ioo 0 R, x ≠ 1 → x ≠ r → HasDerivAt (fun t ↦ RHS t - L t) 0 x := by
    intro x hx hx1 hxr
    have hx0 : 0 < x := hx.1
    have hxa_a : x + a ≠ (1 - r) / 2 := by linarith [ha_def]
    have hxa_b : x + a ≠ (1 + r) / 2 := fun h ↦ hxr (by linarith [ha_def])
    have hxb_a : x + b ≠ (1 - r) / 2 := by linarith [hb_def]
    have hxb_b : x + b ≠ (1 + r) / 2 := by linarith [hb_def]
    have hmeas1 : StronglyMeasurable (fun u ↦ 2 * psi r u ^ 2) :=
      (measurable_const.mul ((measurable_psi r).pow_const 2)).stronglyMeasurable
    have hmeas2 : StronglyMeasurable (psi r) := (measurable_psi r).stronglyMeasurable
    have hmeas3 : StronglyMeasurable (fun u ↦ psi r u * U (u - b)) :=
      ((measurable_psi r).mul (measurable_U.comp (measurable_id.sub measurable_const))).stronglyMeasurable
    have hmeasL : StronglyMeasurable (fun s ↦ U' s * H s r) :=
      (measurable_U'.mul
        (continuous_H.comp (continuous_id.prodMk continuous_const)).measurable).stronglyMeasurable
    have hI1d : HasDerivAt (fun t ↦ I1 (t + a)) (2 * psi r (x + a) ^ 2) x := by
      have hb : HasDerivAt I1 (2 * psi r (x + a) ^ 2) (x + a) :=
        intervalIntegral.integral_hasDerivAt_right
          ((intervalIntegrable_psi_sq r 0 (x + a)).const_mul 2)
          hmeas1.stronglyMeasurableAtFilter
          (continuousAt_const.mul ((continuousAt_psi hxa_a hxa_b).pow 2))
      simpa [Function.comp_def] using hb.comp x ((hasDerivAt_id x).add_const a)
    have hI2db : HasDerivAt (fun t ↦ I2 (t + b)) (psi r (x + b)) x := by
      have hb : HasDerivAt I2 (psi r (x + b)) (x + b) :=
        intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_psi r 0 (x + b))
          hmeas2.stronglyMeasurableAtFilter (continuousAt_psi hxb_a hxb_b)
      simpa [Function.comp_def] using hb.comp x ((hasDerivAt_id x).add_const b)
    have hI2da : HasDerivAt (fun t ↦ I2 (t + a)) (psi r (x + a)) x := by
      have hb : HasDerivAt I2 (psi r (x + a)) (x + a) :=
        intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_psi r 0 (x + a))
          hmeas2.stronglyMeasurableAtFilter (continuousAt_psi hxa_a hxa_b)
      simpa [Function.comp_def] using hb.comp x ((hasDerivAt_id x).add_const a)
    have hI3db : HasDerivAt (fun t ↦ I3 (t + b)) (psi r (x + b) * U (x + b - b)) x := by
      have hb : HasDerivAt I3 (psi r (x + b) * U (x + b - b)) (x + b) :=
        intervalIntegral.integral_hasDerivAt_right (hint_prodU 0 (x + b))
          hmeas3.stronglyMeasurableAtFilter
          ((continuousAt_psi hxb_a hxb_b).mul
            ((continuousAt_U (sub_ne_zero.mpr (by rw [hb_def]; exact hxb_b))).comp
              (f := fun u : ℝ ↦ u - b) (continuousAt_id.sub continuousAt_const)))
      simpa [Function.comp_def] using hb.comp x ((hasDerivAt_id x).add_const b)
    have hI3da : HasDerivAt (fun t ↦ I3 (t + a)) (psi r (x + a) * U (x + a - b)) x := by
      have hb : HasDerivAt I3 (psi r (x + a) * U (x + a - b)) (x + a) :=
        intervalIntegral.integral_hasDerivAt_right (hint_prodU 0 (x + a))
          hmeas3.stronglyMeasurableAtFilter
          ((continuousAt_psi hxa_a hxa_b).mul
            ((continuousAt_U (sub_ne_zero.mpr (by rw [hb_def]; exact hxa_b))).comp
              (f := fun u : ℝ ↦ u - b) (continuousAt_id.sub continuousAt_const)))
      simpa [Function.comp_def] using hb.comp x ((hasDerivAt_id x).add_const a)
    have hLd : HasDerivAt L (U' x * H x r) x := by
      have hb : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, U' s * H s r) (U' x * H x r) x :=
        intervalIntegral.integral_hasDerivAt_right (hint_U'H 0 x)
          hmeasL.stronglyMeasurableAtFilter
          ((continuousAt_U' (ne_of_gt hx0) hx1).mul
            ((continuous_H.comp (continuous_id.prodMk continuous_const)).continuousAt))
      exact hb.const_add (H 0 r)
    have hUd : HasDerivAt U (U' x) x := hasDerivAt_U hx0 hx1
    have htot := ((hI1d.fun_add (hUd.fun_mul (hI2db.fun_sub hI2da))).fun_sub
      (hI3db.fun_sub hI3da)).fun_sub hLd
    refine htot.congr_deriv ?_
    have hI2_diff : I2 (x + b) - I2 (x + a) = H x r := by
      simp only [I2, H]
      rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_psi r 0 (x + b))
        (intervalIntegrable_psi r 0 (x + a))]
      exact (intervalIntegral.integral_comp_add_left (psi r) x (a := a) (b := b)).symm
    have hpsi_val : 2 * psi r (x + a) = U x - U (x + a - b) := by
      simp only [psi]
      have harg1 : x + a - (1 - r) / 2 = x := by linarith [ha_def]
      have harg2 : x + a - (1 + r) / 2 = x + a - b := by linarith [hb_def]
      rw [harg1, harg2]
      ring
    have hxb_sub : x + b - b = x := by ring
    rw [hI2_diff, hxb_sub]
    linear_combination psi r (x + a) * hpsi_val
  have hconst := eq_of_hasDerivAt_zero_except₂ hR hD_cont hD_deriv
  have h0 : RHS 0 - L 0 = 0 := by
    rw [hRHS_eq 0]
    simp only [L, intervalIntegral.integral_same, add_zero, zero_add, U_zero, one_mul]
    have hleft0 : ∫ u in (0 : ℝ)..a, 2 * psi r u ^ 2 = 0 := by
      have hne : ∀ᵐ u ∂volume, u ≠ a := by rw [ae_iff]; simp
      have hcongr : ∫ u in (0 : ℝ)..a, 2 * psi r u ^ 2 = ∫ _u in (0 : ℝ)..a, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with u hua hu
        rw [uIoc_of_le ha0] at hu
        have hlt : u < a := lt_of_le_of_ne hu.2 hua
        have hpsi0 : psi r u = 0 := by
          rw [psi, U_of_neg (by linarith [ha_def]), U_of_neg (by linarith [ha_def, hb_def])]
          norm_num
        rw [hpsi0]
        ring
      rw [hcongr, intervalIntegral.integral_zero]
    have hmid0 : ∫ u in a..b, psi r u * U (u - b) = 0 := by
      have hne : ∀ᵐ u ∂volume, u ≠ b := by rw [ae_iff]; simp
      have hcongr : ∫ u in a..b, psi r u * U (u - b) = ∫ _u in a..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with u hub hu
        rw [uIoc_of_le hab] at hu
        rw [U_of_neg (by linarith [lt_of_le_of_ne hu.2 hub]), mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    have hH0 : H 0 r = ∫ u in a..b, psi r u := by
      simp [H, a, b]
    rw [hleft0, hmid0, hH0]
    ring
  rw [← hRHS_eq R]
  linarith

/-- Outer Fubini swap on `[0, R] × [0, 1]` for `4r U'(s) H(s, r)`. -/
private theorem swap_U'_mul_H {R : ℝ} (hR : 1 ≤ R) :
    (∫ s in (0 : ℝ)..R, U' s * (∫ r in (0 : ℝ)..1, 4 * r * H s r)) =
      ∫ r in (0 : ℝ)..1, 4 * r * (∫ s in (0 : ℝ)..R, U' s * H s r) := by
  have hint_s : ∀ r : ℝ, IntervalIntegrable (fun s ↦ U' s * H s r) volume 0 R := fun r ↦
    (intervalIntegrable_U' 0 R).mul_continuousOn
      ((continuous_H.comp (continuous_id.prodMk continuous_const)).continuousOn)
  have hint_s01 : ∀ r : ℝ, IntervalIntegrable (fun s ↦ U' s * H s r) volume 0 1 := fun r ↦
    (hint_s r).mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le (by norm_num) hR))
  have hint_s1R : ∀ r : ℝ, IntervalIntegrable (fun s ↦ U' s * H s r) volume 1 R := fun r ↦
    (hint_s r).mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le (by norm_num) hR))
  have hPhi_eq : ∀ s : ℝ, 0 ≤ s → ∫ r in (0 : ℝ)..1, 4 * r * H s r = 1 := fun s hs ↦ by
    calc (∫ r in (0 : ℝ)..1, 4 * r * H s r)
        = Phi s := by
          unfold Phi
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le (by norm_num)] at hr
          rw [integral_psi_mul_f hr.1 hr.2 s]
      _ = 1 := Phi_eq_one hs
  -- Split LHS at `s = 1`.
  have hLHS_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ U' s * ∫ r in (0 : ℝ)..1, 4 * r * H s r) volume a b := by
    intro a b ha hab
    refine (intervalIntegrable_U' a b).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le hab] at hs
    rw [hPhi_eq s (le_trans ha (le_of_lt hs.1)), mul_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hLHS_int 0 1 le_rfl (by norm_num)) (hLHS_int 1 R (by norm_num) hR)]
  -- Swap on `[0, 1] × [0, 1]` by replacing `U' s` with `exp s` a.e.
  have hswap01 : (∫ s in (0 : ℝ)..1, U' s * (∫ r in (0 : ℝ)..1, 4 * r * H s r)) =
      ∫ r in (0 : ℝ)..1, 4 * r * (∫ s in (0 : ℝ)..1, U' s * H s r) := by
    have h1 : (∫ s in (0 : ℝ)..1, U' s * (∫ r in (0 : ℝ)..1, 4 * r * H s r)) =
        ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, 4 * r * Real.exp s * H s r := by
      have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with s hs1 hs
      rw [uIoc_of_le (by norm_num)] at hs
      rw [U'_of_mem_Ico_zero_one (le_of_lt hs.1) (lt_of_le_of_ne hs.2 hs1),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    have hcont01 : ContinuousOn (Function.uncurry fun s r : ℝ ↦ 4 * r * Real.exp s * H s r)
        (Icc 0 1 ×ˢ Icc 0 1) := by
      have : Continuous (fun p : ℝ × ℝ ↦ 4 * p.2 * Real.exp p.1 * Function.uncurry H p) :=
        (((continuous_const.mul continuous_snd).mul (Real.continuous_exp.comp continuous_fst)).mul
          continuous_H)
      exact this.continuousOn
    have hsw := intervalIntegral_swap_continuousOn (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1) hcont01
    rw [h1, hsw]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with s hs1 hs
    rw [uIoc_of_le (by norm_num)] at hs
    rw [U'_of_mem_Ico_zero_one (le_of_lt hs.1) (lt_of_le_of_ne hs.2 hs1)]
    ring
  -- Swap on `[1, R] × [0, 1]` directly by `ContinuousOn`.
  have hswap1R : (∫ s in (1 : ℝ)..R, U' s * (∫ r in (0 : ℝ)..1, 4 * r * H s r)) =
      ∫ r in (0 : ℝ)..1, 4 * r * (∫ s in (1 : ℝ)..R, U' s * H s r) := by
    have h1 : (∫ s in (1 : ℝ)..R, U' s * (∫ r in (0 : ℝ)..1, 4 * r * H s r)) =
        ∫ s in (1 : ℝ)..R, ∫ r in (0 : ℝ)..1, 4 * r * U' s * H s r := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    have hcont1R : ContinuousOn (Function.uncurry fun s r : ℝ ↦ 4 * r * U' s * H s r)
        (Icc 1 R ×ˢ Icc 0 1) := by
      have hU'c : ContinuousOn (fun p : ℝ × ℝ ↦ U' p.1) (Icc 1 R ×ˢ Icc 0 1) :=
        continuousOn_U'_Ici.comp continuous_fst.continuousOn (fun p hp ↦ hp.1.1)
      exact (((continuous_const.mul continuous_snd).continuousOn.mul hU'c).mul
        continuous_H.continuousOn)
    have hsw := intervalIntegral_swap_continuousOn hR (by norm_num : (0 : ℝ) ≤ 1) hcont1R
    rw [h1, hsw]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  -- Recombine the `r`-integrals.
  have hcont_r01 : Continuous (fun r : ℝ ↦ 4 * r * ∫ s in (0 : ℝ)..1, U' s * H s r) := by
    have heq : (fun r : ℝ ↦ 4 * r * ∫ s in (0 : ℝ)..1, U' s * H s r) =
        fun r : ℝ ↦ 4 * r * ∫ s in (0 : ℝ)..1, Real.exp s * H s r := by
      ext r
      congr 1
      have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with s hs1 hs
      rw [uIoc_of_le (by norm_num)] at hs
      rw [U'_of_mem_Ico_zero_one (le_of_lt hs.1) (lt_of_le_of_ne hs.2 hs1)]
    rw [heq]
    have hint_param : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.exp s * H s r) := by
      have hcont_f : Continuous (fun p : ℝ × ℝ ↦ Real.exp p.2 * Function.uncurry H (p.2, p.1)) :=
        (Real.continuous_exp.comp continuous_snd).mul
          (continuous_H.comp (continuous_snd.prodMk continuous_fst))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_f 0 1
    exact (continuous_const.mul continuous_id).mul hint_param
  have hcont_r1R : ContinuousOn (fun r : ℝ ↦ 4 * r * ∫ s in (1 : ℝ)..R, U' s * H s r) (Icc 0 1) := by
    have heq : EqOn (fun r : ℝ ↦ ∫ s in (1 : ℝ)..R, U' s * H s r)
        (fun r : ℝ ↦ ∫ s in (1 : ℝ)..R, U' (max 1 s) * H s r) (Icc 0 1) := by
      intro r _
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hR] at hs
      rw [max_eq_right hs.1]
    have hU'_glob : Continuous (fun s : ℝ ↦ U' (max 1 s)) :=
      continuousOn_U'_Ici.comp_continuous (continuous_const.max continuous_id)
        (fun s ↦ le_max_left 1 s)
    have hcont_f : Continuous (fun p : ℝ × ℝ ↦ U' (max 1 p.2) * Function.uncurry H (p.2, p.1)) :=
      (hU'_glob.comp continuous_snd).mul
        (continuous_H.comp (continuous_snd.prodMk continuous_fst))
    have hc : Continuous (fun r : ℝ ↦ ∫ s in (1 : ℝ)..R, U' (max 1 s) * H s r) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_f 1 R
    exact (continuous_const.mul continuous_id).continuousOn.mul (hc.continuousOn.congr heq)
  rw [hswap01, hswap1R,
    ← intervalIntegral.integral_add (hcont_r01.intervalIntegrable 0 1)
      (hcont_r1R.intervalIntegrable_of_Icc (by norm_num))]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals (hint_s01 r) (hint_s1R r)]

/-- Tail integrand for a fixed `r ∈ [0, 1]` at width `R`. -/
noncomputable def tailInner (R r : ℝ) : ℝ :=
  (∫ v in (0 : ℝ)..((1 - r) / 2), 2 * psi r (R + v) ^ 2) +
  ∫ v in ((1 - r) / 2)..((1 + r) / 2),
    psi r (R + v) * (U R - U (R + v - (1 + r) / 2))

/-- Exact decomposition `U(R) = 2 ∫_0^1 4r (∫_0^R ψ_r(u)^2 du) dr + ∫_0^1 4r tailInner(R, r) dr`
together with integrability of the tail integrand. -/
private theorem U_eq_energy_add_tail {R : ℝ} (hR : 1 ≤ R) :
    (U R = 2 * (∫ r in (0 : ℝ)..1, 4 * r * (∫ u in (0 : ℝ)..R, psi r u ^ 2)) +
      ∫ r in (0 : ℝ)..1, 4 * r * tailInner R r) ∧
    IntervalIntegrable (fun r ↦ 4 * r * tailInner R r) volume 0 1 := by
  have hUR_ftc : U R = Phi 0 + ∫ s in (0 : ℝ)..R, U' s * (∫ r in (0 : ℝ)..1, 4 * r * H s r) := by
    have hPhi_eq : ∀ s : ℝ, 0 ≤ s → ∫ r in (0 : ℝ)..1, 4 * r * H s r = 1 := fun s hs ↦ by
      calc (∫ r in (0 : ℝ)..1, 4 * r * H s r)
          = Phi s := by
            unfold Phi
            refine intervalIntegral.integral_congr fun r hr ↦ ?_
            rw [uIcc_of_le (by norm_num)] at hr
            rw [integral_psi_mul_f hr.1 hr.2 s]
        _ = 1 := Phi_eq_one hs
    have hcongr : ∫ s in (0 : ℝ)..R, U' s * (∫ r in (0 : ℝ)..1, 4 * r * H s r) =
        ∫ s in (0 : ℝ)..R, U' s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith)] at hs
      rw [hPhi_eq s hs.1, mul_one]
    rw [Phi_eq_one le_rfl, hcongr, integral_U'_eq_sub le_rfl (by linarith), U_zero]
    ring
  have hPhi0 : Phi 0 = ∫ r in (0 : ℝ)..1, 4 * r * H 0 r := by
    unfold Phi
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hr
    rw [integral_psi_mul_f hr.1 hr.2 0]
  have hH0_int : IntervalIntegrable (fun r : ℝ ↦ 4 * r * H 0 r) volume 0 1 :=
    (((continuous_const.mul continuous_id : Continuous fun r : ℝ ↦ 4 * r).mul
      (continuous_H.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable 0 1
  have hint_sw : IntervalIntegrable (fun r ↦ 4 * r * ∫ s in (0 : ℝ)..R, U' s * H s r) volume 0 1 := by
    have heq : EqOn (fun r : ℝ ↦ 4 * r * ∫ s in (0 : ℝ)..R, U' s * H s r)
        (fun r : ℝ ↦ 4 * r * (∫ s in (0 : ℝ)..1, Real.exp s * H s r) +
          4 * r * (∫ s in (1 : ℝ)..R, U' (max 1 s) * H s r)) (Icc 0 1) := by
      intro r _
      dsimp only
      have hint_s : IntervalIntegrable (fun s ↦ U' s * H s r) volume 0 R :=
        (intervalIntegrable_U' 0 R).mul_continuousOn
          ((continuous_H.comp (continuous_id.prodMk continuous_const)).continuousOn)
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hint_s.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le (by norm_num) hR)))
        (hint_s.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le (by norm_num) hR)))
      rw [← hsp, mul_add]
      congr 1
      · congr 1
        have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with s hs1 hs
        rw [uIoc_of_le (by norm_num)] at hs
        rw [U'_of_mem_Ico_zero_one (le_of_lt hs.1) (lt_of_le_of_ne hs.2 hs1)]
      · congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hR] at hs
        rw [max_eq_right hs.1]
    have hU'_glob : Continuous (fun s : ℝ ↦ U' (max 1 s)) :=
      continuousOn_U'_Ici.comp_continuous (continuous_const.max continuous_id)
        (fun s ↦ le_max_left 1 s)
    have hc1 : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.exp s * H s r) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((Real.continuous_exp.comp continuous_snd).mul
          (continuous_H.comp (continuous_snd.prodMk continuous_fst))) 0 1
    have hc2 : Continuous (fun r : ℝ ↦ ∫ s in (1 : ℝ)..R, U' (max 1 s) * H s r) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((hU'_glob.comp continuous_snd).mul
          (continuous_H.comp (continuous_snd.prodMk continuous_fst))) 1 R
    have hcont : ContinuousOn (fun r ↦ 4 * r * ∫ s in (0 : ℝ)..R, U' s * H s r) (Icc 0 1) :=
      (((continuous_const.mul continuous_id).mul hc1).add
        ((continuous_const.mul continuous_id).mul hc2)).continuousOn.congr heq
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  have hpointwise : ∀ r ∈ Icc (0 : ℝ) 1,
      H 0 r + ∫ s in (0 : ℝ)..R, U' s * H s r =
        2 * (∫ u in (0 : ℝ)..R, psi r u ^ 2) + tailInner R r := by
    intro r hr
    rw [fixed_r_energy_identity hr.1 hr.2 (by linarith)]
    set a : ℝ := (1 - r) / 2 with ha_def
    set b : ℝ := (1 + r) / 2 with hb_def
    have hab : a ≤ b := by linarith [ha_def, hb_def, hr.1]
    have hsplit : ∫ u in (0 : ℝ)..(R + a), 2 * psi r u ^ 2 =
        (∫ u in (0 : ℝ)..R, 2 * psi r u ^ 2) + ∫ u in R..(R + a), 2 * psi r u ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_psi_sq r 0 R).const_mul 2)
        ((intervalIntegrable_psi_sq r R (R + a)).const_mul 2)).symm
    have hshift1 : ∫ u in R..(R + a), 2 * psi r u ^ 2 =
        ∫ v in (0 : ℝ)..a, 2 * psi r (R + v) ^ 2 := by
      have hc := intervalIntegral.integral_comp_add_left (fun u ↦ 2 * psi r u ^ 2) R
        (a := (0 : ℝ)) (b := a)
      simpa using hc.symm
    have hshift2 : U R * (∫ u in (R + a)..(R + b), psi r u) -
        (∫ u in (R + a)..(R + b), psi r u * U (u - b)) =
        ∫ v in a..b, psi r (R + v) * (U R - U (R + v - b)) := by
      have hint_p : IntervalIntegrable (fun u ↦ psi r u * U (u - b)) volume (R + a) (R + b) := by
        have hm : Measurable (fun u ↦ psi r u * U (u - b)) :=
          (measurable_psi r).mul (measurable_U.comp (measurable_id.sub measurable_const))
        refine intervalIntegrable_of_measurable_bounded hm (C :=
          (U (R + b - (1 - r) / 2) + U (R + b - (1 + r) / 2)) * U (R + b - b)) fun u hu ↦ ?_
        rw [uIcc_of_le (by linarith)] at hu
        have h2 : |U (u - b)| ≤ U (R + b - b) := abs_U_le_of_le (by linarith [hu.2])
        rw [abs_mul]
        exact mul_le_mul (abs_psi_le_bound hu.2) h2 (abs_nonneg _)
          (add_nonneg (U_nonneg _) (U_nonneg _))
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub
          ((intervalIntegrable_psi r (R + a) (R + b)).const_mul (U R)) hint_p]
      have hc := intervalIntegral.integral_comp_add_left
        (fun u ↦ U R * psi r u - psi r u * U (u - b)) R (a := a) (b := b)
      rw [← hc]
      refine intervalIntegral.integral_congr fun v _ ↦ by ring
    rw [hsplit, hshift1, intervalIntegral.integral_const_mul, tailInner]
    linarith
  have hpsi_sq_int : IntervalIntegrable
      (fun r ↦ 4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) volume 0 1 := by
    have hm_joint : Measurable (fun p : ℝ × ℝ ↦ psi p.1 p.2 ^ 2) := by
      unfold psi
      exact (((measurable_U.comp (measurable_snd.sub
        ((measurable_const.sub measurable_fst).div_const 2))).sub
        (measurable_U.comp (measurable_snd.sub
          ((measurable_const.add measurable_fst).div_const 2)))).div_const 2).pow_const 2
    have hm_int : Measurable (fun r : ℝ ↦ ∫ u in (0 : ℝ)..R, psi r u ^ 2) := by
      simp_rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ R)]
      exact hm_joint.stronglyMeasurable.integral_prod_right'.measurable
    refine intervalIntegrable_of_measurable_bounded
      ((measurable_const.mul measurable_id).mul hm_int)
      (C := 4 * (R * (2 * U (R + 1)) ^ 2)) fun r hr ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hr
    have hbound_u : |∫ u in (0 : ℝ)..R, psi r u ^ 2| ≤ R * (2 * U (R + 1)) ^ 2 := by
      calc |∫ u in (0 : ℝ)..R, psi r u ^ 2|
          ≤ ∫ u in (0 : ℝ)..R, |psi r u ^ 2| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ _u in (0 : ℝ)..R, (2 * U (R + 1)) ^ 2 := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (intervalIntegrable_psi_sq r 0 R).abs intervalIntegrable_const fun u hu ↦ ?_
            have h1 : U (R - (1 - r) / 2) ≤ U (R + 1) := monotone_U (by linarith [hr.1, hr.2])
            have h2 : U (R - (1 + r) / 2) ≤ U (R + 1) := monotone_U (by linarith [hr.1, hr.2])
            have hp : |psi r u| ≤ 2 * U (R + 1) := by
              have hb := abs_psi_le_bound (r := r) hu.2
              linarith
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) hp 2
        _ = R * (2 * U (R + 1)) ^ 2 := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hr.1]
    have h4r : 4 * r ≤ 4 := by linarith [hr.2]
    exact mul_le_mul h4r hbound_u (abs_nonneg _) (by norm_num)
  have htail_int : IntervalIntegrable (fun r ↦ 4 * r * tailInner R r) volume 0 1 := by
    have hsum_int : IntervalIntegrable
        (fun r ↦ 4 * r * (H 0 r + ∫ s in (0 : ℝ)..R, U' s * H s r)) volume 0 1 := by
      have h := hH0_int.add hint_sw
      convert h using 1
      ext r
      ring
    have hdiff_int := hsum_int.sub (hpsi_sq_int.const_mul 2)
    refine hdiff_int.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [uIoc_of_le (by norm_num)] at hr
    have hp := hpointwise r ⟨le_of_lt hr.1, hr.2⟩
    linear_combination 4 * r * hp
  refine ⟨?_, htail_int⟩
  rw [hUR_ftc, hPhi0, swap_U'_mul_H hR, ← intervalIntegral.integral_add hH0_int hint_sw,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hpsi_sq_int.const_mul 2) htail_int]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le (by norm_num)] at hr
  have hp := hpointwise r hr
  linear_combination 4 * r * hp

/-- Global exponential decay bound `|ψ_r(u) - r| ≤ 6 * 2^(-u)` for all `r ∈ [0, 1]` and `u ≥ 0`. -/
theorem abs_delta_le {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (_hu : 0 ≤ u) :
    |delta r u| ≤ 6 * (2 : ℝ) ^ (-u) := by
  by_cases hu1 : 1 ≤ u
  · have harg1 : 0 ≤ u - (1 - r) / 2 := by linarith
    have harg2 : 0 ≤ u - (1 + r) / 2 := by linarith
    have hU1 := abs_U_sub_linear_le harg1
    have hU2 := abs_U_sub_linear_le harg2
    have hrew : delta r u =
        ((U (u - (1 - r) / 2) - (2 * (u - (1 - r) / 2) + 2 / 3)) -
         (U (u - (1 + r) / 2) - (2 * (u - (1 + r) / 2) + 2 / 3))) / 2 := by
      unfold delta psi
      ring
    rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub
      (U (u - (1 - r) / 2) - (2 * (u - (1 - r) / 2) + 2 / 3))
      (U (u - (1 + r) / 2) - (2 * (u - (1 + r) / 2) + 2 / 3))
    have hpow1 : (2 : ℝ) ^ (-(u - (1 - r) / 2)) ≤ 2 * (2 : ℝ) ^ (-u) := by
      calc (2 : ℝ) ^ (-(u - (1 - r) / 2))
          ≤ (2 : ℝ) ^ (1 - u) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ (1 + (-u)) := by ring_nf
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-u) := Real.rpow_add (by norm_num) 1 (-u)
        _ = 2 * (2 : ℝ) ^ (-u) := by rw [Real.rpow_one]
    have hpow2 : (2 : ℝ) ^ (-(u - (1 + r) / 2)) ≤ 2 * (2 : ℝ) ^ (-u) := by
      calc (2 : ℝ) ^ (-(u - (1 + r) / 2))
          ≤ (2 : ℝ) ^ (1 - u) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ (1 + (-u)) := by ring_nf
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-u) := Real.rpow_add (by norm_num) 1 (-u)
        _ = 2 * (2 : ℝ) ^ (-u) := by rw [Real.rpow_one]
    linarith
  · push Not at hu1
    have hpsi_nn : 0 ≤ psi r u := by
      rw [psi]
      exact div_nonneg (sub_nonneg.mpr (monotone_U (by linarith))) (by norm_num)
    have hpsi_le : psi r u ≤ 3 / 2 := by
      have hU1 : U (u - (1 - r) / 2) ≤ U 1 := monotone_U (by linarith)
      have he3 : U 1 < 3 := by
        rw [U_one]
        exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [psi]
      linarith [U_nonneg (u - (1 + r) / 2)]
    have habs : |delta r u| ≤ 3 := by
      rw [delta, abs_le]
      constructor <;> linarith
    have hpow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-u) := by
      have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, one_div]
      rw [h12]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith

/-- **Lemma 4.** For every real `R ≥ 4`,
`2 * ∫_0^1 4r (∫_0^R ψ_r(u)^2 du) dr - (2R - 1) ≤ 2/3 + 61 * 2^(-R)`. -/
theorem boundary_L2_bound {R : ℝ} (hR : 4 ≤ R) :
    2 * (∫ r in (0 : ℝ)..1, 4 * r * (∫ u in (0 : ℝ)..R, psi r u ^ 2)) - (2 * R - 1) ≤
      2 / 3 + 61 * (2 : ℝ) ^ (-R) := by
  obtain ⟨hdecomp, hint_tail⟩ := U_eq_energy_add_tail (by linarith : 1 ≤ R)
  have h2R_pos : 0 < (2 : ℝ) ^ (-R) := Real.rpow_pos_of_pos (by norm_num) (-R)
  have h2R_le : (2 : ℝ) ^ (-R) ≤ 1 / 16 := by
    have h16 : (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h16]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have htail_r : ∀ r ∈ Icc (0 : ℝ) 1, |tailInner R r - r ^ 2| ≤ 29 * (2 : ℝ) ^ (-R) := by
    intro r hr
    set a : ℝ := (1 - r) / 2 with ha_def
    set b : ℝ := (1 + r) / 2 with hb_def
    have ha0 : 0 ≤ a := by linarith [ha_def, hr.2]
    have hab : a ≤ b := by linarith [ha_def, hb_def, hr.1]
    have hmain1 : ∫ _v in (0 : ℝ)..a, 2 * r ^ 2 = r ^ 2 * (1 - r) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, a]
      ring
    have hmain2 : ∫ v in a..b, 2 * r * (b - v) = r ^ 3 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun v : ℝ ↦ v).intervalIntegrable a b),
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      simp only [a, b]
      ring
    have hint_t1 : IntervalIntegrable (fun v ↦ 2 * psi r (R + v) ^ 2) volume 0 a := by
      have h := ((intervalIntegrable_psi_sq r (R + 0) (R + a)).const_mul 2).comp_add_left R
      simpa using h
    have hint_t2 : IntervalIntegrable
        (fun v ↦ psi r (R + v) * (U R - U (R + v - b))) volume a b := by
      have hm : Measurable (fun v ↦ psi r (R + v) * (U R - U (R + v - b))) :=
        ((measurable_psi r).comp (measurable_const.add measurable_id)).mul
          (measurable_const.sub (measurable_U.comp
            ((measurable_const.add measurable_id).sub measurable_const)))
      refine intervalIntegrable_of_measurable_bounded hm (C :=
        (U (R + b - (1 - r) / 2) + U (R + b - (1 + r) / 2)) * (U R + U (R + b - b))) fun v hv ↦ ?_
      rw [uIcc_of_le hab] at hv
      have h2 : |U (R + v - b)| ≤ U (R + b - b) := abs_U_le_of_le (by linarith [hv.2])
      have hUdiff : |U R - U (R + v - b)| ≤ U R + U (R + b - b) := by
        have htri := abs_sub (U R) (U (R + v - b))
        linarith [abs_of_nonneg (U_nonneg R)]
      rw [abs_mul]
      exact mul_le_mul (abs_psi_le_bound (by linarith [hv.2])) hUdiff (abs_nonneg _)
        (add_nonneg (U_nonneg _) (U_nonneg _))
    have hint_m2 : IntervalIntegrable (fun v : ℝ ↦ 2 * r * (b - v)) volume a b :=
      (by fun_prop : Continuous fun v : ℝ ↦ 2 * r * (b - v)).intervalIntegrable a b
    have hdiff_eq : tailInner R r - r ^ 2 =
        (∫ v in (0 : ℝ)..a, (2 * psi r (R + v) ^ 2 - 2 * r ^ 2)) +
        ∫ v in a..b, (psi r (R + v) * (U R - U (R + v - b)) - 2 * r * (b - v)) := by
      have hsub1 := intervalIntegral.integral_sub hint_t1
        (intervalIntegrable_const (c := 2 * r ^ 2))
      have hsub2 := intervalIntegral.integral_sub hint_t2 hint_m2
      rw [hsub1, hsub2, hmain1, hmain2, tailInner]
      ring
    have herr1 : |∫ v in (0 : ℝ)..a, (2 * psi r (R + v) ^ 2 - 2 * r ^ 2)| ≤
        a * (29 * (2 : ℝ) ^ (-R)) := by
      calc |∫ v in (0 : ℝ)..a, (2 * psi r (R + v) ^ 2 - 2 * r ^ 2)|
          ≤ ∫ v in (0 : ℝ)..a, |2 * psi r (R + v) ^ 2 - 2 * r ^ 2| :=
            intervalIntegral.abs_integral_le_integral_abs ha0
        _ ≤ ∫ _v in (0 : ℝ)..a, 29 * (2 : ℝ) ^ (-R) := by
            refine intervalIntegral.integral_mono_on ha0
              (hint_t1.sub intervalIntegrable_const).abs intervalIntegrable_const fun v hv ↦ ?_
            have hdel : |psi r (R + v) - r| ≤ 6 * (2 : ℝ) ^ (-R) := by
              have h1 := abs_delta_le hr.1 hr.2 (by linarith [hv.1] : 0 ≤ R + v)
              have hpow : (2 : ℝ) ^ (-(R + v)) ≤ (2 : ℝ) ^ (-R) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hv.1])
              rw [delta] at h1
              linarith
            have hsum_le : |psi r (R + v) + r| ≤ 19 / 8 := by
              have hrew : psi r (R + v) + r = (psi r (R + v) - r) + 2 * r := by ring
              rw [hrew]
              have htri := abs_add_le (psi r (R + v) - r) (2 * r)
              have h2r : |2 * r| = 2 * r := abs_of_nonneg (by linarith [hr.1])
              rw [h2r] at htri
              linarith [hr.2]
            have hfac : 2 * psi r (R + v) ^ 2 - 2 * r ^ 2 =
                2 * (psi r (R + v) - r) * (psi r (R + v) + r) := by ring
            rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hprod : |psi r (R + v) - r| * |psi r (R + v) + r| ≤
                (6 * (2 : ℝ) ^ (-R)) * (19 / 8) :=
              mul_le_mul hdel hsum_le (abs_nonneg _) (by positivity)
            linarith
        _ = a * (29 * (2 : ℝ) ^ (-R)) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have herr2 : |∫ v in a..b, (psi r (R + v) * (U R - U (R + v - b)) - 2 * r * (b - v))| ≤
        (b - a) * (29 * (2 : ℝ) ^ (-R)) := by
      calc |∫ v in a..b, (psi r (R + v) * (U R - U (R + v - b)) - 2 * r * (b - v))|
          ≤ ∫ v in a..b, |psi r (R + v) * (U R - U (R + v - b)) - 2 * r * (b - v)| :=
            intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ _v in a..b, 29 * (2 : ℝ) ^ (-R) := by
            refine intervalIntegral.integral_mono_on hab
              (hint_t2.sub hint_m2).abs intervalIntegrable_const fun v hv ↦ ?_
            have hdel : |psi r (R + v) - r| ≤ 6 * (2 : ℝ) ^ (-R) := by
              have h1 := abs_delta_le hr.1 hr.2 (by linarith [hv.1, ha0] : 0 ≤ R + v)
              have hpow : (2 : ℝ) ^ (-(R + v)) ≤ (2 : ℝ) ^ (-R) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hv.1, ha0])
              rw [delta] at h1
              linarith
            have hB : |(U R - U (R + v - b)) - 2 * (b - v)| ≤ 9 * (2 : ℝ) ^ (-R) := by
              have hUR := abs_U_sub_linear_le (x := R) (by linarith)
              have harg_nn : 0 ≤ R + v - b := by linarith [hv.1, ha_def, hb_def, hr.2]
              have hU2 := abs_U_sub_linear_le harg_nn
              have hpow2 : (2 : ℝ) ^ (-(R + v - b)) ≤ 2 * (2 : ℝ) ^ (-R) := by
                calc (2 : ℝ) ^ (-(R + v - b))
                    ≤ (2 : ℝ) ^ (1 - R) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num)
                        (by linarith [hv.1, ha_def, hb_def, hr.2])
                  _ = (2 : ℝ) ^ (1 + (-R)) := by ring_nf
                  _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-R) := Real.rpow_add (by norm_num) 1 (-R)
                  _ = 2 * (2 : ℝ) ^ (-R) := by rw [Real.rpow_one]
              have hrew : (U R - U (R + v - b)) - 2 * (b - v) =
                  (U R - (2 * R + 2 / 3)) - (U (R + v - b) - (2 * (R + v - b) + 2 / 3)) := by ring
              rw [hrew]
              have htri := abs_sub (U R - (2 * R + 2 / 3))
                (U (R + v - b) - (2 * (R + v - b) + 2 / 3))
              linarith
            have hrew : psi r (R + v) * (U R - U (R + v - b)) - 2 * r * (b - v) =
                (psi r (R + v) - r) * (2 * (b - v)) +
                r * ((U R - U (R + v - b)) - 2 * (b - v)) +
                (psi r (R + v) - r) * ((U R - U (R + v - b)) - 2 * (b - v)) := by ring
            rw [hrew]
            have htri1 := abs_add_le
              ((psi r (R + v) - r) * (2 * (b - v)) + r * ((U R - U (R + v - b)) - 2 * (b - v)))
              ((psi r (R + v) - r) * ((U R - U (R + v - b)) - 2 * (b - v)))
            have htri2 := abs_add_le
              ((psi r (R + v) - r) * (2 * (b - v)))
              (r * ((U R - U (R + v - b)) - 2 * (b - v)))
            have h2bv : |2 * (b - v)| = 2 * (b - v) := abs_of_nonneg (by linarith [hv.2])
            have hr_abs : |r| = r := abs_of_nonneg hr.1
            rw [abs_mul] at htri1
            have hmul1 : |(psi r (R + v) - r) * (2 * (b - v))| =
                |psi r (R + v) - r| * (2 * (b - v)) := by rw [abs_mul, h2bv]
            have hmul2 : |r * ((U R - U (R + v - b)) - 2 * (b - v))| =
                r * |(U R - U (R + v - b)) - 2 * (b - v)| := by rw [abs_mul, hr_abs]
            rw [hmul1, hmul2] at htri2
            have hb_v : 2 * (b - v) ≤ 2 := by linarith [hv.1, ha_def, hb_def, hr.2]
            have ht1 : |psi r (R + v) - r| * (2 * (b - v)) ≤ 6 * (2 : ℝ) ^ (-R) * 2 :=
              mul_le_mul hdel hb_v (by linarith [hv.2]) (by positivity)
            have ht2 : r * |(U R - U (R + v - b)) - 2 * (b - v)| ≤ 1 * (9 * (2 : ℝ) ^ (-R)) :=
              mul_le_mul hr.2 hB (abs_nonneg _) (by norm_num)
            have ht3 : |psi r (R + v) - r| * |(U R - U (R + v - b)) - 2 * (b - v)| ≤
                (6 * (2 : ℝ) ^ (-R)) * (9 * (2 : ℝ) ^ (-R)) :=
              mul_le_mul hdel hB (abs_nonneg _) (by positivity)
            have hsq : (6 * (2 : ℝ) ^ (-R)) * (9 * (2 : ℝ) ^ (-R)) ≤ (54 / 16) * (2 : ℝ) ^ (-R) := by
              nlinarith
            linarith
        _ = (b - a) * (29 * (2 : ℝ) ^ (-R)) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [hdiff_eq]
    have htri := abs_add_le
      (∫ v in (0 : ℝ)..a, (2 * psi r (R + v) ^ 2 - 2 * r ^ 2))
      (∫ v in a..b, (psi r (R + v) * (U R - U (R + v - b)) - 2 * r * (b - v)))
    have hb_le1 : b ≤ 1 := by linarith [hb_def, hr.2]
    have hsum_len : a * (29 * (2 : ℝ) ^ (-R)) + (b - a) * (29 * (2 : ℝ) ^ (-R)) ≤
        29 * (2 : ℝ) ^ (-R) := by
      have : a * (29 * (2 : ℝ) ^ (-R)) + (b - a) * (29 * (2 : ℝ) ^ (-R)) =
          b * (29 * (2 : ℝ) ^ (-R)) := by ring
      rw [this]
      nlinarith
    linarith
  have hTail_bound : |(∫ r in (0 : ℝ)..1, 4 * r * tailInner R r) - 1| ≤ 58 * (2 : ℝ) ^ (-R) := by
    have h4r3 : ∫ r in (0 : ℝ)..1, 4 * r * r ^ 2 = 1 := by
      have hcongr : ∫ r in (0 : ℝ)..1, 4 * r * r ^ 2 = ∫ r in (0 : ℝ)..1, 4 * r ^ 3 :=
        intervalIntegral.integral_congr fun r _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    have hint_r3 : IntervalIntegrable (fun r : ℝ ↦ 4 * r * r ^ 2) volume 0 1 :=
      (by fun_prop : Continuous fun r : ℝ ↦ 4 * r * r ^ 2).intervalIntegrable 0 1
    have hsub_eq : (∫ r in (0 : ℝ)..1, 4 * r * tailInner R r) - 1 =
        ∫ r in (0 : ℝ)..1, (4 * r * tailInner R r - 4 * r * r ^ 2) := by
      rw [intervalIntegral.integral_sub hint_tail hint_r3, h4r3]
    rw [hsub_eq]
    calc |∫ r in (0 : ℝ)..1, (4 * r * tailInner R r - 4 * r * r ^ 2)|
        ≤ ∫ r in (0 : ℝ)..1, |4 * r * tailInner R r - 4 * r * r ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ r in (0 : ℝ)..1, 4 * r * (29 * (2 : ℝ) ^ (-R)) := by
          refine intervalIntegral.integral_mono_on (by norm_num) (hint_tail.sub hint_r3).abs
            ((by fun_prop : Continuous fun r : ℝ ↦ 4 * r * (29 * (2 : ℝ) ^ (-R))).intervalIntegrable 0 1)
            fun r hr ↦ ?_
          have hfac : 4 * r * tailInner R r - 4 * r * r ^ 2 = 4 * r * (tailInner R r - r ^ 2) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (by linarith [hr.1])]
          exact mul_le_mul_of_nonneg_left (htail_r r hr) (by linarith [hr.1])
      _ = (∫ r in (0 : ℝ)..1, 4 * r) * (29 * (2 : ℝ) ^ (-R)) :=
          intervalIntegral.integral_mul_const _ _
      _ = 58 * (2 : ℝ) ^ (-R) := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          norm_num
          ring
  have hUR := abs_U_sub_linear_le (x := R) (by linarith)
  linarith [(abs_le.mp hTail_bound).1, (abs_le.mp hUR).2]

end SidonUpperBound
