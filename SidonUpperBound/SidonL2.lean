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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import SidonUpperBound.Defs
public import SidonUpperBound.Kernel

/-!
# Sidon $L^2(\Omega, \nu)$ Bounds and Cauchy–Schwarz

This file establishes Steps 1–3 of the proof of Theorem 1 together with the
elementary Erdős–Turán bound:
- **Erdős–Turán bound**: $|A| - 1 \le \sqrt{2N}$ for any Sidon set $A \subseteq \{1, \dots, N\}$.
- **Discriminant Cauchy–Schwarz** on $\Omega = [0, 1] \times [0, T]$ with weight $4r\,dr\,dx$.
- **Step 1 (Exact inner product)**: $\langle w, S \rangle_\nu = |A| M$.
- **Step 2 (Exact $\|S\|^2$ upper bound)**: $\|S\|_\nu^2 \le M^2 + \frac{4}{3}(|A| - 1)M + \frac{1}{3}$.
- **Step 3 (Exact $\|w\|^2$ upper bound)**: $\|w\|_\nu^2 \le N - 1 + \frac{2}{3}M + 205\,T \cdot 2^{-R}$.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace SidonUpperBound

/-! ### Finite-sum interval integral helpers -/

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, g i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    convert h1.add h2 using 1
    ext x
    rw [Finset.sum_insert hi]

private theorem integral_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in a..b, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := intervalIntegrable_finset_sum s g (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    have hcongr : (∫ x in a..b, ∑ j ∈ insert i s, g j x) =
        ∫ x in a..b, (g i x + ∑ j ∈ s, g j x) :=
      intervalIntegral.integral_congr fun x _ ↦ Finset.sum_insert hi
    rw [hcongr, intervalIntegral.integral_add h1 h2, Finset.sum_insert hi,
      ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))]

/-! ### Elementary Erdős–Turán Bound -/

/-- In a Sidon set `A ⊆ ℕ`, positive differences uniquely determine ordered pairs. -/
theorem isSidon_diff_injOn {A : Finset ℕ} (hS : IsSidon (A : Set ℕ)) :
    Set.InjOn (fun p : ℕ × ℕ ↦ p.2 - p.1)
      (((A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 < p.2) : Set (ℕ × ℕ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  dsimp only at heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
  have hsum : p₁.2 + p₂.1 = p₂.2 + p₁.1 := by omega
  rcases hS p₁.2 hp₁.1.2 p₂.2 hp₂.1.2 p₂.1 hp₂.1.1 p₁.1 hp₁.1.1 hsum with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext h2.symm h1
  · omega

/-- Number of strictly ordered pairs in a finite set `A : Finset ℕ`. -/
theorem two_mul_card_lt_pairs (A : Finset ℕ) :
    2 * ((A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 < p.2).card = A.card * (A.card - 1) := by
  let P1 := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 < p.2
  let P2 := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.2 < p.1
  let P0 := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 = p.2
  have hcard_swap : P2.card = P1.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun p hp ↦ ?_)
    · simp only [P1, P2, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [P1, P2, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hcard_diag : P0.card = A.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun a ha ↦ ?_)
    · simp only [P0, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · simp only [P0, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      exact Prod.ext h (by omega)
    · refine ⟨(a, a), ?_, rfl⟩
      simp [P0, ha]
  have hunion : A ×ˢ A = P1 ∪ (P2 ∪ P0) := by
    ext ⟨a, b⟩
    simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr (Or.inr ⟨h, heq⟩)
      · exact Or.inr (Or.inl ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj1 : Disjoint P1 (P2 ∪ P0) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hdisj2 : Disjoint P2 P0 := by
    rw [Finset.disjoint_left]
    intro p hp2 hp0
    simp only [P2, P0, Finset.mem_filter] at hp2 hp0
    omega
  have htot : A.card * A.card = P1.card + (P2.card + P0.card) := by
    rw [← Finset.card_product, hunion, Finset.card_union_of_disjoint hdisj1,
      Finset.card_union_of_disjoint hdisj2]
  rw [hcard_swap, hcard_diag] at htot
  have hmul : A.card * (A.card - 1) = A.card * A.card - A.card := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  change 2 * P1.card = A.card * (A.card - 1)
  omega

/-- Elementary Erdős–Turán bound: any Sidon subset `A ⊆ {1, ..., N}` satisfies
`|A| - 1 ≤ √(2N)`. -/
theorem erdos_turan_bound {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) - 1 ≤ Real.sqrt (2 * (N : ℝ)) := by
  let P := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 < p.2
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ ↦ p.2 - p.1) (P : Set (ℕ × ℕ))
      ((Finset.Icc 1 N : Finset ℕ) : Set ℕ) := by
    intro p hp
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    have hb := Finset.mem_Icc.mp (hA hp.1.2)
    omega
  have hP_le : P.card ≤ N := by
    have h1 := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.2 - p.1) hmaps
      (isSidon_diff_injOn hS)
    simpa [Nat.card_Icc] using h1
  have hquad : A.card * (A.card - 1) ≤ 2 * N := by
    have h2 : 2 * P.card = A.card * (A.card - 1) := two_mul_card_lt_pairs A
    omega
  by_cases h0 : A.card = 0
  · rw [h0]
    simp only [Nat.cast_zero, zero_sub]
    linarith [Real.sqrt_nonneg (2 * (N : ℝ))]
  have h1 : 1 ≤ A.card := Nat.pos_of_ne_zero h0
  have hsq_nat : (A.card - 1) * (A.card - 1) ≤ 2 * N :=
    le_trans (Nat.mul_le_mul_right (A.card - 1) (Nat.sub_le A.card 1)) hquad
  have hsq_real : ((A.card : ℝ) - 1) ^ 2 ≤ 2 * (N : ℝ) := by
    have hcast : ((A.card - 1 : ℕ) : ℝ) = (A.card : ℝ) - 1 := by
      rw [Nat.cast_sub h1]
      norm_num
    have hle : (((A.card - 1) * (A.card - 1) : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
      exact_mod_cast hsq_nat
    push_cast at hle
    rw [hcast] at hle
    nlinarith
  have hsqrt_sq : Real.sqrt (2 * (N : ℝ)) ^ 2 = 2 * (N : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_nonneg _
  nlinarith

/-! ### Inner product $\langle g, h \rangle_\nu$ and Discriminant Cauchy–Schwarz -/

/-- Weighted inner product `⟨g, h⟩_ν = ∫_0^1 4r (∫_0^T g(r, x) h(r, x) dx) dr`. -/
noncomputable def innerNu (T : ℝ) (g h : ℝ → ℝ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, 4 * r * (∫ x in (0 : ℝ)..T, g r x * h r x)

/-- Elementary 5-line discriminant lemma: if `A + 2tB + t^2 C ≥ 0` for all `t`, then `B^2 ≤ A C`. -/
theorem quadratic_discriminant_le {A B C : ℝ}
    (h : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C) : B ^ 2 ≤ A * C := by
  by_cases hC : C = 0
  · subst hC
    by_cases hB : B = 0
    · simp [hB]
    · exfalso
      have hbad := h (-(A + 1) / (2 * B))
      have hne : 2 * B ≠ 0 := mul_ne_zero (by norm_num) hB
      have hcalc : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * 0 = -1 := by
        field_simp [hne]
        ring
      linarith
  · have hC_pos : 0 < C := by
      by_contra hle
      push Not at hle
      have hC_neg : C < 0 := lt_of_le_of_ne hle hC
      let t : ℝ := max 1 ((|A| + 2 * |B| + 1) / (-C))
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht2 : (|A| + 2 * |B| + 1) / (-C) ≤ t := le_max_right _ _
      have h1 : |A| + 2 * |B| + 1 ≤ (-C) * t := by
        have := (div_le_iff₀ (by linarith : 0 < -C)).mp ht2
        linarith
      have h2 : (|A| + 2 * |B| + 1) * t ≤ (-C) * t ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ t)
        linarith [show (-C) * t * t = (-C) * t ^ 2 by ring]
      have h3 := h t
      have hA_le : A ≤ |A| * t := by
        have hA1 : A ≤ |A| := le_abs_self A
        have hA2 : |A| ≤ |A| * t := by nlinarith [abs_nonneg A, ht1]
        linarith
      have hB_le : 2 * t * B ≤ 2 * |B| * t := by
        have : B ≤ |B| := le_abs_self B
        nlinarith [ht1]
      linarith [hA_le, hB_le, h2, h3, ht1]
    have hmin := h (-B / C)
    have hcalc : (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
      field_simp [ne_of_gt hC_pos]
      ring
    have hmul : 0 ≤ (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C :=
      mul_nonneg hmin (le_of_lt hC_pos)
    linarith

/-- Cauchy–Schwarz for `innerNu`: `⟨g, h⟩_ν^2 ≤ ⟨g, g⟩_ν ⟨h, h⟩_ν`. -/
theorem innerNu_cauchy_schwarz {T : ℝ} (hT : 0 ≤ T) {g h : ℝ → ℝ → ℝ}
    (hgg_x : ∀ r ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun x ↦ g r x * g r x) volume 0 T)
    (hgh_x : ∀ r ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun x ↦ g r x * h r x) volume 0 T)
    (hhh_x : ∀ r ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun x ↦ h r x * h r x) volume 0 T)
    (hgg_r : IntervalIntegrable (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, g r x * g r x) volume 0 1)
    (hgh_r : IntervalIntegrable (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, g r x * h r x) volume 0 1)
    (hhh_r : IntervalIntegrable (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, h r x * h r x) volume 0 1) :
    innerNu T g h ^ 2 ≤ innerNu T g g * innerNu T h h := by
  refine quadratic_discriminant_le fun t ↦ ?_
  have hcomb : innerNu T g g + 2 * t * innerNu T g h + t ^ 2 * innerNu T h h =
      ∫ r in (0 : ℝ)..1,
        (4 * r * (∫ x in (0 : ℝ)..T, g r x * g r x) +
         2 * t * (4 * r * (∫ x in (0 : ℝ)..T, g r x * h r x)) +
         t ^ 2 * (4 * r * (∫ x in (0 : ℝ)..T, h r x * h r x))) := by
    unfold innerNu
    rw [intervalIntegral.integral_add (hgg_r.add (hgh_r.const_mul (2 * t))) (hhh_r.const_mul (t ^ 2)),
      intervalIntegral.integral_add hgg_r (hgh_r.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hcomb]
  refine intervalIntegral.integral_nonneg (by norm_num) fun r hr ↦ ?_
  have hinner :
      (∫ x in (0 : ℝ)..T, g r x * g r x) +
      2 * t * (∫ x in (0 : ℝ)..T, g r x * h r x) +
      t ^ 2 * (∫ x in (0 : ℝ)..T, h r x * h r x) =
      ∫ x in (0 : ℝ)..T, (g r x + t * h r x) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hgg_x r hr) ((hgh_x r hr).const_mul (2 * t)),
      ← intervalIntegral.integral_add ((hgg_x r hr).add ((hgh_x r hr).const_mul (2 * t)))
        ((hhh_x r hr).const_mul (t ^ 2))]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  have hsq_nn : 0 ≤ ∫ x in (0 : ℝ)..T, (g r x + t * h r x) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun x _ ↦ sq_nonneg _
  have hrew : 4 * r * (∫ x in (0 : ℝ)..T, g r x * g r x) +
      2 * t * (4 * r * (∫ x in (0 : ℝ)..T, g r x * h r x)) +
      t ^ 2 * (4 * r * (∫ x in (0 : ℝ)..T, h r x * h r x)) =
      4 * r * ((∫ x in (0 : ℝ)..T, g r x * g r x) +
        2 * t * (∫ x in (0 : ℝ)..T, g r x * h r x) +
        t ^ 2 * (∫ x in (0 : ℝ)..T, h r x * h r x)) := by ring
  rw [hrew, hinner]
  exact mul_nonneg (by linarith [hr.1]) hsq_nn

/-! ### Definitions of $S_r$, $w_r$, and $G$ -/

/-- Smoothed indicator sum `S_r(x) = ∑_{a ∈ A} f_r((x - (a - 1)) / M)`. -/
noncomputable def sidonS (A : Finset ℕ) (M : ℝ) (r x : ℝ) : ℝ :=
  ∑ a ∈ A, f r ((x - ((a : ℝ) - 1)) / M)

/-- Dual boundary weight `w_r(x) = ψ_r(x / M) + ψ_r((T - x) / M) - r`. -/
noncomputable def sidonW (M T : ℝ) (r x : ℝ) : ℝ :=
  psi r (x / M) + psi r ((T - x) / M) - r

/-- Autocorrelation kernel `G(u) = (2/3)(2 - 3|u| + |u|^3)` for `|u| ≤ 1`, else `0`. -/
noncomputable def kernelG (u : ℝ) : ℝ :=
  if |u| ≤ 1 then (2 / 3 : ℝ) * (2 - 3 * |u| + |u| ^ 3) else 0

theorem kernelG_nonneg (u : ℝ) : 0 ≤ kernelG u := by
  unfold kernelG
  split_ifs with h
  · have hfac : 2 - 3 * |u| + |u| ^ 3 = (1 - |u|) ^ 2 * (2 + |u|) := by ring
    rw [hfac]
    have h1 : 0 ≤ (1 - |u|) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 + |u| := by linarith [abs_nonneg u]
    positivity
  · exact le_rfl

theorem kernelG_even (u : ℝ) : kernelG (-u) = kernelG u := by
  simp [kernelG, abs_neg]

theorem kernelG_zero : kernelG 0 = 4 / 3 := by
  simp [kernelG]
  norm_num

/-! ### Integrability helpers for `sidonW` and `sidonS` -/

private theorem measurable_sidonW (M T r : ℝ) : Measurable (sidonW M T r) :=
  (((measurable_psi r).comp (measurable_id.div_const M)).add
    ((measurable_psi r).comp ((measurable_const.sub measurable_id).div_const M))).sub
    measurable_const

private theorem measurable_atomF (a : ℕ) (M r : ℝ) :
    Measurable (fun x : ℝ ↦ f r ((x - ((a : ℝ) - 1)) / M)) :=
  (measurable_f r).comp ((measurable_id.sub measurable_const).div_const M)

private theorem abs_sidonW_le {M T r x hi lo : ℝ} (hM : 0 < M) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    |sidonW M T r x| ≤
      (U (hi / M - (1 - r) / 2) + U (hi / M - (1 + r) / 2)) +
      (U ((T - lo) / M - (1 - r) / 2) + U ((T - lo) / M - (1 + r) / 2)) + |r| := by
  have h1 : |psi r (x / M)| ≤ U (hi / M - (1 - r) / 2) + U (hi / M - (1 + r) / 2) :=
    abs_psi_le_bound (div_le_div_of_nonneg_right hhi (le_of_lt hM))
  have h2 : |psi r ((T - x) / M)| ≤
      U ((T - lo) / M - (1 - r) / 2) + U ((T - lo) / M - (1 + r) / 2) :=
    abs_psi_le_bound (div_le_div_of_nonneg_right (by linarith) (le_of_lt hM))
  unfold sidonW
  have ht1 := abs_sub (psi r (x / M) + psi r ((T - x) / M)) r
  have ht2 := abs_add_le (psi r (x / M)) (psi r ((T - x) / M))
  linarith

private theorem intervalIntegrable_w_mul_atom {M T r p q : ℝ} (hM : 0 < M) (a : ℕ) :
    IntervalIntegrable (fun x ↦ sidonW M T r x * f r ((x - ((a : ℝ) - 1)) / M)) volume p q := by
  set hi := max p q
  set lo := min p q
  refine intervalIntegrable_of_measurable_bounded
    ((measurable_sidonW M T r).mul (measurable_atomF a M r))
    (C := (U (hi / M - (1 - r) / 2) + U (hi / M - (1 + r) / 2)) +
      (U ((T - lo) / M - (1 - r) / 2) + U ((T - lo) / M - (1 + r) / 2)) + |r|)
    fun x hx ↦ ?_
  have hx_le : x ≤ hi := (mem_uIcc.mp hx).elim (fun h ↦ le_trans h.2 (le_max_right p q))
    (fun h ↦ le_trans h.2 (le_max_left p q))
  have hx_ge : lo ≤ x := (mem_uIcc.mp hx).elim (fun h ↦ le_trans (min_le_left p q) h.1)
    (fun h ↦ le_trans (min_le_right p q) h.1)
  have hf_le : |f r ((x - ((a : ℝ) - 1)) / M)| ≤ 1 := by unfold f; split_ifs <;> norm_num
  rw [abs_mul]
  calc |sidonW M T r x| * |f r ((x - ((a : ℝ) - 1)) / M)| ≤ |sidonW M T r x| * 1 :=
        mul_le_mul_of_nonneg_left hf_le (abs_nonneg _)
    _ = |sidonW M T r x| := mul_one _
    _ ≤ _ := abs_sidonW_le hM hx_ge hx_le

private theorem intervalIntegrable_atom_mul_atom (a b : ℕ) (M r p q : ℝ) :
    IntervalIntegrable
      (fun x ↦ f r ((x - ((a : ℝ) - 1)) / M) * f r ((x - ((b : ℝ) - 1)) / M)) volume p q := by
  refine intervalIntegrable_of_measurable_bounded
    ((measurable_atomF a M r).mul (measurable_atomF b M r)) (C := 1) fun x _ ↦ ?_
  have h1 : |f r ((x - ((a : ℝ) - 1)) / M)| ≤ 1 := by unfold f; split_ifs <;> norm_num
  have h2 : |f r ((x - ((b : ℝ) - 1)) / M)| ≤ 1 := by unfold f; split_ifs <;> norm_num
  rw [abs_mul]
  have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  linarith

private theorem intervalIntegrable_w_sq {M T r p q : ℝ} (hM : 0 < M) :
    IntervalIntegrable (fun x ↦ sidonW M T r x * sidonW M T r x) volume p q := by
  set hi := max p q
  set lo := min p q
  set C := (U (hi / M - (1 - r) / 2) + U (hi / M - (1 + r) / 2)) +
    (U ((T - lo) / M - (1 - r) / 2) + U ((T - lo) / M - (1 + r) / 2)) + |r|
  refine intervalIntegrable_of_measurable_bounded
    ((measurable_sidonW M T r).mul (measurable_sidonW M T r)) (C := C * C) fun x hx ↦ ?_
  have hx_le : x ≤ hi := (mem_uIcc.mp hx).elim (fun h ↦ le_trans h.2 (le_max_right p q))
    (fun h ↦ le_trans h.2 (le_max_left p q))
  have hx_ge : lo ≤ x := (mem_uIcc.mp hx).elim (fun h ↦ le_trans (min_le_left p q) h.1)
    (fun h ↦ le_trans (min_le_right p q) h.1)
  have hw := abs_sidonW_le (M := M) (T := T) (r := r) hM hx_ge hx_le
  rw [abs_mul]
  exact mul_le_mul hw hw (abs_nonneg _) (le_trans (abs_nonneg _) hw)

/-! ### Step 1: Exact Inner Product $\langle w, S \rangle_\nu = |A| M$ -/

private theorem integral_f_eq_r {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ t in (0 : ℝ)..1, f r t = r := by
  set a : ℝ := (1 - r) / 2 with ha_def
  set b : ℝ := (1 + r) / 2 with hb_def
  have ha0 : 0 ≤ a := by linarith [ha_def]
  have hab : a ≤ b := by linarith [ha_def, hb_def]
  have hb1 : b ≤ 1 := by linarith [hb_def]
  have hint : ∀ p q : ℝ, IntervalIntegrable (f r) volume p q := fun p q ↦
    intervalIntegrable_of_measurable_bounded (measurable_f r) (C := 1) fun t _ ↦ by
      unfold f; split_ifs <;> norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b 1)]
  have h1 : ∫ t in (0 : ℝ)..a, f r t = 0 := by
    have hne : ∀ᵐ t ∂volume, t ≠ a := by rw [ae_iff]; simp
    have hc : ∫ t in (0 : ℝ)..a, f r t = ∫ _t in (0 : ℝ)..a, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with t hta ht
      rw [uIoc_of_le ha0] at ht
      exact f_of_lt (by linarith [lt_of_le_of_ne ht.2 hta, ha_def])
    rw [hc, intervalIntegral.integral_zero]
  have h3 : ∫ t in b..1, f r t = 0 := by
    have hc : ∫ t in b..1, f r t = ∫ _t in b..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [uIoc_of_le hb1] at ht
      exact f_of_gt (by linarith [ht.1, hb_def])
    rw [hc, intervalIntegral.integral_zero]
  have h2 : ∫ t in a..b, f r t = b - a := by
    have hc : ∫ t in a..b, f r t = ∫ _t in a..b, (1 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hab] at ht
        exact f_of_mem (by linarith [ht.1, ha_def]) (by linarith [ht.2, hb_def])
    rw [hc]
    simp
  rw [h1, h2, h3]
  linarith [ha_def, hb_def]

/-- Inner `x`-integral of `w_r(x) * f_r((x - (a - 1))/M)` for `r ∈ [0, 1]`. -/
private theorem single_atom_inner_x {N : ℕ} {M r : ℝ} (hM : 0 < M)
    (hr : r ∈ Icc (0 : ℝ) 1) {a : ℕ} (ha : a ∈ Finset.Icc 1 N) :
    let T : ℝ := (N : ℝ) - 1 + M
    let a' : ℝ := (a : ℝ) - 1
    (∫ x in (0 : ℝ)..T, sidonW M T r x * f r ((x - a') / M)) =
      M * (H (a' / M) r + H (((N : ℝ) - 1 - a') / M) r - r ^ 2) := by
  intro T a'
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have haN : a ≤ N := (Finset.mem_Icc.mp ha).2
  have ha'_nn : 0 ≤ a' := by
    have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    linarith [show a' = (a : ℝ) - 1 from rfl]
  have ha'_le : a' ≤ (N : ℝ) - 1 := by
    have h1 : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast haN
    linarith [show a' = (a : ℝ) - 1 from rfl]
  have hT_ge : a' + M ≤ T := by simp only [T]; linarith
  have hint_wf : ∀ p q : ℝ,
      IntervalIntegrable (fun x ↦ sidonW M T r x * f r ((x - a') / M)) volume p q :=
    fun p q ↦ intervalIntegrable_w_mul_atom hM a
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_wf 0 a') (hint_wf a' T),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_wf a' (a' + M)) (hint_wf (a' + M) T)]
  have hzero1 : ∫ x in (0 : ℝ)..a', sidonW M T r x * f r ((x - a') / M) = 0 := by
    have hne : ∀ᵐ x ∂volume, x ≠ a' := by rw [ae_iff]; simp
    have hc : ∫ x in (0 : ℝ)..a', sidonW M T r x * f r ((x - a') / M) =
        ∫ _x in (0 : ℝ)..a', (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with x hxa hx
      rw [uIoc_of_le ha'_nn] at hx
      have hlt : (x - a') / M < (1 - r) / 2 := by
        have hneg : (x - a') / M < 0 :=
          div_neg_of_neg_of_pos (by linarith [lt_of_le_of_ne hx.2 hxa]) hM
        linarith [hr.2]
      rw [f_of_lt hlt, mul_zero]
    rw [hc, intervalIntegral.integral_zero]
  have hzero2 : ∫ x in (a' + M)..T, sidonW M T r x * f r ((x - a') / M) = 0 := by
    have hc : ∫ x in (a' + M)..T, sidonW M T r x * f r ((x - a') / M) =
        ∫ _x in (a' + M)..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [uIoc_of_le hT_ge] at hx
      have hgt : (1 + r) / 2 < (x - a') / M := by
        have h1 : 1 < (x - a') / M := (one_lt_div hM).mpr (by linarith [hx.1])
        linarith [hr.2]
      rw [f_of_gt hgt, mul_zero]
    rw [hc, intervalIntegral.integral_zero]
  have hmid : ∫ x in a'..(a' + M), sidonW M T r x * f r ((x - a') / M) =
      M * (H (a' / M) r + H (((N : ℝ) - 1 - a') / M) r - r ^ 2) := by
    have hchg : ∫ t in (0 : ℝ)..1, sidonW M T r (M * t + a') * f r ((M * t + a' - a') / M) =
        M⁻¹ * ∫ x in a'..(a' + M), sidonW M T r x * f r ((x - a') / M) := by
      have h1 := intervalIntegral.integral_comp_mul_add
        (fun x ↦ sidonW M T r x * f r ((x - a') / M)) (ne_of_gt hM) a' (a := (0 : ℝ)) (b := 1)
      have hb0 : M * 0 + a' = a' := by ring
      have hb1 : M * 1 + a' = a' + M := by ring
      rw [hb0, hb1, smul_eq_mul] at h1
      exact h1
    have hM_eq : ∫ x in a'..(a' + M), sidonW M T r x * f r ((x - a') / M) =
        M * ∫ t in (0 : ℝ)..1, sidonW M T r (M * t + a') * f r t := by
      have hsimp : ∫ t in (0 : ℝ)..1, sidonW M T r (M * t + a') * f r ((M * t + a' - a') / M) =
          ∫ t in (0 : ℝ)..1, sidonW M T r (M * t + a') * f r t := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        congr 2
        field_simp [ne_of_gt hM]
        ring
      rw [hsimp] at hchg
      have := congrArg (M * ·) hchg
      field_simp [ne_of_gt hM] at this
      linarith
    rw [hM_eq]
    congr 1
    have harg1 : ∀ t : ℝ, (M * t + a') / M = a' / M + t := fun t ↦ by
      field_simp [ne_of_gt hM]
      ring
    have harg2 : ∀ t : ℝ, (T - (M * t + a')) / M = ((N : ℝ) - 1 - a') / M + (1 - t) := fun t ↦ by
      simp only [T]
      field_simp [ne_of_gt hM]
      ring
    have hint1 : IntervalIntegrable (fun t ↦ psi r (a' / M + t) * f r t) volume 0 1 := by
      refine intervalIntegrable_of_measurable_bounded
        (((measurable_psi r).comp (measurable_const.add measurable_id)).mul (measurable_f r))
        (C := U (a' / M + 1 - (1 - r) / 2) + U (a' / M + 1 - (1 + r) / 2)) fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      have hf1 : |f r t| ≤ 1 := by unfold f; split_ifs <;> norm_num
      rw [abs_mul]
      calc |psi r (a' / M + t)| * |f r t| ≤ |psi r (a' / M + t)| * 1 :=
            mul_le_mul_of_nonneg_left hf1 (abs_nonneg _)
        _ = |psi r (a' / M + t)| := mul_one _
        _ ≤ _ := abs_psi_le_bound (by linarith [ht.2])
    have hint2 : IntervalIntegrable
        (fun t ↦ psi r (((N : ℝ) - 1 - a') / M + (1 - t)) * f r t) volume 0 1 := by
      refine intervalIntegrable_of_measurable_bounded
        (((measurable_psi r).comp (measurable_const.add (measurable_const.sub measurable_id))).mul
          (measurable_f r))
        (C := U (((N : ℝ) - 1 - a') / M + 1 - (1 - r) / 2) +
          U (((N : ℝ) - 1 - a') / M + 1 - (1 + r) / 2)) fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      have hf1 : |f r t| ≤ 1 := by unfold f; split_ifs <;> norm_num
      rw [abs_mul]
      calc |psi r (((N : ℝ) - 1 - a') / M + (1 - t))| * |f r t|
          ≤ |psi r (((N : ℝ) - 1 - a') / M + (1 - t))| * 1 :=
            mul_le_mul_of_nonneg_left hf1 (abs_nonneg _)
        _ = |psi r (((N : ℝ) - 1 - a') / M + (1 - t))| := mul_one _
        _ ≤ _ := abs_psi_le_bound (by linarith [ht.1])
    have hint3 : IntervalIntegrable (fun t ↦ r * f r t) volume 0 1 :=
      (intervalIntegrable_of_measurable_bounded (measurable_f r) (C := 1) fun t _ ↦ by
        unfold f; split_ifs <;> norm_num).const_mul r
    have hcongr : ∫ t in (0 : ℝ)..1, sidonW M T r (M * t + a') * f r t =
        ∫ t in (0 : ℝ)..1,
          ((psi r (a' / M + t) * f r t +
            psi r (((N : ℝ) - 1 - a') / M + (1 - t)) * f r t) - r * f r t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      unfold sidonW
      rw [harg1 t, harg2 t]
      ring
    rw [hcongr, intervalIntegral.integral_sub (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, integral_f_eq_r hr.1 hr.2,
      integral_psi_mul_f hr.1 hr.2 (a' / M)]
    have hsym : ∫ t in (0 : ℝ)..1, psi r (((N : ℝ) - 1 - a') / M + (1 - t)) * f r t =
        H (((N : ℝ) - 1 - a') / M) r := by
      have hc := intervalIntegral.integral_comp_sub_left
        (fun u ↦ psi r (((N : ℝ) - 1 - a') / M + u) * f r u) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      have h0 : (1 : ℝ) - 1 = 0 := by norm_num
      have h1 : (1 : ℝ) - 0 = 1 := by norm_num
      rw [h0, h1] at hc
      have hcon : ∫ t in (0 : ℝ)..1, psi r (((N : ℝ) - 1 - a') / M + (1 - t)) * f r t =
          ∫ t in (0 : ℝ)..1, psi r (((N : ℝ) - 1 - a') / M + (1 - t)) * f r (1 - t) :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [f_symm]
      rw [hcon, hc, integral_psi_mul_f hr.1 hr.2]
    rw [hsym]
    ring
  rw [hzero1, hzero2, hmid]
  ring

private theorem single_atom_inner_r_integrable {N : ℕ} {M : ℝ} (hM : 0 < M)
    {a : ℕ} (ha : a ∈ Finset.Icc 1 N) :
    let T : ℝ := (N : ℝ) - 1 + M
    IntervalIntegrable
      (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonW M T r x * f r ((x - ((a : ℝ) - 1)) / M))
      volume 0 1 := by
  intro T
  set a' : ℝ := (a : ℝ) - 1
  have hcont : Continuous (fun r : ℝ ↦
      4 * r * (M * (H (a' / M) r + H (((N : ℝ) - 1 - a') / M) r - r ^ 2))) :=
    (continuous_const.mul continuous_id).mul (continuous_const.mul
      (((continuous_H.comp (continuous_const.prodMk continuous_id)).add
        (continuous_H.comp (continuous_const.prodMk continuous_id))).sub (continuous_id.pow 2)))
  refine (hcont.intervalIntegrable 0 1).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [uIoc_of_le (by norm_num)] at hr
  rw [single_atom_inner_x hM ⟨le_of_lt hr.1, hr.2⟩ ha]

private theorem single_atom_inner {N : ℕ} {M : ℝ} (hM : 0 < M)
    {a : ℕ} (ha : a ∈ Finset.Icc 1 N) :
    let T : ℝ := (N : ℝ) - 1 + M
    (∫ r in (0 : ℝ)..1, 4 * r *
      ∫ x in (0 : ℝ)..T, sidonW M T r x * f r ((x - ((a : ℝ) - 1)) / M)) = M := by
  intro T
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have haN : a ≤ N := (Finset.mem_Icc.mp ha).2
  set a' : ℝ := (a : ℝ) - 1
  have ha'_nn : 0 ≤ a' := by
    have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    linarith [show a' = (a : ℝ) - 1 from rfl]
  have ha'_le : a' ≤ (N : ℝ) - 1 := by
    have h1 : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast haN
    linarith [show a' = (a : ℝ) - 1 from rfl]
  have hcongr_r : ∫ r in (0 : ℝ)..1, 4 * r *
      (∫ x in (0 : ℝ)..T, sidonW M T r x * f r ((x - a') / M)) =
      M * ∫ r in (0 : ℝ)..1, (4 * r * H (a' / M) r + 4 * r * H (((N : ℝ) - 1 - a') / M) r -
        4 * r ^ 3) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hr
    rw [single_atom_inner_x hM hr ha]
    ring
  have hint_H1 : IntervalIntegrable (fun r : ℝ ↦ 4 * r * H (a' / M) r) volume 0 1 :=
    ((continuous_const.mul continuous_id : Continuous fun r : ℝ ↦ 4 * r).mul
      (continuous_H.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
  have hint_H2 : IntervalIntegrable (fun r : ℝ ↦ 4 * r * H (((N : ℝ) - 1 - a') / M) r) volume 0 1 :=
    ((continuous_const.mul continuous_id : Continuous fun r : ℝ ↦ 4 * r).mul
      (continuous_H.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
  have hint_r3 : IntervalIntegrable (fun r : ℝ ↦ 4 * r ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun r : ℝ ↦ 4 * r ^ 3).intervalIntegrable 0 1
  have hPhi1 : ∫ r in (0 : ℝ)..1, 4 * r * H (a' / M) r = 1 := by
    calc (∫ r in (0 : ℝ)..1, 4 * r * H (a' / M) r)
        = Phi (a' / M) := by
          unfold Phi
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le (by norm_num)] at hr
          rw [integral_psi_mul_f hr.1 hr.2]
      _ = 1 := Phi_eq_one (div_nonneg ha'_nn (le_of_lt hM))
  have hPhi2 : ∫ r in (0 : ℝ)..1, 4 * r * H (((N : ℝ) - 1 - a') / M) r = 1 := by
    calc (∫ r in (0 : ℝ)..1, 4 * r * H (((N : ℝ) - 1 - a') / M) r)
        = Phi (((N : ℝ) - 1 - a') / M) := by
          unfold Phi
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le (by norm_num)] at hr
          rw [integral_psi_mul_f hr.1 hr.2]
      _ = 1 := Phi_eq_one (div_nonneg (by linarith) (le_of_lt hM))
  have h4r3 : ∫ r in (0 : ℝ)..1, 4 * r ^ 3 = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [hcongr_r, intervalIntegral.integral_sub (hint_H1.add hint_H2) hint_r3,
    intervalIntegral.integral_add hint_H1 hint_H2, hPhi1, hPhi2, h4r3]
  ring

/-- **Step 1.** Exact inner product `⟨w, S⟩_ν = |A| * M`. -/
theorem innerNu_w_S {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    {M : ℝ} (hM : 0 < M) :
    let T : ℝ := (N : ℝ) - 1 + M
    innerNu T (sidonW M T) (sidonS A M) = (A.card : ℝ) * M := by
  intro T
  unfold innerNu sidonS
  have hinner : ∀ r : ℝ,
      4 * r * (∫ x in (0 : ℝ)..T, sidonW M T r x * ∑ a ∈ A, f r ((x - ((a : ℝ) - 1)) / M)) =
      ∑ a ∈ A, 4 * r * (∫ x in (0 : ℝ)..T, sidonW M T r x * f r ((x - ((a : ℝ) - 1)) / M)) := by
    intro r
    have hmul : (fun x ↦ sidonW M T r x * ∑ a ∈ A, f r ((x - ((a : ℝ) - 1)) / M)) =
        fun x ↦ ∑ a ∈ A, sidonW M T r x * f r ((x - ((a : ℝ) - 1)) / M) := by
      ext x
      rw [Finset.mul_sum]
    rw [hmul, integral_finset_sum A _ (fun a _ ↦ intervalIntegrable_w_mul_atom hM a),
      Finset.mul_sum]
  simp_rw [hinner]
  rw [integral_finset_sum A _ (fun a ha ↦ single_atom_inner_r_integrable hM (hA ha))]
  have hsum : ∑ a ∈ A, (∫ r in (0 : ℝ)..1, 4 * r *
      ∫ x in (0 : ℝ)..T, sidonW M T r x * f r ((x - ((a : ℝ) - 1)) / M)) = ∑ _a ∈ A, M :=
    Finset.sum_congr rfl fun a ha ↦ single_atom_inner hM (hA ha)
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

/-! ### Step 2: Exact Upper Bound on $\|S\|_{L^2(\nu)}^2$ -/

/-- Overlap integral of two shifted boxcar indicators on `[0, T]`. -/
private theorem overlap_integral_x {N : ℕ} {M r : ℝ} (hM : 0 < M) (hr : r ∈ Icc (0 : ℝ) 1)
    {a b : ℕ} (ha : a ∈ Finset.Icc 1 N) (hb : b ∈ Finset.Icc 1 N) :
    let T : ℝ := (N : ℝ) - 1 + M
    (∫ x in (0 : ℝ)..T, f r ((x - ((a : ℝ) - 1)) / M) * f r ((x - ((b : ℝ) - 1)) / M)) =
      M * max 0 (r - |((b : ℝ) - (a : ℝ)) / M|) := by
  intro T
  set a' : ℝ := (a : ℝ) - 1 with ha'_def
  set b' : ℝ := (b : ℝ) - 1 with hb'_def
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have haN : a ≤ N := (Finset.mem_Icc.mp ha).2
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
  have hbN : b ≤ N := (Finset.mem_Icc.mp hb).2
  have ha'_nn : 0 ≤ a' := by
    have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    linarith [ha'_def]
  have ha'_le : a' ≤ (N : ℝ) - 1 := by
    have h1 : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast haN
    linarith [ha'_def]
  have hb'_nn : 0 ≤ b' := by
    have h1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    linarith [hb'_def]
  have hb'_le : b' ≤ (N : ℝ) - 1 := by
    have h1 : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbN
    linarith [hb'_def]
  set lo : ℝ := max a' b' + (1 - r) / 2 * M with hlo_def
  set hi : ℝ := min a' b' + (1 + r) / 2 * M with hhi_def
  have hprod_iff : ∀ x : ℝ,
      f r ((x - a') / M) * f r ((x - b') / M) = if lo ≤ x ∧ x ≤ hi then 1 else 0 := by
    intro x
    have hiff_a : ((1 - r) / 2 ≤ (x - a') / M ∧ (x - a') / M ≤ (1 + r) / 2) ↔
        (a' + (1 - r) / 2 * M ≤ x ∧ x ≤ a' + (1 + r) / 2 * M) := by
      rw [le_div_iff₀ hM, div_le_iff₀ hM]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hiff_b : ((1 - r) / 2 ≤ (x - b') / M ∧ (x - b') / M ≤ (1 + r) / 2) ↔
        (b' + (1 - r) / 2 * M ≤ x ∧ x ≤ b' + (1 + r) / 2 * M) := by
      rw [le_div_iff₀ hM, div_le_iff₀ hM]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hlo_iff : lo ≤ x ↔ a' + (1 - r) / 2 * M ≤ x ∧ b' + (1 - r) / 2 * M ≤ x := by
      rw [hlo_def]
      constructor
      · intro h; exact ⟨by linarith [le_max_left a' b'], by linarith [le_max_right a' b']⟩
      · intro ⟨h1, h2⟩
        rcases max_choice a' b' with hm | hm <;> rw [hm] <;> linarith
    have hhi_iff : x ≤ hi ↔ x ≤ a' + (1 + r) / 2 * M ∧ x ≤ b' + (1 + r) / 2 * M := by
      rw [hhi_def]
      constructor
      · intro h; exact ⟨by linarith [min_le_left a' b'], by linarith [min_le_right a' b']⟩
      · intro ⟨h1, h2⟩
        rcases min_choice a' b' with hm | hm <;> rw [hm] <;> linarith
    by_cases h : lo ≤ x ∧ x ≤ hi
    · have ha' : (1 - r) / 2 ≤ (x - a') / M ∧ (x - a') / M ≤ (1 + r) / 2 :=
        hiff_a.mpr ⟨(hlo_iff.mp h.1).1, (hhi_iff.mp h.2).1⟩
      have hb' : (1 - r) / 2 ≤ (x - b') / M ∧ (x - b') / M ≤ (1 + r) / 2 :=
        hiff_b.mpr ⟨(hlo_iff.mp h.1).2, (hhi_iff.mp h.2).2⟩
      simp [f, ha', hb', h]
    · simp only [ite_eq_right (fun h' ↦ absurd h' h)]
      by_cases ha' : (1 - r) / 2 ≤ (x - a') / M ∧ (x - a') / M ≤ (1 + r) / 2
      · have hb' : ¬((1 - r) / 2 ≤ (x - b') / M ∧ (x - b') / M ≤ (1 + r) / 2) := fun hb' ↦
          h ⟨hlo_iff.mpr ⟨(hiff_a.mp ha').1, (hiff_b.mp hb').1⟩,
             hhi_iff.mpr ⟨(hiff_a.mp ha').2, (hiff_b.mp hb').2⟩⟩
        simp [f, ha', hb']
      · simp [f, ha']
  have hdiff : hi - lo = M * (r - |((b : ℝ) - (a : ℝ)) / M|) := by
    have habs : max a' b' - min a' b' = |(b : ℝ) - (a : ℝ)| := by
      have hba : b' - a' = (b : ℝ) - (a : ℝ) := by linarith [ha'_def, hb'_def]
      rcases le_total a' b' with h | h
      · rw [max_eq_right h, min_eq_left h, hba, abs_of_nonneg (by linarith)]
      · rw [max_eq_left h, min_eq_right h, ← neg_sub b' a', hba, abs_of_nonpos (by linarith)]
    rw [abs_div, abs_of_pos hM]
    have hM_mul : M * (r - |(b : ℝ) - (a : ℝ)| / M) = r * M - |(b : ℝ) - (a : ℝ)| := by
      field_simp [ne_of_gt hM]
    rw [hM_mul, hhi_def, hlo_def]
    linarith [habs]
  have hlo0 : 0 ≤ lo := by
    rw [hlo_def]
    have h1 : 0 ≤ max a' b' := le_trans ha'_nn (le_max_left a' b')
    have h2 : 0 ≤ (1 - r) / 2 * M := by nlinarith [hr.2]
    linarith
  have hhiT : hi ≤ T := by
    rw [hhi_def]
    have h1 : min a' b' ≤ (N : ℝ) - 1 := le_trans (min_le_left a' b') ha'_le
    have h2 : (1 + r) / 2 * M ≤ M := by nlinarith [hr.2]
    simp only [T]
    linarith
  by_cases hle : lo ≤ hi
  · have hmax : M * max 0 (r - |((b : ℝ) - (a : ℝ)) / M|) = hi - lo := by
      have hnn : 0 ≤ r - |((b : ℝ) - (a : ℝ)) / M| := by
        have : 0 ≤ M * (r - |((b : ℝ) - (a : ℝ)) / M|) := by linarith [hdiff]
        exact nonneg_of_mul_nonneg_right this hM
      rw [max_eq_right hnn, hdiff]
    rw [hmax]
    have hint := fun p q ↦ intervalIntegrable_atom_mul_atom a b M r p q
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 lo) (hint lo T),
      ← intervalIntegral.integral_add_adjacent_intervals (hint lo hi) (hint hi T)]
    have hz1 : ∫ x in (0 : ℝ)..lo, f r ((x - a') / M) * f r ((x - b') / M) = 0 := by
      have hne : ∀ᵐ x ∂volume, x ≠ lo := by rw [ae_iff]; simp
      have hc : ∫ x in (0 : ℝ)..lo, f r ((x - a') / M) * f r ((x - b') / M) =
          ∫ _x in (0 : ℝ)..lo, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with x hxl hx
        rw [uIoc_of_le hlo0] at hx
        rw [hprod_iff x, ite_eq_right (fun h ↦ by linarith [lt_of_le_of_ne hx.2 hxl, h.1])]
      rw [hc, intervalIntegral.integral_zero]
    have hz2 : ∫ x in hi..T, f r ((x - a') / M) * f r ((x - b') / M) = 0 := by
      have hc : ∫ x in hi..T, f r ((x - a') / M) * f r ((x - b') / M) =
          ∫ _x in hi..T, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with x hx
        rw [uIoc_of_le hhiT] at hx
        rw [hprod_iff x, ite_eq_right (fun h ↦ by linarith [hx.1, h.2])]
      rw [hc, intervalIntegral.integral_zero]
    have hmid : ∫ x in lo..hi, f r ((x - a') / M) * f r ((x - b') / M) = hi - lo := by
      have hc : ∫ x in lo..hi, f r ((x - a') / M) * f r ((x - b') / M) =
          ∫ _x in lo..hi, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le hle] at hx
        rw [hprod_iff x]
        simp [hx.1, hx.2]
      rw [hc]
      simp
    rw [hz1, hz2, hmid]
    ring
  · push Not at hle
    have hneg : r - |((b : ℝ) - (a : ℝ)) / M| ≤ 0 := by
      have : M * (r - |((b : ℝ) - (a : ℝ)) / M|) < 0 := by linarith [hdiff]
      nlinarith
    rw [max_eq_left hneg, mul_zero]
    have hc : ∫ x in (0 : ℝ)..T, f r ((x - a') / M) * f r ((x - b') / M) =
        ∫ _x in (0 : ℝ)..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [hprod_iff x, ite_eq_right (fun h ↦ by linarith [h.1, h.2])]
    rw [hc, intervalIntegral.integral_zero]

/-- Integrating `4r * max(0, r - |u|)` over `r ∈ [0, 1]` yields `kernelG u`. -/
private theorem integral_4r_max_eq_kernelG (u : ℝ) :
    ∫ r in (0 : ℝ)..1, 4 * r * max 0 (r - |u|) = kernelG u := by
  by_cases hu : |u| ≤ 1
  · unfold kernelG
    simp only [hu, ↓reduceIte]
    have hcont : Continuous (fun r : ℝ ↦ 4 * r * max 0 (r - |u|)) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 |u|)
      (hcont.intervalIntegrable (μ := volume) |u| 1)]
    have hz : ∫ r in (0 : ℝ)..|u|, 4 * r * max 0 (r - |u|) = 0 := by
      have hc : ∫ r in (0 : ℝ)..|u|, 4 * r * max 0 (r - |u|) = ∫ _r in (0 : ℝ)..|u|, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le (abs_nonneg u)] at hr
        rw [max_eq_left (by linarith [hr.2]), mul_zero]
      rw [hc, intervalIntegral.integral_zero]
    have hm : ∫ r in |u|..1, 4 * r * max 0 (r - |u|) =
        (2 / 3 : ℝ) * (2 - 3 * |u| + |u| ^ 3) := by
      have hc : ∫ r in |u|..1, 4 * r * max 0 (r - |u|) =
          ∫ r in |u|..1, (4 * r ^ 2 - (4 * |u|) * r) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hu] at hr
        rw [max_eq_right (by linarith [hr.1])]
        ring
      rw [hc, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun r : ℝ ↦ 4 * r ^ 2).intervalIntegrable |u| 1)
        ((by fun_prop : Continuous fun r : ℝ ↦ 4 * |u| * r).intervalIntegrable |u| 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_id]
      ring
    rw [hz, hm, zero_add]
  · unfold kernelG
    rw [ite_eq_right (fun h ↦ absurd h hu)]
    push Not at hu
    have hc : ∫ r in (0 : ℝ)..1, 4 * r * max 0 (r - |u|) = ∫ _r in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hr
      rw [max_eq_left (by linarith [hr.2]), mul_zero]
    rw [hc, intervalIntegral.integral_zero]

private theorem pair_overlap_r_integrable {N : ℕ} {M : ℝ} (hM : 0 < M)
    {a b : ℕ} (ha : a ∈ Finset.Icc 1 N) (hb : b ∈ Finset.Icc 1 N) :
    let T : ℝ := (N : ℝ) - 1 + M
    IntervalIntegrable
      (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T,
        f r ((x - ((a : ℝ) - 1)) / M) * f r ((x - ((b : ℝ) - 1)) / M)) volume 0 1 := by
  intro T
  have hcont : Continuous (fun r : ℝ ↦ 4 * r * (M * max 0 (r - |((b : ℝ) - (a : ℝ)) / M|))) := by
    fun_prop
  refine (hcont.intervalIntegrable 0 1).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [uIoc_of_le (by norm_num)] at hr
  rw [overlap_integral_x hM ⟨le_of_lt hr.1, hr.2⟩ ha hb]

private theorem sum_nat_cast_Icc (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (d : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    push_cast
    ring

private theorem sum_nat_cast_cube_Icc (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (d : ℝ) ^ 3 = ((M : ℝ) * ((M : ℝ) + 1) / 2) ^ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    push_cast
    ring

/-- Exact evaluation `2 * ∑_{d=1}^M G(d / M) = M - 4/3 + 1/(3M)` for `M > 0`. -/
private theorem two_mul_sum_kernelG_Icc {M : ℕ} (hM : 0 < M) :
    2 * ∑ d ∈ Finset.Icc 1 M, kernelG ((d : ℝ) / (M : ℝ)) =
      (M : ℝ) - 4 / 3 + 1 / (3 * (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hterm : ∑ d ∈ Finset.Icc 1 M, kernelG ((d : ℝ) / (M : ℝ)) =
      ∑ d ∈ Finset.Icc 1 M,
        ((4 / 3 : ℝ) - (2 / (M : ℝ)) * (d : ℝ) + (2 / (3 * (M : ℝ) ^ 3)) * (d : ℝ) ^ 3) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).2
    have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hle1 : |(d : ℝ) / (M : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hd_nn (le_of_lt hM_pos)), div_le_one hM_pos]
      exact hd_le
    unfold kernelG
    simp only [hle1, ↓reduceIte]
    rw [abs_of_nonneg (div_nonneg hd_nn (le_of_lt hM_pos))]
    ring
  rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_nat_cast_Icc, sum_nat_cast_cube_Icc]
  field_simp [ne_of_gt hM_pos]
  ring

/-- **Step 2.** Exact upper bound `‖S‖_ν^2 ≤ M^2 + (4/3)(|A| - 1) M + 1/3`. -/
theorem innerNu_S_S_le {N M : ℕ} (hM : 0 < M) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    let T : ℝ := (N : ℝ) - 1 + (M : ℝ)
    innerNu T (sidonS A (M : ℝ)) (sidonS A (M : ℝ)) ≤
      (M : ℝ) ^ 2 + (4 / 3 : ℝ) * ((A.card : ℝ) - 1) * (M : ℝ) + 1 / 3 := by
  intro T
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hexpand : innerNu T (sidonS A (M : ℝ)) (sidonS A (M : ℝ)) =
      (M : ℝ) * ∑ a ∈ A, ∑ b ∈ A, kernelG (((b : ℝ) - (a : ℝ)) / (M : ℝ)) := by
    unfold innerNu sidonS
    have hinner : ∀ r : ℝ,
        4 * r * (∫ x in (0 : ℝ)..T,
          (∑ a ∈ A, f r ((x - ((a : ℝ) - 1)) / (M : ℝ))) *
          (∑ b ∈ A, f r ((x - ((b : ℝ) - 1)) / (M : ℝ)))) =
        ∑ a ∈ A, ∑ b ∈ A, 4 * r * (∫ x in (0 : ℝ)..T,
          f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) * f r ((x - ((b : ℝ) - 1)) / (M : ℝ))) := by
      intro r
      have hprod : (fun x ↦ (∑ a ∈ A, f r ((x - ((a : ℝ) - 1)) / (M : ℝ))) *
          (∑ b ∈ A, f r ((x - ((b : ℝ) - 1)) / (M : ℝ)))) =
          fun x ↦ ∑ a ∈ A, ∑ b ∈ A,
            f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) * f r ((x - ((b : ℝ) - 1)) / (M : ℝ)) := by
        ext x
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
      rw [hprod, integral_finset_sum A _ (fun a _ ↦
            intervalIntegrable_finset_sum A _ fun b _ ↦
              intervalIntegrable_atom_mul_atom a b (M : ℝ) r 0 T),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finset_sum A _ (fun b _ ↦ intervalIntegrable_atom_mul_atom a b (M : ℝ) r 0 T),
        Finset.mul_sum]
    simp_rw [hinner]
    rw [integral_finset_sum A _ (fun a ha ↦
          intervalIntegrable_finset_sum A _ fun b hb ↦
            pair_overlap_r_integrable hM_pos (hA ha) (hA hb)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [integral_finset_sum A _ (fun b hb ↦ pair_overlap_r_integrable hM_pos (hA ha) (hA hb)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hcongr : ∫ r in (0 : ℝ)..1, 4 * r *
        (∫ x in (0 : ℝ)..T, f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) *
          f r ((x - ((b : ℝ) - 1)) / (M : ℝ))) =
        (M : ℝ) * ∫ r in (0 : ℝ)..1, 4 * r * max 0 (r - |((b : ℝ) - (a : ℝ)) / (M : ℝ)|) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hr
      rw [overlap_integral_x hM_pos hr (hA ha) (hA hb)]
      ring
    rw [hcongr, integral_4r_max_eq_kernelG]
  rw [hexpand]
  let P1 := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 < p.2
  let P2 := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.2 < p.1
  let P0 := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 = p.2
  have hunion : A ×ˢ A = P1 ∪ (P2 ∪ P0) := by
    ext ⟨a, b⟩
    simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr (Or.inr ⟨h, heq⟩)
      · exact Or.inr (Or.inl ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj1 : Disjoint P1 (P2 ∪ P0) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hdisj2 : Disjoint P2 P0 := by
    rw [Finset.disjoint_left]
    intro p hp2 hp0
    simp only [P2, P0, Finset.mem_filter] at hp2 hp0
    omega
  have hsum_split : ∑ a ∈ A, ∑ b ∈ A, kernelG (((b : ℝ) - (a : ℝ)) / (M : ℝ)) =
      (4 / 3 : ℝ) * (A.card : ℝ) +
      2 * ∑ p ∈ P1, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) := by
    rw [← Finset.sum_product', hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hdiag : ∑ p ∈ P0, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) =
        (4 / 3 : ℝ) * (A.card : ℝ) := by
      have hbij : ∑ p ∈ P0, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) =
          ∑ _a ∈ A, (4 / 3 : ℝ) := by
        refine Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
          (fun a ha ↦ ⟨(a, a), by simp [P0, ha], rfl⟩) (fun p hp ↦ ?_)
        · simp only [P0, Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
        · simp only [P0, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
          exact Prod.ext h (by omega)
        · simp only [P0, Finset.mem_filter] at hp
          rw [hp.2, sub_self, zero_div, kernelG_zero]
      rw [hbij, Finset.sum_const, nsmul_eq_mul]
      ring
    have hsym : ∑ p ∈ P2, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) =
        ∑ p ∈ P1, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        (fun p hp ↦ ⟨(p.2, p.1), ?_, rfl⟩) (fun p _ ↦ ?_)
      · simp only [P1, P2, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · simp only [P1, P2, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · have hneg : ((p.1 : ℝ) - (p.2 : ℝ)) / (M : ℝ) = -(((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) := by
          ring
        rw [hneg, kernelG_even]
    rw [hdiag, hsym]
    ring
  have hP1_le : ∑ p ∈ P1, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 M, kernelG ((d : ℝ) / (M : ℝ)) := by
    let P1_le := P1.filter fun p : ℕ × ℕ ↦ p.2 - p.1 ≤ M
    have hfilt : ∑ p ∈ P1, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) =
        ∑ p ∈ P1_le, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ P1) fun p hp hp_not ↦ ?_
      simp only [P1_le, Finset.mem_filter, not_and, not_le] at hp_not
      have hgt_nat : M < p.2 - p.1 := hp_not hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hgt_real : (M : ℝ) < (p.2 : ℝ) - (p.1 : ℝ) := by
        have h1 : (M : ℝ) < ((p.2 - p.1 : ℕ) : ℝ) := by exact_mod_cast hgt_nat
        rw [Nat.cast_sub (le_of_lt hlt)] at h1
        exact h1
      have hgt1 : 1 < |((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)| := by
        rw [abs_of_pos (div_pos (by linarith) hM_pos), one_lt_div hM_pos]
        exact hgt_real
      unfold kernelG
      exact ite_eq_right (fun h ↦ absurd h (not_le.mpr hgt1))
    rw [hfilt]
    have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.2 - p.1) (P1_le : Set (ℕ × ℕ)) :=
      (isSidon_diff_injOn hS).mono (Finset.coe_subset.mpr (Finset.filter_subset _ P1))
    have himg : P1_le.image (fun p : ℕ × ℕ ↦ p.2 - p.1) ⊆ Finset.Icc 1 M := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      simp only [P1_le, P1, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      omega
    have hsum_img : ∑ p ∈ P1_le, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) =
        ∑ d ∈ P1_le.image (fun p : ℕ × ℕ ↦ p.2 - p.1), kernelG ((d : ℝ) / (M : ℝ)) := by
      rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h ↦ hinj hp₁ hp₂ h)]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.filter_subset _ P1 hp)).2
      rw [Nat.cast_sub (le_of_lt hlt)]
    rw [hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun d _ _ ↦ kernelG_nonneg _
  rw [hsum_split]
  have hGsum := two_mul_sum_kernelG_Icc hM
  have hle_sum : (4 / 3 : ℝ) * (A.card : ℝ) +
      2 * ∑ p ∈ P1, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) ≤
      (4 / 3 : ℝ) * (A.card : ℝ) + ((M : ℝ) - 4 / 3 + 1 / (3 * (M : ℝ))) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle_sum (le_of_lt hM_pos)
  have hrew : (M : ℝ) * ((4 / 3 : ℝ) * (A.card : ℝ) + ((M : ℝ) - 4 / 3 + 1 / (3 * (M : ℝ)))) =
      (M : ℝ) ^ 2 + (4 / 3 : ℝ) * ((A.card : ℝ) - 1) * (M : ℝ) + 1 / 3 := by
    field_simp [ne_of_gt hM_pos]
    ring
  linarith

/-! ### Step 3: Exact Upper Bound on $\|w\|_{L^2(\nu)}^2$ -/

/-- **Step 3.** Exact upper bound `‖w‖_ν^2 ≤ N - 1 + (2/3) M + 205 T * 2^(-R)` for `R ≥ 4`. -/
theorem innerNu_w_w_le {N : ℕ} (hN : 1 ≤ N) {M : ℝ} (hM : 0 < M)
    (hR : 4 ≤ ((N : ℝ) - 1 + M) / M) :
    let T : ℝ := (N : ℝ) - 1 + M
    let R : ℝ := T / M
    innerNu T (sidonW M T) (sidonW M T) ≤
      (N : ℝ) - 1 + (2 / 3 : ℝ) * M + 205 * T * (2 : ℝ) ^ (-R) := by
  intro T R
  have hT_eq : T = M * R := by
    simp only [R]
    field_simp [ne_of_gt hM]
  have hT_nn : 0 ≤ T := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    simp only [T]
    linarith
  have hM_le_T : M ≤ T := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    simp only [T]
    linarith
  have hR_pos : 0 < R := by linarith
  have hw_sq_eq : ∀ r x : ℝ, sidonW M T r x * sidonW M T r x =
      psi r (x / M) ^ 2 + psi r ((T - x) / M) ^ 2 - r ^ 2 +
      2 * delta r (x / M) * delta r ((T - x) / M) := fun r x ↦ by
    unfold sidonW delta
    ring
  have hinner_x : ∀ r ∈ Icc (0 : ℝ) 1,
      (∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x) ≤
      2 * M * (∫ u in (0 : ℝ)..R, psi r u ^ 2) - T * r ^ 2 + 72 * T * (2 : ℝ) ^ (-R) := by
    intro r hr
    have hint1 : IntervalIntegrable (fun x ↦ psi r (x / M) ^ 2) volume 0 T := by
      refine intervalIntegrable_of_measurable_bounded
        (((measurable_psi r).comp (measurable_id.div_const M)).pow_const 2)
        (C := (U (T / M - (1 - r) / 2) + U (T / M - (1 + r) / 2)) ^ 2) fun x hx ↦ ?_
      rw [uIcc_of_le hT_nn] at hx
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_psi_le_bound (div_le_div_of_nonneg_right hx.2 (le_of_lt hM))) 2
    have hint2 : IntervalIntegrable (fun x ↦ psi r ((T - x) / M) ^ 2) volume 0 T := by
      have h := hint1.comp_sub_left T
      simpa using h.symm
    have hint_cross : IntervalIntegrable
        (fun x ↦ 2 * delta r (x / M) * delta r ((T - x) / M)) volume 0 T := by
      have hm : Measurable (fun x ↦ 2 * delta r (x / M) * delta r ((T - x) / M)) :=
        (measurable_const.mul (((measurable_psi r).comp (measurable_id.div_const M)).sub
          measurable_const)).mul
          (((measurable_psi r).comp ((measurable_const.sub measurable_id).div_const M)).sub
            measurable_const)
      refine intervalIntegrable_of_measurable_bounded hm (C := 72 * (2 : ℝ) ^ (-R)) fun x hx ↦ ?_
      rw [uIcc_of_le hT_nn] at hx
      have hd1 := abs_delta_le hr.1 hr.2 (div_nonneg hx.1 (le_of_lt hM))
      have hd2 := abs_delta_le hr.1 hr.2 (div_nonneg (sub_nonneg.mpr hx.2) (le_of_lt hM))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hprod : |delta r (x / M)| * |delta r ((T - x) / M)| ≤
          (6 * (2 : ℝ) ^ (-(x / M))) * (6 * (2 : ℝ) ^ (-((T - x) / M))) :=
        mul_le_mul hd1 hd2 (abs_nonneg _) (by positivity)
      have hexp : (2 : ℝ) ^ (-(x / M)) * (2 : ℝ) ^ (-((T - x) / M)) = (2 : ℝ) ^ (-R) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        simp only [R]
        field_simp [ne_of_gt hM]
        ring
      linarith [show (6 * (2 : ℝ) ^ (-(x / M))) * (6 * (2 : ℝ) ^ (-((T - x) / M))) =
        36 * (2 : ℝ) ^ (-R) by linear_combination 36 * hexp]
    have hsplit : ∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x =
        (∫ x in (0 : ℝ)..T, psi r (x / M) ^ 2) +
        (∫ x in (0 : ℝ)..T, psi r ((T - x) / M) ^ 2) -
        (∫ _x in (0 : ℝ)..T, r ^ 2) +
        (∫ x in (0 : ℝ)..T, 2 * delta r (x / M) * delta r ((T - x) / M)) := by
      have hc : ∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x =
          ∫ x in (0 : ℝ)..T,
            (((psi r (x / M) ^ 2 + psi r ((T - x) / M) ^ 2) - r ^ 2) +
             2 * delta r (x / M) * delta r ((T - x) / M)) :=
        intervalIntegral.integral_congr fun x _ ↦ hw_sq_eq r x
      rw [hc, intervalIntegral.integral_add ((hint1.add hint2).sub intervalIntegrable_const) hint_cross,
        intervalIntegral.integral_sub (hint1.add hint2) intervalIntegrable_const,
        intervalIntegral.integral_add hint1 hint2]
    have h1_val : ∫ x in (0 : ℝ)..T, psi r (x / M) ^ 2 = M * ∫ u in (0 : ℝ)..R, psi r u ^ 2 := by
      have hc := intervalIntegral.integral_comp_div (fun u ↦ psi r u ^ 2) (ne_of_gt hM)
        (a := (0 : ℝ)) (b := T)
      rw [zero_div, smul_eq_mul] at hc
      exact hc
    have h2_val : ∫ x in (0 : ℝ)..T, psi r ((T - x) / M) ^ 2 =
        M * ∫ u in (0 : ℝ)..R, psi r u ^ 2 := by
      have hsym := intervalIntegral.integral_comp_sub_left (fun y ↦ psi r (y / M) ^ 2) T
        (a := (0 : ℝ)) (b := T)
      rw [sub_self, sub_zero] at hsym
      rw [hsym, h1_val]
    have h3_val : ∫ _x in (0 : ℝ)..T, r ^ 2 = T * r ^ 2 := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hcross_le : ∫ x in (0 : ℝ)..T, 2 * delta r (x / M) * delta r ((T - x) / M) ≤
        72 * T * (2 : ℝ) ^ (-R) := by
      calc ∫ x in (0 : ℝ)..T, 2 * delta r (x / M) * delta r ((T - x) / M)
          ≤ ∫ _x in (0 : ℝ)..T, 72 * (2 : ℝ) ^ (-R) := by
            refine intervalIntegral.integral_mono_on hT_nn hint_cross intervalIntegrable_const
              fun x hx ↦ ?_
            have hd1 := abs_delta_le hr.1 hr.2 (div_nonneg hx.1 (le_of_lt hM))
            have hd2 := abs_delta_le hr.1 hr.2 (div_nonneg (sub_nonneg.mpr hx.2) (le_of_lt hM))
            have habs : |2 * delta r (x / M) * delta r ((T - x) / M)| ≤ 72 * (2 : ℝ) ^ (-R) := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have hprod : |delta r (x / M)| * |delta r ((T - x) / M)| ≤
                  (6 * (2 : ℝ) ^ (-(x / M))) * (6 * (2 : ℝ) ^ (-((T - x) / M))) :=
                mul_le_mul hd1 hd2 (abs_nonneg _) (by positivity)
              have hexp : (2 : ℝ) ^ (-(x / M)) * (2 : ℝ) ^ (-((T - x) / M)) = (2 : ℝ) ^ (-R) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 1
                simp only [R]
                field_simp [ne_of_gt hM]
                ring
              linarith [show (6 * (2 : ℝ) ^ (-(x / M))) * (6 * (2 : ℝ) ^ (-((T - x) / M))) =
                36 * (2 : ℝ) ^ (-R) by linear_combination 36 * hexp]
            exact le_trans (le_abs_self _) habs
        _ = 72 * T * (2 : ℝ) ^ (-R) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
            ring
    rw [hsplit, h1_val, h2_val, h3_val]
    linarith
  have hint_w_r : IntervalIntegrable
      (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x) volume 0 1 := by
    have hm_joint : Measurable (fun p : ℝ × ℝ ↦ sidonW M T p.1 p.2 * sidonW M T p.1 p.2) := by
      have hm_w : Measurable (fun p : ℝ × ℝ ↦ sidonW M T p.1 p.2) := by
        unfold sidonW psi
        have h1 : Measurable (fun p : ℝ × ℝ ↦ U (p.2 / M - (1 - p.1) / 2)) :=
          measurable_U.comp ((measurable_snd.div_const M).sub
            ((measurable_const.sub measurable_fst).div_const 2))
        have h2 : Measurable (fun p : ℝ × ℝ ↦ U (p.2 / M - (1 + p.1) / 2)) :=
          measurable_U.comp ((measurable_snd.div_const M).sub
            ((measurable_const.add measurable_fst).div_const 2))
        have h3 : Measurable (fun p : ℝ × ℝ ↦ U ((T - p.2) / M - (1 - p.1) / 2)) :=
          measurable_U.comp (((measurable_const.sub measurable_snd).div_const M).sub
            ((measurable_const.sub measurable_fst).div_const 2))
        have h4 : Measurable (fun p : ℝ × ℝ ↦ U ((T - p.2) / M - (1 + p.1) / 2)) :=
          measurable_U.comp (((measurable_const.sub measurable_snd).div_const M).sub
            ((measurable_const.add measurable_fst).div_const 2))
        exact (((h1.sub h2).div_const 2).add ((h3.sub h4).div_const 2)).sub measurable_fst
      exact hm_w.mul hm_w
    have hm_int : Measurable (fun r : ℝ ↦ ∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x) := by
      simp_rw [intervalIntegral.integral_of_le hT_nn]
      exact hm_joint.stronglyMeasurable.integral_prod_right'.measurable
    refine intervalIntegrable_of_measurable_bounded
      ((measurable_const.mul measurable_id).mul hm_int)
      (C := 4 * (T * (4 * U (R + 1) + 1) ^ 2)) fun r hr ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hr
    have hbx : |∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x| ≤
        T * (4 * U (R + 1) + 1) ^ 2 := by
      calc |∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x|
          ≤ ∫ x in (0 : ℝ)..T, |sidonW M T r x * sidonW M T r x| :=
            intervalIntegral.abs_integral_le_integral_abs hT_nn
        _ ≤ ∫ _x in (0 : ℝ)..T, (4 * U (R + 1) + 1) ^ 2 := by
            refine intervalIntegral.integral_mono_on hT_nn
              (intervalIntegrable_w_sq hM).abs intervalIntegrable_const fun x hx ↦ ?_
            have hw := abs_sidonW_le (M := M) (T := T) (r := r) hM hx.1 hx.2
            have hu1 : U (T / M - (1 - r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R]; linarith [hr.1, hr.2])
            have hu2 : U (T / M - (1 + r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R]; linarith [hr.1, hr.2])
            have hu3 : U ((T - 0) / M - (1 - r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R, sub_zero]; linarith [hr.1, hr.2])
            have hu4 : U ((T - 0) / M - (1 + r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R, sub_zero]; linarith [hr.1, hr.2])
            have hr_abs : |r| ≤ 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
            have hw' : |sidonW M T r x| ≤ 4 * U (R + 1) + 1 := by linarith
            rw [abs_mul]
            have hmul := mul_le_mul hw' hw' (abs_nonneg _) (by linarith [U_nonneg (R + 1)])
            linarith
        _ = T * (4 * U (R + 1) + 1) ^ 2 := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hr.1]
    exact mul_le_mul (by linarith [hr.2]) hbx (abs_nonneg _) (by norm_num)
  have hint_psi_r : IntervalIntegrable
      (fun r ↦ 4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) volume 0 1 := by
    have hm_joint : Measurable (fun p : ℝ × ℝ ↦ psi p.1 p.2 ^ 2) := by
      unfold psi
      exact (((measurable_U.comp (measurable_snd.sub
        ((measurable_const.sub measurable_fst).div_const 2))).sub
        (measurable_U.comp (measurable_snd.sub
          ((measurable_const.add measurable_fst).div_const 2)))).div_const 2).pow_const 2
    have hm_int : Measurable (fun r : ℝ ↦ ∫ u in (0 : ℝ)..R, psi r u ^ 2) := by
      simp_rw [intervalIntegral.integral_of_le (le_of_lt hR_pos)]
      exact hm_joint.stronglyMeasurable.integral_prod_right'.measurable
    refine intervalIntegrable_of_measurable_bounded
      ((measurable_const.mul measurable_id).mul hm_int)
      (C := 4 * (R * (2 * U (R + 1)) ^ 2)) fun r hr ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hr
    have hbu : |∫ u in (0 : ℝ)..R, psi r u ^ 2| ≤ R * (2 * U (R + 1)) ^ 2 := by
      calc |∫ u in (0 : ℝ)..R, psi r u ^ 2|
          ≤ ∫ u in (0 : ℝ)..R, |psi r u ^ 2| :=
            intervalIntegral.abs_integral_le_integral_abs (le_of_lt hR_pos)
        _ ≤ ∫ _u in (0 : ℝ)..R, (2 * U (R + 1)) ^ 2 := by
            refine intervalIntegral.integral_mono_on (le_of_lt hR_pos)
              (intervalIntegrable_psi_sq r 0 R).abs intervalIntegrable_const fun u hu ↦ ?_
            have h1 : U (R - (1 - r) / 2) ≤ U (R + 1) := monotone_U (by linarith [hr.1, hr.2])
            have h2 : U (R - (1 + r) / 2) ≤ U (R + 1) := monotone_U (by linarith [hr.1, hr.2])
            have hp : |psi r u| ≤ 2 * U (R + 1) := by
              have hb := abs_psi_le_bound (r := r) hu.2; linarith
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) hp 2
        _ = R * (2 * U (R + 1)) ^ 2 := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hr.1]
    exact mul_le_mul (by linarith [hr.2]) hbu (abs_nonneg _) (by norm_num)
  have hint_rhs : IntervalIntegrable
      (fun r ↦ 4 * r * (2 * M * (∫ u in (0 : ℝ)..R, psi r u ^ 2) - T * r ^ 2 +
        72 * T * (2 : ℝ) ^ (-R))) volume 0 1 := by
    have h1 := ((hint_psi_r.const_mul (2 * M)).sub
      ((by fun_prop : Continuous fun r : ℝ ↦ 4 * T * r ^ 3).intervalIntegrable 0 1)).add
      ((by fun_prop : Continuous fun r : ℝ ↦ 4 * (72 * T * (2 : ℝ) ^ (-R)) * r).intervalIntegrable 0 1)
    convert h1 using 1
    ext r
    ring
  have hmain_le : innerNu T (sidonW M T) (sidonW M T) ≤
      2 * M * (∫ r in (0 : ℝ)..1, 4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) -
      T + 144 * T * (2 : ℝ) ^ (-R) := by
    unfold innerNu
    have hmono : (∫ r in (0 : ℝ)..1, 4 * r * ∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x) ≤
        ∫ r in (0 : ℝ)..1, 4 * r * (2 * M * (∫ u in (0 : ℝ)..R, psi r u ^ 2) - T * r ^ 2 +
          72 * T * (2 : ℝ) ^ (-R)) := by
      refine intervalIntegral.integral_mono_on (by norm_num) hint_w_r hint_rhs fun r hr ↦ ?_
      exact mul_le_mul_of_nonneg_left (hinner_x r hr) (by linarith [hr.1])
    have heval : ∫ r in (0 : ℝ)..1, 4 * r * (2 * M * (∫ u in (0 : ℝ)..R, psi r u ^ 2) - T * r ^ 2 +
          72 * T * (2 : ℝ) ^ (-R)) =
        2 * M * (∫ r in (0 : ℝ)..1, 4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) -
        T + 144 * T * (2 : ℝ) ^ (-R) := by
      have hc : ∫ r in (0 : ℝ)..1, 4 * r * (2 * M * (∫ u in (0 : ℝ)..R, psi r u ^ 2) - T * r ^ 2 +
            72 * T * (2 : ℝ) ^ (-R)) =
          ∫ r in (0 : ℝ)..1,
            ((2 * M * (4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) - 4 * T * r ^ 3) +
             (288 * T * (2 : ℝ) ^ (-R)) * r) :=
        intervalIntegral.integral_congr fun r _ ↦ by ring
      have hr3_int : IntervalIntegrable (fun r : ℝ ↦ 4 * T * r ^ 3) volume 0 1 :=
        (by fun_prop : Continuous fun r : ℝ ↦ 4 * T * r ^ 3).intervalIntegrable 0 1
      have hr1_int : IntervalIntegrable (fun r : ℝ ↦ (288 * T * (2 : ℝ) ^ (-R)) * r) volume 0 1 :=
        (by fun_prop : Continuous fun r : ℝ ↦ (288 * T * (2 : ℝ) ^ (-R)) * r).intervalIntegrable 0 1
      rw [hc, intervalIntegral.integral_add ((hint_psi_r.const_mul (2 * M)).sub hr3_int) hr1_int,
        intervalIntegral.integral_sub (hint_psi_r.const_mul (2 * M)) hr3_int,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_id]
      norm_num
      ring
    linarith
  have hL4 := boundary_L2_bound hR
  have hM_L4 : M * (2 * (∫ r in (0 : ℝ)..1, 4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) -
      (2 * R - 1)) ≤ M * (2 / 3 + 61 * (2 : ℝ) ^ (-R)) :=
    mul_le_mul_of_nonneg_left hL4 (le_of_lt hM)
  have hM_61 : M * (61 * (2 : ℝ) ^ (-R)) ≤ T * (61 * (2 : ℝ) ^ (-R)) :=
    mul_le_mul_of_nonneg_right hM_le_T (by positivity)
  have hident : 2 * M * (∫ r in (0 : ℝ)..1, 4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) - T =
      M * (2 * (∫ r in (0 : ℝ)..1, 4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) - (2 * R - 1)) +
      ((N : ℝ) - 1) := by
    have hT_def : T = (N : ℝ) - 1 + M := rfl
    linarith [hT_eq, hT_def]
  linarith

/-! ### Combined Cauchy–Schwarz Inequality for Sidon Sets -/

/-- Combined $L^2(\Omega, \nu)$ Cauchy–Schwarz inequality for a Sidon set `A ⊆ {1, ..., N}`. -/
theorem sidon_L2_inequality {N M : ℕ} (hN : 1 ≤ N) (hM : 0 < M)
    (hR : 4 ≤ ((N : ℝ) - 1 + (M : ℝ)) / (M : ℝ))
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    let T : ℝ := (N : ℝ) - 1 + (M : ℝ)
    let R : ℝ := T / (M : ℝ)
    ((A.card : ℝ) * (M : ℝ)) ^ 2 ≤
      ((N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + 205 * T * (2 : ℝ) ^ (-R)) *
      ((M : ℝ) ^ 2 + (4 / 3 : ℝ) * ((A.card : ℝ) - 1) * (M : ℝ) + 1 / 3) := by
  intro T R
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hT_nn : 0 ≤ T := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    simp only [T]
    linarith
  have hww_x : ∀ r ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun x ↦ sidonW (M : ℝ) T r x * sidonW (M : ℝ) T r x) volume 0 T :=
    fun _ _ ↦ intervalIntegrable_w_sq hM_pos
  have hwS_x : ∀ r ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun x ↦ sidonW (M : ℝ) T r x * sidonS A (M : ℝ) r x) volume 0 T := by
    intro r _
    have hmul : (fun x ↦ sidonW (M : ℝ) T r x * sidonS A (M : ℝ) r x) =
        fun x ↦ ∑ a ∈ A, sidonW (M : ℝ) T r x * f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) := by
      ext x; unfold sidonS; rw [Finset.mul_sum]
    rw [hmul]
    exact intervalIntegrable_finset_sum A _ fun a _ ↦ intervalIntegrable_w_mul_atom hM_pos a
  have hSS_x : ∀ r ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun x ↦ sidonS A (M : ℝ) r x * sidonS A (M : ℝ) r x) volume 0 T := by
    intro r _
    have hmul : (fun x ↦ sidonS A (M : ℝ) r x * sidonS A (M : ℝ) r x) =
        fun x ↦ ∑ a ∈ A, ∑ b ∈ A,
          f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) * f r ((x - ((b : ℝ) - 1)) / (M : ℝ)) := by
      ext x; unfold sidonS; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    rw [hmul]
    exact intervalIntegrable_finset_sum A _ fun a _ ↦
      intervalIntegrable_finset_sum A _ fun b _ ↦ intervalIntegrable_atom_mul_atom a b (M : ℝ) r 0 T
  have hwS_r : IntervalIntegrable
      (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonW (M : ℝ) T r x * sidonS A (M : ℝ) r x)
      volume 0 1 := by
    have hrew : (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonW (M : ℝ) T r x * sidonS A (M : ℝ) r x) =
        fun r ↦ ∑ a ∈ A, 4 * r *
          ∫ x in (0 : ℝ)..T, sidonW (M : ℝ) T r x * f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) := by
      ext r
      have hmul : (fun x ↦ sidonW (M : ℝ) T r x * sidonS A (M : ℝ) r x) =
          fun x ↦ ∑ a ∈ A, sidonW (M : ℝ) T r x * f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) := by
        ext x; unfold sidonS; rw [Finset.mul_sum]
      rw [hmul, integral_finset_sum A _ (fun a _ ↦ intervalIntegrable_w_mul_atom hM_pos a),
        Finset.mul_sum]
    rw [hrew]
    exact intervalIntegrable_finset_sum A _ fun a ha ↦ single_atom_inner_r_integrable hM_pos (hA ha)
  have hSS_r : IntervalIntegrable
      (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonS A (M : ℝ) r x * sidonS A (M : ℝ) r x)
      volume 0 1 := by
    have hrew : (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonS A (M : ℝ) r x * sidonS A (M : ℝ) r x) =
        fun r ↦ ∑ a ∈ A, ∑ b ∈ A, 4 * r *
          ∫ x in (0 : ℝ)..T, f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) *
            f r ((x - ((b : ℝ) - 1)) / (M : ℝ)) := by
      ext r
      have hmul : (fun x ↦ sidonS A (M : ℝ) r x * sidonS A (M : ℝ) r x) =
          fun x ↦ ∑ a ∈ A, ∑ b ∈ A,
            f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) * f r ((x - ((b : ℝ) - 1)) / (M : ℝ)) := by
        ext x; unfold sidonS; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
      rw [hmul, integral_finset_sum A _ (fun a _ ↦
            intervalIntegrable_finset_sum A _ fun b _ ↦
              intervalIntegrable_atom_mul_atom a b (M : ℝ) r 0 T),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [integral_finset_sum A _ (fun b _ ↦ intervalIntegrable_atom_mul_atom a b (M : ℝ) r 0 T),
          Finset.mul_sum]
    rw [hrew]
    exact intervalIntegrable_finset_sum A _ fun a ha ↦
      intervalIntegrable_finset_sum A _ fun b hb ↦ pair_overlap_r_integrable hM_pos (hA ha) (hA hb)
  have hww_r : IntervalIntegrable
      (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonW (M : ℝ) T r x * sidonW (M : ℝ) T r x)
      volume 0 1 := by
    have hm_joint : Measurable (fun p : ℝ × ℝ ↦
        sidonW (M : ℝ) T p.1 p.2 * sidonW (M : ℝ) T p.1 p.2) := by
      have hm_w : Measurable (fun p : ℝ × ℝ ↦ sidonW (M : ℝ) T p.1 p.2) := by
        unfold sidonW psi
        have h1 : Measurable (fun p : ℝ × ℝ ↦ U (p.2 / (M : ℝ) - (1 - p.1) / 2)) :=
          measurable_U.comp ((measurable_snd.div_const (M : ℝ)).sub
            ((measurable_const.sub measurable_fst).div_const 2))
        have h2 : Measurable (fun p : ℝ × ℝ ↦ U (p.2 / (M : ℝ) - (1 + p.1) / 2)) :=
          measurable_U.comp ((measurable_snd.div_const (M : ℝ)).sub
            ((measurable_const.add measurable_fst).div_const 2))
        have h3 : Measurable (fun p : ℝ × ℝ ↦ U ((T - p.2) / (M : ℝ) - (1 - p.1) / 2)) :=
          measurable_U.comp (((measurable_const.sub measurable_snd).div_const (M : ℝ)).sub
            ((measurable_const.sub measurable_fst).div_const 2))
        have h4 : Measurable (fun p : ℝ × ℝ ↦ U ((T - p.2) / (M : ℝ) - (1 + p.1) / 2)) :=
          measurable_U.comp (((measurable_const.sub measurable_snd).div_const (M : ℝ)).sub
            ((measurable_const.add measurable_fst).div_const 2))
        exact (((h1.sub h2).div_const 2).add ((h3.sub h4).div_const 2)).sub measurable_fst
      exact hm_w.mul hm_w
    have hm_int : Measurable
        (fun r : ℝ ↦ ∫ x in (0 : ℝ)..T, sidonW (M : ℝ) T r x * sidonW (M : ℝ) T r x) := by
      simp_rw [intervalIntegral.integral_of_le hT_nn]
      exact hm_joint.stronglyMeasurable.integral_prod_right'.measurable
    refine intervalIntegrable_of_measurable_bounded
      ((measurable_const.mul measurable_id).mul hm_int)
      (C := 4 * (T * (4 * U (R + 1) + 1) ^ 2)) fun r hr ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hr
    have hbx : |∫ x in (0 : ℝ)..T, sidonW (M : ℝ) T r x * sidonW (M : ℝ) T r x| ≤
        T * (4 * U (R + 1) + 1) ^ 2 := by
      calc |∫ x in (0 : ℝ)..T, sidonW (M : ℝ) T r x * sidonW (M : ℝ) T r x|
          ≤ ∫ x in (0 : ℝ)..T, |sidonW (M : ℝ) T r x * sidonW (M : ℝ) T r x| :=
            intervalIntegral.abs_integral_le_integral_abs hT_nn
        _ ≤ ∫ _x in (0 : ℝ)..T, (4 * U (R + 1) + 1) ^ 2 := by
            refine intervalIntegral.integral_mono_on hT_nn
              (intervalIntegrable_w_sq hM_pos).abs intervalIntegrable_const fun x hx ↦ ?_
            have hw := abs_sidonW_le (M := (M : ℝ)) (T := T) (r := r) hM_pos hx.1 hx.2
            have hu1 : U (T / (M : ℝ) - (1 - r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R]; linarith [hr.1, hr.2])
            have hu2 : U (T / (M : ℝ) - (1 + r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R]; linarith [hr.1, hr.2])
            have hu3 : U ((T - 0) / (M : ℝ) - (1 - r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R, sub_zero]; linarith [hr.1, hr.2])
            have hu4 : U ((T - 0) / (M : ℝ) - (1 + r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R, sub_zero]; linarith [hr.1, hr.2])
            have hr_abs : |r| ≤ 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
            have hw' : |sidonW (M : ℝ) T r x| ≤ 4 * U (R + 1) + 1 := by linarith
            rw [abs_mul]
            have hmul := mul_le_mul hw' hw' (abs_nonneg _) (by linarith [U_nonneg (R + 1)])
            linarith
        _ = T * (4 * U (R + 1) + 1) ^ 2 := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hr.1]
    exact mul_le_mul (by linarith [hr.2]) hbx (abs_nonneg _) (by norm_num)
  have hCS := innerNu_cauchy_schwarz hT_nn hww_x hwS_x hSS_x hww_r hwS_r hSS_r
  have h1 := innerNu_w_S hA hM_pos
  have h2 := innerNu_S_S_le hM hA hS
  have h3 := innerNu_w_w_le hN hM_pos hR
  have hSS_nn : 0 ≤ innerNu T (sidonS A (M : ℝ)) (sidonS A (M : ℝ)) := by
    unfold innerNu
    refine intervalIntegral.integral_nonneg (by norm_num) fun r hr ↦ ?_
    refine mul_nonneg (by linarith [hr.1]) ?_
    exact intervalIntegral.integral_nonneg hT_nn fun x _ ↦ mul_self_nonneg _
  have hRHS1_nn : 0 ≤ (N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + 205 * T * (2 : ℝ) ^ (-R) := by
    have h1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2' : 0 ≤ 205 * T * (2 : ℝ) ^ (-R) := by positivity
    linarith
  rw [h1] at hCS
  exact le_trans hCS (mul_le_mul h3 h2 hSS_nn hRHS1_nn)

end SidonUpperBound
