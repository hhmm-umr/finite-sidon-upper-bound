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

public import Mathlib.Order.Filter.AtTopBot.Basic
public import SidonUpperBound.Algebra
public import SidonUpperBound.Defs
public import SidonUpperBound.Kernel
public import SidonUpperBound.Renewal
public import SidonUpperBound.SidonL2

/-!
# Exact Closed-Form Upper Bound for Sidon Sets (Ben Green's Open Problem #31)

This barrel module exports the main finite-$N$ bound and the asymptotic resolutions
of Ben Green's Open Problem #31 (`Green31.green_31.variants.upper_eventually` and
`Green31.green_31.upper`):

- `sidon_upper_bound`: For every integer $N \ge 10^7$,
  $$F(N) \le \sqrt{N} + \frac{2\sqrt{2}}{3}\,N^{1/4} + \frac{4}{9}.$$
- `Green31.green_31_upper_eventually_exists`
- `Green31.green_31.variants.upper_eventually`
- `Green31.green_31.upper`
-/

@[expose] public section

open Filter

/-- **Theorem 1.** For every integer `N ≥ 10^7`, the largest Sidon subset of `{1, ..., N}`
satisfies `F(N) ≤ √N + (2√2 / 3) N^(1/4) + 4/9`. -/
theorem sidon_upper_bound (N : ℕ) (hN : 10 ^ 7 ≤ N) :
    Green31.F N ≤ Real.sqrt (N : ℝ) + (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (4⁻¹ : ℝ) + 4 / 9 := by
  unfold Green31.F Finset.maxSidonSubsetCard
  let S := (Finset.Icc 1 N).powerset.filter fun B : Finset ℕ ↦ IsSidon (B : Set ℕ)
  have hne : S.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro i₁ hi₁
    simp at hi₁
  obtain ⟨A, hA_mem, hA_eq⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  rw [show S.sup Finset.card = A.card from hA_eq]
  obtain ⟨hA_pow, hA_sidon⟩ := Finset.mem_filter.mp hA_mem
  have hA_sub : A ⊆ Finset.Icc 1 N := Finset.mem_powerset.mp hA_pow
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN
  set M : ℕ := Nat.floor (Real.sqrt 2 * (N : ℝ) ^ (3 / 4 : ℝ))
  obtain ⟨hM_14, _, _, _, _, hR4⟩ := SidonUpperBound.scale_bounds hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (10 ^ 7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hq3_pos : (0 : ℝ) < ((N : ℝ) ^ (4⁻¹ : ℝ)) ^ 3 :=
    pow_pos (Real.rpow_pos_of_pos hN_pos _) 3
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := by nlinarith only [hM_14, hq3_pos]
  have hM_pos : 0 < M := Nat.cast_pos.mp hM_pos_real
  have hET := SidonUpperBound.erdos_turan_bound hA_sub hA_sidon
  have hCS := SidonUpperBound.sidon_L2_inequality hN1 hM_pos hR4 hA_sub hA_sidon
  exact SidonUpperBound.algebraic_sidon_bound hN hET hCS

namespace Green31

/-- Resolution of `green_31.variants.upper_eventually` with explicit closed-form answer function. -/
theorem green_31.variants.upper_eventually :
    (∀ᶠ N in Filter.atTop, Green31.F N ≤ Green31.green_31.variants.upper_eventually.answer N) ∧
    ∃ c < (0.94349 : ℝ), ∃ C : ℝ, ∀ᶠ N in Filter.atTop,
      Green31.green_31.variants.upper_eventually.answer N - Real.sqrt (N : ℝ) ≤
        c * (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  refine ⟨Filter.eventually_atTop.mpr ⟨10 ^ 7, fun N hN ↦ sidon_upper_bound N hN⟩, ?_⟩
  refine ⟨2 * Real.sqrt 2 / 3, SidonUpperBound.two_sqrt_two_div_three_lt, 4 / 9, ?_⟩
  refine Filter.Eventually.of_forall fun N ↦ ?_
  simp only [green_31.variants.upper_eventually.answer]
  linarith

/-- Existential form of the improved eventual upper bound for Ben Green's Open Problem #31. -/
theorem green_31_upper_eventually_exists :
    ∃ a : ℕ → ℝ,
      (∀ᶠ N in Filter.atTop, Green31.F N ≤ a N) ∧
      ∃ c < (0.94349 : ℝ), ∃ C : ℝ, ∀ᶠ N in Filter.atTop,
        a N - Real.sqrt (N : ℝ) ≤ c * (N : ℝ) ^ (4⁻¹ : ℝ) + C :=
  ⟨Green31.green_31.variants.upper_eventually.answer, Green31.green_31.variants.upper_eventually⟩

/-- Resolution of `green_31.upper` (infinitely many `N`, directly implied by the eventual bound). -/
theorem green_31.upper :
    (∃ᶠ N in Filter.atTop, Green31.F N ≤ Green31.green_31.upper.answer N) ∧
    ∃ c < (0.94349 : ℝ), ∃ C : ℝ, ∀ᶠ N in Filter.atTop,
      Green31.green_31.upper.answer N - Real.sqrt (N : ℝ) ≤ c * (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  refine ⟨(Filter.eventually_atTop.mpr ⟨10 ^ 7, fun N hN ↦ sidon_upper_bound N hN⟩).frequently, ?_⟩
  refine ⟨2 * Real.sqrt 2 / 3, SidonUpperBound.two_sqrt_two_div_three_lt, 4 / 9, ?_⟩
  refine Filter.Eventually.of_forall fun N ↦ ?_
  simp only [green_31.upper.answer]
  linarith

end Green31
