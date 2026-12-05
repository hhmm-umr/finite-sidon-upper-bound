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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Palomar Challenge: Exact Closed-Form Upper Bound for Finite Sidon Sets (Ben Green's Problem #31)

Reproduces verbatim the upstream definitions `IsSidon`, `Finset.maxSidonSubsetCard`, and
`Green31.F` from `google-deepmind/formal-conjectures`, together with the closed-form answer
functions and the four target theorem statements:

- `sidon_upper_bound`
- `Green31.green_31.variants.upper_eventually`
- `Green31.green_31_upper_eventually_exists`
- `Green31.green_31.upper`
-/

@[expose] public section

open Filter

variable {α : Type*} [AddCommMonoid α]

/-- A Sidon set is a set such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon (A : Set α) : Prop := ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Finset

instance (A : Finset α) [DecidableEq α] : Decidable (IsSidon (A : Set α)) := by
  refine decidable_of_iff (∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)) ?_
  rfl

/-- The maximum size of a Sidon set in the supplied `Finset`. -/
def maxSidonSubsetCard (A : Finset α) [DecidableEq α] : ℕ :=
  (A.powerset.filter fun B : Finset α ↦ IsSidon (B : Set α)).sup Finset.card

end Finset

namespace Green31

/-- Let $F(N)$ be the largest Sidon subset of $[N]$. -/
noncomputable def F (N : ℕ) : ℝ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

/-- Closed-form upper bound achieving leading constant $2\sqrt{2}/3$ for `green_31.upper`. -/
noncomputable def green_31.upper.answer : ℕ → ℝ :=
  fun N ↦ Real.sqrt (N : ℝ) + (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (4⁻¹ : ℝ) + 4 / 9

/-- Closed-form upper bound achieving leading constant $2\sqrt{2}/3$ for
`green_31.variants.upper_eventually`. -/
noncomputable def green_31.variants.upper_eventually.answer : ℕ → ℝ :=
  fun N ↦ Real.sqrt (N : ℝ) + (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (4⁻¹ : ℝ) + 4 / 9

end Green31

/-- **Theorem 1.** For every integer `N ≥ 10^7`, the largest Sidon subset of `{1, ..., N}`
satisfies `F(N) ≤ √N + (2√2 / 3) N^(1/4) + 4/9`. -/
theorem sidon_upper_bound (N : ℕ) (hN : 10 ^ 7 ≤ N) :
    Green31.F N ≤ Real.sqrt (N : ℝ) + (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (4⁻¹ : ℝ) + 4 / 9 := by
  sorry

namespace Green31

/-- Resolution of `green_31.variants.upper_eventually` with explicit closed-form answer function. -/
theorem green_31.variants.upper_eventually :
    (∀ᶠ N in Filter.atTop, Green31.F N ≤ Green31.green_31.variants.upper_eventually.answer N) ∧
    ∃ c < (0.94349 : ℝ), ∃ C : ℝ, ∀ᶠ N in Filter.atTop,
      Green31.green_31.variants.upper_eventually.answer N - Real.sqrt (N : ℝ) ≤
        c * (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  sorry

/-- Existential form of the improved eventual upper bound for Ben Green's Open Problem #31. -/
theorem green_31_upper_eventually_exists :
    ∃ a : ℕ → ℝ,
      (∀ᶠ N in Filter.atTop, Green31.F N ≤ a N) ∧
      ∃ c < (0.94349 : ℝ), ∃ C : ℝ, ∀ᶠ N in Filter.atTop,
        a N - Real.sqrt (N : ℝ) ≤ c * (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  sorry

/-- Resolution of `green_31.upper` (infinitely many `N`, directly implied by the eventual bound). -/
theorem green_31.upper :
    (∃ᶠ N in Filter.atTop, Green31.F N ≤ Green31.green_31.upper.answer N) ∧
    ∃ c < (0.94349 : ℝ), ∃ C : ℝ, ∀ᶠ N in Filter.atTop,
      Green31.green_31.upper.answer N - Real.sqrt (N : ℝ) ≤ c * (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  sorry

end Green31
