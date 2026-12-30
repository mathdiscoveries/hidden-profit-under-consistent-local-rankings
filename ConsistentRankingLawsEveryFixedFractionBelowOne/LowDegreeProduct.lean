/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.SignedLaw

/-!
# A product of characters is close to a function of low degree

The factors that are far from one are few and are kept. The product of the other factors is expanded, and the terms with
many factors are dropped.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

section

variable {q Θ : ℕ} [NeZero q] [NeZero Θ] {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- **Truncation.** Each `h i` depends on at most six variables and has modulus one, and all `h i` outside `E` are within
`δ` of one. -/
theorem exists_lowDeg_near_prod (h : ι → (V → ZMod q) → ℂ) (dep : ι → Finset V) (hdep : ∀ i, (dep i).card ≤ 6)
    (hh : ∀ i x y, (∀ v ∈ dep i, x v = y v) → h i x = h i y) (h1 : ∀ i x, ‖h i x‖ = 1) (E : Finset ι) {g₀ m r : ℕ}
    (hE : E.card ≤ g₀) (hr : 6 * (g₀ + m) ≤ r) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ i ∉ E, ∀ x, ‖h i x - 1‖ ≤ δ) :
    ∃ H : (V → ZMod q) → ℂ, LowDeg r H ∧ ∀ x, ‖∏ i, h i x - H x‖ ≤ 2 ^ Fintype.card ι * δ ^ (m + 1) := by
  classical
  let term : Finset ι → (V → ZMod q) → ℂ := fun A x => (∏ i ∈ E, h i x) * ∏ i ∈ A, (h i x - 1)
  have hprod : ∀ x, ∏ i, h i x = ∑ A ∈ Eᶜ.powerset, term A x := fun x => by
    rw [← Finset.prod_mul_prod_compl E]
    simp only [term, ← Finset.mul_sum]
    congr 1
    rw [← Finset.prod_one_add]
    exact Finset.prod_congr rfl fun i _ => by ring
  refine ⟨fun x => ∑ A ∈ Eᶜ.powerset.filter (fun A => A.card ≤ m), term A x, LowDeg.sum r _ _ fun A hA => ?_,
    fun x => ?_⟩
  · have hAm := (mem_filter.1 hA).2
    refine LowDeg.of_dep r ((E ∪ A).biUnion dep) ?_ fun x y hxy => ?_
    · refine (card_biUnion_le_card_mul _ _ 6 fun i _ => hdep i).trans ?_
      have := card_union_le E A
      calc (E ∪ A).card * 6 ≤ (g₀ + m) * 6 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ r := by omega
    · have h2 : ∀ i ∈ E ∪ A, h i x = h i y := fun i hi =>
        hh i x y fun v hv => hxy v (mem_biUnion.2 ⟨i, hi, hv⟩)
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => h2 i (mem_union_left _ hi))
        (Finset.prod_congr rfl fun i hi => by rw [h2 i (mem_union_right _ hi)])
  · dsimp only
    rw [hprod, ← Finset.sum_filter_add_sum_filter_not Eᶜ.powerset fun A => A.card ≤ m, add_sub_cancel_left]
    have h2 : ∀ A ∈ Eᶜ.powerset.filter (fun A => ¬ A.card ≤ m), ‖term A x‖ ≤ δ ^ (m + 1) := fun A hA => by
      obtain ⟨hA1, hA2⟩ := mem_filter.1 hA
      simp only [term]
      rw [norm_mul, norm_prod, norm_prod, Finset.prod_congr rfl fun i _ => h1 i x, Finset.prod_const_one, one_mul]
      calc _ ≤ ∏ _i ∈ A, δ := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi =>
            hδ i (mem_compl.1 (mem_powerset.1 hA1 hi)) x
        _ ≤ _ := by rw [Finset.prod_const]; exact pow_le_pow_of_le_one hδ0 hδ1 (by omega)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h3 : (Eᶜ.powerset.filter (fun A => ¬ A.card ≤ m)).card ≤ 2 ^ Fintype.card ι := by
      refine (card_le_univ _).trans (le_of_eq ?_); rw [Fintype.card_finset]
    exact_mod_cast h3

end

end ConsistentRankingLawsEveryFixedFractionBelowOne
