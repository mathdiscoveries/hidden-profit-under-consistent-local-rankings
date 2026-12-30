/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Pairs

/-!
# Directed cycles

A directed cycle on `n ≥ 4` names with common forward price `1 - η` has a consistent model at level `n - 1` exactly
if `1/n ≤ η ≤ 1 - 1/n`. For `1/n ≤ η ≤ 1 - 1/n` one law on all rankings suffices, and the bounds are necessary
already at level three.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-- The triangle inequality along the path `0, 1, …, m`. -/
theorem pairProb_path {n k : ℕ} {M : Market (n + 1)} (N : ConsistentModel k M) (hk : 3 ≤ k) (c : ℝ)
    (h : ∀ i : Fin n, pairProb N ((Nat.le_succ 2).trans hk) i.castSucc i.succ ≤ c) :
    ∀ m : ℕ, (hm : m < n + 1) → 1 ≤ m → pairProb N ((Nat.le_succ 2).trans hk) 0 ⟨m, hm⟩ ≤ m * c := by
  intro m
  induction m with
  | zero => intro _ h0; omega
  | succ m ih =>
    intro hm _
    have h1 := h ⟨m, by omega⟩
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simpa using h1
    · have h2 := ih (by omega) h0
      have h3 := pairProb_triangle N ((Nat.le_succ 2).trans hk) hk 0 ⟨m, by omega⟩ ⟨m + 1, hm⟩
        (fun h => by have := congrArg Fin.val h; simp at this; omega)
      push_cast
      calc _ ≤ _ := h3
        _ ≤ m * c + c := add_le_add h2 h1
        _ = _ := by ring

theorem pairProb_path' {n k : ℕ} {M : Market (n + 1)} (N : ConsistentModel k M) (hk : 3 ≤ k) (c : ℝ)
    (h : ∀ i : Fin n, pairProb N ((Nat.le_succ 2).trans hk) i.succ i.castSucc ≤ c) :
    ∀ m : ℕ, (hm : m < n + 1) → 1 ≤ m → pairProb N ((Nat.le_succ 2).trans hk) ⟨m, hm⟩ 0 ≤ m * c := by
  intro m
  induction m with
  | zero => intro _ h0; omega
  | succ m ih =>
    intro hm _
    have h1 := h ⟨m, by omega⟩
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simpa using h1
    · have h2 := ih (by omega) h0
      have h3 := pairProb_triangle N ((Nat.le_succ 2).trans hk) hk ⟨m + 1, hm⟩ ⟨m, by omega⟩ 0
        (fun h => by have := congrArg Fin.val h; simp at this)
      push_cast
      calc _ ≤ _ := h3
        _ ≤ c + m * c := add_le_add h1 h2
        _ = _ := by ring

/-- The bounds on `η` hold at every level from three on. -/
theorem directedCycle_necessary {n k : ℕ} (hn : 3 ≤ n) (hk : 3 ≤ k) (η : ℝ) (M : Market n)
    (hM : M.IsDirectedCycle η) (N : ConsistentModel k M) : 1 / (n : ℝ) ≤ η ∧ η ≤ 1 - 1 / (n : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk2 : 2 ≤ k := (Nat.le_succ 2).trans hk
  have hq : ∀ i, s(i, finRotate (n + 1) i) ∈ M.quoted := fun i => by
    rw [hM.1]; exact mem_image_of_mem _ (mem_univ i)
  have hf : ∀ i, pairProb N hk2 i (finRotate (n + 1) i) = 1 - η := fun i => by
    rw [pairProb_quoted N hk2 (hq i), hM.2]
  have hne : ∀ i, i ≠ finRotate (n + 1) i := fun i h => M.distinct _ (hq i) (by simpa using h)
  have hb : ∀ i, pairProb N hk2 (finRotate (n + 1) i) i = η := fun i => by
    rw [pairProb_swap N hk2 (hne i), hf]; ring
  have hsucc : ∀ i : Fin n, finRotate (n + 1) i.castSucc = i.succ := fun i => by
    rw [finRotate_apply, Fin.coeSucc_eq_succ]
  have hlast : finRotate (n + 1) (Fin.last n) = 0 := finRotate_last
  have h1 := pairProb_path N hk (1 - η) (fun i => by rw [← hsucc, hf]) n (by omega) (by omega)
  have h2 := pairProb_path' N hk η (fun i => by rw [← hsucc, hb]) n (by omega) (by omega)
  have h3 : pairProb N hk2 0 (Fin.last n) = η := by rw [← hlast, hb]
  have h4 : pairProb N hk2 (Fin.last n) 0 = 1 - η := by rw [← hlast, hf]
  change pairProb N hk2 0 (Fin.last n) ≤ _ at h1
  change pairProb N hk2 (Fin.last n) 0 ≤ _ at h2
  rw [h3] at h1
  rw [h4] at h2
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  push_cast
  constructor
  · rw [div_le_iff₀ hpos]; nlinarith
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hpos]; nlinarith

/-- The cyclic rotations of the natural order and of its reverse. -/
def cyclePerm {n : ℕ} (a : Fin (n + 1) × Bool) : Equiv.Perm (Fin (n + 1)) :=
  if a.2 then Equiv.subRight a.1 else (Equiv.subRight a.1).trans Fin.revPerm

/-- A rotation is drawn uniformly. The weight of the forward ones is `t`. -/
def cycleWeight (n : ℕ) (t : ℝ) (a : Fin (n + 1) × Bool) : ℝ := (if a.2 then t else 1 - t) / ((n : ℝ) + 1)

theorem sum_forward (n : ℕ) (i : Fin (n + 1)) :
    ∑ s : Fin (n + 1), (if i - s < i + 1 - s then (1 : ℝ) else 0) = n := by
  have h : ∀ s : Fin (n + 1), (if i - s < i + 1 - s then (1 : ℝ) else 0) =
      (fun t : Fin (n + 1) => if t < t + 1 then (1 : ℝ) else 0) (Equiv.subLeft i s) := fun s => by
    rw [Equiv.subLeft_apply, add_sub_right_comm]
  rw [Finset.sum_congr rfl fun s _ => h s, Equiv.sum_comp (Equiv.subLeft i) fun t : Fin (n + 1) => if t < t + 1 then (1 : ℝ) else 0,
    Fin.sum_univ_castSucc]
  simp

theorem cyclePerm_forward {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) (t : ℝ) :
    ∑ a, cycleWeight n t a * (Ranking.ofPerm (cyclePerm a)).indicator i (i + 1) =
      (t * n + (1 - t)) / ((n : ℝ) + 1) := by
  classical
  have hne : ∀ s : Fin (n + 1), i - s ≠ i + 1 - s := fun s h => by
    have h1 : (1 : Fin (n + 1)) = 0 := by simpa using (sub_left_inj.1 h).symm
    have := congrArg Fin.val h1
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    exact one_ne_zero this
  have h1 : ∀ s : Fin (n + 1), (Ranking.ofPerm (cyclePerm (s, true))).indicator i (i + 1) =
      if i - s < i + 1 - s then 1 else 0 := fun s => by
    by_cases h : i - s < i + 1 - s
    · rw [ite_eq_left h, Ranking.indicator_of_above h]
    · rw [ite_eq_right h, Ranking.indicator_of_not_above h]
  have h2 : ∀ s : Fin (n + 1), (Ranking.ofPerm (cyclePerm (s, false))).indicator i (i + 1) =
      1 - if i - s < i + 1 - s then 1 else 0 := fun s => by
    have h3 : (Ranking.ofPerm (cyclePerm (s, false))).above i (i + 1) ↔ i + 1 - s < i - s :=
      Fin.rev_lt_rev (i := i - s) (j := i + 1 - s)
    rcases lt_or_gt_of_ne (hne s) with h | h
    · rw [Ranking.indicator_of_not_above fun h4 => (h3.1 h4).not_gt h, ite_eq_left h, sub_self]
    · rw [Ranking.indicator_of_above (h3.2 h), ite_eq_right h.not_gt, sub_zero]
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  simp only [h1, h2, cycleWeight, ite_true, Bool.false_eq_true, ite_false]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_forward]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- One law on all rankings with the right prices on the cycle. -/
theorem directedCycle_sufficient {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (η : ℝ) (M : Market n) (hM : M.IsDirectedCycle η)
    (h0 : 1 / (n : ℝ) ≤ η) (h1 : η ≤ 1 - 1 / (n : ℝ)) : Nonempty (ConsistentModel k M) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  push_cast at h0 h1
  rw [div_le_iff₀ hpos] at h0
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hpos] at h1
  let t : ℝ := ((1 - η) * (n + 1) - 1) / (n - 1)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hn1.le
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hn1).2 (by linarith)
    linarith
  have hw0 : ∀ a, 0 ≤ cycleWeight n t a := fun a => div_nonneg (by split <;> assumption) hpos.le
  have hw1 : ∑ a, cycleWeight n t a = 1 := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
    simp only [cycleWeight, ite_true, Bool.false_eq_true, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  let μ := (lawOfWeights (cycleWeight n t) hw0 hw1).map fun a => Ranking.ofPerm (cyclePerm a)
  have key : ∀ i, (μ.toOuterMeasure {R | R.above i (finRotate (n + 1) i)}).toReal =
      M.price i (finRotate (n + 1) i) := fun i => by
    rw [prob_map_above, hM.2 i, finRotate_apply]
    simp only [lawOfWeights_toReal]
    rw [cyclePerm_forward (by omega) i t, div_eq_iff hpos.ne']
    have h2 : t * (n - 1) = (1 - η) * (n + 1) - 1 := div_mul_cancel₀ _ hn1.ne'
    linarith
  refine ⟨.ofLaw k M μ fun i j hij => ?_⟩
  have hij' := hij
  rw [hM.1] at hij'
  obtain ⟨a, -, ha⟩ := mem_image.1 hij'
  rcases Sym2.eq_iff.1 ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key a
  · have h3 : s(a, finRotate (n + 1) a) ∈ M.quoted := by rwa [Sym2.eq_swap]
    have hne : a ≠ finRotate (n + 1) a := fun h => M.distinct _ h3 (by simpa using h)
    have h4 := key a
    rw [prob_above] at h4 ⊢
    simp only [Ranking.indicator_swap _ hne, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal_law, h4]
    exact (M.price_swap _ _ h3).symm

set_option linter.unusedVariables false in
/-- **The directed cycle on at least four names.** Let `n ≥ 4` and `0 < η < 1`. A market that is a directed `n`-cycle
with common forward price `1 - η` has an `(n - 1)`-consistent model if and only if `1/n ≤ η ≤ 1 - 1/n`. -/
theorem directed_cycle_iff (n : ℕ) (hn : 4 ≤ n) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (M : Market n)
    (hM : M.IsDirectedCycle η) :
    Nonempty (ConsistentModel (n - 1) M) ↔ 1 / (n : ℝ) ≤ η ∧ η ≤ 1 - 1 / (n : ℝ) :=
  ⟨fun ⟨N⟩ => directedCycle_necessary (by omega) (by omega) η M hM N,
    fun h => directedCycle_sufficient (by omega) _ η M hM h.1 h.2⟩

set_option linter.unusedVariables false in
/-- **The directed cycle on three names.** For every `η` with `0 < η < 1`, a market that is a directed `3`-cycle with
common forward price `1 - η` has a `2`-consistent model. -/
theorem directed_triangle_admissible (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (M : Market 3)
    (hM : M.IsDirectedCycle η) :
    Nonempty (ConsistentModel 2 M) :=
  consistentModel_two M

end ConsistentRankingLawsEveryFixedFractionBelowOne
