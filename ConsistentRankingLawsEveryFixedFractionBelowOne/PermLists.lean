/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Templates
public import Mathlib.Data.List.FinRange

/-!
# A list of all permutations

A program that lists the permutations of a list of numbers, for tests over all rankings of six names, and an integer test
of a linear score over all of them.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-- All ordered selections of `f` entries of a list without replacement. If the list has no duplicates, the entries of each
selection are distinct. -/
def permLists : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | f + 1, l => l.flatMap fun a => (permLists f (l.erase a)).map (a :: ·)

theorem mem_permLists : ∀ (p l : List ℕ), p.Nodup → (∀ a ∈ p, a ∈ l) → p ∈ permLists p.length l
  | [], _, _, _ => by simp [permLists]
  | a :: p, l, hp, hl => by
    rw [List.length_cons, permLists, List.mem_flatMap]
    refine ⟨a, hl a (by simp), List.mem_map.2 ⟨p, mem_permLists p _ (List.nodup_cons.1 hp).2 fun b hb => ?_, rfl⟩⟩
    refine (List.mem_erase_of_ne fun h => (List.nodup_cons.1 hp).1 (by rwa [← h])).2 (hl b (by simp [hb]))

/-- The positions of a ranking as a list. -/
def permList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (σ i).1

theorem permList_getD {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : (permList σ).getD i 0 = (σ i).1 := by
  rw [permList, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem permList_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) : permList σ ∈ permLists n (List.range n) := by
  have h := mem_permLists (permList σ) (List.range n)
    (List.nodup_ofFn.2 fun i j h => σ.injective (Fin.ext h)) fun a ha => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha
      exact List.mem_range.2 (σ i).2
  rwa [show (permList σ).length = n by simp [permList]] at h

/-- The integer score of a ranking that is given by a list of positions. -/
def listScore (n : ℕ) (κ : ℕ → ℕ → ℤ) (p : List ℕ) : ℤ :=
  ((List.finRange n).map fun i : Fin n => ((List.finRange n).map fun j : Fin n =>
    if p.getD i 0 < p.getD j 0 then κ i j else 0).sum).sum

theorem listScore_eq {n : ℕ} (κ : ℕ → ℕ → ℤ) (σ : Equiv.Perm (Fin n)) {p : List ℕ} (h : ∀ i, (σ i).1 = p.getD i 0) :
    score 0 (fun i j : Fin n => (κ i j : ℝ)) (.ofPerm σ) = listScore n κ p := by
  simp only [score, zero_add, listScore, ← Fin.sum_univ_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h, ← h]
  by_cases h1 : σ i < σ j
  · rw [Ranking.indicator_of_above (show (Ranking.ofPerm σ).above i j from h1), mul_one,
      ite_eq_left (show (σ i).1 < (σ j).1 from h1)]
  · rw [Ranking.indicator_of_not_above (show ¬ (Ranking.ofPerm σ).above i j from h1), mul_zero,
      ite_eq_right (show ¬ (σ i).1 < (σ j).1 from h1), Int.cast_zero]

end ConsistentRankingLawsEveryFixedFractionBelowOne
