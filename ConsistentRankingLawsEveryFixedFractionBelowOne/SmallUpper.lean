/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.CheckFive
public import ConsistentRankingLawsEveryFixedFractionBelowOne.CheckSixZero
public import ConsistentRankingLawsEveryFixedFractionBelowOne.CheckSixRest
public import ConsistentRankingLawsEveryFixedFractionBelowOne.CheckSixLarge
public import ConsistentRankingLawsEveryFixedFractionBelowOne.CheckRankings
public import ConsistentRankingLawsEveryFixedFractionBelowOne.Pairs
public import Mathlib.Tactic.Positivity

/-!
# Upper bounds for at most six names

The minimum of a linear score over the matrices of pair probabilities of a consistent model is compared with its minimum
over rankings. This gives `G*(5, 3) ≤ 0`, `G*(6, 4) ≤ 0`, `G*(6, 3) ≤ 1/18` and `G*(6, 2) ≤ 1/3`.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-! ## Numberings of pairs -/

/-- The pairs of five names. -/
def indexFive : PairIndex 5 10 where
  list := pairsFive
  pr := ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
  length_eq := by decide
  getD_eq := by decide
  injective := by decide
  image_eq := by decide

/-- The pairs of six names. -/
def indexSix : PairIndex 6 15 where
  list := pairsSix
  pr := ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5),
    (4, 5)]
  length_eq := by decide
  getD_eq := by decide
  injective := by decide +kernel
  image_eq := by decide +kernel

/-! ## From scores to profits -/

/-- If every linear score has a ranking whose value is at most the value at `y` plus `δ₁` times the norm, and `y` is
within `δ₂` of the prices, then the guaranteed profit is at most `δ₁ + δ₂`. -/
theorem iInf_profit_le_of_value {n : ℕ} (M : Market n) (x : Portfolio n) (hx : x.size M = 1)
    (y : Fin n → Fin n → ℝ) (δ₁ δ₂ : ℝ)
    (h1 : ∀ c : Fin n → Fin n → ℝ, (∀ i, c i i = 0) → ∃ σ : Equiv.Perm (Fin n),
      value c (Ranking.ofPerm σ).indicator ≤ value c y + δ₁ * ∑ i, ∑ j, |c i j|)
    (h2 : ∀ e ∈ M.pairs, |y e.1 e.2 - M.price e.1 e.2| ≤ δ₂) : ⨅ R, x.profit M R ≤ δ₁ + δ₂ := by
  classical
  let c : Fin n → Fin n → ℝ := fun i j => if (i, j) ∈ M.pairs then x.position i j else 0
  have hsum : ∀ f : Fin n → Fin n → ℝ, ∑ i, ∑ j, (if (i, j) ∈ M.pairs then f i j else 0) = ∑ e ∈ M.pairs, f e.1 e.2 :=
    fun f => by
      rw [← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter]
  have hval : ∀ z : Fin n → Fin n → ℝ, value c z = ∑ e ∈ M.pairs, x.position e.1 e.2 * z e.1 e.2 := fun z => by
    rw [← hsum fun i j => x.position i j * z i j]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [c]; split <;> simp
  have hnorm : ∑ i, ∑ j, |c i j| = 1 := by
    rw [← hx, Portfolio.size, ← hsum fun i j => |x.position i j|]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [c]; split <;> simp
  obtain ⟨σ, hσ⟩ := h1 c fun i => by
    have : (i, i) ∉ M.pairs := fun h => lt_irrefl _ (mem_filter.1 h).2.1
    simp [c, this]
  refine (ciInf_le (Set.finite_range _).bddBelow (Ranking.ofPerm σ)).trans ?_
  have h3 : x.profit M (Ranking.ofPerm σ) = (value c (Ranking.ofPerm σ).indicator - value c y) +
      ∑ e ∈ M.pairs, x.position e.1 e.2 * (y e.1 e.2 - M.price e.1 e.2) := by
    rw [hval, hval, Portfolio.profit, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have h4 : ∑ e ∈ M.pairs, x.position e.1 e.2 * (y e.1 e.2 - M.price e.1 e.2) ≤ δ₂ := by
    calc _ ≤ ∑ e ∈ M.pairs, |x.position e.1 e.2| * δ₂ := Finset.sum_le_sum fun e he =>
          (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (h2 e he) (abs_nonneg _)))
      _ = δ₂ := by rw [← Finset.sum_mul, ← Portfolio.size, hx, one_mul]
  rw [hnorm, mul_one] at hσ
  rw [h3]; linarith

/-- The matrix of a list for the identity ranking gives all rankings by renaming. -/
theorem rename_identity {n : ℕ} {X : List (List ℤ)} (h : ∀ i j : Fin n, entry X i j = if i < j then 2 else 0)
    (σ : Equiv.Perm (Fin n)) : rename (ofTemplate n X) σ = (Ranking.ofPerm σ).indicator := by
  funext i j
  simp only [rename, ofTemplate, h]
  by_cases h1 : σ i < σ j
  · rw [Ranking.indicator_of_above (show (Ranking.ofPerm σ).above i j from h1), ite_eq_left h1]; norm_num
  · rw [Ranking.indicator_of_not_above (show ¬ (Ranking.ofPerm σ).above i j from h1), ite_eq_right h1]; norm_num

theorem identityFive_entry : ∀ i j : Fin 5, entry identityFive i j = if i < j then 2 else 0 := by decide

theorem identitySix_entry : ∀ i j : Fin 6, entry identitySix i j = if i < j then 2 else 0 := by decide

theorem pairProb_mem_triangleSet {n k : ℕ} {M : Market n} (N : ConsistentModel k M) (hk : 2 ≤ k) (hk3 : 3 ≤ k) :
    pairProb N hk ∈ triangleSet n :=
  ⟨fun i j hij => by rw [pairProb_swap N hk hij]; ring, fun i j _ => pairProb_nonneg N hk i j,
    fun i j l hij _ _ => pairProb_triangle N hk hk3 i j l hij⟩

theorem coords_template {n m : ℕ} (I : PairIndex n m) (X : List (List ℤ)) :
    I.coords (ofTemplate n X) = (1 / 2 : ℝ) • toVec m (turned I.list X (List.range n)) :=
  I.coords_rename X (p := List.range n) (σ := Equiv.refl _) fun i => by
    rw [List.getD_eq_getElem _ _ (by simp)]; simp

/-! ## The cones -/

/-- A certificate that passes the test gives the cone of directions at its template. -/
theorem cone_of_check {n m : ℕ} (I : PairIndex n m) (Xs : List (List (List ℤ))) (C : TemplateCert)
    (h : C.check n m I.list Xs = true) {y : Fin n → Fin n → ℝ} (hy : y ∈ triangleSet n) :
    ∃ V : Finset (Fin m → ℝ), InCone V (I.coords y - I.coords (ofTemplate n C.template)) ∧
      ∀ v ∈ V, ∃ (r : Fin Xs.length) (τ : Equiv.Perm (Fin n)), ∃ t : ℝ, 0 < t ∧
        v = t • (I.coords (rename (ofTemplate n (Xs.getD r [])) τ) - I.coords (ofTemplate n C.template)) := by
  simp only [TemplateCert.check, Bool.and_eq_true, List.all_eq_true] at h
  refine cone_of_run I Xs C h.1.1 h.2 _ fun a ha => ?_
  exact I.nonneg_of_isTightRow (by rw [turned, List.length_map, I.length_eq]) (h.1.2 a ha) hy (coords_template I _)

/-- **Five names, level three.** The triangle inequalities put every linear score above its value at a ranking. -/
theorem exists_ranking_five {y : Fin 5 → Fin 5 → ℝ} (hy : y ∈ triangleSet 5) (c : Fin 5 → Fin 5 → ℝ)
    (hc : ∀ i, c i i = 0) : ∃ σ : Equiv.Perm (Fin 5), value c (Ranking.ofPerm σ).indicator ≤ value c y := by
  obtain ⟨r, σ, h⟩ := indexFive.exists_template_le (ι := Fin [identityFive].length)
    (fun r => ofTemplate 5 ([identityFive].getD r [])) (by
      intro r i j hij
      obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      have := identityFive_entry i j
      have := identityFive_entry j i
      simp only [Fin.val_zero, List.getD_cons_zero, ofTemplate, *]
      rcases lt_or_gt_of_ne hij with h | h <;> simp [h, h.not_gt])
    (triangleSet 5) (fun y hy σ => rename_mem_triangleSet hy σ) (fun y hy => hy.1) (by
      intro r y hy
      obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      exact cone_of_check indexFive [identityFive] certFive certFive_check hy) c hc hy
  obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
  exact ⟨σ, by rw [← rename_identity identityFive_entry σ]; exact h⟩

/-- The matrices on six names that satisfy the triangle inequalities and, in every order of the names, the larger rows. -/
def largeSet : Set (Fin 6 → Fin 6 → ℝ) :=
  {y | y ∈ triangleSet 6 ∧ ∀ σ, ∀ a ∈ largeRows, 0 ≤ rowForm 15 a (indexSix.coords (rename y σ))}

/-- **Six names, all supporting inequalities.** They put every linear score above its value at a ranking. -/
theorem exists_ranking_six {y : Fin 6 → Fin 6 → ℝ} (hy : y ∈ largeSet) (c : Fin 6 → Fin 6 → ℝ)
    (hc : ∀ i, c i i = 0) : ∃ σ : Equiv.Perm (Fin 6), value c (Ranking.ofPerm σ).indicator ≤ value c y := by
  obtain ⟨r, σ, h⟩ := indexSix.exists_template_le (ι := Fin [identitySix].length)
    (fun r => ofTemplate 6 ([identitySix].getD r [])) (by
      intro r i j hij
      obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      have := identitySix_entry i j
      have := identitySix_entry j i
      simp only [Fin.val_zero, List.getD_cons_zero, ofTemplate, *]
      rcases lt_or_gt_of_ne hij with h | h <;> simp [h, h.not_gt])
    largeSet (fun y hy σ => ⟨rename_mem_triangleSet hy.1 σ, fun τ a ha => hy.2 (τ.trans σ) a ha⟩)
    (fun y hy => hy.1.1) (by
      intro r y hy
      obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      refine cone_of_run indexSix [identitySix] certSixLarge certSixLarge_base certSixLarge_leads _ fun a ha => ?_
      have h1 := List.all_eq_true.1 certSixLarge_rows a ha
      rw [Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · exact indexSix.nonneg_of_isTightRow (by decide) h1 hy.1 (coords_template indexSix identitySix)
      · have h2 : indexSix.coords (ofTemplate 6 identitySix) = 0 := by
          funext e
          have := identitySix_entry (indexSix.pr e).2 (indexSix.pr e).1
          rw [ite_eq_right (indexSix.lt e).not_gt] at this
          rw [PairIndex.coords, ofTemplate, this]; norm_num
        have h3 := hy.2 (Equiv.refl _) a (List.contains_iff_mem.1 h1)
        change 0 ≤ rowForm 15 a (indexSix.coords y - indexSix.coords (ofTemplate 6 identitySix))
        rw [h2, sub_zero]; exact h3) c hc hy
  obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
  exact ⟨σ, by rw [← rename_identity identitySix_entry σ]; exact h⟩

/-! ## Four templates on six names -/

theorem templatesSix_swap : ∀ r : Fin 4, ∀ i j : Fin 6, i ≠ j →
    entry (templatesSix.getD r []) i j + entry (templatesSix.getD r []) j i = 2 := by decide +kernel

theorem ofTemplate_swap (r : Fin 4) {i j : Fin 6} (hij : i ≠ j) :
    ofTemplate 6 (templatesSix.getD r []) i j + ofTemplate 6 (templatesSix.getD r []) j i = 1 := by
  have h := congrArg (Int.cast (R := ℝ)) (templatesSix_swap r i j hij)
  push_cast at h
  rw [ofTemplate, ofTemplate]; linarith

/-- Every linear score on the matrices with the triangle inequalities is at least its value at a renamed template. -/
theorem exists_template_six {y : Fin 6 → Fin 6 → ℝ} (hy : y ∈ triangleSet 6) (c : Fin 6 → Fin 6 → ℝ)
    (hc : ∀ i, c i i = 0) : ∃ (r : Fin 4) (σ : Equiv.Perm (Fin 6)),
      value c (rename (ofTemplate 6 (templatesSix.getD r [])) σ) ≤ value c y := by
  refine indexSix.exists_template_le (ι := Fin 4) (fun r => ofTemplate 6 (templatesSix.getD r []))
    (fun r i j hij => ofTemplate_swap r hij) (triangleSet 6) (fun y hy σ => rename_mem_triangleSet hy σ)
    (fun y hy => hy.1) (fun r y hy => ?_) c hc hy
  fin_cases r
  · exact cone_of_check indexSix templatesSix certSixZero certSixZero_check hy
  · exact cone_of_check indexSix templatesSix certSixOne certSixOne_check hy
  · exact cone_of_check indexSix templatesSix certSixTwo certSixTwo_check hy
  · exact cone_of_check indexSix templatesSix certSixThree certSixThree_check hy

theorem sum_map_sum_mul {α : Type} {ι : Type} [Fintype ι] (L : List α) (w : α → ℝ) (g : ι → ℝ) (F : α → ι → ℝ) :
    (L.map fun q => w q * ∑ e, g e * F q e).sum = ∑ e, g e * (L.map fun q => w q * F q e).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring

theorem le_sum_map {α : Type} (L : List α) (w : α → ℕ) (f : α → ℝ) (B : ℝ) (h : ∀ q ∈ L, B ≤ f q) :
    (L.map fun q => (w q : ℝ)).sum * B ≤ (L.map fun q => (w q : ℝ) * f q).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)) (Nat.cast_nonneg _))
      (ih fun q hq => h q (by simp [hq]))

/-- A mixture of rankings within `1/18` of a template bounds the minimum over rankings. -/
theorem exists_ranking_near {X : List (List ℤ)} {L : List (List ℕ × ℕ)}
    (h : mixtureCheck 6 pairsSix identitySix X L = true) (hX : ∀ i j : Fin 6, i ≠ j →
      ofTemplate 6 X i j + ofTemplate 6 X j i = 1) (c : Fin 6 → Fin 6 → ℝ) (hc : ∀ i, c i i = 0) :
    ∃ σ : Equiv.Perm (Fin 6), value c (Ranking.ofPerm σ).indicator ≤
      value c (ofTemplate 6 X) + 1 / 18 * ∑ i, ∑ j, |c i j| := by
  classical
  simp only [mixtureCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨hperm, hpos⟩, herr⟩ := h
  obtain ⟨σ, -, hmin⟩ := Finset.exists_min_image (univ : Finset (Equiv.Perm (Fin 6)))
    (fun σ => value c (Ranking.ofPerm σ).indicator) univ_nonempty
  refine ⟨σ, ?_⟩
  let g : Fin 15 → ℝ := fun e => c (indexSix.pr e).2 (indexSix.pr e).1 - c (indexSix.pr e).1 (indexSix.pr e).2
  let K : ℝ := ∑ e, c (indexSix.pr e).1 (indexSix.pr e).2
  let F : List ℕ × ℕ → Fin 15 → ℝ := fun q e => ((turned pairsSix identitySix q.1).getD e 0 : ℝ) / 2
  let G : Fin 15 → ℝ := fun e => ((turned pairsSix X (List.range 6)).getD e 0 : ℝ) / 2
  let s : ℝ := (L.map fun q => (q.2 : ℝ)).sum
  have hs : ((L.map fun q => (q.2 : ℤ)).sum : ℝ) = s := by push_cast [s, List.map_map]; rfl
  have hs0 : 0 < s := by rw [← hs]; exact_mod_cast hpos
  have hvX : value c (ofTemplate 6 X) = K + ∑ e, g e * G e := by
    rw [indexSix.value_eq c _ hc hX, coords_template]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Pi.smul_apply, toVec, smul_eq_mul, g, G, indexSix]
    ring
  have hle : ∀ q ∈ L, value c (Ranking.ofPerm σ).indicator ≤ K + ∑ e, g e * F q e := fun q hq => by
    obtain ⟨τ, hτ⟩ := exists_perm_of_isPermList (hperm q hq)
    refine (hmin τ (mem_univ _)).trans (le_of_eq ?_)
    rw [indexSix.value_eq c _ hc fun i j hij => by rw [Ranking.indicator_swap _ hij]; ring,
      ← rename_identity identitySix_entry τ, indexSix.coords_rename _ hτ]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Pi.smul_apply, toVec, smul_eq_mul, g, F, indexSix]
    ring
  have h1 := le_sum_map L (fun q => q.2) _ _ hle
  have h2 : (L.map fun q => (q.2 : ℝ) * (K + ∑ e, g e * F q e)).sum =
      s * K + ∑ e, g e * (L.map fun q => (q.2 : ℝ) * F q e).sum := by
    simp only [mul_add, List.sum_map_add, sum_map_sum_mul, List.sum_map_mul_right]
    rfl
  have h3 : ∀ e : Fin 15, |(L.map fun q => (q.2 : ℝ) * F q e).sum - s * G e| ≤ s / 18 := fun e => by
    have h4 := herr e.1 (by rw [show pairsSix.length = 15 by decide]; exact e.2)
    have h5 : ((L.map fun q => (q.2 : ℤ) * (turned pairsSix identitySix q.1).getD e.1 0).sum : ℝ) =
        2 * (L.map fun q => (q.2 : ℝ) * F q e).sum := by
      rw [← List.sum_map_mul_left]
      push_cast [List.map_map]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp_apply, F]; push_cast; ring
    have h6 := (Int.cast_le (R := ℝ)).2 h4
    push_cast at h6
    push_cast at h5 hs
    rw [h5, hs] at h6
    have h7 : |(2 : ℝ) * (L.map fun q => (q.2 : ℝ) * F q e).sum - s * ((turned pairsSix X (List.range 6)).getD e.1 0 : ℝ)|
        = 2 * |(L.map fun q => (q.2 : ℝ) * F q e).sum - s * G e| := by
      rw [← abs_two (α := ℝ), ← abs_mul, abs_two]
      congr 1
      simp only [G]; ring
    rw [h7] at h6
    linarith
  have h8 : ∑ e, |g e| ≤ ∑ i, ∑ j, |c i j| := by
    rw [sum_sum_eq_sum_lt (fun i j => |c i j|) fun i => by rw [hc, abs_zero], indexSix.sum_eq]
    exact Finset.sum_le_sum fun e _ => (abs_sub _ _).trans (add_comm _ _).le
  have h9 : ∑ e, g e * (L.map fun q => (q.2 : ℝ) * F q e).sum ≤ s * (∑ e, g e * G e) + s / 18 * ∑ e, |g e| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have h10 := (le_abs_self _).trans ((abs_mul (g e) _).le.trans (mul_le_mul_of_nonneg_left (h3 e) (abs_nonneg (g e))))
    linarith
  rw [h2] at h1
  rw [hvX]
  have h11 : s * value c (Ranking.ofPerm σ).indicator ≤ s * (K + ∑ e, g e * G e + 1 / 18 * ∑ i, ∑ j, |c i j|) := by
    have := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ s / 18)
    linarith
  exact le_of_mul_le_mul_left h11 hs0

/-- **Six names, level three.** -/
theorem exists_ranking_six_near {y : Fin 6 → Fin 6 → ℝ} (hy : y ∈ triangleSet 6) (c : Fin 6 → Fin 6 → ℝ)
    (hc : ∀ i, c i i = 0) : ∃ σ : Equiv.Perm (Fin 6), value c (Ranking.ofPerm σ).indicator ≤
      value c y + 1 / 18 * ∑ i, ∑ j, |c i j| := by
  obtain ⟨r, σ, h⟩ := exists_template_six hy c hc
  obtain ⟨τ, hτ⟩ := exists_ranking_near (List.all_eq_true.1 mixturesSix_check r (List.mem_range.2 r.2))
    (fun i j hij => ofTemplate_swap r hij) (rename c σ.symm) fun i => hc _
  refine ⟨σ.trans τ, ?_⟩
  have h1 : value c (Ranking.ofPerm (σ.trans τ)).indicator = value (rename c σ.symm) (Ranking.ofPerm τ).indicator := by
    rw [← value_rename (rename c σ.symm) _ σ]
    congr 1
    · funext i j; simp [rename]
  have h2 : value c (rename (ofTemplate 6 (templatesSix.getD r [])) σ) =
      value (rename c σ.symm) (ofTemplate 6 (templatesSix.getD r [])) := by
    rw [← value_rename (rename c σ.symm) _ σ]
    congr 1
    funext i j; simp [rename]
  have h3 : ∑ i, ∑ j, |rename c σ.symm i j| = ∑ i, ∑ j, |c i j| := by
    unfold rename
    rw [Equiv.sum_comp σ.symm fun i => ∑ j, |c i (σ.symm j)|]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ.symm fun j => |c i j|
  rw [h3] at hτ
  rw [h1]; rw [h2] at h
  linarith

end ConsistentRankingLawsEveryFixedFractionBelowOne
