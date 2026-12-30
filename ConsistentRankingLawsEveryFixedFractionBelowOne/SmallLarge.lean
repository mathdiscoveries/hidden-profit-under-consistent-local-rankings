/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.SmallUpper
public import ConsistentRankingLawsEveryFixedFractionBelowOne.CheckRankings
public import ConsistentRankingLawsEveryFixedFractionBelowOne.CheckRankingsRest

/-!
# The larger inequalities at levels four and two

At level four a law glued along three names realizes every pair in the support of a larger row. At level two the prices
are moved into the interval from `1/3` to `2/3`.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

theorem largeRows_nonneg {a : List ℤ} (ha : a ∈ largeRows) (σ : Equiv.Perm (Fin 6)) :
    0 ≤ rowForm 15 a (indexSix.coords (Ranking.ofPerm σ).indicator) := by
  have h : 0 ≤ dot a (turned pairsSix identitySix (permList σ)) := by
    rw [← List.take_append_drop 11 largeRows] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact of_decide_eq_true
        (List.all_eq_true.1 (List.all_eq_true.1 largeRows_nonneg_check_first _ (permList_mem σ)) a ha)
    · exact of_decide_eq_true
        (List.all_eq_true.1 (List.all_eq_true.1 largeRows_nonneg_check_rest _ (permList_mem σ)) a ha)
  rw [← rename_identity identitySix_entry σ, indexSix.coords_rename identitySix fun i => (permList_getD σ i).symm,
    map_smul, rowForm_toVec _ (by simp [turned, indexSix.length_eq]), smul_eq_mul]
  exact mul_nonneg (by norm_num) (by exact_mod_cast h)

/-- The glued law has the probability of the model on every pair that meets the core. -/
theorem gluedLaw_pairProb {n k : ℕ} [NeZero n] {M : Market n} (N : ConsistentModel k M) (hk : 2 ≤ k)
    {A : Finset (Fin n)} (hA : A.card + 1 ≤ k) {i j : Fin n} (hij : i ≠ j) (h : i ∈ A ∨ j ∈ A) :
    ∑ R, (gluedLaw N hA R).toReal * R.indicator i j = pairProb N hk i j := by
  have core : ∀ i j, i ≠ j → i ∈ A → ∑ R, (gluedLaw N hA R).toReal * R.indicator i j = pairProb N hk i j :=
    fun i j hij hi => by
      rw [← prob_above, gluedLaw_above_arm N hA hi hij]
      exact (pairProb_eq N hk (insert j A) _ (mem_insert_of_mem hi) (mem_insert_self j A)).symm
  rcases h with h | h
  · exact core i j hij h
  · have h1 := core j i hij.symm h
    rw [pairProb_swap N hk hij] at h1
    simp only [Ranking.indicator_swap _ hij, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal_law] at h1
    linarith

/-- **Level four.** The pair probabilities satisfy the larger rows. -/
theorem pairProb_mem_largeSet {k : ℕ} {M : Market 6} (N : ConsistentModel k M) (hk : 2 ≤ k) (hk4 : 4 ≤ k) :
    pairProb N hk ∈ largeSet := by
  classical
  refine ⟨pairProb_mem_triangleSet N hk (by omega), fun σ a ha => ?_⟩
  have h := List.all_eq_true.1 largeRows_independent_check a ha
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨x, hx, y, hy, z, hz, ⟨hxy, hyz⟩, hzero⟩ := h
  let A : Finset (Fin 6) := (univ.filter fun i : Fin 6 => ¬ (i.1 = x ∨ i.1 = y ∨ i.1 = z)).image σ
  have hcard : (univ.filter fun i : Fin 6 => ¬ (i.1 = x ∨ i.1 = y ∨ i.1 = z)).card = 3 := by
    have h1 : (univ.filter fun i : Fin 6 => i.1 = x ∨ i.1 = y ∨ i.1 = z) = {⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} := by
      ext i; simp [Fin.ext_iff]
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 6)))
      fun i : Fin 6 => i.1 = x ∨ i.1 = y ∨ i.1 = z
    rw [h1, card_eq_three.2 ⟨_, _, _, by simp [hxy.ne], by simp [(hxy.trans hyz).ne], by simp [hyz.ne], rfl⟩,
      Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hA : A.card + 1 ≤ k := by
    rw [Finset.card_image_of_injective _ σ.injective, hcard]; exact hk4
  have h1 : rowForm 15 a (indexSix.coords (rename (pairProb N hk) σ)) =
      ∑ R, (gluedLaw N hA R).toReal * rowForm 15 a (indexSix.coords (rename R.indicator σ)) := by
    simp only [rowForm_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hne := σ.injective.ne (indexSix.lt e).ne'
    rcases hzero e.1 e.2 with h2 | h2
    · simp only [h2, Int.cast_zero, zero_mul, mul_zero, Finset.sum_const_zero]
    · rw [show indexSix.coords (rename (pairProb N hk) σ) e = pairProb N hk (σ (indexSix.pr e).2) (σ (indexSix.pr e).1)
        from rfl, ← gluedLaw_pairProb N hk hA hne, Finset.mul_sum]
      · exact Finset.sum_congr rfl fun R _ => by simp only [PairIndex.coords, rename]; ring
      · have h3 := indexSix.getD_eq e
        rw [show indexSix.list = pairsSix from rfl] at h3
        rw [h3] at h2
        rcases h2 with h2 | h2
        · exact Or.inr (mem_image_of_mem σ (mem_filter.2 ⟨mem_univ _, h2⟩))
        · exact Or.inl (mem_image_of_mem σ (mem_filter.2 ⟨mem_univ _, h2⟩))
  rw [h1]
  refine Finset.sum_nonneg fun R _ => mul_nonneg ENNReal.toReal_nonneg ?_
  obtain ⟨τ, rfl⟩ := (Ranking.ofPerm_bijective 6).2 R
  exact largeRows_nonneg ha (σ.trans τ)

/-- Move a number into the interval from `1/3` to `2/3`. -/
def clip (t : ℝ) : ℝ := max (1 / 3) (min (2 / 3) t)

theorem clip_bounds (t : ℝ) : 1 / 3 ≤ clip t ∧ clip t ≤ 2 / 3 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem abs_clip_sub {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : |clip t - t| ≤ 1 / 3 := by
  unfold clip
  rw [abs_le]
  rcases le_total (2 / 3) t with h | h
  · rw [min_eq_left h, max_eq_right (by norm_num)]; constructor <;> linarith
  · rw [min_eq_right h]
    rcases le_total (1 / 3) t with h' | h'
    · rw [max_eq_right h']; constructor <;> linarith
    · rw [max_eq_left h']; constructor <;> linarith

theorem clip_one_sub (t : ℝ) : clip t + clip (1 - t) = 1 := by
  unfold clip
  rcases le_total (2 / 3) t with h | h
  · rw [min_eq_left h, max_eq_right (by norm_num), min_eq_right (by linarith), max_eq_left (by linarith)]; norm_num
  · rw [min_eq_right h]
    rcases le_total (1 / 3) t with h' | h'
    · rw [max_eq_right h', min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_left h', min_eq_left (by linarith), max_eq_right (by norm_num)]; norm_num

/-- A matrix on six names with entries between `1/3` and `2/3`, and with `y i j + y j i = 1` for distinct names, satisfies all
supporting inequalities. -/
theorem clip_mem_largeSet {y : Fin 6 → Fin 6 → ℝ} (h1 : ∀ i j, i ≠ j → y i j + y j i = 1)
    (h2 : ∀ i j, 1 / 3 ≤ y i j ∧ y i j ≤ 2 / 3) : y ∈ largeSet := by
  refine ⟨⟨h1, fun i j _ => by linarith [(h2 i j).1], fun i j l _ _ _ => by
    linarith [(h2 i l).2, (h2 i j).1, (h2 j l).1]⟩, fun σ a ha => ?_⟩
  have h := List.all_eq_true.1 largeRows_clip_check a ha
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨hlen, hsum⟩ := h
  have h3 : (a.map fun x => if 0 ≤ x then x else 2 * x).sum =
      ∑ e : Fin 15, if 0 ≤ a.getD e 0 then a.getD e 0 else 2 * a.getD e 0 := by
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun i h4 h5 => ?_
    have h6 : i < a.length := by simpa using h4
    rw [List.getElem_map, List.getElem_ofFn]
    simp only [List.getD_eq_getElem _ _ h6]
  rw [h3] at hsum
  have h4 : (0 : ℝ) ≤ ∑ e : Fin 15, ((if 0 ≤ a.getD e 0 then a.getD e 0 else 2 * a.getD e 0 : ℤ) : ℝ) := by
    exact_mod_cast hsum
  have h5 : 1 / 3 * ∑ e : Fin 15, ((if 0 ≤ a.getD e 0 then a.getD e 0 else 2 * a.getD e 0 : ℤ) : ℝ) ≤
      rowForm 15 a (indexSix.coords (rename y σ)) := by
    rw [rowForm_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have h6 := h2 (σ (indexSix.pr e).2) (σ (indexSix.pr e).1)
    change _ ≤ _ * y (σ (indexSix.pr e).2) (σ (indexSix.pr e).1)
    split
    · rename_i h7
      have h8 : (0 : ℝ) ≤ (a.getD e 0 : ℤ) := by exact_mod_cast h7
      nlinarith [h6.1]
    · rename_i h7
      have h8 : ((a.getD e 0 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h7).le
      push_cast
      nlinarith [h6.2]
  linarith

/-! ## The four upper bounds -/

theorem GStar_five_three : GStar 5 3 ≤ 0 := by
  refine Real.sSup_le ?_ le_rfl
  rintro m ⟨M, ⟨N⟩, x, hx, rfl⟩
  have h := iInf_profit_le_of_value M x hx (pairProb N (by norm_num)) 0 0 (fun c hc => by
    obtain ⟨σ, hσ⟩ := exists_ranking_five (pairProb_mem_triangleSet N (by norm_num) le_rfl) c hc
    exact ⟨σ, by rw [zero_mul, add_zero]; exact hσ⟩) fun e he => by
      rw [pairProb_quoted N _ (mem_filter.1 he).2.2, sub_self, abs_zero]
  rwa [add_zero] at h

theorem GStar_six_four : GStar 6 4 ≤ 0 := by
  refine Real.sSup_le ?_ le_rfl
  rintro m ⟨M, ⟨N⟩, x, hx, rfl⟩
  have h := iInf_profit_le_of_value M x hx (pairProb N (by norm_num)) 0 0 (fun c hc => by
    obtain ⟨σ, hσ⟩ := exists_ranking_six (pairProb_mem_largeSet N (by norm_num) le_rfl) c hc
    exact ⟨σ, by rw [zero_mul, add_zero]; exact hσ⟩) fun e he => by
      rw [pairProb_quoted N _ (mem_filter.1 he).2.2, sub_self, abs_zero]
  rwa [add_zero] at h

theorem GStar_six_three_le : GStar 6 3 ≤ 1 / 18 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro m ⟨M, ⟨N⟩, x, hx, rfl⟩
  have h := iInf_profit_le_of_value M x hx (pairProb N (by norm_num)) (1 / 18) 0
    (exists_ranking_six_near (pairProb_mem_triangleSet N (by norm_num) le_rfl)) fun e he => by
      rw [pairProb_quoted N _ (mem_filter.1 he).2.2, sub_self, abs_zero]
  rwa [add_zero] at h

theorem GStar_six_two_le : GStar 6 2 ≤ 1 / 3 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro m ⟨M, ⟨N⟩, x, hx, rfl⟩
  have h := iInf_profit_le_of_value M x hx (fun i j => clip (pairProb N le_rfl i j)) 0 (1 / 3) (fun c hc => by
    obtain ⟨σ, hσ⟩ := exists_ranking_six (clip_mem_largeSet (y := fun i j => clip (pairProb N le_rfl i j))
      (fun i j hij => by rw [pairProb_swap N le_rfl hij, clip_one_sub]) fun i j => clip_bounds _) c hc
    exact ⟨σ, by rw [zero_mul, add_zero]; exact hσ⟩) fun e he => by
      rw [← pairProb_quoted N le_rfl (mem_filter.1 he).2.2]
      exact abs_clip_sub (pairProb_nonneg N _ _ _) (pairProb_le_one N _ (mem_filter.1 he).2.1.ne)
  rwa [zero_add] at h

end ConsistentRankingLawsEveryFixedFractionBelowOne
