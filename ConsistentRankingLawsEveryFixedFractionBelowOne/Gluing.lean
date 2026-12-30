/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Guaranteed
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Gluing the local laws along a core

Fix a `k`-consistent model and a set `A` of at most `k - 1` names, the core. One law on the rankings of all names has
the right price for every quoted pair that meets the core. It draws the order of the core, and then the place of every
other name in this order, independently. For `n ≥ 2` and `1 ≤ k ≤ n`, averaging over all cores of exactly
`k - 1` names gives the upper bound for `G*(n, k)`.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-! ## Rankings from keys -/

/-- The ranking in which the name with the smaller key finishes above. -/
def Ranking.ofKey.{u} {α : Type u} (f : α → ℕ) (hf : Function.Injective f) : Ranking α where
  above i j := f i < f j
  isStrictTotalOrder :=
    { irrefl := fun i => lt_irrefl (f i)
      trans := fun _ _ _ h h' => lt_trans h h'
      trichotomous := fun _ _ h1 h2 => hf (le_antisymm (not_lt.1 h2) (not_lt.1 h1)) }

/-- The mean of a function of a random ranking that is made from a random point `a`. -/
theorem prob_map_above.{u, v} {α : Type u} {β : Type v} [Fintype α] [Finite β] (μ : PMF α) (f : α → Ranking β)
    (i j : β) :
    ((μ.map f).toOuterMeasure {R | R.above i j}).toReal = ∑ a, (μ a).toReal * (f a).indicator i j := by
  classical
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun R _ =>
    ne_top_of_le_ne_top (μ.apply_ne_top R) (Set.indicator_apply_le fun _ => le_rfl)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : (f a).above i j
  · rw [Set.indicator_of_mem (show a ∈ f ⁻¹' {R : Ranking β | R.above i j} from h),
      Ranking.indicator_of_above h, mul_one]
  · rw [Set.indicator_of_notMem (show a ∉ f ⁻¹' {R : Ranking β | R.above i j} from h),
      Ranking.indicator_of_not_above h, mul_zero, ENNReal.toReal_zero]

/-- A law on all rankings bounds the minimum profit by the errors of its pair probabilities. -/
theorem iInf_profit_le_errors {n : ℕ} (M : Market n) (x : Portfolio n) (μ : PMF (Ranking (Fin n))) :
    ⨅ R, x.profit M R ≤ ∑ e ∈ M.pairs, |x.position e.1 e.2| *
      |(μ.toOuterMeasure {R | R.above e.1 e.2}).toReal - M.price e.1 e.2| := by
  have hmean : ∑ R, (μ R).toReal * x.profit M R = ∑ e ∈ M.pairs, x.position e.1 e.2 *
      ((μ.toOuterMeasure {R | R.above e.1 e.2}).toReal - M.price e.1 e.2) := by
    simp only [Portfolio.profit, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [prob_above]
    calc ∑ R, (μ R).toReal * (x.position e.1 e.2 * (R.indicator e.1 e.2 - M.price e.1 e.2))
        = x.position e.1 e.2 * (∑ R, (μ R).toReal * R.indicator e.1 e.2)
          - x.position e.1 e.2 * M.price e.1 e.2 * ∑ R, (μ R).toReal := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun R _ => by ring
      _ = _ := by rw [sum_toReal_law]; ring
  calc ⨅ R, x.profit M R = ∑ R, (μ R).toReal * ⨅ R, x.profit M R := by
        rw [← Finset.sum_mul, sum_toReal_law, one_mul]
    _ ≤ ∑ R, (μ R).toReal * x.profit M R := Finset.sum_le_sum fun R _ =>
        mul_le_mul_of_nonneg_left (ciInf_le (Set.finite_range _).bddBelow R) ENNReal.toReal_nonneg
    _ ≤ _ := by
        rw [hmean]
        exact Finset.sum_le_sum fun e _ => (le_abs_self _).trans (abs_mul _ _).le

/-! ## The glued ranking -/

section Glue

variable {n : ℕ} (A : Finset (Fin n))

/-- For each name `v`, an order of the core together with `v`. -/
abbrev Family : Type := (v : Fin n) → Ranking (insert v A : Finset (Fin n))

open Classical in
/-- The number of core names above `v`. -/
def coreAbove (r : Family A) (v : Fin n) : ℕ :=
  (A.attach.filter fun i => (r v).above ⟨i.1, mem_insert_of_mem i.2⟩ ⟨v, mem_insert_self v A⟩).card

open Classical in
/-- The key of the glued ranking. A name outside the core goes directly above the first core name below it. Names in
the same gap are ordered by their index. -/
def glueKey (r : Family A) (v : Fin n) : ℕ := (2 * coreAbove A r v + if v ∈ A then 1 else 0) * n + v.1

theorem glueKey_injective (r : Family A) : Function.Injective (glueKey A r) := by
  intro v w h
  have h1 := congrArg (· % n) h
  simp only [glueKey, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.2, Nat.mod_eq_of_lt w.2] at h1
  exact Fin.ext h1

/-- The glued ranking of all names. -/
def glue (r : Family A) : Ranking (Fin n) := Ranking.ofKey (glueKey A r) (glueKey_injective A r)

variable {A}

theorem glueKey_lt_of_lt (r : Family A) {v w : Fin n}
    (h : 2 * coreAbove A r v + (if v ∈ A then 1 else 0) < 2 * coreAbove A r w + if w ∈ A then 1 else 0) :
    glueKey A r v < glueKey A r w := by
  classical
  unfold glueKey
  have h1 := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at h1
  have := v.2
  convert (show _ < _ from lt_of_lt_of_le (Nat.add_lt_add_left v.2 _) (h1.trans (Nat.le_add_right _ w.1))) using 1

open Classical in
/-- If all orders in the family agree on the core, the glued ranking places each name correctly in the core. -/
theorem glue_above (r : Family A) (ρ : Ranking A) (h : ∀ v, (r v).restrict (subset_insert v A) = ρ)
    {i j : Fin n} (hi : i ∈ A) (hij : i ≠ j) :
    (glue A r).above i j ↔ (r j).above ⟨i, mem_insert_of_mem hi⟩ ⟨j, mem_insert_self j A⟩ := by
  have core : ∀ v (a b : Fin n) (ha : a ∈ A) (hb : b ∈ A),
      (r v).above ⟨a, mem_insert_of_mem ha⟩ ⟨b, mem_insert_of_mem hb⟩ ↔ ρ.above ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro v a b ha hb
    rw [← h v]; rfl
  have self : ∀ v (hv : v ∈ A) (a : Fin n) (ha : a ∈ A),
      (r v).above ⟨a, mem_insert_of_mem ha⟩ ⟨v, mem_insert_self v A⟩ ↔ ρ.above ⟨a, ha⟩ ⟨v, hv⟩ :=
    fun v hv a ha => core v a v ha hv
  have fwd : (r j).above ⟨i, mem_insert_of_mem hi⟩ ⟨j, mem_insert_self j A⟩ → coreAbove A r i < coreAbove A r j := by
    intro hab
    refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
    · rw [mem_filter] at ha ⊢
      refine ⟨ha.1, ?_⟩
      have h1 := (self i hi a.1 a.2).1 ha.2
      exact (r j).trans ((core j a.1 i a.2 hi).2 h1) hab
    · have h1 : (⟨i, hi⟩ : A) ∈ A.attach.filter fun a =>
          (r j).above ⟨a.1, mem_insert_of_mem a.2⟩ ⟨j, mem_insert_self j A⟩ :=
        mem_filter.2 ⟨mem_attach _ _, hab⟩
      exact (r i).irrefl _ (mem_filter.1 (hsub h1)).2
  have hne : (⟨i, mem_insert_of_mem hi⟩ : (insert j A : Finset (Fin n))) ≠ ⟨j, mem_insert_self j A⟩ :=
    fun h' => hij (congrArg (fun a => a.1) h')
  constructor
  · intro hg
    by_contra hab
    have hba := ((r j).above_swap hne).2 hab
    have hle : coreAbove A r j ≤ coreAbove A r i := by
      refine Finset.card_le_card fun a ha => ?_
      rw [mem_filter] at ha ⊢
      refine ⟨ha.1, (self i hi a.1 a.2).2 ((core j a.1 i a.2 hi).1 ((r j).trans ha.2 hba))⟩
    have hlt : glueKey A r j < glueKey A r i := by
      by_cases hj : j ∈ A
      · have h2 : coreAbove A r j < coreAbove A r i := by
          refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
          · rw [mem_filter] at ha ⊢
            exact ⟨ha.1, (self i hi a.1 a.2).2 ((core j a.1 i a.2 hi).1 ((r j).trans ha.2 hba))⟩
          · have h1 : (⟨j, hj⟩ : A) ∈ A.attach.filter fun a =>
                (r i).above ⟨a.1, mem_insert_of_mem a.2⟩ ⟨i, mem_insert_self i A⟩ :=
              mem_filter.2 ⟨mem_attach _ _, (self i hi j hj).2 ((core j j i hj hi).1 hba)⟩
            exact (r j).irrefl _ (mem_filter.1 (hsub h1)).2
        refine glueKey_lt_of_lt r ?_
        simp only [hi, hj, ite_true]; omega
      · refine glueKey_lt_of_lt r ?_
        simp only [hi, hj, ite_true, ite_false]; omega
    exact absurd hg (not_lt.2 hlt.le)
  · intro hab
    have := fwd hab
    refine glueKey_lt_of_lt r ?_
    simp only [hi, ite_true]; split <;> omega

/-! ## The glued law -/

variable {k : ℕ} {M : Market n} (N : ConsistentModel k M) (hA : A.card + 1 ≤ k)

/-- The law of the core together with `v`. -/
def armLaw (v : Fin n) : PMF (Ranking (insert v A : Finset (Fin n))) :=
  N.law (insert v A) ((card_insert_le v A).trans hA)

/-- The law of the core. -/
def coreLaw : PMF (Ranking A) := N.law A ((Nat.le_succ _).trans hA)

open Classical in
/-- The conditional weight of an order of the core together with `v`, given the order `ρ` of the core. -/
def armWeight (ρ : Ranking A) (v : Fin n) (r : Ranking (insert v A : Finset (Fin n))) : ℝ :=
  if r.restrict (subset_insert v A) = ρ then (armLaw N hA v r).toReal / (coreLaw N hA ρ).toReal else 0

theorem armWeight_nonneg (ρ : Ranking A) (v : Fin n) (r : Ranking (insert v A : Finset (Fin n))) :
    0 ≤ armWeight N hA ρ v r := by
  unfold armWeight; split
  · positivity
  · exact le_rfl

open Classical in
theorem coreLaw_eq_sum (ρ : Ranking A) (v : Fin n) : (coreLaw N hA ρ).toReal =
    ∑ r : Ranking (insert v A : Finset (Fin n)),
      if r.restrict (subset_insert v A) = ρ then (armLaw N hA v r).toReal else 0 := by
  have h := N.law_restrict (insert v A) A ((card_insert_le v A).trans hA) (subset_insert v A)
  have h1 : coreLaw N hA ρ = ∑ r : Ranking (insert v A : Finset (Fin n)),
      if r.restrict (subset_insert v A) = ρ then armLaw N hA v r else 0 := by
    rw [coreLaw, ← h, PMF.map_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun r _ => by simp only [eq_comm (a := ρ)]; rfl
  rw [h1, ENNReal.toReal_sum fun r _ => by split; exacts [PMF.apply_ne_top _ _, ENNReal.zero_ne_top]]
  exact Finset.sum_congr rfl fun r _ => by split <;> simp

theorem mul_sum_armWeight (ρ : Ranking A) (v : Fin n) (φ : Ranking (insert v A : Finset (Fin n)) → ℝ) :
    (coreLaw N hA ρ).toReal * ∑ r, armWeight N hA ρ v r * φ r =
      ∑ r, armWeight N hA ρ v r * (coreLaw N hA ρ).toReal * φ r := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring

open Classical in
theorem armWeight_mul (ρ : Ranking A) (v : Fin n) (r : Ranking (insert v A : Finset (Fin n))) :
    armWeight N hA ρ v r * (coreLaw N hA ρ).toReal =
      if r.restrict (subset_insert v A) = ρ then (armLaw N hA v r).toReal else 0 := by
  unfold armWeight
  split
  · rename_i h
    by_cases h0 : (coreLaw N hA ρ).toReal = 0
    · have h1 := coreLaw_eq_sum N hA ρ v
      rw [h0, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by split <;> positivity] at h1
      have h2 := h1 r (mem_univ r)
      rw [ite_eq_left h] at h2
      rw [h0, h2, mul_zero]
    · field_simp
  · rw [zero_mul]

theorem sum_armWeight (ρ : Ranking A) (h0 : (coreLaw N hA ρ).toReal ≠ 0) (v : Fin n) :
    ∑ r, armWeight N hA ρ v r = 1 := by
  classical
  refine mul_right_cancel₀ h0 ?_
  rw [one_mul, Finset.sum_mul, coreLaw_eq_sum N hA ρ v]
  exact Finset.sum_congr rfl fun r _ => by rw [← coreLaw_eq_sum N hA ρ v, armWeight_mul]

/-- The weight of a family of orders: draw the core and then all arms independently. -/
def familyWeight (r : Family A) : ℝ := ∑ ρ, (coreLaw N hA ρ).toReal * ∏ v, armWeight N hA ρ v (r v)

/-- The mean of a function of one arm. -/
theorem sum_familyWeight_mul (j : Fin n) (φ : Ranking (insert j A : Finset (Fin n)) → ℝ) :
    ∑ r : Family A, familyWeight N hA r * φ (r j) = ∑ r, (armLaw N hA j r).toReal * φ r := by
  classical
  have h1 : ∀ ρ : Ranking A, ∑ r : Family A, (coreLaw N hA ρ).toReal * (∏ v, armWeight N hA ρ v (r v)) * φ (r j) =
      ∑ r, (armWeight N hA ρ j r * (coreLaw N hA ρ).toReal) * φ r := by
    intro ρ
    by_cases h0 : (coreLaw N hA ρ).toReal = 0
    · simp [h0]
    have h2 : ∀ r : Family A, (∏ v, armWeight N hA ρ v (r v)) * φ (r j) =
        ∏ v, (armWeight N hA ρ v (r v) * if h : v = j then φ (h ▸ r v) else 1) := by
      intro r
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single j (fun v _ hv => dite_eq_right hv) (fun h => absurd (mem_univ j) h)]
      simp
    simp only [mul_assoc, h2]
    rw [← Finset.mul_sum, ← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
      (fun v r => armWeight N hA ρ v r * if h : v = j then φ (h ▸ r) else 1),
      Finset.prod_eq_single j]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by simp; ring
    · intro v _ hv
      simp only [dite_eq_right hv, mul_one]
      exact sum_armWeight N hA ρ h0 v
    · exact fun h => absurd (mem_univ j) h
  simp only [familyWeight, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun ρ _ => h1 ρ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  simp only [armWeight_mul, Finset.sum_ite_eq, mem_univ, ite_true]

theorem familyWeight_nonneg (r : Family A) : 0 ≤ familyWeight N hA r :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.prod_nonneg fun v _ => armWeight_nonneg N hA _ v _)

theorem sum_familyWeight [NeZero n] : ∑ r : Family A, familyWeight N hA r = 1 := by
  have := sum_familyWeight_mul N hA (0 : Fin n) fun _ => 1
  simpa [sum_toReal_law] using this

/-- A family of positive weight agrees on the core. -/
theorem exists_core_of_ne_zero (r : Family A) (h : familyWeight N hA r ≠ 0) :
    ∃ ρ, ∀ v, (r v).restrict (subset_insert v A) = ρ := by
  classical
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨ρ, fun v => ?_⟩
  by_contra hv
  exact hρ (by rw [Finset.prod_eq_zero (mem_univ v) (by unfold armWeight; exact ite_eq_right hv), mul_zero])

/-- The glued law on all rankings. -/
def gluedLaw [NeZero n] : PMF (Ranking (Fin n)) :=
  (lawOfWeights (familyWeight N hA) (familyWeight_nonneg N hA) (sum_familyWeight N hA)).map (glue A)

theorem lawOfWeights_toReal.{u} {α : Type u} [Fintype α] (w : α → ℝ) (h0 : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1)
    (a : α) : (lawOfWeights w h0 h1 a).toReal = w a := by
  rw [lawOfWeights, PMF.ofFintype_apply, ENNReal.toReal_ofReal (h0 a)]

/-- For a core name and any other name the glued law has the probability of the model. -/
theorem gluedLaw_above_arm [NeZero n] {i j : Fin n} (hi : i ∈ A) (hij : i ≠ j) :
    ((gluedLaw N hA).toOuterMeasure {R | R.above i j}).toReal = ((armLaw N hA j).toOuterMeasure
      {R | R.above ⟨i, mem_insert_of_mem hi⟩ ⟨j, mem_insert_self j A⟩}).toReal := by
  rw [gluedLaw, prob_map_above]
  simp only [lawOfWeights_toReal]
  rw [Finset.sum_congr rfl fun r _ => show familyWeight N hA r * (glue A r).indicator i j =
      familyWeight N hA r * (r j).indicator ⟨i, mem_insert_of_mem hi⟩ ⟨j, mem_insert_self j A⟩ from ?_,
    sum_familyWeight_mul N hA j fun r => r.indicator ⟨i, mem_insert_of_mem hi⟩ ⟨j, mem_insert_self j A⟩,
    ← prob_above]
  · by_cases h0 : familyWeight N hA r = 0
    · rw [h0, zero_mul, zero_mul]
    · obtain ⟨ρ, hρ⟩ := exists_core_of_ne_zero N hA r h0
      congr 1
      by_cases hab : (r j).above ⟨i, mem_insert_of_mem hi⟩ ⟨j, mem_insert_self j A⟩
      · rw [Ranking.indicator_of_above hab, Ranking.indicator_of_above ((glue_above r ρ hρ hi hij).2 hab)]
      · rw [Ranking.indicator_of_not_above hab,
          Ranking.indicator_of_not_above fun h' => hab ((glue_above r ρ hρ hi hij).1 h')]

theorem gluedLaw_above_core [NeZero n] {i j : Fin n} (hi : i ∈ A) (h : s(i, j) ∈ M.quoted) :
    ((gluedLaw N hA).toOuterMeasure {R | R.above i j}).toReal = M.price i j :=
  (gluedLaw_above_arm N hA hi fun h' => M.distinct _ h (by simpa using h')).trans
    (N.law_above (insert j A) ((card_insert_le j A).trans hA) ⟨i, mem_insert_of_mem hi⟩ ⟨j, mem_insert_self j A⟩ h)

/-- The glued law has the right price on every quoted pair that meets the core. -/
theorem gluedLaw_above [NeZero n] {i j : Fin n} (hi : i ∈ A ∨ j ∈ A) (h : s(i, j) ∈ M.quoted) :
    ((gluedLaw N hA).toOuterMeasure {R | R.above i j}).toReal = M.price i j := by
  rcases hi with hi | hj
  · exact gluedLaw_above_core N hA hi h
  · have h' : s(j, i) ∈ M.quoted := by rwa [Sym2.eq_swap]
    have hij : j ≠ i := fun h2 => M.distinct _ h' (by simpa using h2)
    have h1 := gluedLaw_above_core N hA hj h'
    rw [prob_above] at h1 ⊢
    simp only [Ranking.indicator_swap _ hij, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal_law, h1]
    exact (M.price_swap j i h').symm

end Glue

/-! ## The upper bound -/

/-- The bound for one core. -/
theorem iInf_profit_le_core {n k : ℕ} [NeZero n] {M : Market n} (N : ConsistentModel k M) (x : Portfolio n)
    (A : Finset (Fin n)) (hA : A.card + 1 ≤ k) :
    ⨅ R, x.profit M R ≤ ∑ e ∈ M.pairs, if e.1 ∉ A ∧ e.2 ∉ A then |x.position e.1 e.2| else 0 := by
  refine (iInf_profit_le_errors M x (gluedLaw N hA)).trans (Finset.sum_le_sum fun e he => ?_)
  have hq := (Finset.mem_filter.1 he).2.2
  split
  · have h1 := M.price_pos _ _ hq
    have h2 := M.price_lt_one _ _ hq
    have h3 : 0 ≤ ((gluedLaw N hA).toOuterMeasure {R | R.above e.1 e.2}).toReal := ENNReal.toReal_nonneg
    have h4 : ((gluedLaw N hA).toOuterMeasure {R | R.above e.1 e.2}).toReal ≤ 1 := by
      rw [prob_above, ← sum_toReal_law (gluedLaw N hA)]
      exact Finset.sum_le_sum fun R _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (R.indicator_le_one _ _)
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  · rename_i h
    rw [gluedLaw_above N hA (by tauto) hq, sub_self, abs_zero, mul_zero]

theorem card_cores_missing {n j : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ((powersetCard j (univ : Finset (Fin n))).filter fun A => a ∉ A ∧ b ∉ A).card = (n - 2).choose j := by
  have : ((powersetCard j (univ : Finset (Fin n))).filter fun A => a ∉ A ∧ b ∉ A) =
      powersetCard j ((univ : Finset (Fin n)) \ {a, b}) := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_sdiff, disjoint_insert_right, disjoint_singleton_right]
    tauto
  rw [this, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_pair hab, card_univ, Fintype.card_fin]

theorem choose_core_identity (n j : ℕ) (hn : 2 ≤ n) (hj : j ≤ n) :
    ((n - 2).choose j : ℝ) * (n * (n - 1)) = ((n : ℝ) - j) * ((n : ℝ) - j - 1) * n.choose j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases Nat.lt_or_ge (m + 1) j with h | h
  · obtain rfl : j = m + 2 := by omega
    rw [Nat.add_sub_cancel, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · have h1 := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq (m + 1) j)
    have h2 := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq m j)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h] at h2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj] at h1
    rw [Nat.add_sub_cancel]
    push_cast at h1 h2 ⊢
    linear_combination ((m : ℝ) + 2) * h2 + ((m : ℝ) + 1 - j) * h1

/-- **An upper bound for every size.** For `n ≥ 2` and `1 ≤ k ≤ n`,
`G*(n, k) ≤ (n - k + 1) (n - k) / (n (n - 1))`. -/
theorem gluing_upper_bound (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    GStar n k ≤ ((n : ℝ) - k + 1) * ((n : ℝ) - k) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have : NeZero n := ⟨by omega⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  refine Real.sSup_le ?_ (div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le)
  rintro m ⟨M, ⟨N⟩, x, hx, rfl⟩
  have h1 : ∀ A ∈ powersetCard (k - 1) (univ : Finset (Fin n)), ⨅ R, x.profit M R ≤
      ∑ e ∈ M.pairs, if e.1 ∉ A ∧ e.2 ∉ A then |x.position e.1 e.2| else 0 := fun A hA =>
    iInf_profit_le_core N x A (by rw [(mem_powersetCard.1 hA).2]; omega)
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm] at h2
  have h3 : ∑ e ∈ M.pairs, ∑ A ∈ powersetCard (k - 1) (univ : Finset (Fin n)),
      (if e.1 ∉ A ∧ e.2 ∉ A then |x.position e.1 e.2| else 0) = ((n - 2).choose (k - 1) : ℝ) := by
    rw [← mul_one ((n - 2).choose (k - 1) : ℝ), ← hx, Portfolio.size, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_cores_missing (Finset.mem_filter.1 he).2.1.ne]
  rw [h3] at h2
  have hpos : (0 : ℝ) < n.choose (k - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h4 := choose_core_identity n (k - 1) hn (by omega)
  rw [Nat.cast_sub hk, Nat.cast_one] at h4
  rw [le_div_iff₀ hden]
  refine le_of_mul_le_mul_left ?_ hpos
  calc (n.choose (k - 1) : ℝ) * ((⨅ R, x.profit M R) * (n * (n - 1)))
      = (n.choose (k - 1) * ⨅ R, x.profit M R) * (n * (n - 1)) := by ring
    _ ≤ ((n - 2).choose (k - 1) : ℝ) * (n * (n - 1)) := mul_le_mul_of_nonneg_right h2 hden.le
    _ = _ := by rw [h4]; ring

end ConsistentRankingLawsEveryFixedFractionBelowOne
