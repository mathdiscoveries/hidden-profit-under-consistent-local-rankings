/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.DoubleDescription
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.GCDMonoid.Nat

/-!
# The double description method on integer lists

A program that lists the rays of a cone given by integer rows. Vectors are lists of integers. Each ray carries a natural
number whose binary digits record the tight rows. The program is run by the kernel in later modules.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-! ## The program -/

/-- The inner product of two lists. -/
def dot : List ℤ → List ℤ → ℤ
  | a :: u, b :: v => a * b + dot u v
  | _, _ => 0

/-- The list `p * y - q * x`. -/
def combine (p q : ℤ) : List ℤ → List ℤ → List ℤ
  | x :: u, y :: v => (p * y - q * x) :: combine p q u v
  | _, _ => []

/-- The greatest common divisor of the entries. -/
def content : List ℤ → ℕ
  | [] => 0
  | x :: u => Nat.gcd x.natAbs (content u)

/-- Divide a list by the greatest common divisor of its entries. -/
def primitive (w : List ℤ) : List ℤ := if content w ≤ 1 then w else w.map (· / (content w : ℤ))

/-- The new ray made from a ray `u` on the positive side and a ray `v` on the negative side of the row `b`. -/
def newRay (b u v : List ℤ) : List ℤ := primitive (combine (dot b u) (dot b v) u v)

/-- The adjacency test on tight rows: no third ray is tight on all rows that are tight on both rays. -/
def adjacentMasks (V : List (List ℤ × ℕ)) (f g : ℕ) : Bool :=
  V.all fun l => !(Nat.beq (Nat.land l.2 (Nat.land f g)) (Nat.land f g)) || Nat.beq l.2 f || Nat.beq l.2 g

/-- The old rays on the nonnegative side of the row `b`, which has index `s`. -/
def keepRays (b : List ℤ) (s : ℕ) (V : List (List ℤ × ℕ)) : List (List ℤ × ℕ) :=
  V.flatMap fun w => match dot b w.1 with
    | .ofNat 0 => [(w.1, w.2 ||| 2 ^ s)]
    | .ofNat (_ + 1) => [w]
    | .negSucc _ => []

/-- The new rays on the row `b`. -/
def cutRays (b : List ℤ) (s : ℕ) (V : List (List ℤ × ℕ)) : List (List ℤ × ℕ) :=
  (V.filter fun w => decide (0 < dot b w.1)).flatMap fun u =>
    (V.filter fun w => decide (dot b w.1 < 0)).flatMap fun v =>
      if adjacentMasks V u.2 v.2 then [(newRay b u.1 v.1, (u.2 &&& v.2) ||| 2 ^ s)] else []

/-- Cut by all rows of a list. The first one has index `s`. -/
def runRays : List (List ℤ) → ℕ → List (List ℤ × ℕ) → List (List ℤ × ℕ)
  | [], _, V => V
  | b :: rows, s, V => runRays rows (s + 1) (keepRays b s V ++ cutRays b s V)

/-- The digits of the rows that are tight at `d`. -/
def maskOf : ℕ → List (List ℤ) → List ℤ → ℕ
  | _, [], _ => 0
  | s, b :: B, d => (if dot b d = 0 then 2 ^ s else 0) ||| maskOf (s + 1) B d

/-- The first rays, from a list `D` of vectors dual to the rows `B`. -/
def baseRays (B D : List (List ℤ)) : List (List ℤ × ℕ) := D.map fun d => (d, maskOf 0 B d)

/-- The test of the first rays: `D` is dual to `B` up to positive factors, and with the weights `t` it gives back `c`
times the identity. -/
def baseCheck (m : ℕ) (B D : List (List ℤ)) (t : List ℕ) (c : ℕ) : Bool :=
  decide (B.length = m) && decide (D.length = m) && decide (0 < c) && (D.all fun d => decide (d.length = m)) &&
  ((List.range m).all fun i => (List.range m).all fun j =>
    if i = j then decide (0 < dot (B.getD i []) (D.getD j [])) else decide (dot (B.getD i []) (D.getD j []) = 0)) &&
  ((List.range m).all fun k => (List.range m).all fun l =>
    decide (((List.range m).map fun i => (t.getD i 0 : ℤ) * (D.getD i []).getD k 0 * (B.getD i []).getD l 0).sum =
      if k = l then (c : ℤ) else 0))

/-! ## The program lists the rays -/

/-- A list as a real vector. -/
def toVec (m : ℕ) (l : List ℤ) : Fin m → ℝ := fun i => ((l.getD i 0 : ℤ) : ℝ)

/-- A row as a linear functional. -/
def rowForm (m : ℕ) (a : List ℤ) : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin m, ((a.getD i 0 : ℤ) : ℝ) • LinearMap.proj i

theorem rowForm_apply (m : ℕ) (a : List ℤ) (x : Fin m → ℝ) : rowForm m a x = ∑ i : Fin m, ((a.getD i 0 : ℤ) : ℝ) * x i := by
  simp [rowForm, LinearMap.sum_apply]

theorem dot_eq_sum : ∀ (m : ℕ) (a l : List ℤ), l.length = m → dot a l = ∑ i : Fin m, a.getD i 0 * l.getD i 0
  | 0, a, l, h => by
    rw [List.length_eq_zero_iff.1 h]; cases a <;> simp [dot]
  | m + 1, a, [], h => by simp at h
  | m + 1, [], y :: v, h => by simp [dot]
  | m + 1, x :: u, y :: v, h => by
    rw [dot, Fin.sum_univ_succ, dot_eq_sum m u v (by simpa using h)]
    simp

theorem rowForm_toVec {m : ℕ} (a : List ℤ) {l : List ℤ} (h : l.length = m) : rowForm m a (toVec m l) = (dot a l : ℤ) := by
  rw [rowForm_apply, dot_eq_sum m a l h]; push_cast; rfl

theorem combine_spec (p q : ℤ) : ∀ (u v : List ℤ), u.length = v.length →
    (combine p q u v).length = u.length ∧ ∀ i, (combine p q u v).getD i 0 = p * v.getD i 0 - q * u.getD i 0
  | [], [], _ => ⟨rfl, fun i => by simp [combine]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: u, y :: v, h => by
    obtain ⟨h1, h2⟩ := combine_spec p q u v (by simpa using h)
    refine ⟨by simp [combine, h1], fun i => ?_⟩
    cases i with
    | zero => simp [combine]
    | succ i => simpa [combine] using h2 i

theorem content_dvd : ∀ (w : List ℤ), ∀ x ∈ w, (content w : ℤ) ∣ x
  | [], x, h => by simp at h
  | y :: u, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
    · exact (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)).trans (content_dvd u x h)

theorem primitive_spec (m : ℕ) (w : List ℤ) : (primitive w).length = w.length ∧
    ∃ s : ℝ, 0 < s ∧ toVec m (primitive w) = s • toVec m w := by
  unfold primitive
  split
  · exact ⟨rfl, 1, one_pos, (one_smul ℝ _).symm⟩
  · rename_i h
    have hc : (0 : ℝ) < content w := by exact_mod_cast (by omega : 0 < content w)
    refine ⟨by simp, (content w : ℝ)⁻¹, inv_pos.2 hc, funext fun i => ?_⟩
    simp only [toVec, Pi.smul_apply, smul_eq_mul]
    have h1 : (w.map (· / (content w : ℤ))).getD i 0 = w.getD i 0 / (content w : ℤ) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases w[i.1]? <;> simp
    have h2 : (content w : ℤ) ∣ w.getD i 0 := by
      by_cases hi : i.1 < w.length
      · rw [List.getD_eq_getElem _ _ hi]; exact content_dvd w _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact dvd_zero _
    rw [h1]
    obtain ⟨e, he⟩ := h2
    rw [he, Int.mul_ediv_cancel_left _ (by omega)]
    push_cast
    field_simp

/-- Read a list off a real vector. -/
def listOf (m : ℕ) (x : Fin m → ℝ) : List ℤ := List.ofFn fun i => ⌊x i⌋

theorem listOf_toVec {m : ℕ} {l : List ℤ} (h : l.length = m) : listOf m (toVec m l) = l := by
  refine List.ext_getElem (by simp [listOf, h]) fun i h1 h2 => ?_
  simp [listOf, toVec, h2]

/-- What the program knows after the first `s` rows. -/
structure RunState (m : ℕ) (r : ℕ → List ℤ) (s : ℕ) (V : List (List ℤ × ℕ)) : Prop where
  rays : open Classical in
    IsRayList ((Finset.range s).image fun i => rowForm m (r i)) (V.map fun w => toVec m w.1).toFinset
  len : ∀ w ∈ V, w.1.length = m
  mask : ∀ w ∈ V, ∀ i, w.2.testBit i = true ↔ i < s ∧ dot (r i) w.1 = 0

theorem mem_keepRays {b : List ℤ} {s : ℕ} {V : List (List ℤ × ℕ)} {x : List ℤ × ℕ} :
    x ∈ keepRays b s V ↔ ∃ w ∈ V, (dot b w.1 = 0 ∧ x = (w.1, w.2 ||| 2 ^ s)) ∨ (0 < dot b w.1 ∧ x = w) := by
  simp only [keepRays, List.mem_flatMap]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rcases h : dot b w.1 with n | n
  · cases n with
    | zero => simp
    | succ n =>
      have h1 : (0 : ℤ) < Int.ofNat (n + 1) := by simp only [Int.ofNat_eq_natCast]; positivity
      simp only [List.mem_singleton, h1, h1.ne', false_and, true_and, false_or]
  · have h1 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    simp [h1.ne, h1.not_gt]

theorem mem_cutRays {b : List ℤ} {s : ℕ} {V : List (List ℤ × ℕ)} {x : List ℤ × ℕ} :
    x ∈ cutRays b s V ↔ ∃ u ∈ V, 0 < dot b u.1 ∧ ∃ v ∈ V, dot b v.1 < 0 ∧ adjacentMasks V u.2 v.2 = true ∧
      x = (newRay b u.1 v.1, (u.2 &&& v.2) ||| 2 ^ s) := by
  simp only [cutRays, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, and_assoc]
  refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ => exists_congr fun v =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  split <;> simp_all

theorem land_eq_iff (l c : ℕ) : Nat.land l c = c ↔ ∀ i, c.testBit i = true → l.testBit i = true := by
  change l &&& c = c ↔ _
  constructor
  · intro h i hi
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at hi
    exact hi.1
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and]
    by_cases hi : c.testBit i = true
    · rw [hi, h i hi]; rfl
    · rw [Bool.not_eq_true] at hi; rw [hi, Bool.and_false]

section Step

variable {m : ℕ} {r : ℕ → List ℤ} {s : ℕ} {V : List (List ℤ × ℕ)} (h : RunState m r s V)
include h

theorem RunState.eq_of_mask {w x : List ℤ × ℕ} (hw : w ∈ V) (hx : x ∈ V) (he : w.2 = x.2) : w.1 = x.1 := by
  classical
  have h1 : toVec m w.1 = toVec m x.1 := h.rays.incomparable _ (by simpa using ⟨w.1, ⟨w.2, hw⟩, rfl⟩) _
    (by simpa using ⟨x.1, ⟨x.2, hx⟩, rfl⟩) fun a ha h0 => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
      rw [rowForm_toVec _ (h.len w hw), Int.cast_eq_zero] at h0
      rw [rowForm_toVec _ (h.len x hx), Int.cast_eq_zero]
      exact ((h.mask x hx i).1 (he ▸ (h.mask w hw i).2 ⟨mem_range.1 hi, h0⟩)).2
  rw [← listOf_toVec (h.len w hw), h1, listOf_toVec (h.len x hx)]

theorem RunState.adjacent_iff [DecidableEq ((Fin m → ℝ) →ₗ[ℝ] ℝ)] [DecidableEq (Fin m → ℝ)]
    {u v : List ℤ × ℕ} (hu : u ∈ V) (hv : v ∈ V) :
    adjacentMasks V u.2 v.2 = true ↔ AdjacentRays ((Finset.range s).image fun i => rowForm m (r i))
      (V.map fun w => toVec m w.1).toFinset (toVec m u.1) (toVec m v.1) := by
  have key : ∀ w ∈ V, (Nat.land w.2 (Nat.land u.2 v.2) = Nat.land u.2 v.2 ↔
      ∀ a ∈ (Finset.range s).image fun i => rowForm m (r i), a (toVec m u.1) = 0 → a (toVec m v.1) = 0 →
        a (toVec m w.1) = 0) := fun w hw => by
    rw [land_eq_iff]
    constructor
    · intro h1 a ha h2 h3
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
      rw [rowForm_toVec _ (h.len _ hu), Int.cast_eq_zero] at h2
      rw [rowForm_toVec _ (h.len _ hv), Int.cast_eq_zero] at h3
      rw [rowForm_toVec _ (h.len _ hw), Int.cast_eq_zero]
      refine ((h.mask w hw i).1 (h1 i ?_)).2
      change (u.2 &&& v.2).testBit i = true
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨(h.mask u hu i).2 ⟨mem_range.1 hi, h2⟩, (h.mask v hv i).2 ⟨mem_range.1 hi, h3⟩⟩
    · intro h1 i hi
      change (u.2 &&& v.2).testBit i = true at hi
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      have h2 := (h.mask u hu i).1 hi.1
      have h3 := (h.mask v hv i).1 hi.2
      refine (h.mask w hw i).2 ⟨h2.1, ?_⟩
      have h4 := h1 _ (mem_image_of_mem _ (mem_range.2 h2.1))
      rw [rowForm_toVec _ (h.len _ hu), rowForm_toVec _ (h.len _ hv), rowForm_toVec _ (h.len _ hw),
        Int.cast_eq_zero, Int.cast_eq_zero, Int.cast_eq_zero] at h4
      exact h4 h2.2 h3.2
  simp only [adjacentMasks, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, AdjacentRays]
  constructor
  · intro h1 g hg h2
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hg)
    rcases h1 w hw with (h3 | h3) | h3
    · exact absurd ((key w hw).2 h2) (Nat.ne_of_beq_eq_false h3)
    · exact Or.inl (congrArg _ (h.eq_of_mask hw hu h3))
    · exact Or.inr (congrArg _ (h.eq_of_mask hw hv h3))
  · intro h1 w hw
    by_cases h2 : Nat.land w.2 (Nat.land u.2 v.2) = Nat.land u.2 v.2
    · have inj : ∀ x ∈ V, toVec m w.1 = toVec m x.1 → w.2 = x.2 := fun x hx he => by
        have h3 : w.1 = x.1 := by rw [← listOf_toVec (h.len w hw), he, listOf_toVec (h.len x hx)]
        refine Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 ?_
        rw [h.mask w hw, h.mask x hx, h3]
      rcases h1 _ (List.mem_toFinset.2 (List.mem_map.2 ⟨w, hw, rfl⟩)) ((key w hw).1 h2) with h3 | h3
      · exact Or.inl (Or.inr (inj u hu h3))
      · exact Or.inr (inj v hv h3)
    · refine Or.inl (Or.inl ?_)
      cases h3 : Nat.beq (Nat.land w.2 (Nat.land u.2 v.2)) (Nat.land u.2 v.2)
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h3) h2

omit h in
theorem newRay_spec (b : List ℤ) {u v : List ℤ} (hu : u.length = m) (hv : v.length = m) :
    (newRay b u v).length = m ∧
      ∃ t : ℝ, 0 < t ∧ toVec m (newRay b u v) = t • cutRay (rowForm m b) (toVec m u) (toVec m v) := by
  obtain ⟨h1, h2⟩ := combine_spec (dot b u) (dot b v) u v (hu.trans hv.symm)
  obtain ⟨h3, t, ht, h4⟩ := primitive_spec m (combine (dot b u) (dot b v) u v)
  refine ⟨h3.trans (h1.trans hu), t, ht, h4.trans (congrArg _ (funext fun i => ?_))⟩
  simp only [toVec, h2, cutRay, rowForm_toVec b hu, rowForm_toVec b hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

/-- One step of the program. -/
theorem RunState.step : RunState m r (s + 1) (keepRays (r s) s V ++ cutRays (r s) s V) := by
  classical
  have old : ∀ w ∈ V, toVec m w.1 ∈ (V.map fun w => toVec m w.1).toFinset := fun w hw =>
    List.mem_toFinset.2 (List.mem_map.2 ⟨w, hw, rfl⟩)
  have bit : ∀ i, (2 ^ s).testBit i = true ↔ i = s := fun i => by rw [Nat.testBit_two_pow]; simp [eq_comm]
  refine ⟨?_, fun w hw => ?_, fun w hw i => ?_⟩
  · rw [Finset.range_add_one, Finset.image_insert]
    refine h.rays.step (fun u v => toVec m (newRay (r s) (listOf m u) (listOf m v))) ?_ _ fun w => ?_
    · intro u hu v hv _ _
      obtain ⟨u, hu', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hu)
      obtain ⟨v, hv', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      simp only [listOf_toVec (h.len _ hu'), listOf_toVec (h.len _ hv')]
      exact (newRay_spec (r s) (h.len _ hu') (h.len _ hv')).2
    · rw [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨w, hw, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := mem_keepRays.1 hx
          · refine Or.inl ⟨old w hw, ?_⟩
            rw [rowForm_toVec _ (h.len w hw), h1, Int.cast_zero]
          · refine Or.inl ⟨old x hw, ?_⟩
            rw [rowForm_toVec _ (h.len x hw)]; exact_mod_cast h1.le
        · obtain ⟨u, hu, h1, v, hv, h2, h3, rfl⟩ := mem_cutRays.1 hx
          refine Or.inr ⟨_, old u hu, _, old v hv, ?_, ?_, (h.adjacent_iff hu hv).1 h3, ?_⟩
          · rw [rowForm_toVec _ (h.len u hu)]; exact_mod_cast h1
          · rw [rowForm_toVec _ (h.len v hv)]; exact_mod_cast h2
          · simp only [listOf_toVec (h.len _ hu), listOf_toVec (h.len _ hv)]
      · rintro (⟨hw, h0⟩ | ⟨u, hu, v, hv, h1, h2, h3, rfl⟩)
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
          rw [rowForm_toVec _ (h.len x hx)] at h0
          have h0' : 0 ≤ dot (r s) x.1 := by exact_mod_cast h0
          rcases h0'.lt_or_eq with h1 | h1
          · exact ⟨x, List.mem_append_left _ (mem_keepRays.2 ⟨x, hx, Or.inr ⟨h1, rfl⟩⟩), rfl⟩
          · exact ⟨(x.1, x.2 ||| 2 ^ s), List.mem_append_left _ (mem_keepRays.2 ⟨x, hx, Or.inl ⟨h1.symm, rfl⟩⟩), rfl⟩
        · obtain ⟨u, hu', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hu)
          obtain ⟨v, hv', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
          rw [rowForm_toVec _ (h.len u hu')] at h1
          rw [rowForm_toVec _ (h.len v hv')] at h2
          refine ⟨(newRay (r s) u.1 v.1, (u.2 &&& v.2) ||| 2 ^ s), List.mem_append_right _ (mem_cutRays.2
            ⟨u, hu', by exact_mod_cast h1, v, hv', by exact_mod_cast h2, (h.adjacent_iff hu' hv').2 h3, rfl⟩), ?_⟩
          simp only [listOf_toVec (h.len _ hu'), listOf_toVec (h.len _ hv')]
  · rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨x, hx, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := mem_keepRays.1 hw
      · exact h.len x hx
      · exact h.len _ hx
    · obtain ⟨u, hu, h1, v, hv, h2, h3, rfl⟩ := mem_cutRays.1 hw
      exact (newRay_spec (r s) (h.len _ hu) (h.len _ hv)).1
  · rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨x, hx, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := mem_keepRays.1 hw
      · rw [Nat.testBit_or, Bool.or_eq_true, bit, h.mask x hx, Nat.lt_succ_iff_lt_or_eq]
        constructor
        · rintro (h2 | rfl)
          · exact ⟨Or.inl h2.1, h2.2⟩
          · exact ⟨Or.inr rfl, h1⟩
        · rintro ⟨h2 | h2, h3⟩
          · exact Or.inl ⟨h2, h3⟩
          · exact Or.inr h2
      · rw [h.mask w hx, Nat.lt_succ_iff_lt_or_eq]
        constructor
        · exact fun h2 => ⟨Or.inl h2.1, h2.2⟩
        · rintro ⟨h2 | rfl, h3⟩
          · exact ⟨h2, h3⟩
          · exact absurd h3 h1.ne'
    · obtain ⟨u, hu, h1, v, hv, h2, h3, rfl⟩ := mem_cutRays.1 hw
      have hbu : 0 < rowForm m (r s) (toVec m u.1) := by rw [rowForm_toVec _ (h.len u hu)]; exact_mod_cast h1
      have hbv : rowForm m (r s) (toVec m v.1) < 0 := by rw [rowForm_toVec _ (h.len v hv)]; exact_mod_cast h2
      obtain ⟨h4, t, ht, h5⟩ := newRay_spec (r s) (h.len _ hu) (h.len _ hv)
      have hnew : ∀ i, dot (r i) (newRay (r s) u.1 v.1) = 0 ↔
          rowForm m (r i) (cutRay (rowForm m (r s)) (toVec m u.1) (toVec m v.1)) = 0 := fun i => by
        rw [← Int.cast_eq_zero (α := ℝ), ← rowForm_toVec _ h4, h5, map_smul, smul_eq_mul, mul_eq_zero,
          or_iff_right ht.ne']
      rw [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, bit, h.mask u hu, h.mask v hv,
        Nat.lt_succ_iff_lt_or_eq, hnew]
      have tight : i < s → (rowForm m (r i) (cutRay (rowForm m (r s)) (toVec m u.1) (toVec m v.1)) = 0 ↔
          dot (r i) u.1 = 0 ∧ dot (r i) v.1 = 0) := fun hi => by
        rw [cutRay_tight_iff h.rays (old u hu) (old v hv) hbu hbv (mem_image_of_mem _ (mem_range.2 hi)),
          rowForm_toVec _ (h.len u hu), rowForm_toVec _ (h.len v hv), Int.cast_eq_zero, Int.cast_eq_zero]
      constructor
      · rintro (⟨h6, h7⟩ | rfl)
        · exact ⟨Or.inl h6.1, (tight h6.1).2 ⟨h6.2, h7.2⟩⟩
        · exact ⟨Or.inr rfl, apply_cutRay_self _ _ _⟩
      · rintro ⟨h6 | h6, h7⟩
        · have h8 := (tight h6).1 h7
          exact Or.inl ⟨⟨h6, h8.1⟩, h6, h8.2⟩
        · exact Or.inr h6

end Step

theorem RunState.run {m : ℕ} {r : ℕ → List ℤ} : ∀ (rows : List (List ℤ)) (s : ℕ) (V : List (List ℤ × ℕ)),
    (∀ i, i < rows.length → rows.getD i [] = r (s + i)) → RunState m r s V →
    RunState m r (s + rows.length) (runRays rows s V)
  | [], s, V, _, h => h
  | b :: rows, s, V, hr, h => by
    have h1 : b = r s := by simpa using hr 0 (by simp)
    have h2 := RunState.run rows (s + 1) (keepRays b s V ++ cutRays b s V)
      (fun i hi => by have := hr (i + 1) (by simpa using hi); rw [List.getD_cons_succ] at this; rw [this]; congr 1; omega)
      (h1 ▸ h.step)
    rw [runRays, List.length_cons, show s + (rows.length + 1) = s + 1 + rows.length by omega]
    exact h2

theorem maskOf_testBit : ∀ (s : ℕ) (B : List (List ℤ)) (d : List ℤ) (i : ℕ), (maskOf s B d).testBit i = true ↔
    s ≤ i ∧ i < s + B.length ∧ dot (B.getD (i - s) []) d = 0
  | s, [], d, i => by simp only [maskOf, Nat.zero_testBit, List.length_nil]; constructor <;> intro h <;> [simp at h; omega]
  | s, b :: B, d, i => by
    rw [maskOf, Nat.testBit_or, Bool.or_eq_true, maskOf_testBit (s + 1) B d i, List.length_cons]
    have h1 : (if dot b d = 0 then 2 ^ s else 0).testBit i = true ↔ i = s ∧ dot b d = 0 := by
      split
      · rename_i h; rw [Nat.testBit_two_pow]; simp [h, eq_comm]
      · rename_i h; simp [h]
    rw [h1]
    rcases lt_trichotomy i s with h | rfl | h
    · constructor
      · rintro (h2 | h2) <;> omega
      · intro h2; omega
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j, i = s + (j + 1) := ⟨i - s - 1, by omega⟩
      rw [show s + (j + 1) - s = j + 1 by omega, List.getD_cons_succ, show s + (j + 1) - (s + 1) = j by omega]
      constructor
      · rintro (h2 | h2)
        · omega
        · exact ⟨by omega, by omega, h2.2.2⟩
      · intro h2; exact Or.inr ⟨by omega, by omega, h2.2.2⟩

/-- The first rays satisfy the invariant. -/
theorem runState_base {m : ℕ} {B D : List (List ℤ)} {t : List ℕ} {c : ℕ} (h : baseCheck m B D t c = true)
    (r : ℕ → List ℤ) (hr : ∀ i, i < m → r i = B.getD i []) : RunState m r m (baseRays B D) := by
  classical
  simp only [baseCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hB, hD⟩, hc⟩, hlen⟩, hdual⟩, hid⟩ := h
  have hlen' : ∀ j, j < m → (D.getD j []).length = m := fun j hj => by
    rw [List.getD_eq_getElem _ _ (hD ▸ hj)]; exact hlen _ (List.getElem_mem _)
  have hdiag : ∀ i, i < m → 0 < dot (r i) (D.getD i []) := fun i hi => by
    have := hdual i hi i hi
    rw [ite_eq_left rfl, decide_eq_true_eq] at this
    rwa [hr i hi]
  have hoff : ∀ i, i < m → ∀ j, j < m → i ≠ j → dot (r i) (D.getD j []) = 0 := fun i hi j hj hij => by
    have := hdual i hi j hj
    rw [ite_eq_right hij, decide_eq_true_eq] at this
    rwa [hr i hi]
  have hmem : ∀ w, w ∈ baseRays B D ↔ ∃ j, j < m ∧ w = (D.getD j [], maskOf 0 B (D.getD j [])) := fun w => by
    rw [baseRays, List.mem_map]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
      exact ⟨j, hD ▸ hj, by rw [List.getD_eq_getElem _ _ hj]⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨D.getD j [], by rw [List.getD_eq_getElem _ _ (hD ▸ hj)]; exact List.getElem_mem _, rfl⟩
  have hmem' : ∀ x, x ∈ ((baseRays B D).map fun w => toVec m w.1).toFinset ↔ ∃ j, j < m ∧ x = toVec m (D.getD j []) :=
    fun x => by
      rw [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨j, hj, rfl⟩ := (hmem w).1 hw
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨_, (hmem _).2 ⟨j, hj, rfl⟩, rfl⟩
  -- the rows and the dual vectors give back every vector
  have hx : ∀ x : Fin m → ℝ, x = ∑ i ∈ Finset.range m,
      ((t.getD i 0 : ℝ) * rowForm m (r i) x / c) • toVec m (D.getD i []) := fun x => by
    funext k
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, rowForm_apply, toVec]
    have h1 : ∀ l : Fin m, ∑ i ∈ Finset.range m, (t.getD i 0 : ℝ) * (((D.getD i []).getD k 0 : ℤ) : ℝ) *
        (((r i).getD l 0 : ℤ) : ℝ) = if k = l then (c : ℝ) else 0 := fun l => by
      have h2 := hid k.1 k.2 l.1 l.2
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at h2
      have h3 := congrArg (Int.cast (R := ℝ)) h2
      push_cast at h3
      simp only [Fin.ext_iff]
      rw [← h3]
      exact Finset.sum_congr rfl fun i hi => by rw [hr i (mem_range.1 hi)]
    calc x k = (∑ l : Fin m, (if k = l then (c : ℝ) else 0) * x l) / c := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]; field_simp
      _ = _ := by
          simp only [← h1, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hrow : ∀ a, a ∈ (Finset.range m).image (fun i => rowForm m (r i)) ↔ ∃ i, i < m ∧ a = rowForm m (r i) :=
    fun a => by simp [eq_comm]
  refine ⟨⟨fun x hx0 => ?_, fun v hv a ha => ?_, fun u hu v hv huv => ?_, fun x hx0 => ?_⟩, fun w hw => ?_,
    fun w hw i => ?_⟩
  · rw [hx x]
    refine InCone.sum _ _ fun i hi => (InCone.of_mem ((hmem' _).2 ⟨i, mem_range.1 hi, rfl⟩)).smul ?_
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx0 _ ((hrow _).2 ⟨i, mem_range.1 hi, rfl⟩))) (Nat.cast_nonneg _)
  · obtain ⟨j, hj, rfl⟩ := (hmem' v).1 hv
    obtain ⟨i, hi, rfl⟩ := (hrow a).1 ha
    rw [rowForm_toVec _ (hlen' j hj)]
    by_cases hij : i = j
    · subst hij; exact_mod_cast (hdiag i hi).le
    · rw [hoff i hi j hj hij, Int.cast_zero]
  · obtain ⟨i, hi, rfl⟩ := (hmem' u).1 hu
    obtain ⟨j, hj, rfl⟩ := (hmem' v).1 hv
    by_cases hij : j = i
    · rw [hij]
    · have h1 := huv _ ((hrow _).2 ⟨j, hj, rfl⟩) (by
        rw [rowForm_toVec _ (hlen' i hi), hoff j hj i hi hij, Int.cast_zero])
      rw [rowForm_toVec _ (hlen' j hj), Int.cast_eq_zero] at h1
      exact absurd h1 (hdiag j hj).ne'
  · rw [hx x]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hx0 _ ((hrow _).2 ⟨i, mem_range.1 hi, rfl⟩), mul_zero, zero_div, zero_smul]
  · obtain ⟨j, hj, rfl⟩ := (hmem w).1 hw
    exact hlen' j hj
  · obtain ⟨j, hj, rfl⟩ := (hmem w).1 hw
    rw [maskOf_testBit, zero_add, hB, Nat.sub_zero]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, by rwa [hr i h1]⟩
    · rintro ⟨h1, h2⟩; exact ⟨Nat.zero_le _, h1, by rwa [hr i h1] at h2⟩

/-- **The program is correct.** If all rows of `B` and `rows` are nonnegative at `x`, then `x` is a combination of the
listed rays with nonnegative coefficients. -/
theorem inCone_run {m : ℕ} {B D : List (List ℤ)} {t : List ℕ} {c : ℕ} (h : baseCheck m B D t c = true)
    (rows : List (List ℤ)) (x : Fin m → ℝ) (hx : ∀ a ∈ B ++ rows, 0 ≤ rowForm m a x) :
    ∃ V : Finset (Fin m → ℝ), InCone V x ∧ ∀ v ∈ V, ∃ w ∈ runRays rows m (baseRays B D), v = toVec m w.1 := by
  classical
  have hB : B.length = m := by
    simp only [baseCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1
  have h1 : RunState m (fun i => (B ++ rows).getD i []) (m + rows.length) (runRays rows m (baseRays B D)) := by
    refine RunState.run rows m _ (fun i hi => ?_) (runState_base h _ fun i hi => ?_)
    · rw [← hB, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    · rw [List.getD_append _ _ _ _ (hB.symm ▸ hi)]
  refine ⟨_, h1.rays.gen x fun a ha => ?_, fun v hv => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    have h2 : i < (B ++ rows).length := by rw [List.length_append, hB]; exact mem_range.1 hi
    rw [List.getD_eq_getElem _ _ h2]
    exact hx _ (List.getElem_mem _)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
    exact ⟨w, hw, rfl⟩

theorem runRays_length {m : ℕ} {B D : List (List ℤ)} {t : List ℕ} {c : ℕ} (h : baseCheck m B D t c = true)
    (rows : List (List ℤ)) : ∀ w ∈ runRays rows m (baseRays B D), w.1.length = m := by
  have hB : B.length = m := by
    simp only [baseCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1
  have h1 : RunState m (fun i => (B ++ rows).getD i []) (m + rows.length) (runRays rows m (baseRays B D)) := by
    refine RunState.run rows m _ (fun i hi => ?_) (runState_base h _ fun i hi => ?_)
    · rw [← hB, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    · rw [List.getD_append _ _ _ _ (hB.symm ▸ hi)]
  exact h1.len

end ConsistentRankingLawsEveryFixedFractionBelowOne
