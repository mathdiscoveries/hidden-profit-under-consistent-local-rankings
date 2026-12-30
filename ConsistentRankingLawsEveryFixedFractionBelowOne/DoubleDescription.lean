/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Field.Basic

/-!
# One step of the double description method

A pointed cone is given by finitely many linear inequalities `0 ≤ a x`, for `a ∈ A`, and `V` is a list of its extreme rays.
One further inequality `0 ≤ b x` cuts the cone. The new extreme rays are the old ones on the nonnegative side and one
combination for each adjacent pair of rays on opposite sides. Two distinct rays are adjacent if no third ray is tight on
all inequalities that are tight on both.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- `x` is a combination of the elements of `V` with nonnegative coefficients. -/
def InCone (V : Finset E) (x : E) : Prop := ∃ c : E → ℝ, (∀ v, 0 ≤ c v) ∧ ∑ v ∈ V, c v • v = x

theorem InCone.of_mem {V : Finset E} {v : E} (h : v ∈ V) : InCone V v := by
  classical
  exact ⟨fun w => if w = v then 1 else 0, fun w => by
    by_cases h' : w = v <;> simp [h'], by simp [ite_smul, h]⟩

theorem InCone.add {V : Finset E} {x y : E} (hx : InCone V x) (hy : InCone V y) : InCone V (x + y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  exact ⟨fun v => c v + d v, fun v => add_nonneg (hc v) (hd v), by simp [add_smul, Finset.sum_add_distrib]⟩

theorem InCone.smul {V : Finset E} {x : E} {s : ℝ} (hs : 0 ≤ s) (hx : InCone V x) : InCone V (s • x) := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨fun v => s * c v, fun v => mul_nonneg hs (hc v), by simp [mul_smul, Finset.smul_sum]⟩

theorem InCone.zero (V : Finset E) : InCone V 0 := ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

theorem InCone.sum {V : Finset E} {ι : Type} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, InCone V (f i)) :
    InCone V (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InCone.zero V
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- A linear functional that is nonnegative on `V` is nonnegative on the cone. -/
theorem InCone.nonneg {V : Finset E} {x : E} (hx : InCone V x) (f : E →ₗ[ℝ] ℝ) (hf : ∀ v ∈ V, 0 ≤ f v) : 0 ≤ f x := by
  obtain ⟨c, hc, rfl⟩ := hx
  rw [map_sum]
  exact Finset.sum_nonneg fun v hv => by
    rw [map_smul, smul_eq_mul]; exact mul_nonneg (hc v) (hf v hv)

/-- No third member of `V` is tight on all the inequalities that are tight on both `u` and `v`. -/
def AdjacentRays (A : Finset (E →ₗ[ℝ] ℝ)) (V : Finset E) (u v : E) : Prop :=
  ∀ g ∈ V, (∀ a ∈ A, a u = 0 → a v = 0 → a g = 0) → g = u ∨ g = v

/-- `V` generates the pointed cone given by the inequalities `A` and lies in it, and the sets of tight inequalities of two
distinct members of `V` are never contained in one another. -/
structure IsRayList (A : Finset (E →ₗ[ℝ] ℝ)) (V : Finset E) : Prop where
  gen : ∀ x, (∀ a ∈ A, 0 ≤ a x) → InCone V x
  sound : ∀ v ∈ V, ∀ a ∈ A, 0 ≤ a v
  incomparable : ∀ u ∈ V, ∀ v ∈ V, (∀ a ∈ A, a u = 0 → a v = 0) → u = v
  pointed : ∀ x, (∀ a ∈ A, a x = 0) → x = 0

open Classical in
/-- The number of inequalities that are not tight at `p`. -/
def looseCount (A : Finset (E →ₗ[ℝ] ℝ)) (p : E) : ℕ := (A.filter fun a => a p ≠ 0).card

/-- Subtract the largest possible multiple of `z` from `p`, inside the cone. -/
theorem exists_subtract (A : Finset (E →ₗ[ℝ] ℝ)) (p z : E) (hp : ∀ a ∈ A, 0 ≤ a p) (hz : ∀ a ∈ A, 0 ≤ a z)
    (hpz : ∀ a ∈ A, a p = 0 → a z = 0) (hz0 : ∃ a ∈ A, a z ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ (∀ a ∈ A, 0 ≤ a (p - s • z)) ∧ (∀ a ∈ A, a p = 0 → a (p - s • z) = 0) ∧
      looseCount A (p - s • z) < looseCount A p := by
  classical
  let F := A.filter fun a => a z ≠ 0
  have hF : F.Nonempty := by
    obtain ⟨a, ha, h⟩ := hz0
    exact ⟨a, mem_filter.2 ⟨ha, h⟩⟩
  have hFz : ∀ a ∈ F, 0 < a z := fun a ha =>
    lt_of_le_of_ne (hz a (mem_filter.1 ha).1) (mem_filter.1 ha).2.symm
  have hFp : ∀ a ∈ F, 0 < a p := fun a ha =>
    lt_of_le_of_ne (hp a (mem_filter.1 ha).1) fun h => (mem_filter.1 ha).2 (hpz a (mem_filter.1 ha).1 h.symm)
  obtain ⟨b, hb, hmin⟩ := F.exists_min_image (fun a => a p / a z) hF
  have hval : ∀ a : E →ₗ[ℝ] ℝ, a (p - (b p / b z) • z) = a p - b p / b z * a z := fun a => by
    rw [map_sub, map_smul, smul_eq_mul]
  have htight : ∀ a ∈ A, a p = 0 → a (p - (b p / b z) • z) = 0 := fun a ha h => by
    rw [hval, h, hpz a ha h]; ring
  have hb0 : b (p - (b p / b z) • z) = 0 := by
    rw [hval, div_mul_cancel₀ _ (hFz b hb).ne', sub_self]
  refine ⟨b p / b z, div_pos (hFp b hb) (hFz b hb), fun a ha => ?_, htight, ?_⟩
  · rw [hval]
    by_cases h : a z = 0
    · rw [h, mul_zero, sub_zero]; exact hp a ha
    · have h1 := hmin a (mem_filter.2 ⟨ha, h⟩)
      have h2 : 0 < a z := hFz a (mem_filter.2 ⟨ha, h⟩)
      have h3 := (le_div_iff₀ h2).1 h1
      linarith
  · refine Finset.card_lt_card ⟨fun a ha => ?_, fun h => ?_⟩
    · rw [mem_filter] at ha ⊢
      exact ⟨ha.1, fun h => ha.2 (htight a ha.1 h)⟩
    · have h1 : b ∈ A.filter fun a => a p ≠ 0 := mem_filter.2 ⟨(mem_filter.1 hb).1, (hFp b hb).ne'⟩
      exact (mem_filter.1 (h h1)).2 hb0

variable {A : Finset (E →ₗ[ℝ] ℝ)} {V : Finset E} (h : IsRayList A V) (b : E →ₗ[ℝ] ℝ)

/-- The combination of `u` and `v` on the hyperplane `b = 0`. -/
def cutRay (u v : E) : E := b u • v - b v • u

theorem apply_cutRay (a : E →ₗ[ℝ] ℝ) (u v : E) : a (cutRay b u v) = b u * a v - b v * a u := by
  rw [cutRay, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem apply_cutRay_self (u v : E) : b (cutRay b u v) = 0 := by rw [apply_cutRay]; ring

variable {b}

include h in
theorem cutRay_tight_iff {u v : E} (hu : u ∈ V) (hv : v ∈ V) (hbu : 0 < b u) (hbv : b v < 0)
    {a : E →ₗ[ℝ] ℝ} (ha : a ∈ A) : a (cutRay b u v) = 0 ↔ a u = 0 ∧ a v = 0 := by
  have h1 := h.sound u hu a ha
  have h2 := h.sound v hv a ha
  rw [apply_cutRay]
  constructor
  · intro h3
    have h4 : 0 ≤ b u * a v := mul_nonneg hbu.le h2
    have h5 : 0 ≤ -b v * a u := mul_nonneg (by linarith) h1
    have h6 : b u * a v = 0 := by linarith
    have h7 : b v * a u = 0 := by linarith
    exact ⟨(mul_eq_zero.1 h7).resolve_left hbv.ne, (mul_eq_zero.1 h6).resolve_left hbu.ne'⟩
  · rintro ⟨h3, h4⟩; rw [h3, h4]; ring

include h in
theorem cutRay_nonneg {u v : E} (hu : u ∈ V) (hv : v ∈ V) (hbu : 0 < b u) (hbv : b v < 0)
    {a : E →ₗ[ℝ] ℝ} (ha : a ∈ A) : 0 ≤ a (cutRay b u v) := by
  rw [apply_cutRay]
  have h4 : 0 ≤ b u * a v := mul_nonneg hbu.le (h.sound v hv a ha)
  have h5 : 0 ≤ -b v * a u := mul_nonneg (by linarith) (h.sound u hu a ha)
  linarith

include h in
/-- Extreme rays are not combinations of other rays. -/
theorem eq_of_eq_combination {w g e : E} (hw : w ∈ V) (hg : g ∈ V) (he : e ∈ V) {κ μ : ℝ} (hκ : 0 < κ)
    (hc : w = κ • g + μ • e) : g = w := by
  have hval : ∀ a : E →ₗ[ℝ] ℝ, a w = κ * a g + μ * a e := fun a => by
    rw [hc, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases le_or_gt 0 μ with hμ | hμ
  · refine (h.incomparable w hw g hg fun a ha h0 => ?_).symm
    have h1 := hval a
    have h2 := mul_nonneg hκ.le (h.sound g hg a ha)
    have h3 := mul_nonneg hμ (h.sound e he a ha)
    have h4 : κ * a g = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_left hκ.ne'
  · refine h.incomparable g hg w hw fun a ha h0 => ?_
    have h1 := hval a
    rw [h0, mul_zero, zero_add] at h1
    have h2 := h.sound w hw a ha
    have h3 := mul_nonneg (neg_nonneg.2 hμ.le) (h.sound e he a ha)
    linarith

/-- Two different directions in one face: `z` is a combination of points on smaller faces. -/
theorem inCone_of_two_directions (h : IsRayList A V) {V' : Finset E} {z z' : E} (hz : ∀ a ∈ A, 0 ≤ a z)
    (hz' : ∀ a ∈ A, 0 ≤ a z') (hzz' : ∀ a ∈ A, a z = 0 → a z' = 0) (h0 : z ≠ 0) (h0' : z' ≠ 0)
    (hbz : b z = 0) (hbz' : b z' = 0) (hne : ∀ κ : ℝ, 0 < κ → z ≠ κ • z')
    (ih : ∀ y, looseCount A y < looseCount A z → (∀ a ∈ A, 0 ≤ a y) → b y = 0 → InCone V' y) : InCone V' z := by
  classical
  have ex : ∀ y : E, y ≠ 0 → ∃ a ∈ A, a y ≠ 0 := fun y hy => by
    by_contra hcon
    push Not at hcon
    exact hy (h.pointed y hcon)
  obtain ⟨l, hl, hr, -, hlt⟩ := exists_subtract A z z' hz hz' hzz' (ex z' h0')
  have hr1 : InCone V' (z - l • z') := ih _ hlt hr (by rw [map_sub, map_smul, hbz, hbz']; simp)
  have hsub : (A.filter fun a => a z' ≠ 0) ⊆ A.filter fun a => a z ≠ 0 := fun a ha => by
    rw [mem_filter] at ha ⊢
    exact ⟨ha.1, fun h1 => ha.2 (hzz' a ha.1 h1)⟩
  rcases (Finset.card_le_card hsub).lt_or_eq with hc | hc
  · have h2 : InCone V' z' := ih z' hc hz' hbz'
    have := hr1.add (h2.smul hl.le)
    rwa [sub_add_cancel] at this
  · have heq := Finset.eq_of_subset_of_card_le hsub hc.ge
    have hz'z : ∀ a ∈ A, a z' = 0 → a z = 0 := fun a ha h1 => by
      by_contra h2
      have h3 : a ∈ A.filter fun a => a z' ≠ 0 := heq ▸ mem_filter.2 ⟨ha, h2⟩
      exact (mem_filter.1 h3).2 h1
    obtain ⟨m, hm, hr', -, hlt'⟩ := exists_subtract A z' z hz' hz hz'z (ex z h0)
    have hr2 : InCone V' (z' - m • z) := ih _ (hlt'.trans_eq hc) hr'
      (by rw [map_sub, map_smul, hbz, hbz']; simp)
    have hsum : (z - l • z') + l • (z' - m • z) = (1 - l * m) • z := by module
    obtain ⟨a, ha, haz⟩ := ex z h0
    have hapos : 0 < a z := lt_of_le_of_ne (hz a ha) haz.symm
    have h1 : 0 ≤ (1 - l * m) * a z := by
      have h2 := congrArg a hsum
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
      rw [← h2]
      exact add_nonneg (hr a ha) (mul_nonneg hl.le (hr' a ha))
    have h2 : 0 ≤ 1 - l * m := nonneg_of_mul_nonneg_left h1 hapos
    rcases h2.lt_or_eq with h3 | h3
    · have h4 := (hr1.add (hr2.smul hl.le)).smul (inv_nonneg.2 h2)
      rwa [hsum, smul_smul, inv_mul_cancel₀ h3.ne', one_smul] at h4
    · exfalso
      refine hne l hl (sub_eq_zero.1 (h.pointed _ fun a ha => ?_))
      have h5 := congrArg a hsum
      rw [← h3, zero_smul, map_zero, map_add, map_smul, smul_eq_mul] at h5
      have h6 := hr a ha
      have h7 := mul_nonneg hl.le (hr' a ha)
      linarith

/-- **One step of the method.** The list `V'` has the old rays with `0 ≤ b` and, for each adjacent pair of rays on
opposite sides, one positive multiple `ζ u v` of the combination on the hyperplane `b = 0`. -/
theorem IsRayList.step (h : IsRayList A V) [DecidableEq (E →ₗ[ℝ] ℝ)] (ζ : E → E → E)
    (hζ : ∀ u ∈ V, ∀ v ∈ V, 0 < b u → b v < 0 → ∃ s : ℝ, 0 < s ∧ ζ u v = s • cutRay b u v) (V' : Finset E)
    (hV' : ∀ w, w ∈ V' ↔ (w ∈ V ∧ 0 ≤ b w) ∨
      ∃ u ∈ V, ∃ v ∈ V, 0 < b u ∧ b v < 0 ∧ AdjacentRays A V u v ∧ w = ζ u v) :
    IsRayList (insert b A) V' := by
  classical
  have ex : ∀ y : E, y ≠ 0 → ∃ a ∈ A, a y ≠ 0 := fun y hy => by
    by_contra hcon
    push Not at hcon
    exact hy (h.pointed y hcon)
  have cut_ne : ∀ u ∈ V, ∀ v ∈ V, 0 < b u → b v < 0 → cutRay b u v ≠ 0 := fun u hu v hv hbu hbv h0 => by
    have h1 : u = 0 := h.pointed u fun a ha =>
      ((cutRay_tight_iff h hu hv hbu hbv ha).1 (by rw [h0, map_zero])).1
    rw [h1, map_zero] at hbu
    exact lt_irrefl _ hbu
  have cut_mem : ∀ u ∈ V, ∀ v ∈ V, 0 < b u → b v < 0 → AdjacentRays A V u v → InCone V' (cutRay b u v) :=
    fun u hu v hv hbu hbv hadj => by
      obtain ⟨s, hs, h1⟩ := hζ u hu v hv hbu hbv
      have h2 : InCone V' (ζ u v) := .of_mem ((hV' _).2 (Or.inr ⟨u, hu, v, hv, hbu, hbv, hadj, rfl⟩))
      have h3 := h2.smul (inv_nonneg.2 hs.le)
      rwa [h1, smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h3
  have main : ∀ n : ℕ, ∀ p, looseCount A p = n → (∀ a ∈ A, 0 ≤ a p) → 0 ≤ b p → InCone V' p := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p hn hp hbp
    obtain ⟨c, hc, hcp⟩ := h.gen p hp
    have hval : ∀ a : E →ₗ[ℝ] ℝ, a p = ∑ v ∈ V, c v * a v := fun a => by
      rw [← hcp, map_sum]; exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
    by_cases hall : ∀ v ∈ V, 0 < c v → 0 ≤ b v
    · rw [← hcp]
      refine InCone.sum _ _ fun v hv => ?_
      rcases (hc v).lt_or_eq with h1 | h1
      · exact (InCone.of_mem ((hV' v).2 (Or.inl ⟨hv, hall v hv h1⟩))).smul h1.le
      · rw [← h1, zero_smul]; exact InCone.zero V'
    push Not at hall
    obtain ⟨v, hv, hcv, hbv⟩ := hall
    obtain ⟨u, hu, hcu, hbu⟩ : ∃ u ∈ V, 0 < c u ∧ 0 < b u := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ w ∈ V, c w * b w < 0 := by
        refine Finset.sum_neg' (fun w hw => ?_) ⟨v, hv, mul_neg_of_pos_of_neg hcv hbv⟩
        rcases (hc w).lt_or_eq with h1 | h1
        · exact mul_nonpos_of_nonneg_of_nonpos h1.le (hcon w hw h1)
        · rw [← h1, zero_mul]
      rw [← hval b] at h1
      exact absurd hbp (not_le.2 h1)
    have used : ∀ w ∈ V, 0 < c w → ∀ a ∈ A, a p = 0 → a w = 0 := fun w hw hcw a ha h0 => by
      rw [hval a, Finset.sum_eq_zero_iff_of_nonneg fun w hw => mul_nonneg (hc w) (h.sound w hw a ha)] at h0
      exact (mul_eq_zero.1 (h0 w hw)).resolve_left hcw.ne'
    have hz := fun a ha => cutRay_nonneg h hu hv hbu hbv (a := a) ha
    have hzt := fun a ha => cutRay_tight_iff h hu hv hbu hbv (a := a) ha
    have hz0 := cut_ne u hu v hv hbu hbv
    have hpz : ∀ a ∈ A, a p = 0 → a (cutRay b u v) = 0 := fun a ha h0 =>
      (hzt a ha).2 ⟨used u hu hcu a ha h0, used v hv hcv a ha h0⟩
    have hle : looseCount A (cutRay b u v) ≤ n := by
      rw [← hn]
      refine Finset.card_le_card fun a ha => ?_
      rw [mem_filter] at ha ⊢
      exact ⟨ha.1, fun h1 => ha.2 (hpz a ha.1 h1)⟩
    obtain ⟨s, hs, hr, -, hlt⟩ := exists_subtract A p _ hp hz hpz (ex _ hz0)
    have h1 : InCone V' (p - s • cutRay b u v) := ih _ (hn ▸ hlt) _ rfl hr (by
      rw [map_sub, map_smul, apply_cutRay_self, smul_zero, sub_zero]; exact hbp)
    suffices h2 : InCone V' (cutRay b u v) by
      have := h1.add (h2.smul hs.le)
      rwa [sub_add_cancel] at this
    by_cases hadj : AdjacentRays A V u v
    · exact cut_mem u hu v hv hbu hbv hadj
    have ih' : ∀ y, looseCount A y < looseCount A (cutRay b u v) → (∀ a ∈ A, 0 ≤ a y) → b y = 0 → InCone V' y :=
      fun y hy hy0 hby => ih _ (hy.trans_le hle) y rfl hy0 hby.ge
    unfold AdjacentRays at hadj
    push Not at hadj
    obtain ⟨g, hg, hgt, hgu, hgv⟩ := hadj
    rcases lt_trichotomy (b g) 0 with hbg | hbg | hbg
    · refine inCone_of_two_directions h hz (fun a ha => cutRay_nonneg h hu hg hbu hbg ha) (fun a ha h0 => ?_) hz0
        (cut_ne u hu g hg hbu hbg) (apply_cutRay_self b u v) (apply_cutRay_self b u g) (fun κ hκ he => ?_) ih'
      · have h2 := (hzt a ha).1 h0
        exact (cutRay_tight_iff h hu hg hbu hbg ha).2 ⟨h2.1, hgt a ha h2.1 h2.2⟩
      · refine hgv (eq_of_eq_combination h hv hg hu (κ := κ) (μ := (b v - κ * b g) / b u) hκ ?_)
        have h2 : b u • v = b u • (κ • g + ((b v - κ * b g) / b u) • u) := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbu.ne']
          have h3 : b u • v = κ • cutRay b u g + b v • u := by rw [← he, cutRay, sub_add_cancel]
          rw [h3, cutRay]; module
        simpa only [inv_smul_smul₀ hbu.ne'] using congrArg ((b u)⁻¹ • ·) h2
    · have hgV : InCone V' g := .of_mem ((hV' g).2 (Or.inl ⟨hg, hbg.ge⟩))
      have hg0 : g ≠ 0 := fun h0 => hgu (h.incomparable g hg u hu fun a ha _ => by
        have h2 : g = v := h.incomparable v hv g hg (fun a _ _ => by rw [h0, map_zero]) |>.symm
        exact absurd h2 hgv)
      obtain ⟨l, hl, hr2, -, hlt2⟩ := exists_subtract A _ g hz (h.sound g hg)
        (fun a ha h0 => hgt a ha ((hzt a ha).1 h0).1 ((hzt a ha).1 h0).2) (ex g hg0)
      have h2 := (ih' _ hlt2 hr2 (by rw [map_sub, map_smul, apply_cutRay_self, hbg]; simp)).add (hgV.smul hl.le)
      rwa [sub_add_cancel] at h2
    · refine inCone_of_two_directions h hz (fun a ha => cutRay_nonneg h hg hv hbg hbv ha) (fun a ha h0 => ?_) hz0
        (cut_ne g hg v hv hbg hbv) (apply_cutRay_self b u v) (apply_cutRay_self b g v) (fun κ hκ he => ?_) ih'
      · have h2 := (hzt a ha).1 h0
        exact (cutRay_tight_iff h hg hv hbg hbv ha).2 ⟨hgt a ha h2.1 h2.2, h2.2⟩
      · refine hgu (eq_of_eq_combination h hu hg hv (κ := κ) (μ := (b u - κ * b g) / b v) hκ ?_)
        have h2 : b v • u = b v • (κ • g + ((b u - κ * b g) / b v) • v) := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbv.ne]
          have h3 : b v • u = b u • v - κ • cutRay b g v := by rw [← he, cutRay, sub_sub_cancel]
          rw [h3, cutRay]; module
        simpa only [inv_smul_smul₀ hbv.ne] using congrArg ((b v)⁻¹ • ·) h2
  have new_tight : ∀ u ∈ V, ∀ v ∈ V, 0 < b u → b v < 0 → ∀ a ∈ A, (a (ζ u v) = 0 ↔ a u = 0 ∧ a v = 0) :=
    fun u hu v hv hbu hbv a ha => by
      obtain ⟨s, hs, h1⟩ := hζ u hu v hv hbu hbv
      rw [h1, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hs.ne']
      exact cutRay_tight_iff h hu hv hbu hbv ha
  have new_zero : ∀ u ∈ V, ∀ v ∈ V, 0 < b u → b v < 0 → b (ζ u v) = 0 := fun u hu v hv hbu hbv => by
    obtain ⟨s, hs, h1⟩ := hζ u hu v hv hbu hbv
    rw [h1, map_smul, apply_cutRay_self, smul_zero]
  refine ⟨fun x hx => ?_, fun w hw a ha => ?_, fun w hw y hy hwy => ?_, fun x hx => ?_⟩
  · exact main _ x rfl (fun a ha => hx a (mem_insert_of_mem ha)) (hx b (mem_insert_self b A))
  · rcases (hV' w).1 hw with ⟨h1, h2⟩ | ⟨u, hu, v, hv, hbu, hbv, -, rfl⟩
    · rcases mem_insert.1 ha with rfl | ha
      · exact h2
      · exact h.sound w h1 a ha
    · rcases mem_insert.1 ha with rfl | ha
      · exact (new_zero u hu v hv hbu hbv).ge
      · obtain ⟨s, hs, h1⟩ := hζ u hu v hv hbu hbv
        rw [h1, map_smul, smul_eq_mul]
        exact mul_nonneg hs.le (cutRay_nonneg h hu hv hbu hbv ha)
  · have hA : ∀ a ∈ A, a w = 0 → a y = 0 := fun a ha => hwy a (mem_insert_of_mem ha)
    rcases (hV' w).1 hw with ⟨h1, h2⟩ | ⟨u, hu, v, hv, hbu, hbv, hadj, rfl⟩ <;>
      rcases (hV' y).1 hy with ⟨h3, h4⟩ | ⟨u', hu', v', hv', hbu', hbv', hadj', rfl⟩
    · exact h.incomparable w h1 y h3 hA
    · have h5 : w = u' := h.incomparable w h1 u' hu' fun a ha h0 =>
        ((new_tight u' hu' v' hv' hbu' hbv' a ha).1 (hA a ha h0)).1
      have h6 : w = v' := h.incomparable w h1 v' hv' fun a ha h0 =>
        ((new_tight u' hu' v' hv' hbu' hbv' a ha).1 (hA a ha h0)).2
      rw [← h5, h6] at hbu'
      exact absurd hbu' hbv'.not_gt
    · have h5 : b y = 0 := hwy b (mem_insert_self b A) (new_zero u hu v hv hbu hbv)
      rcases hadj y h3 fun a ha h6 h7 => hA a ha ((new_tight u hu v hv hbu hbv a ha).2 ⟨h6, h7⟩) with h8 | h8
      · rw [← h8, h5] at hbu; exact absurd hbu (lt_irrefl _)
      · rw [← h8, h5] at hbv; exact absurd hbv (lt_irrefl _)
    · have h5 : ∀ a ∈ A, a u = 0 → a v = 0 → a u' = 0 ∧ a v' = 0 := fun a ha h6 h7 =>
        (new_tight u' hu' v' hv' hbu' hbv' a ha).1 (hA a ha ((new_tight u hu v hv hbu hbv a ha).2 ⟨h6, h7⟩))
      have h6 : u' = u := (hadj u' hu' fun a ha h6 h7 => (h5 a ha h6 h7).1).resolve_right fun h8 => by
        rw [h8] at hbu'; exact absurd hbu' hbv.not_gt
      have h7 : v' = v := (hadj v' hv' fun a ha h6 h7 => (h5 a ha h6 h7).2).resolve_left fun h8 => by
        rw [h8] at hbv'; exact absurd hbu hbv'.not_gt
      rw [h6, h7]
  · exact h.pointed x fun a ha => hx a (mem_insert_of_mem ha)

end

end ConsistentRankingLawsEveryFixedFractionBelowOne
