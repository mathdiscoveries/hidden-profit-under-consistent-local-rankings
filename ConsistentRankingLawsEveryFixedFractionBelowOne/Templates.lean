/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.ConeRun
public import ConsistentRankingLawsEveryFixedFractionBelowOne.SignedModel
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Linear scores on matrices of pair probabilities

A matrix `y` has in place `(i, j)` a number for "`i` finishes above `j`". Take a set of matrices that
is closed under renaming the names, and a finite nonempty family of templates, all with `y i j + y j i = 1` for distinct
names. Suppose that each direction from a template to a matrix in the set is a nonnegative combination of directions to
renamed templates. Then for each score with zero diagonal coefficients and each matrix in the set, some renamed template has
a score that is at most the score of the matrix.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-- The value of the linear score with coefficients `c` at the matrix `y`. -/
def value {n : ℕ} (c y : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, c i j * y i j

/-- Rename the names of a matrix. -/
def rename {n : ℕ} (y : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : Fin n → Fin n → ℝ := fun i j => y (σ i) (σ j)

theorem value_rename {n : ℕ} (c y : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    value (rename c σ) (rename y σ) = value c y := by
  unfold value rename
  rw [← Equiv.sum_comp σ fun i => ∑ j, c i j * y i j]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => c (σ i) j * y (σ i) j

/-- A numbering of the pairs `a < b`, both as a list and as a function. -/
structure PairIndex (n m : ℕ) where
  list : List (ℕ × ℕ)
  pr : Fin m → Fin n × Fin n
  length_eq : list.length = m
  getD_eq : ∀ e : Fin m, list.getD e (0, 0) = ((pr e).1.1, (pr e).2.1)
  injective : Function.Injective pr
  image_eq : univ.image pr = univ.filter fun e : Fin n × Fin n => e.1 < e.2

namespace PairIndex

variable {n m : ℕ} (I : PairIndex n m)

theorem lt (e : Fin m) : (I.pr e).1 < (I.pr e).2 := by
  have h : I.pr e ∈ univ.image I.pr := mem_image_of_mem _ (mem_univ e)
  rw [I.image_eq] at h
  exact (mem_filter.1 h).2

theorem exists_pr {a b : Fin n} (h : a < b) : ∃ e, I.pr e = (a, b) := by
  have h1 : (a, b) ∈ univ.image I.pr := by rw [I.image_eq]; exact mem_filter.2 ⟨mem_univ _, h⟩
  obtain ⟨e, -, he⟩ := mem_image.1 h1
  exact ⟨e, he⟩

theorem sum_eq (f : Fin n × Fin n → ℝ) :
    ∑ e ∈ (univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2), f e = ∑ e, f (I.pr e) := by
  rw [← I.image_eq, Finset.sum_image fun _ _ _ _ h => I.injective h]

/-- The coordinates of a matrix: for `a < b` the number for "`b` finishes above `a`". -/
def coords (y : Fin n → Fin n → ℝ) : Fin m → ℝ := fun e => y (I.pr e).2 (I.pr e).1

theorem value_eq (c y : Fin n → Fin n → ℝ) (hc : ∀ i, c i i = 0) (hy : ∀ i j, i ≠ j → y i j + y j i = 1) :
    value c y = (∑ e, c (I.pr e).1 (I.pr e).2) +
      ∑ e, (c (I.pr e).2 (I.pr e).1 - c (I.pr e).1 (I.pr e).2) * I.coords y e := by
  rw [value, sum_sum_eq_sum_lt _ fun i => by rw [hc, zero_mul], I.sum_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := hy _ _ (I.lt e).ne
  rw [coords, show y (I.pr e).1 (I.pr e).2 = 1 - y (I.pr e).2 (I.pr e).1 by linarith]
  ring

/-- **Some renamed template scores at most as much as the given matrix.** -/
theorem exists_template_le {ι : Type} [Fintype ι] [Nonempty ι] (Y : ι → Fin n → Fin n → ℝ)
    (hY : ∀ r i j, i ≠ j → Y r i j + Y r j i = 1) (S : Set (Fin n → Fin n → ℝ))
    (hS : ∀ y ∈ S, ∀ σ, rename y σ ∈ S) (hswap : ∀ y ∈ S, ∀ i j, i ≠ j → y i j + y j i = 1)
    (cone : ∀ r, ∀ y ∈ S, ∃ V : Finset (Fin m → ℝ), InCone V (I.coords y - I.coords (Y r)) ∧
      ∀ v ∈ V, ∃ r' τ, ∃ t : ℝ, 0 < t ∧ v = t • (I.coords (rename (Y r') τ) - I.coords (Y r)))
    (c : Fin n → Fin n → ℝ) (hc : ∀ i, c i i = 0) {y : Fin n → Fin n → ℝ} (hy : y ∈ S) :
    ∃ r σ, value c (rename (Y r) σ) ≤ value c y := by
  classical
  obtain ⟨⟨r, σ⟩, -, hmin⟩ := Finset.exists_min_image (univ : Finset (ι × Equiv.Perm (Fin n)))
    (fun x => value c (rename (Y x.1) x.2)) univ_nonempty
  refine ⟨r, σ, ?_⟩
  have back : ∀ z : Fin n → Fin n → ℝ, value (rename c σ.symm) z = value c (rename z σ) := fun z => by
    rw [← value_rename (rename c σ.symm) z σ]
    congr 1
    funext i j; simp [rename]
  have hcs : ∀ i, rename c σ.symm i i = 0 := fun i => hc _
  have hy' := hS y hy σ.symm
  obtain ⟨V, hV, hV'⟩ := cone r _ hy'
  let g : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    ∑ e, (rename c σ.symm (I.pr e).2 (I.pr e).1 - rename c σ.symm (I.pr e).1 (I.pr e).2) • LinearMap.proj e
  have hg : ∀ x, g x = ∑ e, (rename c σ.symm (I.pr e).2 (I.pr e).1 - rename c σ.symm (I.pr e).1 (I.pr e).2) * x e :=
    fun x => by simp [g, LinearMap.sum_apply]
  have hval : ∀ z z' : Fin n → Fin n → ℝ, (∀ i j, i ≠ j → z i j + z j i = 1) → (∀ i j, i ≠ j → z' i j + z' j i = 1) →
      g (I.coords z - I.coords z') = value (rename c σ.symm) z - value (rename c σ.symm) z' := fun z z' hz hz' => by
    rw [map_sub, hg, hg, I.value_eq _ z hcs hz, I.value_eq _ z' hcs hz']; ring
  have h0 := hV.nonneg g fun v hv => by
    obtain ⟨r', τ, t, ht, rfl⟩ := hV' v hv
    rw [map_smul, smul_eq_mul, hval (rename (Y r') τ) _ (fun i j hij => hY r' _ _ (τ.injective.ne hij)) (hY r),
      back, back]
    refine mul_nonneg ht.le (sub_nonneg.2 ?_)
    exact hmin (r', σ.trans τ) (mem_univ _)
  rw [hval _ _ (hswap _ hy') (hY r), back, back] at h0
  have h1 : rename (rename y σ.symm) σ = y := by funext i j; simp [rename]
  rw [h1] at h0
  linarith

end PairIndex

/-! ## Matrices that satisfy the triangle inequalities -/

/-- The matrices with `y i j + y j i = 1` and `0 ≤ y i j` for distinct names `i, j`, and with the triangle inequalities for
all triples of distinct names. -/
def triangleSet (n : ℕ) : Set (Fin n → Fin n → ℝ) :=
  {y | (∀ i j, i ≠ j → y i j + y j i = 1) ∧ (∀ i j, i ≠ j → 0 ≤ y i j) ∧
    ∀ i j l, i ≠ j → j ≠ l → i ≠ l → y i l ≤ y i j + y j l}

theorem rename_mem_triangleSet {n : ℕ} {y : Fin n → Fin n → ℝ} (h : y ∈ triangleSet n) (σ : Equiv.Perm (Fin n)) :
    rename y σ ∈ triangleSet n :=
  ⟨fun _ _ hij => h.1 _ _ (σ.injective.ne hij), fun _ _ hij => h.2.1 _ _ (σ.injective.ne hij),
    fun _ _ _ h1 h2 h3 => h.2.2 _ _ _ (σ.injective.ne h1) (σ.injective.ne h2) (σ.injective.ne h3)⟩

/-- The row with entry `s` at the pair `(a, b)`. -/
def unitRow (P : List (ℕ × ℕ)) (s : ℤ) (a b : ℕ) : List ℤ := P.map fun e => if e = (a, b) then s else 0

/-- The row of a triangle `a < b < d` with sign `s`. -/
def triangleRow (P : List (ℕ × ℕ)) (s : ℤ) (a b d : ℕ) : List ℤ :=
  P.map fun e => (if e = (a, b) then s else 0) + (if e = (b, d) then s else 0) - (if e = (a, d) then s else 0)

/-- The test that `0 ≤ r z` follows from the triangle inequalities, for the difference `z` of the coordinates of a matrix
and `x / 2`. -/
def isTightRow (n : ℕ) (P : List (ℕ × ℕ)) (x r : List ℤ) : Bool :=
  (P.any fun e => (decide (r = unitRow P 1 e.1 e.2) && decide (dot r x = 0)) ||
    (decide (r = unitRow P (-1) e.1 e.2) && decide (dot r x = -2))) ||
  (List.range n).any fun a => (List.range n).any fun b => (List.range n).any fun d =>
    decide (a < b) && decide (b < d) && ((decide (r = triangleRow P 1 a b d) && decide (dot r x = 0)) ||
      (decide (r = triangleRow P (-1) a b d) && decide (dot r x = -2)))

section Rows

variable {n m : ℕ} (I : PairIndex n m)

theorem PairIndex.rowForm_map (F : ℕ × ℕ → ℤ) (z : Fin m → ℝ) :
    rowForm m (I.list.map F) z = ∑ e, (F ((I.pr e).1.1, (I.pr e).2.1) : ℝ) * z e := by
  rw [rowForm_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he : e.1 < I.list.length := I.length_eq.symm ▸ e.2
  have h := I.getD_eq e
  rw [List.getD_eq_getElem _ _ he] at h
  rw [List.getD_eq_getElem _ _ (by simpa using he), List.getElem_map, h]

theorem PairIndex.sum_ite (s : ℤ) {a b : Fin n} (h : a < b) (z : Fin m → ℝ) (y : Fin n → Fin n → ℝ)
    (hz : z = I.coords y) :
    ∑ e, ((if ((I.pr e).1.1, (I.pr e).2.1) = (a.1, b.1) then s else 0 : ℤ) : ℝ) * z e = s * y b a := by
  obtain ⟨e, he⟩ := I.exists_pr h
  rw [Finset.sum_eq_single e]
  · simp [he, hz, coords]
  · intro f _ hf
    rw [ite_eq_right, Int.cast_zero, zero_mul]
    intro h1
    refine hf (I.injective ?_)
    rw [he]
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)
  · exact fun h1 => absurd (mem_univ e) h1

theorem PairIndex.unitRow_coords (s : ℤ) {a b : Fin n} (h : a < b) (y : Fin n → Fin n → ℝ) :
    rowForm m (unitRow I.list s a b) (I.coords y) = s * y b a := by
  rw [unitRow, I.rowForm_map, I.sum_ite s h _ y rfl]

theorem PairIndex.triangleRow_coords (s : ℤ) {a b d : Fin n} (h : a < b) (h' : b < d) (y : Fin n → Fin n → ℝ) :
    rowForm m (triangleRow I.list s a b d) (I.coords y) = s * (y b a + y d b - y d a) := by
  rw [triangleRow, I.rowForm_map]
  simp only [Int.cast_sub, Int.cast_add, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [I.sum_ite s h _ y rfl, I.sum_ite s h' _ y rfl, I.sum_ite s (h.trans h') _ y rfl]
  ring

/-- A row that passes the test is nonnegative at the difference to the matrix with coordinates `x / 2`. -/
theorem PairIndex.nonneg_of_isTightRow {x r : List ℤ} (hx : x.length = m) (h : isTightRow n I.list x r = true)
    {y : Fin n → Fin n → ℝ} (hy : y ∈ triangleSet n) {z : Fin m → ℝ} (hz : z = (1 / 2 : ℝ) • toVec m x) :
    0 ≤ rowForm m r (I.coords y - z) := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hrz : rowForm m r z = (dot r x : ℤ) / 2 := by rw [hz, map_smul, rowForm_toVec r hx, smul_eq_mul]; ring
  rw [map_sub, hrz]
  simp only [isTightRow, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, List.mem_range] at h
  rcases h with ⟨e, he, h⟩ | ⟨a, ha, b, hb, d, hd, ⟨hab, hbd⟩, h⟩
  · obtain ⟨j, hj, he'⟩ := List.getElem_of_mem he
    have h4 := I.getD_eq ⟨j, I.length_eq ▸ hj⟩
    rw [List.getD_eq_getElem _ _ hj, he'] at h4
    have hlt := I.lt ⟨j, I.length_eq ▸ hj⟩
    subst h4
    have h5 := h1 _ _ hlt.ne
    have h6 := h2 _ _ hlt.ne
    have h7 := h2 _ _ hlt.ne'
    rcases h with ⟨rfl, h0⟩ | ⟨rfl, h0⟩ <;> rw [h0, I.unitRow_coords _ hlt] <;> push_cast <;> linarith
  · have h5 : (⟨a, ha⟩ : Fin n) < ⟨b, hb⟩ := hab
    have h6 : (⟨b, hb⟩ : Fin n) < ⟨d, hd⟩ := hbd
    have h7 := h3 _ _ _ h5.ne h6.ne (h5.trans h6).ne
    have h8 := h3 _ _ _ h6.ne' h5.ne' (h5.trans h6).ne'
    have h9 := h1 _ _ h5.ne
    have h10 := h1 _ _ h6.ne
    have h11 := h1 _ _ (h5.trans h6).ne
    rcases h with ⟨rfl, h0⟩ | ⟨rfl, h0⟩ <;>
      rw [h0, I.triangleRow_coords _ h5 h6] <;> push_cast <;> linarith

end Rows

/-! ## Permutations and templates as lists -/

/-- The test that a list is a permutation of `0, …, n - 1`. -/
def isPermList (n : ℕ) (p : List ℕ) : Bool := decide (p.length = n) && (p.all fun i => decide (i < n)) &&
  (List.range n).all fun i => p.any fun j => Nat.beq i j

theorem exists_perm_of_isPermList {n : ℕ} {p : List ℕ} (h : isPermList n p = true) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, (σ i).1 = p.getD i 0 := by
  simp only [isPermList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.any_eq_true,
    Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h4 : ∀ i : Fin n, p.getD i 0 < n := fun i => by
    rw [List.getD_eq_getElem _ _ (h1.symm ▸ i.2)]; exact h2 _ (List.getElem_mem _)
  let f : Fin n → Fin n := fun i => ⟨p.getD i 0, h4 i⟩
  have hf : Function.Surjective f := fun i => by
    obtain ⟨j, hj, hij⟩ := h3 i.1 i.2
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hj
    refine ⟨⟨l, h1 ▸ hl⟩, Fin.ext ?_⟩
    simp only [f, List.getD_eq_getElem _ _ hl]
    exact hij.symm
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.1 hf), fun i => rfl⟩

/-- Twice the entry of a template. -/
def entry (X : List (List ℤ)) (i j : ℕ) : ℤ := (X.getD i []).getD j 0

/-- The matrix of a template, whose list has the doubled entries. -/
def ofTemplate (n : ℕ) (X : List (List ℤ)) : Fin n → Fin n → ℝ := fun i j => (entry X i j : ℝ) / 2

/-- Twice the coordinates of a renamed template. -/
def turned (P : List (ℕ × ℕ)) (X : List (List ℤ)) (p : List ℕ) : List ℤ :=
  P.map fun e => entry X (p.getD e.2 0) (p.getD e.1 0)

theorem PairIndex.coords_rename {n m : ℕ} (I : PairIndex n m) (X : List (List ℤ)) {p : List ℕ}
    {σ : Equiv.Perm (Fin n)} (h : ∀ i, (σ i).1 = p.getD i 0) :
    I.coords (rename (ofTemplate n X) σ) = (1 / 2 : ℝ) • toVec m (turned I.list X p) := by
  funext e
  have he : e.1 < I.list.length := I.length_eq.symm ▸ e.2
  have h1 := I.getD_eq e
  rw [List.getD_eq_getElem _ _ he] at h1
  simp only [coords, rename, ofTemplate, toVec, Pi.smul_apply, smul_eq_mul, turned]
  rw [List.getD_eq_getElem _ _ (by simpa using he), List.getElem_map, h1, h, h]
  ring

/-- The test of one template `X`: `R` lists for each ray a template and a permutation, and the ray leads to that renamed
template. -/
def raysLead (n : ℕ) (P : List (ℕ × ℕ)) (Xs : List (List (List ℤ))) (X : List (List ℤ)) :
    List (List ℤ × ℕ) → List (ℕ × ℤ × List ℕ) → Bool
  | [], [] => true
  | w :: V, (r, t, p) :: R => decide (r < Xs.length) && decide (0 < t) && isPermList n p &&
      decide (turned P (Xs.getD r []) p = List.zipWith (fun a b => a + t * b) (turned P X (List.range n)) w.1) &&
      raysLead n P Xs X V R
  | _, _ => false

theorem raysLead_spec {n : ℕ} {P : List (ℕ × ℕ)} {Xs : List (List (List ℤ))} {X : List (List ℤ)} :
    ∀ {V : List (List ℤ × ℕ)} {R : List (ℕ × ℤ × List ℕ)}, raysLead n P Xs X V R = true → ∀ w ∈ V,
      ∃ r t p, r < Xs.length ∧ 0 < t ∧ isPermList n p = true ∧
        turned P (Xs.getD r []) p = List.zipWith (fun a b => a + t * b) (turned P X (List.range n)) w.1
  | [], _, _, w, hw => by simp at hw
  | _ :: _, [], h, _, _ => by simp [raysLead] at h
  | v :: V, (r, t, p) :: R, h, w, hw => by
    simp only [raysLead, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨r, t, p, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
    · exact raysLead_spec h.2 w hw

/-- The certificate for one template. -/
structure TemplateCert where
  template : List (List ℤ)
  base : List (List ℤ)
  dual : List (List ℤ)
  weights : List ℕ
  factor : ℕ
  rows : List (List ℤ)
  leads : List (ℕ × ℤ × List ℕ)

/-- The test of a certificate, for the triangle inequalities. -/
def TemplateCert.check (n m : ℕ) (P : List (ℕ × ℕ)) (Xs : List (List (List ℤ))) (C : TemplateCert) : Bool :=
  baseCheck m C.base C.dual C.weights C.factor &&
  ((C.base ++ C.rows).all fun r => isTightRow n P (turned P C.template (List.range n)) r) &&
  raysLead n P Xs C.template (runRays C.rows m (baseRays C.base C.dual)) C.leads

theorem isPermList_range (n : ℕ) : isPermList n (List.range n) = true := by
  simp [isPermList, Nat.beq_eq]

/-- The rays listed by the program lead to renamed templates. -/
theorem leads_of_raysLead {n m : ℕ} (I : PairIndex n m) (Xs : List (List (List ℤ))) (X : List (List ℤ))
    {V : List (List ℤ × ℕ)} {R : List (ℕ × ℤ × List ℕ)} (h : raysLead n I.list Xs X V R = true)
    (hlen : ∀ w ∈ V, w.1.length = m) {w : List ℤ × ℕ} (hw : w ∈ V) :
    ∃ (r : Fin Xs.length) (τ : Equiv.Perm (Fin n)), ∃ t : ℝ, 0 < t ∧
      toVec m w.1 = t • (I.coords (rename (ofTemplate n (Xs.getD r [])) τ) - I.coords (ofTemplate n X)) := by
  obtain ⟨r, t, p, hr, ht, hp, he⟩ := raysLead_spec h w hw
  obtain ⟨τ, hτ⟩ := exists_perm_of_isPermList hp
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨⟨r, hr⟩, τ, 2 / t, by positivity, ?_⟩
  have h1 := I.coords_rename X (p := List.range n) (σ := Equiv.refl _) fun i => by
    rw [List.getD_eq_getElem _ _ (by simp)]; simp
  change I.coords (ofTemplate n X) = _ at h1
  rw [I.coords_rename _ hτ, h1, he]
  funext e
  have h2 : e.1 < w.1.length := by rw [hlen w hw]; exact e.2
  have h3 : e.1 < (turned I.list X (List.range n)).length := by
    rw [turned, List.length_map, I.length_eq]; exact e.2
  simp only [toVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [List.getD_eq_getElem (List.zipWith _ _ _) _ (by rw [List.length_zipWith]; exact lt_min h3 h2),
    List.getElem_zipWith, List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h3]
  push_cast
  field_simp
  ring

/-- The rays of a certificate generate the directions from its template to a matrix that satisfies all rows. -/
theorem cone_of_run {n m : ℕ} (I : PairIndex n m) (Xs : List (List (List ℤ))) (C : TemplateCert)
    (hbase : baseCheck m C.base C.dual C.weights C.factor = true)
    (hlead : raysLead n I.list Xs C.template (runRays C.rows m (baseRays C.base C.dual)) C.leads = true)
    (z : Fin m → ℝ) (hz : ∀ a ∈ C.base ++ C.rows, 0 ≤ rowForm m a z) :
    ∃ V : Finset (Fin m → ℝ), InCone V z ∧ ∀ v ∈ V, ∃ (r : Fin Xs.length) (τ : Equiv.Perm (Fin n)), ∃ t : ℝ, 0 < t ∧
      v = t • (I.coords (rename (ofTemplate n (Xs.getD r [])) τ) - I.coords (ofTemplate n C.template)) := by
  obtain ⟨V, hV, hV'⟩ := inCone_run hbase C.rows z hz
  refine ⟨V, hV, fun v hv => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hV' v hv
  exact leads_of_raysLead I Xs C.template hlead (runRays_length hbase C.rows) hw

/-- The test of a mixture of rankings for a template: the pair probabilities are within `1 / 18` of the template. -/
def mixtureCheck (n : ℕ) (P : List (ℕ × ℕ)) (Id X : List (List ℤ)) (L : List (List ℕ × ℕ)) : Bool :=
  (L.all fun q => isPermList n q.1) && decide (0 < (L.map fun q => (q.2 : ℤ)).sum) &&
  (List.range P.length).all fun e =>
    decide (|(L.map fun q => (q.2 : ℤ) * (turned P Id q.1).getD e 0).sum -
      (L.map fun q => (q.2 : ℤ)).sum * (turned P X (List.range n)).getD e 0| * 9 ≤ (L.map fun q => (q.2 : ℤ)).sum)

end ConsistentRankingLawsEveryFixedFractionBelowOne
