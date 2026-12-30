/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Characters

/-!
# A signed law for modular equations

`Φ` sends combinations of rows to combinations of variables, modulo a number `q`. Combinations of few rows have large
images. The signed law on the vectors `x` gives the character of a combination of at most `r` rows the value that it
has if all equations `dotp (Φ l) x = dotp l b` hold, and gives all other characters the mean zero. The mean of the squared
modulus of a function of degree at most `r` is nonnegative.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

section Law

variable {q : ℕ} [NeZero q] {ι Row : Type} [Fintype ι] [DecidableEq ι] [Fintype Row] [DecidableEq Row]

/-- The number of nonzero entries. -/
def wt {κ : Type} [Fintype κ] (v : κ → ZMod q) : ℕ := (univ.filter fun i => v i ≠ 0).card

omit [NeZero q] in
theorem wt_neg {κ : Type} [Fintype κ] (v : κ → ZMod q) : wt (-v) = wt v := by simp [wt]

omit [NeZero q] in
theorem wt_add_le {κ : Type} [Fintype κ] [DecidableEq κ] (v w : κ → ZMod q) : wt (v + w) ≤ wt v + wt w := by
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  rw [mem_union, mem_filter, mem_filter]
  by_contra h
  simp only [mem_univ, true_and, not_or, not_not] at h
  exact (mem_filter.1 hi).2 (by rw [Pi.add_apply, h.1, h.2, add_zero])

omit [NeZero q] in
theorem wt_sub_le {κ : Type} [Fintype κ] [DecidableEq κ] (v w : κ → ZMod q) : wt (v - w) ≤ wt v + wt w := by
  rw [sub_eq_add_neg, ← wt_neg w]; exact wt_add_le _ _

omit [NeZero q] in
theorem wt_zero {κ : Type} [Fintype κ] : wt (0 : κ → ZMod q) = 0 := by simp [wt]

variable (Φ : (Row → ZMod q) →+ (ι → ZMod q)) (b : Row → ZMod q) (r : ℕ)

/-- The combinations of at most `r` rows. -/
def small : Finset (Row → ZMod q) := univ.filter fun l => wt l ≤ r

/-- The signed law as a complex number. -/
def sigmaC (x : ι → ZMod q) : ℂ := ((q : ℂ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ small r, ee (dotp l b - dotp (Φ l) x)

/-- The signed law. -/
def sigma (x : ι → ZMod q) : ℝ := (sigmaC Φ b r x).re

omit [DecidableEq ι] in
theorem sigma_eq (x : ι → ZMod q) : (sigma Φ b r x : ℂ) = sigmaC Φ b r x := by
  refine Complex.conj_eq_iff_re.1 ?_
  rw [sigmaC, map_mul, map_inv₀, map_pow, map_natCast, map_sum]
  congr 1
  refine Finset.sum_nbij' (fun l => -l) (fun l => -l) ?_ ?_ (by simp) (by simp) ?_
  · intro l hl; simpa [small, wt_neg] using hl
  · intro l hl; simpa [small, wt_neg] using hl
  · intro l _
    rw [← ee_neg, map_neg, dotp_neg_left, dotp_neg_left]
    congr 1; ring

/-- The moments of the signed law. -/
def moment (v : ι → ZMod q) : ℂ := ∑ x, (sigma Φ b r x : ℂ) * ee (dotp v x)

theorem moment_eq (v : ι → ZMod q) : moment Φ b r v = ∑ l ∈ small r, if Φ l = v then ee (dotp l b) else 0 := by
  have hq : ((q : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne q))
  simp only [moment, sigma_eq, sigmaC, mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : ∀ x, ee (dotp l b - dotp (Φ l) x) * ee (dotp v x) = ee (dotp l b) * ee (dotp x (v - Φ l)) := fun x => by
    rw [← ee_add, ← ee_add, dotp_sub_right, dotp_comm x v, dotp_comm x (Φ l)]
    congr 1; ring
  simp only [h1]
  rw [← Finset.mul_sum, sum_ee_dotp]
  by_cases h : Φ l = v
  · rw [ite_eq_left (sub_eq_zero.2 h.symm), ite_eq_left h]; field_simp
  · rw [ite_eq_right fun h' => h (sub_eq_zero.1 h').symm, ite_eq_right h]; simp

variable (hΦ : ∀ l : Row → ZMod q, l ≠ 0 → wt l ≤ 2 * r → 2 * wt l < wt (Φ l))
include hΦ

omit [DecidableEq ι] in
theorem injOn_small : Set.InjOn Φ (small r : Finset (Row → ZMod q)) := by
  intro l hl k hk h
  by_contra hne
  have h1 := hΦ (l - k) (sub_ne_zero.2 hne) ((wt_sub_le l k).trans (by
    have := (mem_filter.1 hl).2; have := (mem_filter.1 hk).2; omega))
  rw [map_sub, h, sub_self, wt_zero] at h1
  omega

theorem moment_apply {l : Row → ZMod q} (hl : wt l ≤ r) : moment Φ b r (Φ l) = ee (dotp l b) := by
  have hl' : l ∈ small r := mem_filter.2 ⟨mem_univ _, hl⟩
  rw [moment_eq, Finset.sum_eq_single l]
  · rw [ite_eq_left rfl]
  · exact fun k hk hne => ite_eq_right fun h => hne (injOn_small Φ r hΦ hk hl' h)
  · exact fun h => absurd hl' h

omit hΦ in
theorem exists_of_moment_ne_zero {v : ι → ZMod q} (h : moment Φ b r v ≠ 0) : ∃ l, wt l ≤ r ∧ Φ l = v := by
  rw [moment_eq] at h
  obtain ⟨l, hl, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨l, (mem_filter.1 hl).2, ?_⟩
  by_contra h2
  exact h1 (ite_eq_right h2)

/-- The signed law has total mass one. -/
theorem sum_sigma : ∑ x, sigma Φ b r x = 1 := by
  have h := moment_apply Φ b r hΦ (l := 0) (by rw [wt_zero]; exact Nat.zero_le r)
  rw [map_zero, moment] at h
  have h1 : (∑ x, (sigma Φ b r x : ℂ)) = 1 := by simpa [dotp, ee_zero] using h
  exact_mod_cast h1

theorem abs_sigma_le_one (x : ι → ZMod q) : |sigma Φ b r x| ≤ 1 := by
  have hq : (0 : ℝ) < (q : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))) _
  have h1 : ((small r : Finset (Row → ZMod q)).card : ℝ) ≤ (q : ℝ) ^ Fintype.card ι := by
    have h2 := card_le_card_of_injOn (s := small r) (t := univ) Φ (fun _ _ => mem_coe.2 (mem_univ _)) (injOn_small Φ r hΦ)
    rw [card_univ, Fintype.card_fun, ZMod.card] at h2
    exact_mod_cast h2
  rw [← Real.norm_eq_abs, ← Complex.norm_real, sigma_eq, sigmaC, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    inv_mul_le_iff₀ hq, mul_one]
  refine le_trans ((norm_sum_le _ _).trans (le_of_eq ?_)) h1
  simp [norm_ee]

theorem sum_abs_sigma_le : ∑ x, |sigma Φ b r x| ≤ (q : ℝ) ^ Fintype.card ι := by
  refine (Finset.sum_le_sum fun x _ => abs_sigma_le_one Φ b r hΦ x).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one]; push_cast; rfl

/-! ## Functions of low degree -/

omit hΦ in
/-- A function of degree at most `r`: a combination of characters with at most `r` nonzero entries. -/
def LowDeg (r : ℕ) (f : (ι → ZMod q) → ℂ) : Prop :=
  ∃ c : (ι → ZMod q) → ℂ, (∀ v, r < wt v → c v = 0) ∧ ∀ x, f x = ∑ v, c v * ee (dotp v x)

omit hΦ in
theorem LowDeg.sum {κ : Type} (s : Finset κ) (f : κ → (ι → ZMod q) → ℂ) (h : ∀ k ∈ s, LowDeg r (f k)) :
    LowDeg r fun x => ∑ k ∈ s, f k x := by
  classical
  choose! c hc hf using h
  refine ⟨fun v => ∑ k ∈ s, c k v, fun v hv => Finset.sum_eq_zero fun k hk => hc k hk v hv, fun x => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k hk => hf k hk x

omit hΦ in
theorem LowDeg.const_mul {f : (ι → ZMod q) → ℂ} (h : LowDeg r f) (a : ℂ) : LowDeg r fun x => a * f x := by
  obtain ⟨c, hc, hf⟩ := h
  exact ⟨fun v => a * c v, fun v hv => by simp only [hc v hv, mul_zero], fun x => by
    simp only [hf x, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => (mul_assoc _ _ _).symm⟩

omit hΦ in
/-- A function that depends on at most `r` variables has degree at most `r`. -/
theorem LowDeg.of_dep {f : (ι → ZMod q) → ℂ} (A : Finset ι) (hA : A.card ≤ r)
    (h : ∀ x y, (∀ i ∈ A, x i = y i) → f x = f y) : LowDeg r f := by
  have hq : ((q : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne q))
  refine ⟨fun v => ((q : ℂ) ^ Fintype.card ι)⁻¹ * ∑ y, f y * ee (-dotp v y), fun v hv => ?_, fun x => ?_⟩
  · -- some nonzero entry of `v` lies outside `A`
    obtain ⟨i, hi, hiA⟩ : ∃ i, v i ≠ 0 ∧ i ∉ A := by
      by_contra hcon
      push Not at hcon
      exact absurd ((card_le_card fun i hi => hcon i (mem_filter.1 hi).2).trans hA) (not_le.2 hv)
    obtain ⟨t, ht⟩ : ∃ t : ZMod q, ee (t * v i) ≠ 1 := by
      by_contra hcon
      push Not at hcon
      have h1 := sum_ee_mul (v i)
      rw [ite_eq_right hi, Finset.sum_congr rfl fun t _ => hcon t] at h1
      simp [ZMod.card, NeZero.ne q] at h1
    have h1 : ∑ y, f y * ee (-dotp v y) = ee (-(t * v i)) * ∑ y, f y * ee (-dotp v y) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i t : ι → ZMod q))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Equiv.coe_addRight]
      change f (y + Pi.single i t) * ee (-dotp v (y + Pi.single i t)) = _
      have h5 : f (y + Pi.single i t) = f y := h _ _ fun j hj => by
        rw [Pi.add_apply, Pi.single_eq_of_ne fun h' => hiA (by rwa [← h']), add_zero]
      rw [h5]
      have h2 : dotp v (y + Pi.single i t) = dotp v y + t * v i := by
        rw [dotp_add_right]
        congr 1
        rw [dotp, Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, mul_comm]
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
        · exact fun h' => absurd (mem_univ i) h'
      rw [h2, neg_add, ee_add]; ring
    have h3 : ee (-(t * v i)) ≠ 1 := fun h4 => ht (by
      rw [ee_neg] at h4
      have := congrArg (starRingEnd ℂ) h4
      rwa [Complex.conj_conj, map_one] at this)
    have h4 : (1 - ee (-(t * v i))) * ∑ y, f y * ee (-dotp v y) = 0 := by linear_combination h1
    simp only [(mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (Ne.symm h3)), mul_zero]
  · have h1 : ∀ v, (((q : ℂ) ^ Fintype.card ι)⁻¹ * ∑ y, f y * ee (-dotp v y)) * ee (dotp v x) =
        ((q : ℂ) ^ Fintype.card ι)⁻¹ * ∑ y, f y * ee (dotp v (x - y)) := fun v => by
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_assoc, ← ee_add, dotp_sub_right]
      congr 2; ring
    simp only [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h2 : ∀ y, ∑ v, f y * ee (dotp v (x - y)) = if y = x then f y * (q : ℂ) ^ Fintype.card ι else 0 := fun y => by
      rw [← Finset.mul_sum, sum_ee_dotp]
      by_cases h3 : y = x
      · rw [ite_eq_left h3, ite_eq_left (sub_eq_zero.2 h3.symm)]
      · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 (sub_eq_zero.1 h4).symm, mul_zero]
    simp only [h2, Finset.sum_ite_eq', mem_univ, ite_true]
    field_simp

/-- Two moments compose. -/
theorem moment_mul {u v w : ι → ZMod q} (hv : wt v ≤ r) (hw : wt w ≤ r) (h1 : moment Φ b r (v - u) ≠ 0)
    (h2 : moment Φ b r (u - w) ≠ 0) :
    moment Φ b r (v - w) = moment Φ b r (v - u) * moment Φ b r (u - w) ∧ moment Φ b r (v - w) ≠ 0 := by
  obtain ⟨l, hl, hl'⟩ := exists_of_moment_ne_zero Φ b r h1
  obtain ⟨k, hk, hk'⟩ := exists_of_moment_ne_zero Φ b r h2
  have h3 : Φ (l + k) = v - w := by rw [map_add, hl', hk']; abel
  have h4 : wt (l + k) ≤ r := by
    by_cases h0 : l + k = 0
    · rw [h0, wt_zero]; exact Nat.zero_le r
    · have h5 := hΦ _ h0 ((wt_add_le l k).trans (by omega))
      rw [h3] at h5
      have := wt_sub_le v w
      omega
  have h5 := moment_apply Φ b r hΦ h4
  rw [h3] at h5
  refine ⟨?_, fun h => ?_⟩
  · rw [h5, ← hl', ← hk', moment_apply Φ b r hΦ hl, moment_apply Φ b r hΦ hk, dotp_add_left, ee_add]
  · have := norm_ee (dotp (l + k) b)
    rw [← h5, h, norm_zero] at this
    exact zero_ne_one this

omit hΦ in
theorem moment_neg (v : ι → ZMod q) : moment Φ b r (-v) = starRingEnd ℂ (moment Φ b r v) := by
  rw [moment, moment, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_mul, Complex.conj_ofReal, dotp_neg_left, ee_neg]

/-- **Squared moduli of functions of low degree have a nonnegative mean.** -/
theorem sum_sigma_mul_normSq_nonneg {f : (ι → ZMod q) → ℂ} (hf : LowDeg r f) : 0 ≤ ∑ x, sigma Φ b r x * ‖f x‖ ^ 2 := by
  obtain ⟨c, hc, hf⟩ := hf
  let V : Finset (ι → ZMod q) := univ.filter fun v => wt v ≤ r
  let μ := moment Φ b r
  let nn : (ι → ZMod q) → ℕ := fun u => (V.filter fun t => μ (t - u) ≠ 0).card
  have hswap : ∀ v u, μ (v - u) = starRingEnd ℂ (μ (u - v)) := fun v u => by
    rw [← neg_sub u v]; exact moment_neg Φ b r _
  have hne : ∀ v u, μ (v - u) ≠ 0 ↔ μ (u - v) ≠ 0 := fun v u => by rw [hswap v u, Ne, Ne, map_eq_zero]
  have hself : ∀ v, μ (v - v) ≠ 0 := fun v => by
    have := moment_apply Φ b r hΦ (l := 0) (by rw [wt_zero]; exact Nat.zero_le r)
    rw [map_zero] at this
    simp only [μ, sub_self, this, dotp, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ee_zero]
    exact one_ne_zero
  have hV : ∀ v, v ∈ V ↔ wt v ≤ r := fun v => by simp [V]
  -- the matrix of moments is a sum of rank-one matrices
  have key : ∀ v ∈ V, ∀ w ∈ V, μ (v - w) =
      ∑ u ∈ V, ((nn u : ℂ))⁻¹ * (μ (v - u) * starRingEnd ℂ (μ (w - u))) := by
    intro v hv w hw
    by_cases h0 : μ (v - w) = 0
    · rw [h0]
      refine (Finset.sum_eq_zero fun u hu => ?_).symm
      by_cases h1 : μ (v - u) = 0
      · rw [h1, zero_mul, mul_zero]
      by_cases h2 : μ (w - u) = 0
      · rw [h2, map_zero, mul_zero, mul_zero]
      · exact absurd h0 (moment_mul Φ b r hΦ ((hV v).1 hv) ((hV w).1 hw) h1 ((hne w u).1 h2)).2
    · have hiff : ∀ u ∈ V, (μ (v - u) ≠ 0 ↔ μ (w - u) ≠ 0) := fun u hu => by
        constructor
        · exact fun h1 => (moment_mul Φ b r hΦ ((hV w).1 hw) ((hV u).1 hu) ((hne v w).1 h0) h1).2
        · exact fun h1 => (moment_mul Φ b r hΦ ((hV v).1 hv) ((hV u).1 hu) h0 h1).2
      have hnn : ∀ u ∈ V, μ (v - u) ≠ 0 → nn u = nn v := fun u hu h1 => by
        refine congrArg card (filter_congr fun t ht => ?_)
        constructor
        · exact fun h2 => (moment_mul Φ b r hΦ ((hV t).1 ht) ((hV v).1 hv) h2 ((hne v u).1 h1)).2
        · exact fun h2 => (moment_mul Φ b r hΦ ((hV t).1 ht) ((hV u).1 hu) h2 h1).2
      have h3 : ∀ u ∈ V, ((nn u : ℂ))⁻¹ * (μ (v - u) * starRingEnd ℂ (μ (w - u))) =
          if μ (u - v) ≠ 0 then ((nn v : ℂ))⁻¹ * μ (v - w) else 0 := fun u hu => by
        by_cases h1 : μ (v - u) = 0
        · rw [ite_eq_right (not_not.2 (by_contra fun h2 => (hne u v).1 h2 h1)), h1, zero_mul, mul_zero]
        · rw [ite_eq_left ((hne v u).1 h1), hnn u hu h1, ← hswap u w,
            ← (moment_mul Φ b r hΦ ((hV v).1 hv) ((hV w).1 hw) h1 ((hne w u).1 ((hiff u hu).1 h1))).1]
      rw [Finset.sum_congr rfl h3, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      have h4 : (V.filter fun u => μ (u - v) ≠ 0).card = nn v := rfl
      have h5 : (nn v : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 ⟨v, mem_filter.2 ⟨hv, hself v⟩⟩).ne'
      rw [h4, mul_inv_cancel₀ h5, one_mul]
  have hf' : ∀ x, f x = ∑ v ∈ V, c v * ee (dotp v x) := fun x => by
    rw [hf x]
    refine (Finset.sum_subset (subset_univ V) fun v _ hv => ?_).symm
    rw [hc v (not_le.1 fun h => hv ((hV v).2 h)), zero_mul]
  have h1 : ((∑ x, sigma Φ b r x * ‖f x‖ ^ 2 : ℝ) : ℂ) =
      ∑ v ∈ V, ∑ w ∈ V, c v * starRingEnd ℂ (c w) * μ (v - w) := by
    push_cast
    have h2 : ∀ x, ((sigma Φ b r x : ℝ) : ℂ) * (‖f x‖ : ℂ) ^ 2 = ∑ v ∈ V, ∑ w ∈ V,
        c v * starRingEnd ℂ (c w) * ((sigma Φ b r x : ℂ) * ee (dotp (v - w) x)) := fun x => by
      rw [← Complex.mul_conj', hf', map_sum, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_mul, ← ee_neg, dotp_sub_left, sub_eq_add_neg, ee_add]; ring
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum]; rfl
  have h2 : (∑ v ∈ V, ∑ w ∈ V, c v * starRingEnd ℂ (c w) * μ (v - w)) =
      ((∑ u ∈ V, ((nn u : ℝ))⁻¹ * ‖∑ v ∈ V, c v * μ (v - u)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have h3 : ∀ u, (‖∑ v ∈ V, c v * μ (v - u)‖ : ℂ) ^ 2 = ∑ v ∈ V, ∑ w ∈ V,
        c v * starRingEnd ℂ (c w) * (μ (v - u) * starRingEnd ℂ (μ (w - u))) := fun u => by
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [map_mul]; ring
    simp only [h3, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [key v hv w hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  have h3 : ∑ x, sigma Φ b r x * ‖f x‖ ^ 2 = ∑ u ∈ V, ((nn u : ℝ))⁻¹ * ‖∑ v ∈ V, c v * μ (v - u)‖ ^ 2 := by
    exact_mod_cast h1.trans h2
  rw [h3]
  exact Finset.sum_nonneg fun u _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sq_nonneg _)

/-- **Each equation holds in the mean.** For a combination of at most `r` rows, a real function of the left side has the mean
that it would have if the equation held. -/
theorem sum_sigma_mul_row {l : Row → ZMod q} (hl : ∀ c : ZMod q, wt (c • l) ≤ r) (g : ZMod q → ℝ) :
    ∑ x, sigma Φ b r x * g (dotp (Φ l) x) = g (dotp l b) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  -- one-dimensional inversion
  have inv : ∀ t : ZMod q, (g t : ℂ) = (q : ℂ)⁻¹ * ∑ s : ZMod q, ∑ c : ZMod q, (g s : ℂ) * ee (c * (t - s)) := by
    intro t
    have h1 : ∀ s : ZMod q, ∑ c : ZMod q, (g s : ℂ) * ee (c * (t - s)) = if s = t then (g s : ℂ) * q else 0 := fun s => by
      rw [← Finset.mul_sum, sum_ee_mul]
      by_cases h : s = t
      · rw [ite_eq_left h, ite_eq_left (sub_eq_zero.2 h.symm)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (sub_eq_zero.1 h').symm, mul_zero]
    simp only [h1, Finset.sum_ite_eq', mem_univ, ite_true]
    rw [mul_comm (g t : ℂ), inv_mul_cancel_left₀ hq]
  have hsmul : ∀ (c : ZMod q) (x : ι → ZMod q), c * dotp (Φ l) x = dotp (Φ (c • l)) x := fun c x => by
    have h1 : Φ (c • l) = c • Φ l := by
      have h2 := map_nsmul Φ c.val l
      have h3 : ∀ {κ : Type} (v : κ → ZMod q), c.val • v = c • v := fun v => by
        funext i; rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, smul_eq_mul]
      rwa [h3, h3] at h2
    rw [h1, dotp, dotp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have h1 : (∑ x, (sigma Φ b r x : ℂ) * (g (dotp (Φ l) x) : ℂ)) = (g (dotp l b) : ℂ) := by
    rw [Finset.sum_congr rfl fun x _ => congrArg ((sigma Φ b r x : ℂ) * ·) (inv (dotp (Φ l) x)), inv (dotp l b)]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h2 := moment_apply Φ b r hΦ (hl c)
    rw [moment] at h2
    have h3 : ee (c * (dotp l b - s)) = ee (dotp (c • l) b) * ee (-(c * s)) := by
      rw [← ee_add]
      congr 1
      rw [dotp, dotp, mul_sub, Finset.mul_sum, sub_eq_add_neg]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [h3, ← h2, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_sub, hsmul, sub_eq_add_neg, ee_add]; ring
  exact_mod_cast h1

end Law

/-! ## Equations that cannot be satisfied together -/

/-- For some right side every vector violates at least a quarter of the equations. -/
theorem exists_bad_targets {q N : ℕ} [NeZero q] (hq : 16 < q ^ 2) (hN : 0 < N) {ι Row : Type} [Fintype ι]
    [DecidableEq ι] [Fintype Row] [DecidableEq Row] (hι : Fintype.card ι = N) (hR : Fintype.card Row = 4 * N)
    (F : (ι → ZMod q) → Row → ZMod q) : ∃ b : Row → ZMod q, ∀ x, N ≤ (univ.filter fun l => F x l ≠ b l).card := by
  by_contra hcon
  push Not at hcon
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  -- the weight of a right side: a factor `q` for each equation that holds
  let w : (ι → ZMod q) → (Row → ZMod q) → ℕ := fun x b => ∏ l, if b l = F x l then q else 1
  have h1 : ∀ x, ∑ b, w x b ≤ (2 * q) ^ (4 * N) := fun x => by
    have h2 : ∑ b, w x b = ∏ l : Row, ∑ c : ZMod q, if c = F x l then q else 1 := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [h2, ← hR, ← card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod fun l _ => ?_
    calc ∑ c : ZMod q, (if c = F x l then q else 1) ≤ ∑ c : ZMod q, ((if c = F x l then q else 0) + 1) :=
          Finset.sum_le_sum fun c _ => by split <;> omega
      _ = 2 * q := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ, ite_eq_left (mem_univ _), Finset.sum_const, card_univ,
            ZMod.card, smul_eq_mul]; ring
  have h2 : ∀ b, q ^ (3 * N) ≤ ∑ x, w x b := fun b => by
    obtain ⟨x, hx⟩ := hcon b
    refine le_trans ?_ (Finset.single_le_sum (f := fun x => w x b) (fun _ _ => Nat.zero_le _) (mem_univ x))
    have h3 : w x b = q ^ (univ.filter fun l => b l = F x l).card := by
      simp only [w]; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [h3]
    refine Nat.pow_le_pow_right hq0 ?_
    have h4 := Finset.card_filter_add_card_filter_not (s := (univ : Finset Row)) fun l => b l = F x l
    rw [card_univ, hR] at h4
    have h5 : (univ.filter fun l => ¬ b l = F x l) = univ.filter fun l => F x l ≠ b l := by
      ext l; simp [eq_comm]
    rw [h5] at h4
    omega
  have h3 : q ^ (4 * N) * q ^ (3 * N) ≤ q ^ N * (2 * q) ^ (4 * N) := by
    calc q ^ (4 * N) * q ^ (3 * N) = ∑ _b : Row → ZMod q, q ^ (3 * N) := by
          rw [Finset.sum_const, card_univ, Fintype.card_fun, ZMod.card, hR, smul_eq_mul]
      _ ≤ ∑ b, ∑ x, w x b := Finset.sum_le_sum fun b _ => h2 b
      _ = ∑ x, ∑ b, w x b := Finset.sum_comm
      _ ≤ ∑ _x : ι → ZMod q, (2 * q) ^ (4 * N) := Finset.sum_le_sum fun x _ => h1 x
      _ = _ := by rw [Finset.sum_const, card_univ, Fintype.card_fun, ZMod.card, hι, smul_eq_mul]
  have h4 : (q ^ N * (2 * q) ^ (4 * N)) = 16 ^ N * (q ^ (3 * N) * q ^ (2 * N)) := by
    rw [mul_pow, pow_mul 2 4 N, ← pow_add, show 4 * N = N + 3 * N by ring, pow_add]
    norm_num
    ring
  have h5 : 16 ^ N < q ^ (2 * N) := by rw [pow_mul]; exact Nat.pow_lt_pow_left hq hN.ne'
  have h6 : 16 ^ N * (q ^ (3 * N) * q ^ (2 * N)) < q ^ (2 * N) * (q ^ (3 * N) * q ^ (2 * N)) :=
    Nat.mul_lt_mul_of_pos_right h5 (by positivity)
  have h7 : q ^ (2 * N) * (q ^ (3 * N) * q ^ (2 * N)) = q ^ (4 * N) * q ^ (3 * N) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  rw [h4, ← h7] at h3
  exact absurd h3 (not_le.2 h6)

end ConsistentRankingLawsEveryFixedFractionBelowOne
