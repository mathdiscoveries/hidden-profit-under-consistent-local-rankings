/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.FourierBound
public import ConsistentRankingLawsEveryFixedFractionBelowOne.LowDegreeProduct

/-!
# A lower bound for the signed mass of one value

The signed law `σ` of the variables `x` and an independent product density of the counts `y` give a signed mass to the
event that `A y` equals `B z(x) + κ₀` modulo `Θ`. The mass is an average over frequencies of signed means of squared
moduli. Under the hypotheses of `signed_mass_ge` these are compared with squared moduli of functions of low degree, whose
signed means are nonnegative, and the total error is bounded. This gives the explicit lower bound of `signed_mass_ge`. For the
constants and the matrix of the construction, `Numbers.mass_ge` in `Exposure` turns it into `-P ^ (-(a + 70) M)`.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

section

/-- The arithmetic of one frequency: `f` is within `n` of `g`, and `g` is within `η m` of `h`. -/
theorem abs_sq_sub_sq_le {f g h : ℂ} {m n η ζ : ℝ} (hm : 0 ≤ m) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hζ : 0 < ζ)
    (h1 : ‖f - g‖ ≤ n) (h2 : ‖g‖ ≤ m) (h3 : ‖g - h‖ ≤ η * m) :
    |‖f‖ ^ 2 - ‖h‖ ^ 2| ≤ (3 * η + ζ) * m ^ 2 + (1 + 1 / ζ) * n ^ 2 := by
  have hn : 0 ≤ n := (norm_nonneg _).trans h1
  have hηm : 0 ≤ η * m := mul_nonneg hη0 hm
  have hηm' : η * m ≤ m := mul_le_of_le_one_left hm hη1
  have e1 : |‖f‖ - ‖g‖| ≤ n := (abs_norm_sub_norm_le f g).trans h1
  have e2 : |‖g‖ - ‖h‖| ≤ η * m := (abs_norm_sub_norm_le g h).trans h3
  have e3 : ‖f‖ ≤ m + n := by have := (abs_le.1 e1).2; linarith
  have e4 : ‖h‖ ≤ 2 * m := by have := (abs_le.1 e2).1; linarith
  have a1 : |‖f‖ ^ 2 - ‖g‖ ^ 2| ≤ n * (2 * m + n) := by
    rw [sq_sub_sq, mul_comm, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg f) (norm_nonneg g))]
    exact mul_le_mul e1 (by linarith) (by positivity) hn
  have a2 : |‖g‖ ^ 2 - ‖h‖ ^ 2| ≤ η * m * (3 * m) := by
    rw [sq_sub_sq, mul_comm, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg g) (norm_nonneg h))]
    exact mul_le_mul e2 (by linarith) (by positivity) hηm
  have a3 : 2 * m * n ≤ ζ * m ^ 2 + 1 / ζ * n ^ 2 := by
    have h4 : 0 ≤ (ζ * m - n) ^ 2 / ζ := by positivity
    have h5 : (ζ * m - n) ^ 2 / ζ = ζ * m ^ 2 - 2 * m * n + 1 / ζ * n ^ 2 := by field_simp; ring
    linarith
  calc _ = |(‖f‖ ^ 2 - ‖g‖ ^ 2) + (‖g‖ ^ 2 - ‖h‖ ^ 2)| := by ring_nf
    _ ≤ n * (2 * m + n) + η * m * (3 * m) := (abs_add_le _ _).trans (add_le_add a1 a2)
    _ ≤ _ := by nlinarith

variable {q Θ : ℕ} [NeZero q] [NeZero Θ] {V ι J : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  [Fintype J] [DecidableEq J]

/-- The transform of the density on the solutions of `A y = k`. -/
theorem sum_hatProd_eq (g : J → ZMod Θ → ℂ) (A : ι → J → ℕ) (k : ι → ZMod Θ) (w : J → ZMod Θ) :
    ((Θ : ℂ) ^ Fintype.card ι)⁻¹ * ∑ θ : ι → ZMod Θ, hatProd g (w + tmul A θ) * ee (dotp θ k) =
      ∑ y : J → ZMod Θ, (if mulA A y = k then ∏ j, g j (y j) else 0) * ee (-dotp w y) := by
  have hΘ : ((Θ : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne Θ))
  simp only [hatProd_eq, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : ∀ θ : ι → ZMod Θ, (∏ j, g j (y j)) * ee (-dotp (w + tmul A θ) y) * ee (dotp θ k) =
      (∏ j, g j (y j)) * ee (-dotp w y) * ee (dotp θ (k - mulA A y)) := fun θ => by
    rw [dotp_add_left, dotp_tmul, neg_add, ee_add, dotp_sub_right, sub_eq_add_neg, ee_add]; ring
  simp only [h1]
  rw [← Finset.mul_sum, sum_ee_dotp]
  by_cases h : mulA A y = k
  · rw [ite_eq_left (sub_eq_zero.2 h.symm), ite_eq_left h]; field_simp
  · rw [ite_eq_right fun h' => h (sub_eq_zero.1 h').symm, ite_eq_right h]; simp

/-- **A lower bound for the signed mass of one value of the vector.** -/
theorem signed_mass_ge (σ : (V → ZMod q) → ℝ) {r : ℕ} (hσ : ∀ f, LowDeg r f → 0 ≤ ∑ x, σ x * ‖f x‖ ^ 2) {Q : ℝ}
    (hσ1 : ∑ x, |σ x| ≤ Q) (z : ι → (V → ZMod q) → ℕ) (hz : ∀ i x, z i x ≤ q) (dep : ι → Finset V)
    (hdep : ∀ i, (dep i).card ≤ 6) (hzdep : ∀ i x y, (∀ v ∈ dep i, x v = y v) → z i x = z i y) (κ₀ : ι → ZMod Θ)
    (A : ι → J → ℕ) (I : Finset J) {τ e₀ t₀ g₀ m₂ B : ℕ} (hB : 0 < B) (hτ : 0 < τ) (hI : t₀ + 2 * e₀ ≤ I.card)
    (hA : ∀ θ : ι → ZMod Θ, g₀ ≤ (univ.filter fun i => 2 * B * τ < dist0 ((B : ZMod Θ) * θ i)).card →
        (univ.filter fun j => dist0 (∑ i, (A i j : ZMod Θ) * θ i) ≤ τ).card < t₀)
    (hr : 6 * (g₀ + m₂) ≤ r) (δ ϱ p ζ : ℝ) (hδ : ((7 * (q * (2 * B * τ)) : ℕ) : ℝ) / Θ ≤ δ) (hδ1 : δ ≤ 1)
    (hη : 2 ^ Fintype.card ι * δ ^ (m₂ + 1) ≤ 1)
    (hϱ : ((B * (2 * (2 * B * τ) + 1) : ℕ) : ℝ) ≤ ϱ * Θ) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hζ : 0 < ζ) (g : J → ZMod Θ → ℝ) (hg : ∀ j, ∑ y, g j y ^ 2 = 1)
    (hgp : ∀ j ∈ I, (Θ : ℝ) ^ 2 / (4 * τ ^ 2) * ∑ y, (g j y - g j (y - 1)) ^ 2 ≤ p) :
    -(Q * ((3 * (2 ^ Fintype.card ι * δ ^ (m₂ + 1)) + ζ) * (2 ^ Fintype.card ι * ϱ ^ (Fintype.card ι - g₀)) +
        (1 + 1 / ζ) * (2 ^ Fintype.card J * p ^ e₀))) ≤
      ∑ x, σ x * ∑ y : J → ZMod Θ, if mulA A y = (fun i => (B : ZMod Θ) * (z i x : ZMod Θ) + κ₀ i)
        then ∏ j, g j (y j) ^ 2 else 0 := by
  classical
  have hΘ : (0 : ℝ) < Θ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Θ)
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  set η : ℝ := 2 ^ Fintype.card ι * δ ^ (m₂ + 1) with hηdef
  have hη0 : 0 ≤ η := by positivity
  set dd : ℝ := 2 ^ Fintype.card ι * ϱ ^ (Fintype.card ι - g₀)
  set bb : ℝ := 2 ^ Fintype.card J * p ^ e₀
  set c : ℝ := (Θ : ℝ) ^ Fintype.card ι
  have hc : 0 < c := by positivity
  set C : ℝ := (Θ : ℝ) ^ Fintype.card J
  have hC : 0 < C := by positivity
  let G : J → ZMod Θ → ℂ := fun j y => (g j y : ℂ)
  have hGn : ∀ j y, ‖G j y‖ ^ 2 = g j y ^ 2 := fun j y => by
    simp only [G]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let k : (V → ZMod q) → ι → ZMod Θ := fun x i => (B : ZMod Θ) * (z i x : ZMod Θ) + κ₀ i
  let D : (J → ZMod Θ) → Finset (ι → ZMod Θ) := goodSet A I τ e₀
  let F : (J → ZMod Θ) → ℝ := fun w => ‖hatProd G w‖
  let mm : (J → ZMod Θ) → ℝ := fun w => c⁻¹ * ∑ θ ∈ D w, F (w + tmul A θ)
  let nn : (J → ZMod Θ) → ℝ := fun w => c⁻¹ * ∑ θ ∈ (D w)ᶜ, F (w + tmul A θ)
  let f : (V → ZMod q) → (J → ZMod Θ) → ℂ := fun x w =>
    ((Θ : ℂ) ^ Fintype.card ι)⁻¹ * ∑ θ : ι → ZMod Θ, hatProd G (w + tmul A θ) * ee (dotp θ (k x))
  have hcn : ‖((Θ : ℂ) ^ Fintype.card ι)⁻¹‖ = c⁻¹ := by rw [norm_inv, norm_pow, Complex.norm_natCast]
  -- one frequency
  have one : ∀ w, -(Q * ((3 * η + ζ) * mm w ^ 2 + (1 + 1 / ζ) * nn w ^ 2)) ≤ ∑ x, σ x * ‖f x w‖ ^ 2 := by
    intro w
    have hmm : 0 ≤ mm w := mul_nonneg (inv_nonneg.2 hc.le) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    obtain ⟨H, hH, hclose⟩ : ∃ H : (V → ZMod q) → ℂ, LowDeg r H ∧ ∀ x,
        |‖f x w‖ ^ 2 - ‖H x‖ ^ 2| ≤ (3 * η + ζ) * mm w ^ 2 + (1 + 1 / ζ) * nn w ^ 2 := by
      let good : (V → ZMod q) → ℂ := fun x =>
        ((Θ : ℂ) ^ Fintype.card ι)⁻¹ * ∑ θ ∈ D w, hatProd G (w + tmul A θ) * ee (dotp θ (k x))
      have hfg : ∀ x, ‖f x w - good x‖ ≤ nn w := fun x => by
        have h1 : f x w - good x = ((Θ : ℂ) ^ Fintype.card ι)⁻¹ *
            ∑ θ ∈ (D w)ᶜ, hatProd G (w + tmul A θ) * ee (dotp θ (k x)) := by
          simp only [f, good]
          rw [← mul_sub, ← Finset.sum_add_sum_compl (D w), add_sub_cancel_left]
        rw [h1, norm_mul, hcn]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (inv_nonneg.2 hc.le)
        exact Finset.sum_congr rfl fun θ _ => by rw [norm_mul, norm_ee, mul_one]
      have hgm : ∀ x, ‖good x‖ ≤ mm w := fun x => by
        rw [norm_mul, hcn]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (inv_nonneg.2 hc.le)
        exact Finset.sum_congr rfl fun θ _ => by rw [norm_mul, norm_ee, mul_one]
      rcases (D w).eq_empty_or_nonempty with h0 | ⟨θ₀, h₀⟩
      · refine ⟨fun _ => 0, ⟨fun _ => 0, fun _ _ => rfl, fun x => by simp⟩, fun x => ?_⟩
        refine abs_sq_sub_sq_le hmm hη0 hη hζ (hfg x) (hgm x) ?_
        have : good x = 0 := by simp only [good]; rw [h0, Finset.sum_empty, mul_zero]
        rw [this, sub_zero, norm_zero]; positivity
      -- the factors of the character
      let h : (ι → ZMod Θ) → ι → (V → ZMod q) → ℂ := fun θ i x =>
        ee ((z i x : ZMod Θ) * ((B : ZMod Θ) * (θ i - θ₀ i)))
      have happ : ∀ θ ∈ D w, ∃ H : (V → ZMod q) → ℂ, LowDeg r H ∧ ∀ x, ‖∏ i, h θ i x - H x‖ ≤ η := fun θ hθ => by
        refine exists_lowDeg_near_prod (h θ) dep hdep (fun i x y hxy => by simp only [h]; rw [hzdep i x y hxy])
          (fun i x => norm_ee _) (apart B τ θ θ₀) (card_apart_lt A I hI hA hθ h₀).le hr δ hδ0 hδ1 fun i hi x => ?_
        refine (norm_ee_sub_one_le _).trans (le_trans ?_ hδ)
        have h1 : dist0 ((B : ZMod Θ) * (θ i - θ₀ i)) ≤ 2 * B * τ :=
          not_lt.1 fun h' => hi (mem_filter.2 ⟨mem_univ _, h'⟩)
        have h2 : dist0 ((z i x : ZMod Θ) * ((B : ZMod Θ) * (θ i - θ₀ i))) ≤ q * (2 * B * τ) :=
          (dist0_natCast_mul_le _ _).trans (Nat.mul_le_mul (hz i x) h1)
        refine div_le_div_of_nonneg_right ?_ hΘ.le
        have h3 := Nat.mul_le_mul_left 7 h2
        exact_mod_cast h3
      choose! Hθ hHl hHc using happ
      let ph : (V → ZMod q) → ℂ := fun x => ee (dotp θ₀ (fun i => (B : ZMod Θ) * (z i x : ZMod Θ)))
      have hsplit : ∀ θ x, ee (dotp θ (k x)) = ph x * (ee (dotp θ κ₀) * ∏ i, h θ i x) := fun θ x => by
        simp only [ph, h]
        rw [← ee_sum, ← ee_add, ← ee_add]
        congr 1
        simp only [dotp, k, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      let H : (V → ZMod q) → ℂ := fun x => ∑ θ ∈ D w,
        (((Θ : ℂ) ^ Fintype.card ι)⁻¹ * (hatProd G (w + tmul A θ) * ee (dotp θ κ₀))) * Hθ θ x
      refine ⟨H, LowDeg.sum r _ _ fun θ hθ => (hHl θ hθ).const_mul r _, fun x => ?_⟩
      have hph : ‖ph x * H x‖ = ‖H x‖ := by rw [norm_mul, norm_ee, one_mul]
      rw [← hph]
      refine abs_sq_sub_sq_le hmm hη0 hη hζ (hfg x) (hgm x) ?_
      have h1 : good x - ph x * H x = ∑ θ ∈ D w, ph x * (((Θ : ℂ) ^ Fintype.card ι)⁻¹ *
          (hatProd G (w + tmul A θ) * ee (dotp θ κ₀))) * (∏ i, h θ i x - Hθ θ x) := by
        simp only [good, H]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun θ _ => by rw [hsplit]; ring
      rw [h1]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ θ ∈ D w, c⁻¹ * F (w + tmul A θ) * η := Finset.sum_le_sum fun θ hθ => by
            rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ee, norm_ee, hcn, one_mul, mul_one]
            exact mul_le_mul_of_nonneg_left (hHc θ hθ x) (mul_nonneg (inv_nonneg.2 hc.le) (norm_nonneg _))
        _ = η * mm w := by
            simp only [mm]; rw [← Finset.sum_mul, ← Finset.mul_sum, mul_comm]
    set E := (3 * η + ζ) * mm w ^ 2 + (1 + 1 / ζ) * nn w ^ 2
    have hE : 0 ≤ E := by positivity
    have h1 : ∑ x, σ x * ‖H x‖ ^ 2 - ∑ x, |σ x| * E ≤ ∑ x, σ x * ‖f x w‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have h2 : |σ x * (‖f x w‖ ^ 2 - ‖H x‖ ^ 2)| ≤ |σ x| * E := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hclose x) (abs_nonneg _)
      have := (abs_le.1 h2).1
      linarith
    have h2 := hσ H hH
    rw [← Finset.sum_mul] at h1
    have h3 := mul_le_mul_of_nonneg_right hσ1 hE
    linarith
  -- all frequencies
  have hPars : ∑ w, F w ^ 2 = C := by
    have h1 := sum_norm_hat_pi (Θ := Θ) fun y : J → ZMod Θ => ∏ j, G j (y j)
    simp only [F, hatProd_eq]
    rw [h1]
    have h2 : ∑ y : J → ZMod Θ, ‖∏ j, G j (y j)‖ ^ 2 = ∏ j, ∑ t, ‖G j t‖ ^ 2 := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun y _ => by rw [norm_prod, Finset.prod_pow]
    rw [h2]
    simp only [hGn, hg, Finset.prod_const_one, mul_one]
    rfl
  have hmsum : ∑ w, mm w ^ 2 ≤ dd * C := by
    have h1 := sum_sq_average_le A F D (fun _ => True) (fun _ _ _ => trivial) dd
      (card_goodSet_le A I hB hI hA ϱ hϱ hϱ0 hϱ1) (by positivity)
    rwa [Finset.filter_true, hPars] at h1
  have hnsum : ∑ w, nn w ^ 2 ≤ bb * C := by
    have h1 := sum_sq_average_le A F (fun w => (D w)ᶜ) (fun w => e₀ ≤ (exceptional I τ w).card)
      (fun w θ hθ => not_lt.1 fun h' => (mem_compl.1 hθ) (mem_filter.2 ⟨mem_univ _, h'⟩)) 1 (fun w => by
        rw [mul_one]
        have := card_le_univ ((D w)ᶜ)
        rw [Fintype.card_fun, ZMod.card] at this
        exact_mod_cast this) zero_le_one
    have h2 := sum_bad_le G (fun j => by simp only [hGn]; exact hg j) I (e₀ := e₀) hτ p hp0 hp1 fun j hj => by
      refine le_trans (le_of_eq ?_) (hgp j hj)
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [G]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [one_mul] at h1
    exact (h1.trans h2).trans (le_of_eq (mul_comm _ _))
  have hmass : ∀ x, ∑ w, ‖f x w‖ ^ 2 = C * ∑ y : J → ZMod Θ, if mulA A y = k x then ∏ j, g j (y j) ^ 2 else 0 :=
    fun x => by
      simp only [f, sum_hatProd_eq]
      rw [sum_norm_hat_pi]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      split
      · rw [norm_prod, ← Finset.prod_pow]; exact Finset.prod_congr rfl fun j _ => hGn j _
      · simp
  have h1 : ∑ w, ∑ x, σ x * ‖f x w‖ ^ 2 =
      C * ∑ x, σ x * ∑ y : J → ZMod Θ, if mulA A y = k x then ∏ j, g j (y j) ^ 2 else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, hmass]; ring
  have hQ : 0 ≤ Q := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hσ1
  have h2 : -(Q * ((3 * η + ζ) * dd + (1 + 1 / ζ) * bb)) * C ≤ ∑ w, ∑ x, σ x * ‖f x w‖ ^ 2 := by
    refine le_trans ?_ (Finset.sum_le_sum fun w _ => one w)
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h3 := mul_le_mul_of_nonneg_left hmsum (by positivity : 0 ≤ 3 * η + ζ)
    have h4 := mul_le_mul_of_nonneg_left hnsum (by positivity : 0 ≤ 1 + 1 / ζ)
    have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hQ
    linarith
  rw [h1] at h2
  refine le_of_mul_le_mul_left ?_ hC
  linarith

end

end ConsistentRankingLawsEveryFixedFractionBelowOne
