/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Numbers
public import ConsistentRankingLawsEveryFixedFractionBelowOne.ExposureBound
public import ConsistentRankingLawsEveryFixedFractionBelowOne.SpreadMatrix
public import ConsistentRankingLawsEveryFixedFractionBelowOne.BinomialRoot
public import ConsistentRankingLawsEveryFixedFractionBelowOne.Completions
public import Mathlib.Data.Nat.Prime.Factorial

/-!
# The matrix and the masses for the chosen constants

The spreading matrix exists for the constants. In the construction, if at most `(1 - 4/s) J L` of the `J L` fair bits are exposed, with
`J = P M` groups of `L` bits, then each conditional mass of a full digit vector is at least `-P ^ (-(a + 70) M)`.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

variable {a s K D C B q P P₁ L L' T h : ℕ}

namespace Numbers

variable (H : Numbers a s K D C B q P P₁ L L' T h)
include H

theorem P_pos : 0 < P := by have := H.h5; omega

theorem B_pos : 0 < B := H.hB ▸ K.factorial_pos

theorem a_ge : 100 ≤ a := by rw [H.ha]; norm_num

theorem L_pos : 0 < L := H.hL ▸ pow_pos H.P_pos _

theorem T_pos : 0 < T := (Nat.zero_le _).trans_lt H.hT0

theorem two_le_K : 2 ≤ K := by have := H.hK; have := H.hs; omega

theorem q_ge : 6 ≤ q := by have := H.hK; have := H.hs; have := H.hKq; omega

theorem q_le : q ≤ P := by
  have h1 := H.h1
  have h2 := Nat.le_mul_of_pos_right q H.B_pos
  omega

theorem Bq_le : B * q ≤ P := by have h1 := H.h1; rw [mul_comm q B] at h1; omega

theorem coprime : B.Coprime q := by
  rw [H.hB, Nat.coprime_comm]; exact (Nat.Prime.coprime_iff_not_dvd H.hq).2 fun h => absurd ((Nat.Prime.dvd_factorial H.hq).1 h) (by have := H.hKq; omega)

theorem L_lt : L + 1 < 2 * T := by
  have h1 := H.hT0
  have h2 : L ≤ P ^ (2 * a + 2) := H.hL ▸ Nat.pow_le_pow_right H.P_pos (by omega)
  have := H.L_pos
  omega

/-- **The spreading matrix for the chosen constants.** -/
theorem exists_matrix [NeZero (2 * T)] {ι : Type} [Fintype ι] [DecidableEq ι] {M g₀ : ℕ} (hM : Fintype.card ι = M) (hM0 : 0 < M)
    (hg : M ≤ 10 ^ 8 * g₀) :
    ∃ A : ι → Fin (P * M) → ℕ, (∀ j, ∑ i, A i j ≤ C) ∧ (∀ i, ∑ j, A i j ≤ 2 * C * P * 10 ^ 8) ∧
      ∀ θ : ι → ZMod (2 * T), g₀ ≤ (univ.filter fun i => 2 * B * P ^ (a + 3) < dist0 ((B : ZMod (2 * T)) * θ i)).card →
        (univ.filter fun j => dist0 (∑ i, (A i j : ZMod (2 * T)) * θ i) ≤ P ^ (a + 3)).card < P₁ * M := by
  have hs : (0 : ℝ) < s := by have := H.hs; exact_mod_cast (show 0 < s by omega)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hg0 : 0 < g₀ := by omega
  rw [H.hC, H.hB]
  refine exists_spread_matrix (K := K) (D := D) (by have := H.two_le_K; omega) (1 / (32 * s)) (fun U hU => ?_) (hM ▸ hM0) ?_ _ ?_
  · -- a column misses a large set with small probability
    have h1 : (1 : ℝ) / (2 * 10 ^ 8) ≤ (U.card : ℝ) / Fintype.card ι := by
      rw [hM, div_le_div_iff₀ (by norm_num) hM']
      have h2 : M ≤ U.card * (2 * 10 ^ 8) := by omega
      rw [one_mul]; exact_mod_cast h2
    have h2 : (U.card : ℝ) / Fintype.card ι ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast card_le_univ U) (Nat.cast_nonneg _)
    have h3 : (1 - (U.card : ℝ) / Fintype.card ι) ^ D ≤ 1 / (64 * s) := by
      calc _ ≤ (Real.exp (-(1 / (2 * 10 ^ 8)))) ^ D := by
            refine pow_le_pow_left₀ (by linarith) ?_ D
            have := Real.add_one_le_exp (-(1 / (2 * 10 ^ 8) : ℝ))
            linarith
        _ = Real.exp (-(64 * s)) := by
            rw [← Real.exp_nat_mul, H.hD]; congr 1; push_cast; ring
        _ ≤ 1 / (64 * s) := by
            rw [Real.exp_neg, ← one_div]
            refine one_div_le_one_div_of_le (by positivity) ?_
            linarith [Real.add_one_le_exp (64 * s : ℝ)]
    have h4 : (1 : ℝ) / K = 1 / (64 * s) := by rw [H.hK]; push_cast; rfl
    calc _ ≤ (1 : ℝ) / (64 * s) + 1 / (64 * s) := add_le_add h3 h4.le
      _ = _ := by field_simp; norm_num
  · rw [hM, Fintype.card_fin, pow_mul, ← mul_pow, pow_mul]
    exact pow_lt_pow_left₀ H.h8 (by positivity) hM0.ne'
  · rw [Fintype.card_fin, ← H.hC]
    have h1 : C * P * M ≤ C * P * (10 ^ 8 * g₀) := Nat.mul_le_mul_left _ hg
    calc 2 * (C * (P * M)) = 2 * (C * P * M) := by ring
      _ ≤ 2 * (C * P * (10 ^ 8 * g₀)) := Nat.mul_le_mul_left _ h1
      _ < g₀ * (2 * C * P * 10 ^ 8 + 1) := by
        rw [show g₀ * (2 * C * P * 10 ^ 8 + 1) = 2 * (C * P * (10 ^ 8 * g₀)) + g₀ by ring]; omega

/-- **Every conditional mass is almost nonnegative.** -/
theorem mass_ge [NeZero q] [NeZero (2 * T)] {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {M g₀ m₂ r : ℕ}
    (hM : Fintype.card ι = M) (haM : a ≤ M) (hg : 10 ^ 8 * g₀ ≤ M + 10 ^ 8) (hm : M ≤ 10 ^ 7 * (m₂ + 1)) (hr : 6 * (g₀ + m₂) ≤ r)
    (σ : (V → ZMod q) → ℝ) (hσ : ∀ f, LowDeg r f → 0 ≤ ∑ x, σ x * ‖f x‖ ^ 2) {Q : ℝ} (hσ1 : ∑ x, |σ x| ≤ Q)
    (hQ : Q ≤ (P : ℝ) ^ M) (z : ι → (V → ZMod q) → ℕ) (hz : ∀ i x, z i x ≤ q) (dep : ι → Finset V)
    (hdep : ∀ i, (dep i).card ≤ 6) (hzdep : ∀ i x y, (∀ v ∈ dep i, x v = y v) → z i x = z i y) (A : ι → Fin (P * M) → ℕ)
    (hA : ∀ θ : ι → ZMod (2 * T), g₀ ≤ (univ.filter fun i => 2 * B * P ^ (a + 3) < dist0 ((B : ZMod (2 * T)) * θ i)).card →
      (univ.filter fun j => dist0 (∑ i, (A i j : ZMod (2 * T)) * θ i) ≤ P ^ (a + 3)).card < P₁ * M)
    (E : Finset (Fin (P * M) × Fin L)) (hE : 4 * (P * M * L) ≤ s * Eᶜ.card) (κ₀ : ι → ZMod (2 * T)) :
    -(1 / ((P : ℝ) ^ M) ^ (a + 70)) ≤ ∑ x, σ x * ∑ y : Fin (P * M) → ZMod (2 * T),
      if mulA A y = (fun i => (B : ZMod (2 * T)) * (z i x : ZMod (2 * T)) + κ₀ i) then ∏ j, binom (openBits E j).card (y j) else 0 := by
  classical
  have hP0 := H.P_pos
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP0
  have hP8 : (72 : ℝ) ≤ P := by have := H.h3; have := H.hs; exact_mod_cast (show 72 ≤ P by omega)
  have hM0 : 0 < M := by have := H.a_ge; omega
  have ha2 : a + 3 + (a - 2) = 2 * a + 1 := by have := H.a_ge; omega
  have hT0 : (P : ℝ) ^ (2 * a + 2) < T := by exact_mod_cast H.hT0
  have hT1 : (T : ℝ) ≤ 2 * (P : ℝ) ^ (2 * a + 2) := by exact_mod_cast H.hT1
  have hT : (0 : ℝ) < T := by exact_mod_cast H.T_pos
  have hy : (8 : ℝ) ≤ (P : ℝ) ^ M := by
    calc (8 : ℝ) ≤ P := by linarith
      _ ≤ _ := le_self_pow₀ (by linarith) hM0.ne'
  have hopen : ∀ j, (openBits E j).card ≤ L := fun j => (card_le_univ _).trans (by rw [Fintype.card_fin])
  -- groups with many open bits
  let I : Finset (Fin (P * M)) := univ.filter fun j => L ≤ s * (openBits E j).card
  have hI : P₁ * M + 2 * (P₁ * M) ≤ I.card := by
    have h1 : s * Eᶜ.card ≤ I.card * (s * L) + P * M * L := by
      rw [card_compl_eq_sum, Finset.mul_sum]
      calc ∑ j, s * (openBits E j).card ≤ ∑ j, ((if j ∈ I then s * L else 0) + L) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases h : j ∈ I
            · rw [ite_eq_left h]; exact (Nat.mul_le_mul_left _ (hopen j)).trans (Nat.le_add_right _ _)
            · rw [ite_eq_right h, zero_add]
              exact (not_le.1 fun h' => h (mem_filter.2 ⟨mem_univ _, h'⟩)).le
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.sum_const, card_univ,
              Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    have h2 : 3 * (P₁ * M) * (s * L) ≤ I.card * (s * L) := by
      have h3 : P * M * L = P₁ * M * (s * L) := by rw [H.hP]; ring
      rw [h3] at h1 hE
      linarith
    have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos (by have := H.hs; omega) H.L_pos)
    omega
  have hQ0 : 0 ≤ Q := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hσ1
  have hη := eta_le (x := (P : ℝ)) (by linarith) H.ha hm
  have key := signed_mass_ge σ hσ hσ1 z hz dep hdep hzdep κ₀ A I (τ := P ^ (a + 3)) (e₀ := P₁ * M) (t₀ := P₁ * M) (g₀ := g₀) (m₂ := m₂)
    (B := B) H.B_pos (pow_pos hP0 _) hI hA hr (1 / (P : ℝ) ^ (a - 2)) (1 / (P : ℝ) ^ (a - 2)) (1 / P) (1 / ((P : ℝ) ^ M) ^ 98)
    (by
      have h1 : (14 * (q * B) : ℝ) ≤ P := by exact_mod_cast H.h1
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc (7 * (q * (2 * B * (P : ℝ) ^ (a + 3)))) * (P : ℝ) ^ (a - 2) = 14 * (q * B) * (P : ℝ) ^ (a + 3 + (a - 2)) := by
            rw [pow_add (P : ℝ) (a + 3) (a - 2)]; ring
        _ ≤ P * (P : ℝ) ^ (a + 3 + (a - 2)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (P : ℝ) ^ (2 * a + 2) := by rw [ha2, pow_succ (P : ℝ) (2 * a + 1), mul_comm]
        _ ≤ 2 * T := by linarith)
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith))
    (by
      rw [hM]
      refine hη.trans ?_
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith))
    (by
      have h1 : (B * (4 * B + 1) : ℝ) ≤ 2 * P := by exact_mod_cast H.h2
      have h2 : (1 : ℝ) ≤ (P : ℝ) ^ (a + 3) := one_le_pow₀ (by linarith)
      push_cast
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      calc (B * (2 * (2 * B * (P : ℝ) ^ (a + 3)) + 1)) * (P : ℝ) ^ (a - 2)
          ≤ (B * (4 * B + 1) * (P : ℝ) ^ (a + 3)) * (P : ℝ) ^ (a - 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) B)
            linarith
        _ = B * (4 * B + 1) * (P : ℝ) ^ (a + 3 + (a - 2)) := by rw [pow_add (P : ℝ) (a + 3) (a - 2)]; ring
        _ ≤ 2 * P * (P : ℝ) ^ (a + 3 + (a - 2)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * (P : ℝ) ^ (2 * a + 2) := by rw [ha2, pow_succ (P : ℝ) (2 * a + 1)]; ring
        _ ≤ 2 * T := by linarith)
    (by positivity) (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)) (by positivity)
    (by rw [div_le_one hP']; linarith) (by positivity) (fun j y => √(binom (openBits E j).card y))
    (fun j => by
      simp only [Real.sq_sqrt (binom_nonneg _ _)]
      exact sum_binom (lt_of_le_of_lt (hopen j) (by have := H.L_lt; omega)))
    (fun j hj => by
      have h1 := (mem_filter.1 hj).2
      have h2 : (L : ℝ) ≤ s * ((openBits E j).card + 1 : ℝ) := by
        have : (L : ℝ) ≤ s * (openBits E j).card := by exact_mod_cast h1
        have := Nat.cast_nonneg (α := ℝ) s
        linarith
      have hs : (0 : ℝ) < s := by have := H.hs; exact_mod_cast (show 0 < s by omega)
      have hL : (0 : ℝ) < L := by exact_mod_cast H.L_pos
      have h3 : (8 * s : ℝ) ≤ P := by exact_mod_cast H.h3
      refine (mul_le_mul_of_nonneg_left (sum_sq_sqrt_binom_sub_le (lt_of_le_of_lt (Nat.add_le_add_right (hopen j) 1) H.L_lt))
        (by positivity)).trans ?_
      have h4 : 2 / ((openBits E j).card + 1 : ℝ) ≤ 2 * s / L := by
        rw [div_le_div_iff₀ (by positivity) hL]; linarith
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
      have h5 : (L : ℝ) = (P : ℝ) ^ (2 * a) := by exact_mod_cast H.hL
      have h6 : (T : ℝ) ^ 2 ≤ (2 * (P : ℝ) ^ (2 * a + 2)) ^ 2 := pow_le_pow_left₀ hT.le hT1 2
      push_cast
      rw [h5, div_mul_div_comm, div_le_div_iff₀ (by positivity) hP', one_mul]
      calc ((2 * (T : ℝ)) ^ 2 * (2 * s)) * P = 8 * s * T ^ 2 * P := by ring
        _ ≤ P * (2 * (P : ℝ) ^ (2 * a + 2)) ^ 2 * P := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul h3 h6 (by positivity) hP'.le) hP'.le
        _ = _ := by ring)
  refine le_trans (neg_le_neg ?_) (key.trans (le_of_eq ?_))
  · rw [hM, Fintype.card_fin]
    exact mass_error_le hy H.ha hQ0 hQ hη (by positivity) (volume_le (by linarith) H.ha hg haM) (bad_le hP0 H.h6)
  · simp only [Real.sq_sqrt (binom_nonneg _ _)]

end Numbers

end ConsistentRankingLawsEveryFixedFractionBelowOne
