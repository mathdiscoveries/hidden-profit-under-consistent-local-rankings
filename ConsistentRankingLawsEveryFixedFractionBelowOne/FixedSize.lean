/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Exposure
public import ConsistentRankingLawsEveryFixedFractionBelowOne.BitForms
public import Mathlib.Logic.Equiv.Prod

/-!
# The hidden profit at one market size

The signed law on bits with its correction satisfies all conditions of `exists_profit_of_bits`.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


open Finset

/-- A sum over all bits as a double sum over the bits of the groups and the digits. -/
theorem sum_bits {β ι : Type} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] {h : ℕ}
    (F : (β → Bool) → (ι → Fin h → Bool) → ℝ) :
    ∑ v : β ⊕ (ι × Fin h) → Bool, F (fun a => v (Sum.inl a)) (fun i k => v (Sum.inr (i, k))) = ∑ b, ∑ d, F b d := by
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp ((Equiv.sumArrowEquivProdArrow β (ι × Fin h) Bool).trans
    ((Equiv.refl _).prodCongr (Equiv.curry ι (Fin h) Bool))) fun p : (β → Bool) × (ι → Fin h → Bool) => F p.1 p.2

/-- Sums over completions of a joint exposure, reduced to exposures of the bits of the groups for fixed digits. -/
theorem sum_agree_nonneg {β ι : Type} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] {h : ℕ}
    (F : (β → Bool) → (ι → Fin h → Bool) → ℝ) (S : Finset (β ⊕ (ι × Fin h))) (v : β ⊕ (ι × Fin h) → Bool)
    (hF : ∀ d, 0 ≤ ∑ b ∈ agree (univ.filter fun a => Sum.inl a ∈ S) (fun a => v (Sum.inl a)), F b d) :
    0 ≤ ∑ w ∈ agree S v, F (fun a => w (Sum.inl a)) (fun i k => w (Sum.inr (i, k))) := by
  let D : Finset (ι × Fin h) := univ.filter fun p => Sum.inr p ∈ S
  let E : Finset β := univ.filter fun a => Sum.inl a ∈ S
  have h1 : ∑ w ∈ agree S v, F (fun a => w (Sum.inl a)) (fun i k => w (Sum.inr (i, k))) =
      ∑ b, ∑ d, if b ∈ agree E (fun a => v (Sum.inl a)) ∧ ∀ p ∈ D, d p.1 p.2 = v (Sum.inr p) then F b d else 0 := by
    rw [← sum_bits fun b d => if b ∈ agree E (fun a => v (Sum.inl a)) ∧ ∀ p ∈ D, d p.1 p.2 = v (Sum.inr p) then F b d else 0,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [agree, D, E, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => ⟨fun a ha => h _ ha, fun p hp => h _ hp⟩
    · rintro ⟨h2, h3⟩ (a | p) hp
      · exact h2 a hp
      · exact h3 p hp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_nonneg fun d _ => ?_
  by_cases h2 : ∀ p ∈ D, d p.1 p.2 = v (Sum.inr p)
  · simp only [and_iff_left h2]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hF d
  · exact (Finset.sum_eq_zero fun b _ => ite_eq_right fun h3 => h2 h3.2).ge

theorem card_left_le {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β] (S : Finset (α ⊕ β)) {k : ℕ} (hS : S.card ≤ k) :
    (univ.filter fun a => Sum.inl a ∈ S).card ≤ k :=
  (card_le_card_of_injOn Sum.inl (fun _ ha => (mem_filter.1 (mem_coe.1 ha)).2) Sum.inl_injective.injOn).trans hS

theorem abs_affine_le {β Λ : Type} [Fintype β] (e₀ : Λ → ℝ) (e : Λ → β → ℝ) (v : β → Bool) (l : Λ) :
    |affine e₀ e (bitVal v) l| ≤ |e₀ l| + ∑ i, |e l i| := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
  rw [abs_mul, bitVal]
  split <;> simp

/-- **The hidden profit at one size.** The number of variables of the modular system is `6 G`. -/
theorem exists_profit_of_numbers {a s K D C B q P P₁ L L' T h : ℕ} (H : Numbers a s K D C B q P P₁ L L' T h)
    {b₀ R U V c H₁ Z W G n k : ℕ} (hb₀ : b₀ = 5 * (P * L + h)) (hR : R = (6 + q) * (4 * T + 2 * C * P * L * 10 ^ 8) + B * q)
    (hU : U = 7 * (h + 2 * C * P * L * 10 ^ 8)) (hV : V = 24 * (C + 1)) (hc : c = U * V + 1) (hH : H₁ = V * R ^ 2)
    (hZ : Z = 8 * R ^ 2 + 5 * H₁ * b₀) (hW : W = Z + 2 * c * (Z + 1)) (hG : 10 ^ 6 ≤ 6 * G) (hGR : 16 * R ^ 2 ≤ 6 * G)
    (hk : 2 ≤ k) (hkE : s * k + 4 * (P * (30 * G) * L) ≤ s * (P * (30 * G) * L)) (hn : b₀ * (6 * G) + 2 * c + 1 ≤ n) :
    0 < W ∧ ∃ M : Market n, Nonempty (ConsistentModel k M) ∧ ∃ x : Portfolio n, x.size M = 1 ∧
      ∀ R, 1 / (2 * (W : ℝ)) ≤ x.profit M R := by
  classical
  have : NeZero q := ⟨H.hq.ne_zero⟩
  have : NeZero (2 * T) := ⟨by have := H.T_pos; omega⟩
  set M := 30 * G with hMdef
  have hP0 := H.P_pos
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP0
  have hP8 : (72 : ℝ) ≤ P := by have := H.h3; have := H.hs; exact_mod_cast (show 72 ≤ P by omega)
  have hM0 : 0 < M := by omega
  have hTR : T ≤ R := by
    rw [hR]
    have : 4 * T + 2 * C * P * L * 10 ^ 8 ≤ (6 + q) * (4 * T + 2 * C * P * L * 10 ^ 8) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hPT : P ≤ T := (Nat.le_self_pow (by omega) P).trans H.hT0.le
  have hRR : R ≤ R ^ 2 := Nat.le_self_pow (by norm_num) R
  have haM : a ≤ M := by have := H.h5; omega
  -- the modular system
  let r := 6 * G / 10 ^ 5
  obtain ⟨π, hπ⟩ := exists_expander G r (by omega)
  have hΦ : ∀ l : Fin 24 × Fin G → ZMod q, l ≠ 0 → wt l ≤ 2 * r → 2 * wt l < wt (rowMap π l) := fun l hl hw => by
    have h1 : ∀ {κ : Type} [Fintype κ] (f : κ → ZMod q), (suppOf f).card = wt f := fun f => by
      unfold suppOf wt; congr
    have h2 := card_supp_transposeRows π hπ l hl (by rw [h1]; exact hw)
    rw [h1, h1] at h2
    exact h2
  obtain ⟨b, hb⟩ := exists_bad_targets (q := q) (N := 6 * G) (by have := H.q_ge; nlinarith) (by omega)
    (ι := Fin G × Fin 6) (Row := Fin 24 × Fin G) (by simp [mul_comm]) (by simp; ring) (rowSum π)
  have hι : Fintype.card ((Fin G × Fin 6) ⊕ (Fin 24 × Fin G)) = M := by simp [hMdef]; ring
  -- the matrix
  let g₀ := (M + 10 ^ 8 - 1) / 10 ^ 8
  let m₂ := M / 10 ^ 7
  obtain ⟨A, hAC, hAρ, hA⟩ := H.exists_matrix (g₀ := g₀) hι hM0 (by omega)
  have hhalf : ∀ i, rowHalf A L' i ≤ C * P * 10 ^ 8 * L := fun i => by
    rw [rowHalf, ← Finset.sum_mul]
    calc _ ≤ 2 * C * P * 10 ^ 8 * L' := Nat.mul_le_mul_right _ (hAρ i)
      _ = _ := by rw [H.hL']; ring
  have hrange : ∀ i, B * q + rowHalf A L' i < T := fun i => lt_of_le_of_lt (Nat.add_le_add_left (hhalf i) _) H.h7
  -- the signed law
  let σ := sigma (rowMap π) b r
  have hσ1 : ∑ x, |σ x| ≤ (q : ℝ) ^ (6 * G) := by
    have h1 := sum_abs_sigma_le (rowMap π) b r hΦ
    rwa [show Fintype.card (Fin G × Fin 6) = 6 * G by simp [mul_comm]] at h1
  have hQ : (q : ℝ) ^ (6 * G) ≤ (P : ℝ) ^ M :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast H.q_le) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  set y : ℝ := (P : ℝ) ^ M with hydef
  have hy : 72 ≤ y := hP8.trans (le_self_pow₀ (by linarith) hM0.ne')
  let g := P ^ (a + 2)
  have hg : (g : ℝ) = (P : ℝ) ^ (a + 2) := by simp only [g]; push_cast; rfl
  have hg0 : 0 < g := pow_pos hP0 _
  let c₁ : ℝ := 1 / y ^ (2 * a + 6)
  let c₂ : ℝ := 1 / y ^ (a + 5)
  let θ : ℝ := (g : ℝ) / (g + 1)
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by simp only [θ]; rw [div_lt_one (by positivity)]; linarith
  let F : (Fin (P * M) × Fin L → Bool) → ((Fin G × Fin 6) ⊕ (Fin 24 × Fin G) → Fin h → Bool) → ℝ := fun e d =>
    nuLaw σ (reps π) A B T L' e d + kapLaw A T L' c₁ c₂ θ e d
  have hF : ∀ (E : Finset (Fin (P * M) × Fin L)), E.card ≤ k → ∀ e d, 0 ≤ ∑ b ∈ agree E e, F b d := by
    intro E hE e d
    have hEc : 4 * (P * M * L) ≤ s * Eᶜ.card := by
      rw [card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_sub]
      have := Nat.mul_le_mul_left s hE
      omega
    refine completion_nonneg σ (reps π) A (Θ := 2 * T) (R := M * g) (C := C) (t := 1 / (P : ℝ) ^ a) (E₁ := 1 / y ^ (a + 70))
      (tl := 1 / (2 * (y * y ^ (2 * a + 6)))) rfl H.hh H.hL' (by have := H.L_lt; omega) hrange (reps_le π H.q_ge)
      hσ1 hc₁ hc₂ hθ0 hθ1.le hAC (by positivity) ?_ ?_ ?_ ?_ ?_ E ?_ e d
    · rw [hι, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have h1 := tail_le (x := (P : ℝ)) (a := a) (M := M) (by exact_mod_cast H.h5) hM0 (C := C) (by exact_mod_cast H.h4) (P * M * L)
        (by rw [H.hL]; push_cast; ring)
      rw [show ((M * g : ℕ) : ℝ) = M * (P : ℝ) ^ (a + 2) by rw [Nat.cast_mul, hg]]
      exact h1
    · have h1 : (1 : ℝ) ≤ y * y ^ (2 * a + 6) := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · exact near_le (x := (P : ℝ)) (by linarith) hM0 g hg0
    · calc (q : ℝ) ^ (6 * G) * (1 / (2 * (y * y ^ (2 * a + 6)))) ≤ y * (1 / (2 * (y * y ^ (2 * a + 6)))) :=
            mul_le_mul_of_nonneg_right hQ (by positivity)
        _ = 1 / y ^ (2 * a + 6) / 2 := by field_simp
        _ ≤ _ := by simp only [c₁]; linarith
    · rw [hι]
      refine Nat.mul_le_mul_left _ (H.Bq_le.trans (Nat.le_self_pow (by omega) P))
    · exact fun κ₀ => H.mass_ge hι haM (g₀ := g₀) (m₂ := m₂) (r := r) (by omega) (by omega) (by omega) σ
        (fun f hf => sum_sigma_mul_normSq_nonneg (rowMap π) b r hΦ hf) hσ1 hQ (reps π) (reps_le π H.q_ge) (repsDep π)
        (card_repsDep_le π) (reps_congr π) A hA E hEc κ₀
  -- the total masses
  let Sκ : ℝ := ∑ e, ∑ d, kapLaw A T L' c₁ c₂ θ (L := L) (h := h) e d
  have hκ0 : ∀ e d, 0 ≤ kapLaw A T L' c₁ c₂ θ (L := L) (h := h) e d := kapLaw_nonneg A hc₁ hc₂ hθ0
  have hSκ0 : 0 ≤ Sκ := Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun d _ => hκ0 e d
  have hSκ : Sκ ≤ 2 / y ^ 2 := by
    have h1 := sum_kapLaw_le (J := Fin (P * M)) (L := L) A (T := T) (L' := L') (Θ := 2 * T) (c₁ := c₁) (c₂ := c₂) H.hh hc₂ hθ0 hθ1
    rw [hι] at h1
    refine h1.trans (correction_le (x := (P : ℝ)) (by linarith) (Nat.cast_nonneg _) ?_ g hg)
    have h2 : (T : ℝ) ≤ 2 * (P : ℝ) ^ (2 * a + 2) := by exact_mod_cast H.hT1
    push_cast; linarith
  have hν1 := sum_nuLaw_mul (J := Fin (P * M)) σ (reps π) A (Θ := 2 * T) rfl H.hh H.hL' hrange (reps_le π H.q_ge) fun _ => 1
  simp only [mul_one] at hν1
  rw [show ∑ x, σ x = 1 from sum_sigma (rowMap π) b r hΦ] at hν1
  let μ : ((Fin (P * M) × Fin L) ⊕ (((Fin G × Fin 6) ⊕ (Fin 24 × Fin G)) × Fin h) → Bool) → ℝ := fun v =>
    F (fun a => v (Sum.inl a)) (fun i k => v (Sum.inr (i, k))) / (1 + Sκ)
  have hS1 : 0 < 1 + Sκ := by linarith
  -- the cost
  let φ : ((Fin G × Fin 6) ⊕ (Fin 24 × Fin G) → ℤ) → ℝ := fun w => ∑ l, (resid π B b l w : ℝ) ^ 2
  let e₀ := bitConst π b B T L' A
  let e := bitCoef (q := q) (L := L) (h := h) π A
  have hcost : ∀ v, ∑ l, affine e₀ e (bitVal v) l ^ 2 = φ (wval A T L' (fun a => v (Sum.inl a)) fun i k => v (Sum.inr (i, k))) :=
    fun v => Finset.sum_congr rfl fun l _ => by rw [affine_bits]
  have hnorm : ∀ l, |e₀ l| + ∑ i, |e l i| ≤ R := fun l => by
    have h1 := norm_bits_le (L := L) π b B T L' hAρ H.hh (by
      calc 2 * C * P * 10 ^ 8 * L' = C * P * 10 ^ 8 * L := by rw [H.hL']; ring
        _ ≤ T := (Nat.le_add_left _ _).trans H.h7.le) l
    refine h1.trans (le_of_eq ?_)
    rw [hR]; congr 1; ring
  refine exists_profit_of_bits (N := 6 * G) (b₀ := b₀) (R' := R) (U := U) (V := V) (μ := μ) hc hH hZ hW (by omega) hk ?_ ?_ hn e₀ e hnorm
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hι, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hb₀]
    ring
  · simp; ring
  · intro l
    refine (card_used_le (L := L) π hAρ l).trans (le_of_eq ?_)
    rw [hU]; ring
  · intro p
    rw [hV]; exact card_forms_le π hAC p
  · intro v
    rw [hcost]
    have h1 := le_sum_resid_sq π H.hq H.coprime b hb (wval A T L' (fun a => v (Sum.inl a)) fun i k => v (Sum.inr (i, k)))
    simp only [φ]
    exact_mod_cast h1
  · simp only [μ]
    rw [← Finset.sum_div, sum_bits F]
    simp only [F, Finset.sum_add_distrib]
    rw [hν1]; exact div_self hS1.ne'
  · have h1 : ∑ v, μ v * ∑ l, affine e₀ e (bitVal v) l ^ 2 = (∑ e, ∑ d, kapLaw A T L' c₁ c₂ θ (L := L) (h := h) e d * φ (wval A T L' e d)) / (1 + Sκ) := by
      simp only [hcost, μ, div_mul_eq_mul_div]
      rw [← Finset.sum_div, sum_bits fun e d => F e d * φ (wval A T L' e d)]
      simp only [F, add_mul, Finset.sum_add_distrib]
      rw [sum_nuLaw_mul σ (reps π) A (Θ := 2 * T) rfl H.hh H.hL' hrange (reps_le π H.q_ge) φ,
        sum_sigma_mul_resid π (r := r) (by omega) hΦ B b, zero_add]
    have h2 : ∀ e' d, φ (wval A T L' e' d) ≤ 24 * G * (R : ℝ) ^ 2 := fun e' d => by
      let v : (Fin (P * M) × Fin L) ⊕ (((Fin G × Fin 6) ⊕ (Fin 24 × Fin G)) × Fin h) → Bool := Sum.elim e' fun p => d p.1 p.2
      have h3 : φ (wval A T L' e' d) = ∑ l, affine e₀ e (bitVal v) l ^ 2 := (hcost v).symm
      rw [h3]
      calc _ ≤ ∑ _l : Fin 24 × Fin G, (R : ℝ) ^ 2 := Finset.sum_le_sum fun l _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_affine_le e₀ e v l).trans (hnorm l)) 2
        _ = _ := by simp
    have h3 : ∑ e, ∑ d, kapLaw A T L' c₁ c₂ θ (L := L) (h := h) e d * φ (wval A T L' e d) ≤ Sκ * (24 * G * (R : ℝ) ^ 2) := by
      simp only [Sκ, Finset.sum_mul]
      exact Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (h2 e d) (hκ0 e d)
    have h4 : 32 * (R : ℝ) ^ 2 ≤ y ^ 2 := by
      have h5 : (M : ℝ) ≤ y := by
        have h6 : M < 2 ^ M := Nat.lt_two_pow_self
        calc (M : ℝ) ≤ 2 ^ M := by exact_mod_cast h6.le
          _ ≤ y := pow_le_pow_left₀ (by norm_num) (by linarith) M
      have h6 : 32 * R ^ 2 ≤ M := by omega
      have h7 : 32 * (R : ℝ) ^ 2 ≤ M := by exact_mod_cast h6
      nlinarith
    have h5 : Sκ * (16 * (R : ℝ) ^ 2) ≤ 1 := by
      calc _ ≤ 2 / y ^ 2 * (16 * (R : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hSκ (by positivity)
        _ = 32 * (R : ℝ) ^ 2 / y ^ 2 := by ring
        _ ≤ 1 := (div_le_one (by positivity)).2 h4
    have h6 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    rw [h1, div_le_iff₀ hS1]
    push_cast
    have h7 : Sκ * (24 * G * (R : ℝ) ^ 2) = 6 * G / 4 * (Sκ * (16 * (R : ℝ) ^ 2)) := by ring
    have h8 : 6 * (G : ℝ) / 4 * (Sκ * (16 * (R : ℝ) ^ 2)) ≤ 6 * G / 4 * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
    have h9 : 0 ≤ 6 * (G : ℝ) / 4 * Sκ := by positivity
    linarith
  · intro S hS v
    simp only [μ]
    rw [← Finset.sum_div]
    refine div_nonneg (sum_agree_nonneg F S v fun d => ?_) hS1.le
    exact hF _ (card_left_le S hS) _ d

end ConsistentRankingLawsEveryFixedFractionBelowOne
