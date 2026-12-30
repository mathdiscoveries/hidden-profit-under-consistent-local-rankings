/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# The numerical estimates

The relations between the constants that the construction uses, and the estimates of the error terms that follow from them.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


/-- The relations between the constants. Here `P₁ = P / s` and `L' = L / 2`. -/
structure Numbers (a s K D C B q P P₁ L L' T h : ℕ) : Prop where
  ha : a = 10 ^ 9
  hs : 9 ≤ s
  hK : K = 64 * s
  hD : D = 128 * s * 10 ^ 8
  hC : C = D * K
  hB : B = K.factorial
  hq : q.Prime
  hKq : K < q
  hP : P = s * P₁
  hL : L = P ^ (2 * a)
  hL' : L = 2 * L'
  hh : 2 ^ h = 2 * T
  hT0 : P ^ (2 * a + 2) < T
  hT1 : T ≤ 2 * P ^ (2 * a + 2)
  h1 : 14 * (q * B) ≤ P
  h2 : B * (4 * B + 1) ≤ 2 * P
  h3 : 8 * s ≤ P
  h4 : C ^ 2 ≤ 4 * P
  h5 : 4 * a + 16 ≤ P
  h6 : 2 ^ P * P ^ (2 * a + 200) ≤ P ^ P₁
  h7 : B * q + C * P * 10 ^ 8 * L < T
  h8 : ((2 * T : ℕ) : ℝ) * (1 + 1 / (32 * s)) ^ P < 2 ^ P₁

section Estimates

variable {x : ℝ} {a M : ℕ}

/-- The discarded terms of the expansion. -/
theorem eta_le (hx : 2 ≤ x) (ha : a = 10 ^ 9) {m₂ : ℕ} (hm : M ≤ 10 ^ 7 * (m₂ + 1)) :
    2 ^ M * (1 / x ^ (a - 2)) ^ (m₂ + 1) ≤ 1 / (x ^ M) ^ 98 := by
  have hx1 : 1 ≤ x := by linarith
  have h1 : M * 99 ≤ (a - 2) * (m₂ + 1) := by subst ha; omega
  have h2 : (2 : ℝ) ^ M ≤ x ^ M := pow_le_pow_left₀ (by norm_num) hx M
  have h3 : (1 / x ^ (a - 2)) ^ (m₂ + 1) ≤ 1 / (x ^ M) ^ 99 := by
    rw [one_div_pow, ← pow_mul, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hx1 h1)
  calc _ ≤ x ^ M * (1 / (x ^ M) ^ 99) := mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = _ := by rw [pow_succ (x ^ M) 98]; field_simp

/-- The volume of the good points. -/
theorem volume_le (hx : 2 ≤ x) (ha : a = 10 ^ 9) {g₀ : ℕ} (hg : 10 ^ 8 * g₀ ≤ M + 10 ^ 8) (haM : a ≤ M) :
    2 ^ M * (1 / x ^ (a - 2)) ^ (M - g₀) ≤ 1 / (x ^ M) ^ (a - 14) := by
  have hx1 : 1 ≤ x := by linarith
  have h1 : M * (a - 14 + 1) ≤ (a - 2) * (M - g₀) := by subst ha; omega
  have h2 : (2 : ℝ) ^ M ≤ x ^ M := pow_le_pow_left₀ (by norm_num) hx M
  have h3 : (1 / x ^ (a - 2)) ^ (M - g₀) ≤ 1 / (x ^ M) ^ (a - 14 + 1) := by
    rw [one_div_pow, ← pow_mul, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hx1 h1)
  calc _ ≤ x ^ M * (1 / (x ^ M) ^ (a - 14 + 1)) := mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = _ := by rw [pow_succ (x ^ M) (a - 14)]; field_simp

/-- The mass of the bad frequencies. -/
theorem bad_le {P P₁ : ℕ} (hP : 0 < P) (h6 : 2 ^ P * P ^ (2 * a + 200) ≤ P ^ P₁) :
    (2 : ℝ) ^ (P * M) * (1 / (P : ℝ)) ^ (P₁ * M) ≤ 1 / ((P : ℝ) ^ M) ^ (2 * a + 200) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h : (2 : ℝ) ^ P * (P : ℝ) ^ (2 * a + 200) ≤ (P : ℝ) ^ P₁ := by exact_mod_cast h6
  have h1 := pow_le_pow_left₀ (by positivity) h M
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h1
  rw [one_div_pow, ← pow_mul, mul_comm M, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h1

/-- **The error of one conditional mass.** -/
theorem mass_error_le {y η dd bb Q : ℝ} (hy : 8 ≤ y) (ha : a = 10 ^ 9) (hQ0 : 0 ≤ Q) (hQ : Q ≤ y) (hη : η ≤ 1 / y ^ 98)
    (hdd0 : 0 ≤ dd) (hdd : dd ≤ 1 / y ^ (a - 14)) (hbb : bb ≤ 1 / y ^ (2 * a + 200)) :
    Q * ((3 * η + 1 / y ^ 98) * dd + (1 + 1 / (1 / y ^ 98)) * bb) ≤ 1 / y ^ (a + 70) := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  obtain ⟨m, hm⟩ : ∃ m, a = m + 14 := ⟨a - 14, by omega⟩
  have h1 : (3 * η + 1 / y ^ 98) * dd ≤ 4 / y ^ (m + 98) := by
    calc _ ≤ (4 / y ^ 98) * (1 / y ^ m) := by
          refine mul_le_mul ?_ (by rwa [hm, Nat.add_sub_cancel] at hdd) hdd0 (by positivity)
          have : (4 : ℝ) / y ^ 98 = 3 * (1 / y ^ 98) + 1 / y ^ 98 := by ring
          linarith
      _ = _ := by rw [pow_add]; field_simp
  have h2 : (1 + 1 / (1 / y ^ 98)) * bb ≤ 2 / y ^ (m + 98) := by
    have h3 : 1 ≤ y ^ 98 := one_le_pow₀ hy1
    calc _ ≤ (2 * y ^ 98) * (1 / y ^ (2 * a + 200)) := by
          rw [one_div_one_div]
          refine (mul_le_mul_of_nonneg_left hbb (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ ≤ (2 * y ^ 98) * (1 / y ^ (98 + (m + 98))) := by
          refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hy1 (by omega))) (by positivity)
      _ = _ := by rw [pow_add y 98 (m + 98)]; field_simp
  have h3 : a + 70 + 1 + 1 ≤ m + 98 := by omega
  calc _ ≤ y * (4 / y ^ (m + 98) + 2 / y ^ (m + 98)) :=
        (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hQ0).trans (mul_le_mul_of_nonneg_right hQ (by positivity))
    _ = y * 6 * (1 / y ^ (m + 98)) := by ring
    _ ≤ y * 6 * (1 / y ^ (a + 70 + 1 + 1)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hy1 h3)) (by positivity)
    _ = 6 / y * (1 / y ^ (a + 70)) := by rw [pow_succ, pow_succ]; field_simp
    _ ≤ 1 * (1 / y ^ (a + 70)) := mul_le_mul_of_nonneg_right (by rw [div_le_one hy0]; linarith) (by positivity)
    _ = _ := one_mul _

/-- The numerical bound for the large deviations. -/
theorem tail_le (hx : (4 * a + 16 : ℝ) ≤ x) (hM : 0 < M) {C : ℝ} (hC : C ^ 2 ≤ 4 * x) (m : ℕ) (hm : (m : ℝ) = x * M * x ^ (2 * a)) :
    2 ^ M * Real.exp (m * (1 / x ^ a * C) ^ 2 / 8 - 1 / x ^ a * (M * x ^ (a + 2))) ≤
      1 / (2 * ((x ^ M) * (x ^ M) ^ (2 * a + 6))) := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (m : ℝ) * (1 / x ^ a * C) ^ 2 / 8 = x * M * C ^ 2 / 8 := by
    rw [hm, mul_pow, one_div_pow, ← pow_mul, mul_comm a 2]; field_simp
  have h2 : 1 / x ^ a * (M * x ^ (a + 2)) = M * x ^ 2 := by rw [pow_add]; field_simp
  have h3 : x * M * C ^ 2 / 8 - M * x ^ 2 ≤ -(M * (x * (2 * a + 8))) := by
    have h4 : x * M * C ^ 2 ≤ x * M * (4 * x) := mul_le_mul_of_nonneg_left hC (by positivity)
    have h5 : M * x * (4 * a + 16) ≤ M * x * x := mul_le_mul_of_nonneg_left hx (by positivity)
    nlinarith
  have h4 : (x ^ (2 * a + 8)) ^ M ≤ Real.exp (M * (x * (2 * a + 8))) := by
    have h5 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h6 : Real.exp (M * (x * (2 * a + 8))) = (Real.exp x ^ (2 * a + 8)) ^ M := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h6]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hx0.le h5 _) M
  have h5 : (2 : ℝ) * 2 ^ M ≤ x ^ M := by
    calc (2 : ℝ) * 2 ^ M ≤ 2 ^ M * 2 ^ M := mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hM.ne') (by positivity)
      _ = 4 ^ M := by rw [← mul_pow]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) M
  have h6 : (x ^ (2 * a + 8)) ^ M = x ^ M * (x ^ M * (x ^ M) ^ (2 * a + 6)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  rw [h1, h2]
  calc _ ≤ 2 ^ M * Real.exp (-(M * (x * (2 * a + 8)))) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) (by positivity)
    _ ≤ 2 ^ M * (1 / (x ^ (2 * a + 8)) ^ M) := by
        rw [Real.exp_neg, ← one_div]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h4) (by positivity)
    _ ≤ _ := by
        rw [h6, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have := mul_le_mul_of_nonneg_right h5 (show 0 ≤ x ^ M * (x ^ M) ^ (2 * a + 6) by positivity)
        linarith

/-- The geometric weight near the center. -/
theorem near_le (hx : 27 ≤ x) (hM : 0 < M) (g : ℕ) (hg : 0 < g) :
    1 / (x ^ M) ^ (a + 70) ≤ 1 / (x ^ M) ^ (a + 5) * ((g : ℝ) / (g + 1)) ^ (3 * (M * g)) / 2 := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have h1 : (1 / 3 : ℝ) ≤ ((g : ℝ) / (g + 1)) ^ g := by
    have h2 : ((g + 1 : ℝ) / g) ^ g ≤ 3 := by
      calc ((g + 1 : ℝ) / g) ^ g ≤ (Real.exp (1 / g)) ^ g := by
            refine pow_le_pow_left₀ (by positivity) ?_ g
            rw [add_div, div_self hg'.ne', add_comm]; exact Real.add_one_le_exp _
        _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [show (g : ℝ) / (g + 1) = ((g + 1 : ℝ) / g)⁻¹ from (inv_div _ _).symm, inv_pow, one_div]
    exact inv_anti₀ (by positivity) h2
  have h2 : 1 / x ^ M ≤ ((g : ℝ) / (g + 1)) ^ (3 * (M * g)) := by
    calc 1 / x ^ M ≤ 1 / 27 ^ M := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hx M)
      _ = ((1 / 3 : ℝ) ^ 3) ^ M := by rw [← one_div_pow]; norm_num
      _ ≤ ((((g : ℝ) / (g + 1)) ^ g) ^ 3) ^ M := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h1 3) M
      _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hy : 2 ≤ x ^ M := by
    calc (2 : ℝ) ≤ x := by linarith
      _ ≤ x ^ M := le_self_pow₀ (by linarith) hM.ne'
  set y := x ^ M
  have hy0 : 0 < y := by linarith
  calc 1 / y ^ (a + 70) ≤ 1 / y ^ (a + 5 + 1 + 1) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    _ = 1 / y ^ (a + 5) * (1 / y) / y := by rw [pow_succ, pow_succ]; field_simp
    _ ≤ 1 / y ^ (a + 5) * (1 / y) / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hy
    _ ≤ _ := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)

/-- **The total mass of the correction.** -/
theorem correction_le (hx : 4 ≤ x) {Θ : ℝ} (hΘ0 : 0 ≤ Θ) (hΘ : Θ ≤ 4 * x ^ (2 * a + 2)) (g : ℕ) (hg : (g : ℝ) = x ^ (a + 2)) :
    1 / (x ^ M) ^ (2 * a + 6) * Θ ^ M + 1 / (x ^ M) ^ (a + 5) * (2 / (1 - (g : ℝ) / (g + 1))) ^ M ≤ 2 / (x ^ M) ^ 2 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : Θ ^ M ≤ (x ^ M) ^ (2 * a + 4) := by
    rw [← pow_mul, mul_comm M, pow_mul]
    refine pow_le_pow_left₀ hΘ0 (hΘ.trans ?_) M
    rw [pow_succ x (2 * a + 3), mul_comm]
    exact mul_le_mul (pow_le_pow_right₀ hx1 (by omega)) hx (by norm_num) (by positivity)
  have hg1 : 1 ≤ (g : ℝ) := by rw [hg]; exact one_le_pow₀ hx1
  have h2 : (2 / (1 - (g : ℝ) / (g + 1))) ^ M ≤ (x ^ M) ^ (a + 3) := by
    have h3 : 2 / (1 - (g : ℝ) / (g + 1)) = 2 * (g + 1) := by
      have : 1 - (g : ℝ) / (g + 1) = 1 / (g + 1) := by field_simp; ring
      rw [this]; field_simp
    rw [h3, ← pow_mul, mul_comm M, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ M
    rw [pow_succ x (a + 2), ← hg]
    nlinarith
  have hy : 0 < x ^ M := by positivity
  calc _ ≤ 1 / (x ^ M) ^ (2 * a + 6) * (x ^ M) ^ (2 * a + 4) + 1 / (x ^ M) ^ (a + 5) * (x ^ M) ^ (a + 3) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by
        rw [show 2 * a + 6 = 2 * a + 4 + 2 by ring, show a + 5 = a + 3 + 2 by ring, pow_add _ (2 * a + 4) 2, pow_add _ (a + 3) 2]
        field_simp; ring

end Estimates

end ConsistentRankingLawsEveryFixedFractionBelowOne
