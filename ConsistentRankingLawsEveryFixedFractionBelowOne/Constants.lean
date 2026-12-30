/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConsistentRankingLawsEveryFixedFractionBelowOne.Defs
public import ConsistentRankingLawsEveryFixedFractionBelowOne.Numbers
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The explicit constants satisfy the numerical relations

For `0 < d < 1` the constants at the fraction `d` satisfy all relations of `Numbers`, and for all large sizes the number
of variables and the level fit together.
-/

@[expose] public section

noncomputable section

namespace ConsistentRankingLawsEveryFixedFractionBelowOne


/-! ## Relations -/

section Relations

variable {a s K D C B q P L T h X : ℕ}

/-- For every `N` there is a least power of two greater than `N`. -/
theorem least_power_of_two (N : ℕ) :
    (∃ e : ℕ, sInf {m : ℕ | (∃ e : ℕ, m = 2 ^ e) ∧ N < m} = 2 ^ e) ∧
      N < sInf {m : ℕ | (∃ e : ℕ, m = 2 ^ e) ∧ N < m} :=
  Nat.sInf_mem (s := {m : ℕ | (∃ e : ℕ, m = 2 ^ e) ∧ N < m}) ⟨2 ^ N, ⟨N, rfl⟩, Nat.lt_two_pow_self⟩

/-- For `N > 0`, the least power of two above `N` is at most `2 N`. -/
theorem least_power_of_two_le {N : ℕ} (hN : 0 < N) : sInf {m : ℕ | (∃ e : ℕ, m = 2 ^ e) ∧ N < m} ≤ 2 * N := by
  obtain ⟨⟨e, he⟩, h1⟩ := least_power_of_two N
  by_contra h2
  rw [he] at h1 h2
  cases e with
  | zero => rw [pow_zero] at h1; omega
  | succ e =>
    have h3 : N < 2 ^ e := by rw [pow_succ] at h2; omega
    have h4 := Nat.sInf_le (s := {m : ℕ | (∃ e : ℕ, m = 2 ^ e) ∧ N < m}) ⟨⟨e, rfl⟩, h3⟩
    rw [he, pow_succ] at h4
    have := Nat.two_pow_pos e
    omega

theorem two_pow_log {N : ℕ} : 2 ^ Nat.log 2 (2 * sInf {m : ℕ | (∃ e : ℕ, m = 2 ^ e) ∧ N < m}) =
    2 * sInf {m : ℕ | (∃ e : ℕ, m = 2 ^ e) ∧ N < m} := by
  obtain ⟨⟨e, he⟩, -⟩ := least_power_of_two N
  rw [he, ← pow_succ', Nat.log_pow (by norm_num)]

/-- The factors of `X` are small compared with `X`. -/
theorem factor_bounds (ha : 1 ≤ a) (hs : 1 ≤ s) (hB : 1 ≤ B) (hC : 1 ≤ C) (hq : 1 ≤ q) (hX : X = 1000 * a * s * B * C * q) :
    1000 * (a * s) ≤ X ∧ 1000 * (q * B) ≤ X ∧ 1000 * C ≤ X := by
  subst hX
  refine ⟨?_, ?_, ?_⟩
  · calc 1000 * (a * s) = 1000 * a * s * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  · calc 1000 * (q * B) = 1000 * 1 * 1 * B * 1 * q := by ring
      _ ≤ _ := by gcongr
  · calc 1000 * C = 1000 * 1 * 1 * 1 * C * 1 := by ring
      _ ≤ _ := by gcongr

/-- The estimate behind the bound for `h` and the count for the spreading matrix. -/
theorem log_bound (ha : 1 ≤ a) (hs : 1 ≤ s) (hXas : 1000 * (a * s) ≤ X) (hP : P = X ^ (100 * s)) :
    32 * s * (2 + X * (100 * s * (2 * a + 2))) < 30 * P ∧ 4 * P ^ (2 * a + 2) < 2 ^ (2 + X * (100 * s * (2 * a + 2)) + 1) := by
  have hX : 1000 ≤ X := le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos ha hs)) hXas
  constructor
  · have h1 : X ^ 4 ≤ P := by rw [hP]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : s ≤ a * s := Nat.le_mul_of_pos_left s ha
    have h3 : s * (2 * a + 2) ≤ 4 * (a * s) := by nlinarith
    calc 32 * s * (2 + X * (100 * s * (2 * a + 2))) = 64 * s + 3200 * (X * (s * (s * (2 * a + 2)))) := by ring
      _ ≤ 64 * (a * s) + 3200 * (X * (a * s * (4 * (a * s)))) := by gcongr
      _ = 64 * (a * s) + 12800 * (X * (a * s * (a * s))) := by ring
      _ ≤ X * (X * X) + 1 * (X * (X * X)) := by
          refine Nat.add_le_add ?_ ?_
          · calc 64 * (a * s) ≤ X * (1 * 1) := by omega
              _ ≤ _ := by gcongr <;> omega
          · calc 12800 * (X * (a * s * (a * s))) ≤ X * (1000 * (a * s) * (1000 * (a * s))) := by
                  rw [show X * (1000 * (a * s) * (1000 * (a * s))) = 1000000 * (X * (a * s * (a * s))) by ring]
                  exact Nat.mul_le_mul_right _ (by norm_num)
              _ ≤ 1 * (X * (X * X)) := by rw [one_mul]; gcongr
      _ = 2 * X ^ 3 := by ring
      _ < X * X ^ 3 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = X ^ 4 := by ring
      _ ≤ 30 * P := by omega
  · have h1 : P ^ (2 * a + 2) ≤ 2 ^ (X * (100 * s * (2 * a + 2))) := by
      rw [hP, ← pow_mul, pow_mul 2 X]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := X)).le _
    calc 4 * P ^ (2 * a + 2) ≤ 2 ^ 2 * 2 ^ (X * (100 * s * (2 * a + 2))) := by gcongr; norm_num
      _ = 2 ^ (2 + X * (100 * s * (2 * a + 2))) := by rw [pow_add]
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **All relations hold for the constants of the theorem.** -/
theorem numbers_of_eq (ha : a = 10 ^ 9) (hs : 9 ≤ s) (hK : K = 64 * s) (hD : D = 128 * s * 10 ^ 8) (hC : C = D * K)
    (hB : B = K.factorial) (hq : q.Prime) (hKq : K < q) (hX : X = 1000 * a * s * B * C * q) (hP : P = X ^ (100 * s))
    (hL : L = P ^ (2 * a)) (hT : T = sInf {m : ℕ | (∃ e : ℕ, m = 2 ^ e) ∧ P ^ (2 * a + 2) < m}) (hh : h = Nat.log 2 (2 * T)) :
    Numbers a s K D C B q P (P / s) L (L / 2) T h ∧ s * h ≤ P := by
  have ha1 : 1 ≤ a := by rw [ha]; norm_num
  have hs1 : 1 ≤ s := by omega
  have hB1 : 1 ≤ B := hB ▸ K.factorial_pos
  have hC1 : 1 ≤ C := by rw [hC, hD, hK]; have h0 : 0 < s := hs1; exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨hXas, hXqB, hXC⟩ := factor_bounds ha1 hs1 hB1 hC1 hq.one_lt.le hX
  have has : a ≤ a * s := Nat.le_mul_of_pos_right a (by omega)
  have hsa : s ≤ a * s := Nat.le_mul_of_pos_left s (by omega)
  have hX0 : 1000 ≤ X := by omega
  have hpow : ∀ m ≤ 900, X ^ m ≤ P := fun m hm => by rw [hP]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hP0 : 0 < P := hP ▸ pow_pos (by omega) _
  have hXP : X ≤ P := by simpa using hpow 1 (by norm_num)
  have hXP2 : X * X ≤ P := by simpa [sq] using hpow 2 (by norm_num)
  have hdvd : 32 * s ∣ P := by
    have h1 : 32 * s ∣ X ^ 2 := ⟨31250 * (a * a) * s * (B * C * q) ^ 2, by rw [hX]; ring⟩
    rw [hP]; exact h1.trans (pow_dvd_pow X (by omega))
  obtain ⟨P₂, hP₂⟩ := hdvd
  have hP₁ : P / s = 32 * P₂ := by
    rw [hP₂, show 32 * s * P₂ = s * (32 * P₂) by ring, Nat.mul_div_cancel_left _ (by omega)]
  have hsP : P = s * (P / s) := by rw [hP₁, hP₂]; ring
  have hL2 : L = 2 * (L / 2) := by
    refine (Nat.mul_div_cancel' ?_).symm
    rw [hL]
    exact (show 2 ∣ P from ⟨16 * s * P₂, by rw [hP₂]; ring⟩).trans (dvd_pow_self P (by omega))
  have hL0 : 0 < L := hL ▸ pow_pos hP0 _
  have hT0 : P ^ (2 * a + 2) < T := hT ▸ (least_power_of_two _).2
  have hT1 : T ≤ 2 * P ^ (2 * a + 2) := hT ▸ least_power_of_two_le (pow_pos hP0 _)
  have hhT : 2 ^ h = 2 * T := by rw [hh, hT]; exact two_pow_log
  obtain ⟨hlog, hlog2⟩ := log_bound ha1 hs1 hXas hP
  set E := 2 + X * (100 * s * (2 * a + 2)) with hE
  have hTE : 2 * T < 2 ^ (E + 1) := by omega
  have hhE : h ≤ E := by
    rw [← hhT] at hTE
    exact Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right (by norm_num)).1 hTE)
  have hEP : E < 30 * P₂ := by
    have h1 : 32 * s * E < 32 * s * (30 * P₂) := by
      calc 32 * s * E < 30 * P := hlog
        _ = _ := by rw [hP₂]; ring
    exact lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
  refine ⟨⟨ha, hs, hK, hD, hC, hB, hq, hKq, hsP, hL, hL2, hhT, hT0, hT1, by omega, ?_, by omega, ?_, by omega, ?_, ?_, ?_⟩, ?_⟩
  · -- the square of `B`
    have h1 : B ≤ q * B := Nat.le_mul_of_pos_left B hq.pos
    calc B * (4 * B + 1) ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 2 * P := by omega
  · calc C ^ 2 ≤ X * X := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 4 * P := by omega
  · -- the mass of the bad frequencies
    have h1 : P ^ (P / s) = X ^ (100 * P) := by
      have h2 : P ^ (P / s) = X ^ (100 * s * (P / s)) := by rw [pow_mul, ← hP]
      rw [h2]; congr 1
      calc 100 * s * (P / s) = 100 * (s * (P / s)) := by ring
        _ = 100 * P := by rw [← hsP]
    have h2 : P ^ (2 * a + 200) = X ^ (100 * s * (2 * a + 200)) := by rw [hP, ← pow_mul]
    have h3 : 100 * s * (2 * a + 200) ≤ 99 * P := by
      calc 100 * s * (2 * a + 200) = 200 * (a * s) + 20000 * s := by ring
        _ ≤ 200 * (a * s) + 20000 * (a * s) := by gcongr
        _ ≤ 99 * X := by omega
        _ ≤ _ := by omega
    rw [h1, h2]
    calc 2 ^ P * X ^ (100 * s * (2 * a + 200)) ≤ X ^ P * X ^ (99 * P) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) h3)
      _ = _ := by rw [← pow_add]; congr 1; ring
  · -- the range of the digits
    refine lt_of_le_of_lt ?_ hT0
    have h1 : B * q ≤ X := by rw [mul_comm]; omega
    have h2 : C * 10 ^ 8 ≤ X * X := by
      have h4 : a ≤ X := by omega
      calc C * 10 ^ 8 ≤ X * a := Nat.mul_le_mul (by omega) (by rw [ha]; norm_num)
        _ ≤ X * X := Nat.mul_le_mul_left _ h4
    have h3 : X + X * X ≤ P := by
      calc X + X * X ≤ X * X + X * X := by gcongr; nlinarith
        _ = 2 * (X * X) := by ring
        _ ≤ X * (X * X) := by gcongr; omega
        _ = X ^ 3 := by ring
        _ ≤ P := hpow 3 (by norm_num)
    calc B * q + C * P * 10 ^ 8 * L ≤ X * (P * L) + X * X * (P * L) := by
          refine Nat.add_le_add (h1.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hP0 hL0))) ?_
          calc C * P * 10 ^ 8 * L = C * 10 ^ 8 * (P * L) := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ h2
      _ = (X + X * X) * (P * L) := by ring
      _ ≤ P * (P * L) := Nat.mul_le_mul_right _ h3
      _ = P ^ (2 * a + 2) := by rw [hL]; ring
  · -- the count for the spreading matrix
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs1
    have h1 : (1 + 1 / (32 * s) : ℝ) ^ (32 * s) ≤ 4 := by
      calc (1 + 1 / (32 * s) : ℝ) ^ (32 * s) ≤ (Real.exp (1 / (32 * s))) ^ (32 * s) := by
            refine pow_le_pow_left₀ (by positivity) ?_ _
            rw [add_comm]; exact Real.add_one_le_exp _
        _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
        _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h2 : (1 + 1 / (32 * s) : ℝ) ^ P ≤ 2 ^ (2 * P₂) := by
      rw [hP₂, pow_mul, pow_mul 2 2]
      exact pow_le_pow_left₀ (by positivity) (h1.trans (by norm_num)) _
    have h3 : ((2 * T : ℕ) : ℝ) < 2 ^ (30 * P₂) := by
      have : 2 * T < 2 ^ (30 * P₂) := lt_of_lt_of_le hTE (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    rw [hP₁]
    calc _ ≤ ((2 * T : ℕ) : ℝ) * 2 ^ (2 * P₂) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ < 2 ^ (30 * P₂) * 2 ^ (2 * P₂) := mul_lt_mul_of_pos_right h3 (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; ring
  · calc s * h ≤ s * E := Nat.mul_le_mul_left _ hhE
      _ ≤ P := by
          have h1 : 30 * (s * E) ≤ 32 * s * E := by rw [mul_assoc 32]; omega
          omega

end Relations

/-! ## Sizes -/

/-- **The size and the level fit together.** The hypothesis `hn` says that the names of `G + 1`
blocks of six variables do not fit into `n`. The application takes the largest `G` whose names fit. -/
theorem level_bound {s P L h b₀ c G n k : ℕ} {d : ℝ} (hs : 9 ≤ s) (hd : (8 : ℝ) ≤ s * (1 - d)) (hP : 0 < P) (hL : 0 < L) (hsh : s * h ≤ P)
    (hb₀ : b₀ = 5 * (P * L + h)) (hG1 : (2 * c + 1) * s ≤ 6 * G) (hG2 : 12 * s ≤ 6 * G) (hn : n < b₀ * (6 * (G + 1)) + 2 * c + 1)
    (hk : (k : ℝ) ≤ max 2 (d * n)) : s * k + 4 * (P * (30 * G) * L) ≤ s * (P * (30 * G) * L) := by
  set Y := P * (30 * G) * L with hY
  have hPL : 0 < P * L := Nat.mul_pos hP hL
  have hYG : 30 * G ≤ Y := by
    calc 30 * G ≤ 30 * G * (P * L) := Nat.le_mul_of_pos_right _ hPL
      _ = Y := by rw [hY]; ring
  have h1 : s * (b₀ * (6 * G)) ≤ s * Y + Y := by
    have h2 : s * h * (30 * G) ≤ P * L * (30 * G) := Nat.mul_le_mul_right _ (hsh.trans (Nat.le_mul_of_pos_right _ hL))
    calc s * (b₀ * (6 * G)) = s * Y + s * h * (30 * G) := by rw [hb₀, hY]; ring
      _ ≤ s * Y + P * L * (30 * G) := Nat.add_le_add_left h2 _
      _ = _ := by rw [hY]; ring
  have h2 : 9 * (b₀ * (6 * G)) ≤ 10 * Y := by
    have h3 : s * (9 * (b₀ * (6 * G))) ≤ s * (10 * Y) := by
      calc s * (9 * (b₀ * (6 * G))) = 9 * (s * (b₀ * (6 * G))) := by ring
        _ ≤ 9 * (s * Y + Y) := Nat.mul_le_mul_left _ h1
        _ ≤ 9 * (s * Y) + s * Y := by have := Nat.mul_le_mul_right Y hs; omega
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have h3 : 2 * (s * (b₀ * 6)) ≤ b₀ * (6 * G) := by
    calc 2 * (s * (b₀ * 6)) = b₀ * (12 * s) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hG2
  have h4 : s * n ≤ s * Y + 2 * Y := by
    have h5 : s * n ≤ s * (b₀ * (6 * (G + 1)) + 2 * c + 1) := Nat.mul_le_mul_left _ hn.le
    have h6 : s * (b₀ * (6 * (G + 1)) + 2 * c + 1) = s * (b₀ * (6 * G)) + s * (b₀ * 6) + (2 * c + 1) * s := by ring
    omega
  have hY4 : 30 ≤ Y := by omega
  have hs' : (9 : ℝ) ≤ s := by exact_mod_cast hs
  have hY' : (30 : ℝ) ≤ Y := by exact_mod_cast hY4
  have h4' : (s : ℝ) * n ≤ s * Y + 2 * Y := by exact_mod_cast h4
  have key : (s : ℝ) * k + 4 * Y ≤ s * Y := by
    rcases le_max_iff.1 hk with h5 | h5
    · nlinarith
    · -- multiply by `s`
      have h6 : (s : ℝ) * k ≤ (s - 8) * n := by
        have h7 : (s : ℝ) * d ≤ s - 8 := by linarith
        calc (s : ℝ) * k ≤ s * (d * n) := mul_le_mul_of_nonneg_left h5 (by linarith)
          _ = s * d * n := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg n)
      have h8 : (s : ℝ) * (s * k) ≤ (s - 8) * (s * Y + 2 * Y) := by
        calc (s : ℝ) * (s * k) ≤ s * ((s - 8) * n) := mul_le_mul_of_nonneg_left h6 (by linarith)
          _ = (s - 8) * (s * n) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h4' (by linarith)
      have h9 : (s : ℝ) * (s * k + 4 * Y) ≤ s * (s * Y) := by nlinarith
      exact le_of_mul_le_mul_left h9 (by linarith)
  exact_mod_cast key

end ConsistentRankingLawsEveryFixedFractionBelowOne
