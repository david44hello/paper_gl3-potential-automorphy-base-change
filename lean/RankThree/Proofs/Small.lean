-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RankThree.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Small arithmetic steps

Proofs of the arithmetic steps of §§3.1, 3.3, 4.1, 5.1, 5.4 and 6.2.
-/

public section

namespace RankThree

theorem sec3_1_prime_arithmetic_proof (N t d p : ℕ) (hN : 0 < N) (ht : 0 < t) (hd : 0 < d)
    (hp : 4 * N * t * d ∣ p + 1) :
    Odd ((p - 1) / 2) ∧ Nat.Coprime ((p - 1) / 2) d ∧ p % 4 = 3 ∧ N ∣ p + 1 ∧
      4 * N * t * d ≤ p + 1 := by
  obtain ⟨k, hk⟩ := hp
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hk
      omega
    · exact h
  have hdM : d ∣ 2 * (N * t * d * k) := ⟨2 * N * t * k, by ring⟩
  have hp' : p + 1 = 4 * (N * t * d * k) := by rw [hk]; ring
  have hMpos : 0 < N * t * d * k := by positivity
  have hNdvd : N ∣ p + 1 := ⟨4 * t * d * k, by rw [hk]; ring⟩
  have hle : 4 * N * t * d ≤ p + 1 := Nat.le_of_dvd (by omega) ⟨k, hk⟩
  generalize N * t * d * k = M at hdM hp' hMpos
  have hhalf : (p - 1) / 2 = 2 * M - 1 := by omega
  refine ⟨?_, ?_, by omega, hNdvd, hle⟩
  · rw [hhalf]
    exact ⟨M - 1, by omega⟩
  · rw [hhalf]
    have h1 : Nat.gcd (2 * M - 1) d ∣ 2 * M := (Nat.gcd_dvd_right _ _).trans hdM
    have h2 : Nat.gcd (2 * M - 1) d ∣ 2 * M - 1 := Nat.gcd_dvd_left _ _
    have h3 := Nat.dvd_sub h1 h2
    have h4 : 2 * M - (2 * M - 1) = 1 := by omega
    rw [h4] at h3
    exact Nat.dvd_one.mp h3

theorem sec3_3_centralizer_proof (σ : Equiv.Perm (Fin 3)) :
    σ * Equiv.swap 0 2 = Equiv.swap 0 2 * σ ↔ σ = 1 ∨ σ = Equiv.swap 0 2 := by
  revert σ
  decide

theorem sec4_1_determinant_proof {G : Type*} [CommMonoid G] (det β c : G) (b₀ d k n : ℕ)
    (hdet : det ^ b₀ = 1) (hb : b₀ ∣ d) (hβ : β ^ 2 = c ^ (n - 1)) (hn : n = k * d)
    (heven : Even n) :
    det ^ d * β ^ (k * d) = c ^ (n * (n - 1) / 2) := by
  obtain ⟨e, he⟩ := hb
  obtain ⟨r, hr⟩ := heven
  have h1 : det ^ d = 1 := by rw [he, pow_mul, hdet, one_pow]
  have hn2 : n = 2 * r := by omega
  have h2 : β ^ n = c ^ ((n - 1) * r) := by
    calc β ^ n = (β ^ 2) ^ r := by rw [← pow_mul, ← hn2]
      _ = c ^ ((n - 1) * r) := by rw [hβ, ← pow_mul]
  have h3 : n * (n - 1) / 2 = (n - 1) * r := by
    have h4 : n * (n - 1) = 2 * ((n - 1) * r) := by
      generalize n - 1 = s
      rw [hn2]
      ring
    rw [h4, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [h1, one_mul, ← hn, h2, h3]

theorem sec4_1_induction_sign_proof (d : ℕ) (hd : Even d) (hd0 : 0 < d) :
    Equiv.Perm.sign (finRotate d) * (-1) = 1 := by
  rw [sign_finRotate, ← pow_succ, Nat.sub_add_cancel hd0]
  exact hd.neg_one_pow

theorem sec5_1_prime_to_p_proof (p N d x : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hN : 2 ≤ N)
    (hNp : N - 1 < p) (hd : 0 < d) (hdp : d < p) (hx : x ∣ 4 * (N - 1) * d * (p - 1)) :
    ¬ p ∣ x := by
  intro hpx
  have h := hpx.trans hx
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · have := Nat.le_of_dvd (by norm_num) h
        interval_cases p <;> revert hp h <;> decide
      · have := Nat.le_of_dvd (by omega) h
        omega
    · have := Nat.le_of_dvd hd h
      omega
  · have := Nat.le_of_dvd (by omega) h
    omega

theorem sec5_4_cyclic_kernel_proof {K : Type*} [CommRing K] (d : ℕ) [NeZero d] (v : Fin d → K)
    (hv : ∀ j, v j - v (j + 1) = 0) : ∀ j, v j = v 0 := by
  have step : ∀ j, v (j + 1) = v j := fun j => (sub_eq_zero.mp (hv j)).symm
  have key : ∀ k : ℕ, ∀ j : Fin d, j.val = k → v j = v 0 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      congr 1
      exact Fin.ext (by simp [hj])
    | succ k ih =>
      intro j hj
      have hk : k < d := by omega
      have hj' : j = (⟨k, hk⟩ : Fin d) + 1 := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < d by omega)]
        rw [Nat.mod_eq_of_lt (show k + 1 < d by omega)]
        exact hj
      rw [hj', step, ih _ rfl]
  intro j
  exact key j.val j rfl

theorem sec6_2_pair_sum_proof (n : ℕ) (hn : 0 < n) (x y : Fin n → ℤ) (C : ℤ)
    (hx : ∑ l, x l = (n : ℤ) * (n - 1) / 2) (hy : ∑ l, y l = (n : ℤ) * (n - 1) / 2)
    (hC : ∀ l, x l + y l = C) :
    C = n - 1 ∧ ∀ l, y l = n - 1 - x l := by
  have hsum : ∑ l, (x l + y l) = n * C := by
    simp [hC, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_add_distrib, hx, hy] at hsum
  have heven : (n : ℤ) * (n - 1) / 2 * 2 = n * (n - 1) :=
    Int.ediv_mul_cancel (Int.even_mul_pred_self (n : ℤ)).two_dvd
  have hnC : (n : ℤ) * C = n * (n - 1) := by linear_combination -hsum + heven
  have hC' : C = n - 1 := mul_left_cancel₀ (by exact_mod_cast hn.ne') hnC
  refine ⟨hC', fun l => ?_⟩
  have := hC l
  linarith

end RankThree
