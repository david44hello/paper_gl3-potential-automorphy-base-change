-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RankThree.Defs
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! Two local calculations for the auxiliary elliptic curve. -/

public section
namespace RankThree

open Polynomial

/-- Only the middle term in the expansion of the binomial contributes. -/
private theorem middle_term {R : Type*} [CommRing R] (r : ℕ) :
    ((X ^ 3 - X : Polynomial R) ^ (2 * r)).coeff (4 * r) =
      (-1 : R) ^ r * ((2 * r).choose r : R) := by
  rw [show (X ^ 3 - X : Polynomial R) = (X ^ 2 + C (-1)) * X by rw [map_neg, map_one]; ring,
    mul_pow, show 4 * r = 2 * r + 2 * r by omega, coeff_mul_X_pow, add_pow, finsetSum_coeff,
    Finset.sum_eq_single r]
  · rw [← pow_mul, ← map_pow, coeff_mul_natCast, coeff_mul_C, coeff_X_pow_self, one_mul,
      show 2 * r - r = r by omega]
  · intro i _ hi
    rw [← pow_mul, ← map_pow, coeff_mul_natCast, coeff_mul_C, coeff_X_pow,
      ite_eq_right (by omega), zero_mul, zero_mul]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

theorem sec6_1_hasse_invariant_proof (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1) :
    ((Polynomial.X ^ 3 - Polynomial.X : Polynomial (ZMod q)) ^ ((q - 1) / 2)).coeff (q - 1) ≠ 0 := by
  let r := (q - 1) / 4
  have deg : q - 1 = 4 * r := by unfold r; omega
  have half : (q - 1) / 2 = 2 * r := by omega
  have hp : q.Prime := Fact.out
  have hchoose : ¬ q ∣ (2 * r).choose r := by
    intro h
    have hf := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h (Nat.factorial r))
      (Nat.factorial (2 * r - r))
    rw [Nat.choose_mul_factorial_mul_factorial (by omega)] at hf
    have := hp.dvd_factorial.mp hf
    omega
  rw [half, deg, middle_term]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    ((CharP.cast_eq_zero_iff (ZMod q) q _).not.mpr hchoose)

theorem sec6_1_trace_zero_proof (l : ℕ) [Fact l.Prime] (hl : l % 4 = 3) :
    ∑ x : ZMod l, quadraticChar (ZMod l) (x ^ 3 - x) = 0 := by
  have hchar : ringChar (ZMod l) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hneg : quadraticChar (ZMod l) (-1) = -1 := by
    rw [quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_nat_three_mod_four hl]
  let f := fun x : ZMod l => quadraticChar (ZMod l) (x ^ 3 - x)
  have h (x : ZMod l) : f (-x) = -f x := by
    unfold f
    rw [show (-x) ^ 3 - -x = (-1) * (x ^ 3 - x) by ring, map_mul, hneg, neg_one_mul]
  have eq : (∑ x, f x) = -(∑ x, f x) := by
    calc
      _ = ∑ x, f (-x) := (Equiv.sum_comp (Equiv.neg (ZMod l)) f).symm
      _ = _ := by simp_rw [h, Finset.sum_neg_distrib]
  change (∑ x, f x) = 0
  omega

end RankThree
