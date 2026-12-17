-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RankThree.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Products of involutions and interpolation of powers of unipotent elements. -/

public section

open Matrix
namespace RankThree

private theorem trace_rank_one {K : Type*} [Field K] (u f : Fin 3 → K) :
    (vecMulVec u f).trace = f ⬝ᵥ u := by
  rw [dotProduct_comm]
  rfl

theorem sec5_3_commutator_trace_proof {K : Type*} [Field K] (u f : Fin 3 → K) (hfu : f ⬝ᵥ u = 1)
    (h : Matrix (Fin 3) (Fin 3) K) (hh : IsUnit h.det) :
    (2 • vecMulVec u f - 1) * (2 • vecMulVec u f - 1) = (1 : Matrix (Fin 3) (Fin 3) K) ∧
      Matrix.trace ((2 • vecMulVec u f - 1) * h * (2 • vecMulVec u f - 1) * h⁻¹) =
        -1 + 4 * ((f ⬝ᵥ (h *ᵥ u)) * (f ⬝ᵥ (h⁻¹ *ᵥ u))) := by
  let P := vecMulVec u f
  have hP : P * P = P := by
    unfold P
    rw [vecMulVec_mul_vecMulVec, hfu, one_smul]
  have trP : P.trace = 1 := (trace_rank_one u f).trans hfu
  have trC : (h * P * h⁻¹).trace = 1 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul h hh, one_mul, trP]
  have trD : (P * h * P * h⁻¹).trace = (f ⬝ᵥ (h *ᵥ u)) * (f ⬝ᵥ (h⁻¹ *ᵥ u)) := by
    unfold P
    rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, ← dotProduct_mulVec,
      vecMulVec_smul, smul_mul_assoc, trace_smul, vecMulVec_mul,
      trace_rank_one, ← dotProduct_mulVec, smul_eq_mul]
  have hph : P * h * h⁻¹ = P := by rw [Matrix.mul_assoc, mul_nonsing_inv h hh, mul_one]
  rw [two_smul]
  change (P + P - 1) * (P + P - 1) = (1 : Matrix (Fin 3) (Fin 3) K) ∧
    ((P + P - 1) * h * (P + P - 1) * h⁻¹).trace = _
  constructor
  · simp only [sub_mul, mul_sub, add_mul, mul_add, hP, one_mul, mul_one]
    abel
  · simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hph,
      mul_nonsing_inv h hh, trace_sub, trace_add, trD, trP, trC, trace_one, Fintype.card_fin]
    push_cast
    ring

theorem sec5_3_p_element_unipotent_proof {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (U : Matrix (Fin 3) (Fin 3) K) (e : ℕ) (hU : U ^ (p ^ e) = 1) :
    (U - 1) ^ 3 = 0 := by
  have hn : IsNilpotent (U - 1) := by
    refine ⟨p ^ e, ?_⟩
    rw [sub_pow_char_pow_of_commute p e (Commute.one_right U), hU, one_pow, sub_self]
  have hc := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp
    (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn))
  have ha := Matrix.aeval_self_charpoly (U - 1)
  rw [hc, map_pow, Polynomial.aeval_X, Fintype.card_fin] at ha
  exact ha

theorem sec5_3_unipotent_power_proof {R : Type*} [CommRing R] (U : Matrix (Fin 3) (Fin 3) R)
    (hU : (U - 1) ^ 3 = 0) (x : ℕ) :
    U ^ x = 1 + (x : R) • (U - 1) + ((x.choose 2 : ℕ) : R) • (U - 1) ^ 2 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_succ,
      Nat.cast_add, add_smul, add_smul, one_smul]
    let N := U - 1
    have h2 : N * U = N ^ 2 + N := by
      conv_lhs => rhs; rw [show U = N + 1 from (sub_add_cancel U 1).symm]
      rw [mul_add, mul_one, sq]
    have h3 : N ^ 2 * U = N ^ 2 := by
      conv_lhs => rhs; rw [show U = N + 1 from (sub_add_cancel U 1).symm]
      rw [mul_add, mul_one, ← pow_succ, show N ^ 3 = 0 from hU, zero_add]
    unfold N at h2 h3
    simp only [add_mul, one_mul, smul_mul_assoc, h2, h3, smul_add, Nat.succ_eq_add_one]
    abel

end RankThree
