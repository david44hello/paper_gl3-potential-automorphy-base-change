-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RankThree.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Cyclic differences and the character exponents in the split fibre. -/

public section
namespace RankThree

theorem sec5_4_cyclic_difference_proof {K : Type*} [CommRing K] (d : ℕ) [NeZero d] (w : Fin d → K) :
    (∃ v : Fin d → K, ∀ j, v j - v (j + 1) = w j) ↔ ∑ j, w j = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    simp_rw [← hv, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin d)) v).symm
  · intro h
    let a : ℕ → K := fun j => w (Fin.ofNat d j)
    let partialSum (j : ℕ) := ∑ i ∈ Finset.range j, a i
    have total : partialSum d = 0 := by
      unfold partialSum
      rw [← Fin.sum_univ_eq_sum_range]
      simpa [a] using h
    refine ⟨fun j => -partialSum j.val, fun j => ?_⟩
    have step : partialSum (j + 1).val = partialSum (j.val + 1) := by
      cases d with
      | zero => exact Fin.elim0 j
      | succ n =>
        rw [Fin.val_add_one]
        split
        · subst j
          rw [Fin.val_last, total]
          simp [partialSum]
        · rfl
    dsimp only
    rw [step, neg_sub_neg]
    unfold partialSum
    rw [Finset.sum_range_succ, add_sub_cancel_left]
    simp [a]

theorem sec5_4_distinct_entries_proof (t d : ℕ) [Fact t.Prime] (ht : t ≠ 2) (hdt : d < t) :
    Function.Injective (fun j : Fin d => ((j : ℕ) : ZMod t) - ((d : ZMod t) - 1) / 2) ∧
      ∑ j : Fin d, (((j : ℕ) : ZMod t) - ((d : ZMod t) - 1) / 2) = 0 ∧
      ∀ j : Fin d, -(((j : ℕ) : ZMod t) - ((d : ZMod t) - 1) / 2) =
        (((Fin.rev j : ℕ) : ZMod t) - ((d : ZMod t) - 1) / 2) := by
  have hprime : t.Prime := Fact.out
  have two : (2 : ZMod t) ≠ 0 := by
    have lt : 2 < t := lt_of_le_of_ne hprime.two_le ht.symm
    have h := (CharP.cast_eq_zero_iff (ZMod t) t 2).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) lt)
    simpa using h
  let a := fun j : Fin d => (j.val : ZMod t) - ((d : ZMod t) - 1) / 2
  have rev (j : Fin d) : -a j = a j.rev := by
    have hn : j.rev.val + j.val + 1 = d := by simp [Fin.rev]; omega
    have he := congrArg (fun n : ℕ => (n : ZMod t)) hn
    simp only [Nat.cast_add, Nat.cast_one] at he
    unfold a
    rw [← he]
    field_simp
    ring
  refine ⟨?_, ?_, rev⟩
  · intro j k eq
    exact Fin.ext (CharP.natCast_injOn_Iio (ZMod t) t (j.isLt.trans hdt)
      (k.isLt.trans hdt) (sub_left_inj.mp eq))
  · have hs : -(∑ j, a j) = ∑ j, a j := by
      rw [← Finset.sum_neg_distrib]
      exact (Finset.sum_congr rfl (fun j _ => rev j)).trans (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin d)) a)
    apply (mul_eq_zero.mp (show (2 : ZMod t) * (∑ j, a j) = 0 by
      rw [two_mul]
      exact neg_eq_iff_add_eq_zero.mp hs)).resolve_left two

end RankThree
