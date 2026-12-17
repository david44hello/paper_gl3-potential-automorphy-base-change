-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RankThree.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-! A direct cyclic antiderivative for separating the translated marker characters. -/

public section
namespace RankThree

variable {K : Type*} [Field K] {d t : ℕ} [NeZero d]

/-- The quadratic takes the same value at 0 and d. Its cyclic difference is
twice the progression of centred indices. -/
private theorem quadratic_diff (j : Fin d) :
    (j.val : K) * (d - (j.val : K)) -
      ((j + 1).val : K) * (d - ((j + 1).val : K)) = 2 * j.val + 1 - d := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [Fin.val_add_one]
    split
    · subst j
      simp only [Fin.val_last, Nat.cast_succ, Nat.cast_zero]
      ring
    · push_cast
      ring

/-- A single simultaneous choice on all pairs of opposite embeddings.
First take the conjugation difference and then the cyclic difference
on each fibre. This is injective along every fibre. -/
theorem sec5_4_paired_markers_proof {K : Type*} [Field K] {d t : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
    [CharP K t] (c : ι → ι) (hinv : Function.Involutive c) (hfree : ∀ i, c i ≠ i)
    (ht : d < t) (htwo : (2 : K) ≠ 0) :
    ∃ a : ι → Fin d → K, ∀ i, Function.Injective (fun j =>
      (a i j - a (c i) j) - (a i (j + 1) - a (c i) (j + 1))) := by
  classical
  let u := Fintype.equivFin ι
  let Q := fun j : Fin d => (j.val : K) * (d - (j.val : K))
  have hQ : Function.Injective fun j : Fin d => Q j - Q (j + 1) := by
    intro j k eq
    simp only [Q, quadratic_diff] at eq
    have hcast := mul_left_cancel₀ htwo (add_right_cancel (sub_left_inj.mp eq))
    exact Fin.ext (CharP.natCast_injOn_Iio K t (j.isLt.trans ht) (k.isLt.trans ht) hcast)
  refine ⟨fun i j => if u i < u (c i) then Q j else 0, ?_⟩
  intro i
  have hne : u i ≠ u (c i) := u.injective.ne (hfree i).symm
  rcases lt_or_gt_of_ne hne with lt | gt
  · simpa only [hinv i, ite_eq_left lt, ite_eq_right (not_lt.mpr lt.le), sub_zero] using hQ
  · intro j k eq
    simp only [hinv i, ite_eq_left gt, ite_eq_right (not_lt.mpr gt.le), zero_sub, neg_sub_neg] at eq
    apply hQ
    simpa using congrArg Neg.neg eq

end RankThree
