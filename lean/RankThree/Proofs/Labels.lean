-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RankThree.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Labels after cyclic induction and their recovery by cancellation. -/

public section
namespace RankThree

open Finset LaurentPolynomial

private def shift (k g : ℕ) (a : ℤ) (j b : ℕ) : ℤ :=
  (j : ℤ) * k * g + b - a

/-- Reversing both block indices reflects the shift in the centre of the target. -/
private theorem reflect_shift (k g d : ℕ) (a : ℤ) (hg : g ∣ d)
    (center : a + ((k : ℤ) - 1) * g = -a) (j : Fin (d / g)) (b : Fin g) :
    shift k g a j.rev b.rev = (k : ℤ) * d - 1 - shift k g a j b := by
  have hj : (j.rev.val : ℤ) + j.val + 1 = ((d / g : ℕ) : ℤ) := by
    exact_mod_cast (show j.rev.val + j.val + 1 = d / g by simp [Fin.rev]; omega)
  have hb : (b.rev.val : ℤ) + b.val + 1 = (g : ℤ) := by
    exact_mod_cast (show b.rev.val + b.val + 1 = g by simp [Fin.rev]; omega)
  have hd : ((d / g : ℕ) : ℤ) * g = d := by exact_mod_cast Nat.div_mul_cancel hg
  unfold shift
  rw [show (j.rev.val : ℤ) = ((d / g : ℕ) : ℤ) - j.val - 1 by omega]
  linear_combination hb - center + (k : ℤ) * hd


/-- Place the block number, the label index and the residue in successive
mixed-radix positions. -/
private theorem tiling (k m d : ℕ) (hg : gapStep k m ∣ d) :
    ∃ e : (Fin (d / gapStep k m) × Fin (gapStep k m)) × Fin k ≃ Fin (k * d),
    ∀ z i, shift k (gapStep k m) (-m) z.1 z.2 +
      (-(m : ℤ) + (i.val : ℤ) * gapStep k m) = ((e (z, i)).val : ℤ) := by
  let g := gapStep k m
  let e : (Fin (d / g) × Fin g) × Fin k ≃ Fin (k * d) :=
    (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
    (((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv).trans
      (finCongr (by rw [Nat.mul_comm (d / g), Nat.mul_assoc, Nat.div_mul_cancel hg])))))
  refine ⟨e, fun z i => ?_⟩
  change _ = ((z.2.val + g * (i.val + k * z.1.val) : ℕ) : ℤ)
  unfold shift
  dsimp only [g]
  push_cast
  ring

private theorem shift_mem (k m d : ℕ) (s : ℤ) :
    s ∈ shiftSet k m d ↔ ∃ z : Fin (d / gapStep k m) × Fin (gapStep k m),
      shift k (gapStep k m) (-m) z.1 z.2 = s := by
  simp only [shiftSet, mem_image, mem_product, mem_range]
  constructor
  · rintro ⟨⟨j, b⟩, ⟨hj, hb⟩, rfl⟩
    exact ⟨(⟨j, hj⟩, ⟨b, hb⟩), by simp [shift]⟩
  · rintro ⟨⟨j, b⟩, rfl⟩
    exact ⟨(j.val, b.val), ⟨j.isLt, b.isLt⟩, by simp [shift]⟩

private theorem label_mem (k m : ℕ) (a : ℤ) :
    a ∈ centeredLabels k m ↔ ∃ i : Fin k,
      -(m : ℤ) + (i.val : ℤ) * gapStep k m = a := by
  simp [centeredLabels, Fin.exists_iff]

theorem sec4_2_shift_set_proof (k m d : ℕ) (hk : k = 2 ∨ k = 3) (_hm : 0 < m) (_hd : 0 < d)
    (hmd : 2 * m ∣ d) :
    (shiftSet k m d).card = d ∧
      (∀ s ∈ shiftSet k m d, (k : ℤ) * d - 1 - s ∈ shiftSet k m d) ∧
      (∀ x : ℤ, 0 ≤ x → x < (k : ℤ) * d →
        ∃! y : ℤ × ℤ, y.1 ∈ shiftSet k m d ∧ y.2 ∈ centeredLabels k m ∧ y.1 + y.2 = x) ∧
      (∀ s ∈ shiftSet k m d, ∀ a ∈ centeredLabels k m, 0 ≤ s + a ∧ s + a < (k : ℤ) * d) := by
  -- Divisibility alone suffices for the tiling, even for empty blocks.
  let g := gapStep k m
  have hg : g ∣ d := by
    rcases hk with rfl | rfl
    · exact hmd
    · exact dvd_trans (dvd_mul_left m 2) hmd
  have center : -(m : ℤ) + ((k : ℤ) - 1) * g = -(-(m : ℤ)) := by
    rcases hk with rfl | rfl <;> simp [g, gapStep] <;> ring
  obtain ⟨e, he⟩ := tiling k m d hg
  let S := fun z : Fin (d / g) × Fin g => shift k g (-m) z.1 z.2
  let A := fun i : Fin k => -(m : ℤ) + (i.val : ℤ) * g
  have inject (z z' : Fin (d / g) × Fin g) (i i' : Fin k)
      (heq : S z + A i = S z' + A i') : (z, i) = (z', i') := by
    apply e.injective
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [← he, ← he]
    exact heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · have setEq : shiftSet k m d = univ.image S := by
      ext s
      simp only [shift_mem, mem_image, mem_univ, true_and]
      rfl
    have inj : Function.Injective S := by
      intro z z' h
      let i : Fin k := ⟨0, by omega⟩
      exact (Prod.mk.inj (inject z z' i i (by rw [h]))).1
    rw [setEq, card_image_of_injective _ inj, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.div_mul_cancel hg]
  · intro s hs
    obtain ⟨⟨j, b⟩, rfl⟩ := (shift_mem _ _ _ _).mp hs
    exact (shift_mem _ _ _ _).mpr ⟨(j.rev, b.rev), reflect_shift k g d (-m) hg center j b⟩
  · intro x hx hx'
    let u : Fin (k * d) := ⟨x.toNat, by
      have h : x < ((k * d : ℕ) : ℤ) := by simpa using hx'
      omega⟩
    obtain ⟨⟨z, i⟩, hi⟩ := e.surjective u
    have hsum : S z + A i = x := (he z i).trans (by rw [hi]; exact Int.toNat_of_nonneg hx)
    refine ⟨(S z, A i), ⟨(shift_mem _ _ _ _).mpr ⟨z, rfl⟩,
      (label_mem _ _ _).mpr ⟨i, rfl⟩, hsum⟩, ?_⟩
    rintro ⟨s, a⟩ ⟨hs, ha, eq⟩
    obtain ⟨z', hs'⟩ := (shift_mem _ _ _ s).mp hs
    obtain ⟨i', ha'⟩ := (label_mem _ _ a).mp ha
    change s + a = x at eq
    subst s a
    have h := inject z' z i' i (eq.trans hsum.symm)
    exact congrArg (fun v => (S v.1, A v.2)) h
  · intro s hs a ha
    obtain ⟨z, rfl⟩ := (shift_mem _ _ _ _).mp hs
    obtain ⟨i, rfl⟩ := (label_mem _ _ _).mp ha
    rw [he]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast (e (z, i)).isLt⟩

theorem sec4_2_laurent_identity_proof (k m d : ℕ) (hk : k = 2 ∨ k = 3) (hm : 0 < m) (hd : 0 < d)
    (hmd : 2 * m ∣ d) :
    (∑ a ∈ centeredLabels k m, (LaurentPolynomial.T a : LaurentPolynomial ℤ)) *
        (∑ s ∈ shiftSet k m d, (LaurentPolynomial.T s : LaurentPolynomial ℤ)) =
      ∑ i ∈ Finset.range (k * d), (LaurentPolynomial.T (i : ℤ) : LaurentPolynomial ℤ) := by
  obtain ⟨_, _, unique, sums⟩ := sec4_2_shift_set_proof k m d hk hm hd hmd
  rw [mul_comm, sum_mul_sum, ← sum_product']
  let f := fun y : ℤ × ℤ => (y.1 + y.2).toNat
  have bounds (y : ℤ × ℤ) (hy : y ∈ shiftSet k m d ×ˢ centeredLabels k m) :=
    sums y.1 (mem_product.mp hy).1 y.2 (mem_product.mp hy).2
  have value (y : ℤ × ℤ) (hy : y ∈ shiftSet k m d ×ˢ centeredLabels k m) :
      (f y : ℤ) = y.1 + y.2 := Int.toNat_of_nonneg (bounds y hy).1
  refine sum_bij (fun y _ => f y) ?_ ?_ ?_ ?_
  · intro y hy
    apply mem_range.mpr
    have h : (f y : ℤ) < (k : ℤ) * d := (value y hy).trans_lt (bounds y hy).2
    exact_mod_cast h
  · intro y hy z hz eq
    apply (unique (y.1 + y.2) (bounds y hy).1 (bounds y hy).2).unique
    · exact ⟨(mem_product.mp hy).1, (mem_product.mp hy).2, rfl⟩
    · exact ⟨(mem_product.mp hz).1, (mem_product.mp hz).2, by rw [← value z hz, ← eq, value y hy]⟩
  · intro i hi
    obtain ⟨y, ⟨hs, ha, hy⟩, _⟩ := unique i (Int.natCast_nonneg _) (by exact_mod_cast mem_range.mp hi)
    exact ⟨y, mem_product.mpr ⟨hs, ha⟩, by simp [f, hy]⟩
  · intro y hy
    rw [value y hy, T_add]


private theorem label_coefficient (A : Multiset ℤ) (a : ℤ) :
    (A.map (T : ℤ → LaurentPolynomial ℤ)).sum.coeff a = (A.count a : ℤ) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons b A ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, T_apply, ih, Multiset.count_cons]
    by_cases h : a = b <;> simp [h, Ne.symm, add_comm]

theorem sec7_2_cancel_proof (A B : Multiset ℤ) (S : Finset ℤ) (hS : S.Nonempty)
    (h : (B.map (LaurentPolynomial.T : ℤ → LaurentPolynomial ℤ)).sum *
          ∑ s ∈ S, (LaurentPolynomial.T s : LaurentPolynomial ℤ) =
        (A.map (LaurentPolynomial.T : ℤ → LaurentPolynomial ℤ)).sum *
          ∑ s ∈ S, (LaurentPolynomial.T s : LaurentPolynomial ℤ)) :
    B = A := by
  obtain ⟨s, hs⟩ := hS
  have hne : (∑ s ∈ S, (T s : LaurentPolynomial ℤ)) ≠ 0 := by
    intro hz
    have he := label_coefficient S.val s
    change (∑ t ∈ S, (T t : LaurentPolynomial ℤ)).coeff s = _ at he
    rw [hz] at he
    have hn : S.val.count s ≠ 0 := (Multiset.count_pos.mpr hs).ne'
    simp at he
    exact hn (by exact_mod_cast he.symm)
  have he := mul_right_cancel₀ hne h
  apply Multiset.ext.mpr
  intro a
  apply Int.ofNat_inj.mp
  rw [← label_coefficient, ← label_coefficient, he]

theorem sec7_2_label_recovery_proof (k m d : ℕ) (hk : k = 2 ∨ k = 3) (hm : 0 < m) (hd : 0 < d)
    (hmd : 2 * m ∣ d) (B : Multiset ℤ)
    (hB : (B.map (LaurentPolynomial.T : ℤ → LaurentPolynomial ℤ)).sum *
          ∑ s ∈ shiftSet k m d, (LaurentPolynomial.T s : LaurentPolynomial ℤ) =
        ∑ i ∈ Finset.range (k * d), (LaurentPolynomial.T (i : ℤ) : LaurentPolynomial ℤ)) :
    B = (centeredLabels k m).val := by
  have hs : (shiftSet k m d).Nonempty :=
    card_pos.mp ((sec4_2_shift_set_proof k m d hk hm hd hmd).1.symm ▸ hd)
  apply sec7_2_cancel_proof _ _ _ hs
  exact hB.trans (sec4_2_laurent_identity_proof k m d hk hm hd hmd).symm

end RankThree
