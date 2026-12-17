-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RankThree.Defs
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Spectral separation after multiplying the powered triple by the markers. -/

public section
namespace RankThree

/-- The exponent exclusion and distinct markers suffice for simple spectrum
on the whole induced space. Taking t-th powers first forgets the markers. -/
theorem sec5_4_simple_spectrum_proof {K : Type*} [Field K] {t d : ℕ}
    (z : K) (hz : z ≠ 0) (hex : z ^ (4 * t ^ 2) ≠ 1)
    (b : Fin d → K) (hb : Function.Injective b) (ht : ∀ j, b j ^ t = 1) :
    Function.Injective (fun a : Fin 3 × Fin d =>
      (if a.1 = 0 then 1 else if a.1 = 1 then z ^ (2 * t) else (z ^ (2 * t))⁻¹) * b a.2) := by
  let w := z ^ (2 * t)
  let row := fun i : Fin 3 => if i = 0 then (1 : K) else if i = 1 then w else w⁻¹
  have hw : w ≠ 0 := pow_ne_zero _ hz
  have hsq : (w ^ t) ^ 2 ≠ 1 := by
    unfold w
    rw [← pow_mul, ← pow_mul, show 2 * t * (t * 2) = 4 * t ^ 2 by ring]
    exact hex
  have hn : w ^ t ≠ 1 := fun h => hsq (by rw [h, one_pow])
  have hni : w ^ t ≠ (w ^ t)⁻¹ := by
    intro e
    apply hsq
    rw [sq]
    exact (congrArg (w ^ t * ·) e).trans (mul_inv_cancel₀ (pow_ne_zero t hw))
  have hrow : Function.Injective (fun i => row i ^ t) := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [row, inv_pow, hn, Ne.symm hn, hni, Ne.symm hni] at e ⊢
  rintro ⟨i, j⟩ ⟨k, l⟩ e
  change row i * b j = row k * b l at e
  have hpow := congrArg (· ^ t) e
  simp only [mul_pow, ht, mul_one] at hpow
  have h := hrow hpow
  subst k
  have hne : row i ≠ 0 := by unfold row; split_ifs <;> simp [hw]
  exact Prod.ext rfl (hb (mul_left_cancel₀ hne e))

end RankThree
