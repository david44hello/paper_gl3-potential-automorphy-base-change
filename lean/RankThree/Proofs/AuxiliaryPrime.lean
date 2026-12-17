-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RankThree.Defs
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Choosing the auxiliary prime for the Legendre curve. -/

public section
namespace RankThree

theorem sec6_1_auxiliary_prime_proof (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq7 : q ≠ 7) (M : ℕ) :
    ∃ l : ℕ, l.Prime ∧ M < l ∧ l % 4 = 3 ∧ ¬ IsSquare (-(l : ZMod 7)) ∧
      ¬ IsSquare (-(l : ZMod q)) := by
  have hp : q.Prime := Fact.out
  have htwo := (Nat.coprime_primes Nat.prime_two hp).mpr hq2.symm
  have hseven := (Nat.coprime_primes (by decide : Nat.Prime 7) hp).mpr hq7.symm
  have hcop : Nat.Coprime 28 q := (htwo.mul_left htwo).mul_left hseven
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare
    (show ringChar (ZMod q) ≠ 2 by rwa [ZMod.ringChar_zmod_n])
  have hne : a ≠ 0 := fun e => ha (e.symm ▸ IsSquare.zero)
  -- The residue 15 gives 3 modulo 4 and 1 modulo 7; it is its own inverse modulo 28.
  let e := ZMod.chineseRemainder hcop
  have hunit : IsUnit ((15 : ZMod 28), -a) := by
    exact Prod.isUnit_iff.mpr ⟨⟨⟨15, 15, by decide, by decide⟩, rfl⟩,
      isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hne)⟩
  obtain ⟨l, hl, hlp, he⟩ := Nat.forall_exists_prime_gt_and_eq_mod (hunit.map e.symm) M
  have pair := congrArg e he
  rw [map_natCast, e.apply_symm_apply] at pair
  have h28 : (l : ZMod 28) = 15 := congrArg Prod.fst pair
  have hq : (l : ZMod q) = -a := congrArg Prod.snd pair
  have hmod : l ≡ 15 [MOD 28] := (ZMod.natCast_eq_natCast_iff l 15 28).mp (by simpa using h28)
  have h4 := hmod.of_dvd (by decide : 4 ∣ 28)
  have h7 := hmod.of_dvd (by decide : 7 ∣ 28)
  refine ⟨l, hlp, hl, h4, ?_, ?_⟩
  · have hl7 : (l : ZMod 7) = 1 := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h7).trans (by decide)
    rw [hl7]
    rintro ⟨b, hb⟩
    exact (by decide : ∀ b : ZMod 7, -1 ≠ b * b) b hb
  · rwa [hq, neg_neg]

end RankThree
