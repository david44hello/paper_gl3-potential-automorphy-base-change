-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RankThree.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.GroupTheory.Sylow

/-! The central label and the field degree arguments. -/

public section
namespace RankThree

theorem sec1_2_centering_proof (w : ℤ) (H : Finset ℤ) (hcard : H.card = 3)
    (hsymm : ∀ h ∈ H, w - h ∈ H) :
    ∃ a m : ℤ, 0 < m ∧ w = 2 * a ∧ H = {a - m, a, a + m} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  have sx := hsymm x (by simp)
  have sy := hsymm y (by simp)
  have sz := hsymm z (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at sx sy sz
  -- The unique fixed point is the middle label. The width is measured
  -- from the smallest of the three labels, regardless of enumeration.
  let a := w / 2
  let m := a - min x (min y z)
  refine ⟨a, m, ?_, ?_, ?_⟩
  · dsimp [m, a]
    omega
  · dsimp [a]
    omega
  · ext u
    simp only [Finset.mem_insert, Finset.mem_singleton, m, a]
    omega

theorem sec2_1_cubic_no_even_subfield_proof {F K : Type*} [Field F] [Field K] [Algebra F K]
    (hK : Module.finrank F K = 3) (L : IntermediateField F K)
    (hL : Even (Module.finrank F L)) : False := by
  have h := hL.mul_right (Module.finrank L K)
  rw [Module.finrank_mul_finrank F L K, hK] at h
  exact (by decide : ¬ Even 3) h

theorem sec6_3_degree_survives_proof {T Ω : Type*} [Field T] [Field Ω] [Algebra T Ω]
    (E₁ E₂ : IntermediateField T Ω) [FiniteDimensional T E₁] [FiniteDimensional T E₂]
    (d e : ℕ) (hE₁ : Module.finrank T E₁ = d) (hE₂ : Module.finrank T E₂ ∣ e)
    (hcop : Nat.Coprime e d) :
    Module.finrank T ↥(E₁ ⊔ E₂) = d * Module.finrank T E₂ := by
  rw [← hE₁]
  exact (IntermediateField.LinearDisjoint.of_finrank_coprime
    (by rw [hE₁]; exact hcop.symm.of_dvd_right hE₂)).finrank_sup

theorem sec8_2_sylow_odd_degree_proof {K J : Type*} [Field K] [Field J] [Algebra K J]
    [FiniteDimensional K J] [IsGalois K J] (P : Sylow 2 (J ≃ₐ[K] J)) :
    Odd (Module.finrank K (IntermediateField.fixedField (P : Subgroup (J ≃ₐ[K] J)))) := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.fixingSubgroup_fixedField,
    ← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact P.not_dvd_index

end RankThree
