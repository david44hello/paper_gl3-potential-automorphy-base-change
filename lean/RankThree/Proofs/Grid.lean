-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RankThree.Defs
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-! Simultaneous avoidance using bounds on the degree in each variable. -/

public section

namespace RankThree

open MvPolynomial Finset

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

/-- A grid in the coefficient domain suffices, even when the coefficients
are in a larger field than the values allowed for the variables. -/
theorem grid_nonzero (S : Finset R) (P : MvPolynomial (Fin n) R)
    (hp : P ≠ 0) (hd : ∀ i, degreeOf i P < S.card) :
    ∃ x : Fin n → R, (∀ i, x i ∈ S) ∧ eval x P ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨0, fun i => Fin.elim0 i, ?_⟩
    rw [P.eq_C_of_isEmpty] at hp ⊢
    simpa using hp
  | succ n ih =>
    let Q := finSuccEquiv R n P
    have hq : Q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hp
    have hl : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    obtain ⟨tail, ht, hn⟩ := ih Q.leadingCoeff hl
      (fun i => lt_of_le_of_lt (degreeOf_coeff_finSuccEquiv P i Q.natDegree) (hd i.succ))
    let U := Q.map (eval tail)
    have hu : U ≠ 0 := by
      intro he
      apply hn
      rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map]
      change U.coeff Q.natDegree = 0
      rw [he, Polynomial.coeff_zero]
    have hdeg : U.natDegree < S.card := by
      apply lt_of_le_of_lt Polynomial.natDegree_map_le
      simpa only [Q, natDegree_finSuccEquiv] using hd 0
    by_contra! all
    apply hu
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' U S ?_ hdeg
    intro a ha
    have hmem : ∀ i, (Fin.cons a tail : Fin (n + 1) → R) i ∈ S := by
      intro i
      cases i using Fin.cases with
      | zero => simpa using ha
      | succ i => simpa using ht i
    simpa only [eval_eq_eval_mv_eval'] using all (Fin.cons a tail) hmem

/-- Choose a single specialization avoiding the same forbidden set for every
coordinate. No bound on the number of variables or the total degree is needed. -/
theorem simultaneous_avoidance {ι : Type*} [Fintype ι]
    (S forbidden : Finset R) (P : ι → MvPolynomial (Fin n) R)
    (hP : ∀ i c, P i ≠ C c) (hd : ∀ i j, degreeOf j (P i) ≤ 4)
    (hcard : Fintype.card ι * (forbidden.card * 4) < S.card) :
    ∃ x : Fin n → R, (∀ j, x j ∈ S) ∧ ∀ i, eval x (P i) ∉ forbidden := by
  classical
  let Q := fun i => ∏ c ∈ forbidden, (P i - C c)
  have hq (i : ι) : Q i ≠ 0 :=
    prod_ne_zero_iff.mpr fun c _ => sub_ne_zero.mpr (hP i c)
  have hdeg (j : Fin n) (i : ι) : degreeOf j (Q i) ≤ forbidden.card * 4 := by
    apply (degreeOf_prod_le j forbidden (fun c => P i - C c)).trans
    calc
      _ ≤ ∑ _c ∈ forbidden, 4 := by
        apply sum_le_sum
        intro c _
        exact (degreeOf_sub_le _ _ _).trans (max_le (hd i j) (by simp))
      _ = _ := by simp
  have hdQ (j : Fin n) : degreeOf j (∏ i, Q i) < S.card := by
    apply lt_of_le_of_lt (degreeOf_prod_le j univ Q)
    refine lt_of_le_of_lt (sum_le_sum (fun i _ => hdeg j i)) ?_
    simpa using hcard
  obtain ⟨x, hx, hprod⟩ := grid_nonzero S (∏ i, Q i)
    (prod_ne_zero_iff.mpr fun i _ => hq i) hdQ
  refine ⟨x, hx, fun i hi => ?_⟩
  rw [map_prod] at hprod
  have h := prod_ne_zero_iff.mp hprod i (mem_univ i)
  unfold Q at h
  rw [map_prod] at h
  have hn := prod_ne_zero_iff.mp h (eval x (P i)) hi
  simp only [map_sub, eval_C, sub_self, ne_eq, not_true_eq_false] at hn


variable {K : Type*} [Field K]

private theorem nonconstant_product {F G : MvPolynomial (Fin n) K}
    (hf : ∀ c, F ≠ C c) (hg : G ≠ 0) (c : K) : F * G ≠ C c := by
  intro he
  have hn : F ≠ 0 := by simpa using hf 0
  have hd := totalDegree_mul_of_isDomain hn hg
  rw [he, totalDegree_C] at hd
  exact hf _ (totalDegree_eq_zero_iff_eq_C.mp (by omega))

/-- In characteristic p, one point with prime-field coordinates simultaneously
excludes all forbidden traces, even when trace coefficients lie in an extension.
The factors represent the two matrix coefficients for the word and its inverse. -/
theorem sec5_3_exclude_traces_proof {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι] {p t : ℕ}
    [CharP K p] (ht : 0 < t) (hp : 16 * t ^ 2 * Fintype.card ι < p) (hfour : (4 : K) ≠ 0)
    (F G : ι → MvPolynomial (Fin n) K)
    (hf : ∀ i c, F i ≠ MvPolynomial.C c) (hg : ∀ i, G i ≠ 0)
    (df : ∀ i j, MvPolynomial.degreeOf j (F i) ≤ 2)
    (dg : ∀ i j, MvPolynomial.degreeOf j (G i) ≤ 2) :
    ∃ x : Fin n → K, (∀ j, ∃ a : ZMod p, ZMod.castHom (dvd_refl p) K a = x j) ∧
      ∀ i (z : K), z ^ (4 * t ^ 2) = 1 →
        4 * (MvPolynomial.eval x (F i) * MvPolynomial.eval x (G i)) - 1 ≠ 1 + z + z⁻¹ := by
  classical
  have : NeZero p := ⟨(Nat.zero_lt_of_lt hp).ne'⟩
  let S := univ.image (ZMod.castHom (dvd_refl p) K)
  have size : S.card = p := by
    unfold S
    rw [card_image_of_injective _ (ZMod.castHom_injective K),
      card_univ, ZMod.card]
  let bad := Polynomial.nthRootsFinset (4 * t ^ 2) (1 : K)
  let value := fun z : K => (1 + z + z⁻¹ + 1) / 4
  have bound : (bad.image value).card ≤ 4 * t ^ 2 := by
    apply card_image_le.trans
    unfold bad
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hc : Fintype.card ι * ((bad.image value).card * 4) < S.card := by
    rw [size]
    calc
      _ ≤ Fintype.card ι * (4 * t ^ 2 * 4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bound)
      _ = 16 * t ^ 2 * Fintype.card ι := by ring
      _ < p := hp
  obtain ⟨x, hx, he⟩ := simultaneous_avoidance S (bad.image value) (fun i => F i * G i)
    (fun i => nonconstant_product (hf i) (hg i))
    (fun i j => (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (df i j) (dg i j))) hc
  refine ⟨x, ?_, ?_⟩
  · intro j
    obtain ⟨a, _, ha⟩ := mem_image.mp (hx j)
    exact ⟨a, ha⟩
  · intro i z hz eq
    apply he i
    refine mem_image.mpr ⟨z, (Polynomial.mem_nthRootsFinset (by positivity) _).mpr hz, ?_⟩
    rw [map_mul]
    unfold value
    apply (div_eq_iff hfour).mpr
    rw [← eq, sub_add_cancel, mul_comm]


theorem sec5_3_nonvanishing_point_proof {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {σ : Type*} [Fintype σ] (Q : MvPolynomial σ K) (hQ : Q ≠ 0)
    (hdeg : ∀ i, Q.degreeOf i < p) :
    ∃ x : σ → ZMod p, MvPolynomial.eval (fun i => ZMod.castHom (dvd_refl p) K (x i)) Q ≠ 0 := by
  classical
  let e := Fintype.equivFin σ
  let S := univ.image (ZMod.castHom (dvd_refl p) K)
  have size : S.card = p := by
    unfold S
    rw [card_image_of_injective _ (ZMod.castHom_injective K), card_univ, ZMod.card]
  have hn : rename e Q ≠ 0 := by
    rw [← map_zero (rename e : MvPolynomial σ K →ₐ[K] _), (rename_injective _ e.injective).ne_iff]
    exact hQ
  have bound : ∀ i, degreeOf i (rename e Q) < S.card := by
    intro i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [degreeOf_rename_of_injective e.injective, size]
    exact hdeg j
  obtain ⟨x, hx, he⟩ := grid_nonzero S _ hn bound
  have hcoord (j : σ) : ∃ a : ZMod p, ZMod.castHom (dvd_refl p) K a = x (e j) := by
    obtain ⟨a, _, ha⟩ := mem_image.mp (hx (e j))
    exact ⟨a, ha⟩
  choose a ha using hcoord
  refine ⟨a, ?_⟩
  rw [eval_rename] at he
  simpa only [ha, Function.comp_def] using he

end RankThree
