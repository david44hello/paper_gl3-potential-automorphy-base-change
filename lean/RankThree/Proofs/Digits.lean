-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RankThree.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Signed digits and the two possible local weight patterns.
-/

public section
namespace RankThree

open Finset

private theorem weightSum_succ (p : ℤ) (f : ℕ) (x : ℕ → ℤ) :
    weightSum p (f + 1) x = x 0 + p * weightSum p f (fun j => x (j + 1)) := by
  unfold weightSum
  rw [sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

private theorem weightSum_bound {p : ℤ} (hp : 1 < p) (f : ℕ) (x : ℕ → ℤ)
    (hb : ∀ j < f, -(p - 1) < x j ∧ x j < p - 1) :
    -(p ^ f - 1) ≤ weightSum p f x ∧ weightSum p f x ≤ p ^ f - 1 ∧
    (0 < f → -(p ^ f - 1) < weightSum p f x ∧ weightSum p f x < p ^ f - 1) := by
  induction f generalizing x with
  | zero => simp [weightSum]
  | succ f ih =>
    have step := ih (fun j => x (j + 1)) (fun j hj => hb _ (Nat.succ_lt_succ hj))
    have hl := mul_le_mul_of_nonneg_left step.1 (show 0 ≤ p by omega)
    have hu := mul_le_mul_of_nonneg_left step.2.1 (show 0 ≤ p by omega)
    have h0 := hb 0 (Nat.succ_pos _)
    rw [weightSum_succ, pow_succ]
    refine ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;> linarith

private theorem weightSum_zero {p : ℤ} (hp : 1 < p) (f : ℕ) (x : ℕ → ℤ)
    (hb : ∀ j < f, -(p - 1) < x j ∧ x j < p - 1)
    (hz : weightSum p f x = 0) : ∀ j < f, x j = 0 := by
  induction f generalizing x with
  | zero => simp
  | succ f ih =>
    rw [weightSum_succ] at hz
    have hd : p ∣ x 0 := ⟨-weightSum p f (fun j => x (j + 1)), by linarith⟩
    have h0 := hb 0 (Nat.succ_pos _)
    have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    rw [he, zero_add] at hz
    have tail := ih (fun j => x (j + 1)) (fun j hj => hb _ (Nat.succ_lt_succ hj))
      ((mul_eq_zero.mp hz).resolve_left (by omega))
    rintro (_ | j) hj
    · exact he
    · exact tail j (Nat.lt_of_succ_lt_succ hj)

/-- Uniqueness in the signed digit box, modulo the exact tame order. -/
theorem sec3_2_digit_uniqueness_proof {p m : ℤ} {f : ℕ} (hp : 2 * m + 1 < p) (hf : 0 < f)
    (x y : ℕ → ℤ) (hx : ∀ j < f, -m ≤ x j ∧ x j ≤ m) (hy : ∀ j < f, -m ≤ y j ∧ y j ≤ m)
    (hd : p ^ f - 1 ∣ weightSum p f x - weightSum p f y) :
    ∀ j < f, x j = y j := by
  have hp' : 1 < p := by have := hx 0 hf; omega
  let z := fun j => x j - y j
  have hb : ∀ j < f, -(p - 1) < z j ∧ z j < p - 1 := by
    intro j hj
    have := hx j hj
    have := hy j hj
    unfold z
    omega
  have dvd : p ^ f - 1 ∣ weightSum p f z := by
    simpa only [weightSum, z, sub_mul, sum_sub_distrib] using hd
  have hbound := (weightSum_bound hp' f z hb).2.2 hf
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega)
  exact fun j hj => sub_eq_zero.mp (weightSum_zero hp' f z hb hz j hj)


/-- A single rotation multiplies the residue by the inverse of the base. -/
private theorem shift_dvd {p : ℤ} {f : ℕ} (hf : 0 < f) {x y : ℕ → ℤ}
    (hc : x f = x 0) (hd : p ^ f - 1 ∣ weightSum p f x - p * weightSum p f y) :
    p ^ f - 1 ∣ weightSum p f (fun j => x (j + 1)) - weightSum p f y := by
  have top : weightSum p (f + 1) x = weightSum p f x + x f * p ^ f := by
    simp only [weightSum, sum_range_succ]
  rw [hc, weightSum_succ] at top
  let w := weightSum p f (fun j => x (j + 1)) - weightSum p f y
  have hmul : p ^ f - 1 ∣ p * w := by
    convert dvd_add hd (dvd_mul_right (p ^ f - 1) (x 0)) using 1
    unfold w
    linarith
  have step := dvd_mul_of_dvd_right hmul (p ^ (f - 1))
  rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hf] at step
  convert dvd_sub step (dvd_mul_right (p ^ f - 1) w) using 1
  change w = _
  ring

/-- Closure under shift and negation in a set of rows distinguished by
column zero forces the same sign at every step of every row. -/
private theorem row_dichotomy {ι : Type*} {m : ℤ} (hm : 0 < m) (h : ι → ℕ → ℤ)
    (values : ∀ i j, h i j = m ∨ h i j = -m ∨ h i j = 0)
    (period : ∃ n : ℕ, 0 < n ∧ ∀ i, h i n = h i 0)
    (pos : ∃ i, h i 0 = m)
    (inj : Function.Injective fun i => h i 0)
    (rot : ∀ i, ∃ k, ∀ j, h i (j + 1) = h k j)
    (neg : ∀ i, ∃ k, ∀ j, h k j = -h i j) :
    (∀ i j, h i j = h i 0) ∨ (∀ i (j : ℕ), h i j = (-1 : ℤ) ^ j * h i 0) := by
  obtain ⟨a, ha⟩ := pos
  obtain ⟨b, hb⟩ := neg a
  have zero : ∀ i, h i 0 = 0 → ∀ j, h i j = 0 := by
    intro i hi j
    obtain ⟨k, hk⟩ := neg i
    have e : k = i := inj (show h k 0 = h i 0 by rw [hk, hi, neg_zero])
    subst k
    have := hk j
    omega
  obtain ⟨c, hc⟩ := rot a
  have hstep : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ j, h a (j + 1) = ε * h a j := by
    rcases values c 0 with hp | hn | hz
    · have e : c = a := inj (hp.trans ha.symm)
      subst c
      exact ⟨1, .inl rfl, by simpa using hc⟩
    · have e : c = b := inj (show h c 0 = h b 0 by rw [hn, hb, ha])
      subst c
      exact ⟨-1, .inr rfl, fun j => by rw [hc, hb, neg_one_mul]⟩
    · obtain ⟨n, hn, rep⟩ := period
      cases n with
      | zero => omega
      | succ n =>
        have hfalse := rep a
        rw [hc, zero c hz, ha] at hfalse
        omega
  obtain ⟨ε, hε, step⟩ := hstep
  have general : ∀ i j, h i (j + 1) = ε * h i j := by
    intro i j
    rcases values i 0 with hp | hn | hz
    · have e : i = a := inj (hp.trans ha.symm)
      subst i
      exact step j
    · have e : i = b := inj (show h i 0 = h b 0 by rw [hn, hb, ha])
      subst i
      rw [hb, hb, step, mul_neg]
    · rw [zero i hz, zero i hz, mul_zero]
  have all : ∀ i j, h i j = ε ^ j * h i 0 := by
    intro i j
    induction j with
    | zero => simp
    | succ j ih => rw [general, ih, ← mul_assoc, pow_succ']
  rcases hε with rfl | rfl
  · left
    simpa using all
  · exact .inr all


private theorem periodic_ext {x y : ℕ → ℤ} {f : ℕ} (hf : 0 < f)
    (hx : ∀ j, x (j + f) = x j) (hy : ∀ j, y (j + f) = y j)
    (eq : ∀ j < f, x j = y j) (j : ℕ) : x j = y j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < f
    · exact eq j hj
    · have e := ih (j - f) (by omega)
      conv_lhs => rw [← Nat.sub_add_cancel (le_of_not_gt hj), hx, e]
      rw [← hy (j - f), Nat.sub_add_cancel (le_of_not_gt hj)]

/-- From the Frobenius and dual symmetries of the inertia exponents, recover
a common pattern on all rows of the local array, in ranks two and three. -/
theorem lem_3_1_two_patterns_proof {ι : Type*} {m p : ℤ} {f : ℕ}
    (hm : 0 < m) (hp : 2 * m + 1 < p) (hf : 0 < f) (h : ι → ℕ → ℤ)
    (period : ∀ i j, h i (j + f) = h i j)
    (values : ∀ i j, h i j = m ∨ h i j = -m ∨ h i j = 0)
    (pos : ∃ i, h i 0 = m)
    (inj : Function.Injective fun i => h i 0)
    (frob : ∀ i, ∃ k, p ^ f - 1 ∣ weightSum p f (h i) - p * weightSum p f (h k))
    (dual : ∀ i, ∃ k, p ^ f - 1 ∣ weightSum p f (h i) + weightSum p f (h k)) :
    (∀ i j, h i j = h i 0) ∨ (∀ i (j : ℕ), h i j = (-1 : ℤ) ^ j * h i 0) := by
  have box : ∀ i j, -m ≤ h i j ∧ h i j ≤ m := by
    intro i j
    have := values i j
    omega
  refine row_dichotomy hm h values ⟨f, hf, fun i => by simpa using period i 0⟩ pos inj ?_ ?_
  · intro i
    obtain ⟨k, hk⟩ := frob i
    have hs := shift_dvd hf (x := h i) (by simpa using period i 0) hk
    refine ⟨k, periodic_ext (x := fun j => h i (j + 1)) hf ?_ (period k)
      (sec3_2_digit_uniqueness_proof hp hf _ _ (fun j _ => box i (j + 1)) (fun j _ => box k j) hs)⟩
    intro j
    rw [Nat.add_right_comm, period]
  · intro i
    obtain ⟨k, hk⟩ := dual i
    have hd : p ^ f - 1 ∣ weightSum p f (h k) - weightSum p f (fun j => -h i j) := by
      simpa only [weightSum, neg_mul, sum_neg_distrib, sub_neg_eq_add, add_comm] using hk
    refine ⟨k, periodic_ext (y := fun j => -h i j) hf (period k) ?_
      (sec3_2_digit_uniqueness_proof hp hf _ _ (fun j _ => box k j) ?_ hd)⟩
    · intro j
      rw [period]
    · intro j _
      have := box i j
      omega

end RankThree
