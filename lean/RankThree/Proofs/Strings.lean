-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RankThree.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
Recovering special strings from a semisimple support.
-/

public section

namespace RankThree

open Multiset

variable {ι : Type*}

private theorem allowed {s : ι × ℝ × ℕ} (h : |stringCenter s| < 1 / 2) :
    -1 < 2 * s.2.1 + s.2.2 ∧ 2 * s.2.1 + s.2.2 < 1 := by
  have ht := abs_lt.mp h
  unfold stringCenter at ht
  constructor <;> linarith

private theorem mem_stringPoints {s : ι × ℝ × ℕ} {x : ι × ℝ} :
    x ∈ stringPoints s ↔ ∃ i : ℕ, i ≤ s.2.2 ∧ (s.1, s.2.1 + i) = x := by
  simp only [stringPoints, mem_map, Multiset.mem_range, Nat.lt_succ_iff]

/-- The farther endpoint pins down the string among all strings of at most its
length. This works across coincident types without first partitioning by type. -/
private theorem detecting_endpoint (s : ι × ℝ × ℕ) :
    ∃ x ∈ stringPoints s, ∀ t, |stringCenter t| < 1 / 2 → t.2.2 ≤ s.2.2 →
      x ∈ stringPoints t → t = s := by
  obtain ⟨a, l, n⟩ := s
  rcases le_total 0 (2 * l + (n : ℝ)) with right | left
  · refine ⟨(a, l + n), mem_stringPoints.mpr ⟨n, le_rfl, rfl⟩, ?_⟩
    rintro ⟨b, y, m⟩ ht hmn hx
    have upper := (allowed ht).2
    obtain ⟨i, him, e⟩ := mem_stringPoints.mp hx
    obtain ⟨rfl, he⟩ := Prod.mk.inj e
    change i ≤ m at him
    change m ≤ n at hmn
    change y + (i : ℝ) = l + n at he
    change 2 * y + (m : ℝ) < 1 at upper
    have bound : (n : ℝ) + m < 2 * (i : ℝ) + 1 := by linarith
    have : n + m < 2 * i + 1 := by exact_mod_cast bound
    have hi : i = n := by omega
    have hm : m = n := by omega
    subst i m
    rw [add_right_cancel he]
  · refine ⟨(a, l), mem_stringPoints.mpr ⟨0, Nat.zero_le _, by simp⟩, ?_⟩
    rintro ⟨b, y, m⟩ ht hmn hx
    have lower := (allowed ht).1
    obtain ⟨i, _, e⟩ := mem_stringPoints.mp hx
    obtain ⟨rfl, he⟩ := Prod.mk.inj e
    change m ≤ n at hmn
    change y + (i : ℝ) = l at he
    change -1 < 2 * y + (m : ℝ) at lower
    have bound : (n : ℝ) + 2 * i < m + 1 := by linarith
    have : n + 2 * i < m + 1 := by exact_mod_cast bound
    have hi : i = 0 := by omega
    have hm : m = n := by omega
    subst i m
    simp only [Nat.cast_zero, add_zero] at he
    rw [he]

/-- For arbitrary bounded types, equality of the complete supports, counted
with multiplicity, determines every string including its length and centre. -/
theorem sec8_3_string_uniqueness_proof {ι : Type*} (S S' : Multiset (ι × ℝ × ℕ))
    (hS : ∀ s ∈ S, |stringCenter s| < 1 / 2) (hS' : ∀ s ∈ S', |stringCenter s| < 1 / 2)
    (hpts : S.bind stringPoints = S'.bind stringPoints) : S = S' := by
  induction S using Multiset.strongInductionOn generalizing S' with
  | _ S ih =>
    by_cases empty : S + S' = 0
    · have h := congrArg Multiset.card empty
      simp only [card_add, card_zero, Nat.add_eq_zero_iff, card_eq_zero] at h
      exact h.1.trans h.2.symm
    obtain ⟨s, hs, hmax⟩ := Multiset.exists_max_image (fun t => t.2.2) empty
    obtain ⟨x, hx, detect⟩ := detecting_endpoint s
    have hxB : x ∈ S'.bind stringPoints := by
      rcases mem_add.mp hs with h | h
      · rw [← hpts]
        exact mem_bind.mpr ⟨s, h, hx⟩
      · exact mem_bind.mpr ⟨s, h, hx⟩
    obtain ⟨u, hu, hxu⟩ := mem_bind.mp (hpts.symm ▸ hxB : x ∈ S.bind stringPoints)
    obtain ⟨v, hv, hxv⟩ := mem_bind.mp hxB
    have hu' := detect u (hS u hu) (hmax u (mem_add.mpr (.inl hu))) hxu
    have hv' := detect v (hS' v hv) (hmax v (mem_add.mpr (.inr hv))) hxv
    subst u v
    obtain ⟨C, rfl⟩ := exists_cons_of_mem hu
    obtain ⟨D, rfl⟩ := exists_cons_of_mem hv
    rw [cons_bind, cons_bind] at hpts
    exact congrArg (Multiset.cons s) (ih C (lt_cons_self C s) D
      (fun t ht => hS t (mem_cons_of_mem ht))
      (fun t ht => hS' t (mem_cons_of_mem ht)) (add_left_cancel hpts))


/-- Step-one strings in a common residue class with allowed centres are nested. -/
theorem sec8_3_nested_proof {ι : Type*} (s s' : ι × ℝ × ℕ) (hs : |stringCenter s| < 1 / 2)
    (hs' : |stringCenter s'| < 1 / 2) (hint : ∃ z : ℤ, s'.2.1 - s.2.1 = z) :
    (s.2.1 ≤ s'.2.1 ∧ s'.2.1 + s'.2.2 ≤ s.2.1 + s.2.2) ∨
      (s'.2.1 ≤ s.2.1 ∧ s.2.1 + s.2.2 ≤ s'.2.1 + s'.2.2) := by
  obtain ⟨z, hz⟩ := hint
  have hleft := allowed hs
  have hright := allowed hs'
  have high : (2 : ℝ) * z + s'.2.2 < (s.2.2 : ℝ) + 2 := by linarith
  have low : (s.2.2 : ℝ) < 2 * z + s'.2.2 + 2 := by linarith
  have h1 : 2 * z + s'.2.2 < (s.2.2 : ℤ) + 2 := by exact_mod_cast high
  have h2 : (s.2.2 : ℤ) < 2 * z + s'.2.2 + 2 := by exact_mod_cast low
  have he : (0 ≤ z ∧ z + s'.2.2 ≤ (s.2.2 : ℤ)) ∨
      (z ≤ 0 ∧ (s.2.2 : ℤ) ≤ z + s'.2.2) := by omega
  rcases he with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have hl' : (0 : ℝ) ≤ z := by exact_mod_cast hl
    have hr' : (z : ℝ) + s'.2.2 ≤ s.2.2 := by exact_mod_cast hr
    left
    constructor <;> linarith
  · have hl' : (z : ℝ) ≤ 0 := by exact_mod_cast hl
    have hr' : (s.2.2 : ℝ) ≤ (z : ℝ) + s'.2.2 := by exact_mod_cast hr
    right
    constructor <;> linarith

end RankThree
