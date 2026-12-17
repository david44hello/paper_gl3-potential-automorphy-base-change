-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Range
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Definitions

Shared definitions for the Lean statements of the paper
*Potential automorphy in rank three without self-duality and Galois base change for GL(3)*.

* `weightSum p f x` is the integer `∑_{j<f} x_j p^j`. In §3.2 the residual inertia character of a
  crystalline character with jumps `h_j` at the embeddings `x ↦ x^{p^j}` is `ζ^{-weightSum p f h}`
  with `ζ` of order `p^f - 1`; the paper's arguments use only this exponent modulo `p^f - 1`.
* `gapStep`, `centeredLabels` and `shiftSet` are the data of §4.2 for rank `k ∈ {2, 3}` and
  extreme label `m`: the step `g` (`g = m` for `k = 3`, `g = 2m` for `k = 2`), the centered labels
  `-m + i g` for `0 ≤ i < k`, and the `d` shifts `j k g + b - h` with `h = -m`,
  `0 ≤ j < d / g`, `0 ≤ b < g`.
* A string of §8.3 is a triple `(τ, a, ℓ)`: a bounded type `τ`, a real starting exponent `a` and a
  number of steps `ℓ`. Its points are `(τ, a), (τ, a + 1), …, (τ, a + ℓ)`, and its center is
  `a + ℓ / 2`.
-/

@[expose] public section

namespace RankThree

/-- The integer `∑_{j<f} x_j p^j` (§3.2). -/
def weightSum (p : ℤ) (f : ℕ) (x : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Finset.range f, x j * p ^ j

/-- The step `g` of §4.2: `g = m` in rank three and `g = 2m` in rank two. -/
def gapStep (k m : ℕ) : ℕ :=
  if k = 3 then m else 2 * m

/-- The centered labels `-m + i g`, `0 ≤ i < k`, of §4.2: `{-m, 0, m}` in rank three and
`{-m, m}` in rank two. -/
def centeredLabels (k m : ℕ) : Finset ℤ :=
  (Finset.range k).image fun i : ℕ => -(m : ℤ) + (i : ℤ) * (gapStep k m : ℤ)

/-- The `d` shifts `j k g + b - h` of §4.2, where `h = -m`, `0 ≤ j < d / g` and `0 ≤ b < g`. -/
def shiftSet (k m d : ℕ) : Finset ℤ :=
  ((Finset.range (d / gapStep k m)) ×ˢ (Finset.range (gapStep k m))).image fun x =>
    ((x.1 * k * gapStep k m + x.2 : ℕ) : ℤ) + (m : ℤ)

/-- The points `(τ, a + i)`, `0 ≤ i ≤ ℓ`, of the string `(τ, a, ℓ)` of §8.3. -/
def stringPoints {ι : Type*} (s : ι × ℝ × ℕ) : Multiset (ι × ℝ) :=
  (Multiset.range (s.2.2 + 1)).map fun i : ℕ => (s.1, s.2.1 + (i : ℝ))

/-- The center `a + ℓ / 2` of the string `(τ, a, ℓ)` of §8.3. -/
noncomputable def stringCenter {ι : Type*} (s : ι × ℝ × ℕ) : ℝ :=
  s.2.1 + (s.2.2 : ℝ) / 2

end RankThree
