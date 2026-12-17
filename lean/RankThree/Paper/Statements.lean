-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RankThree.Defs
public import RankThree.Proofs.AuxiliaryPrime
public import RankThree.Proofs.Spectrum
public import RankThree.Proofs.Elliptic
public import RankThree.Proofs.Degrees
public import RankThree.Proofs.Markers
public import RankThree.Proofs.Cyclic
public import RankThree.Proofs.Strings
public import RankThree.Proofs.Small
public import RankThree.Proofs.Matrices
public import RankThree.Proofs.Labels
public import RankThree.Proofs.Grid
public import RankThree.Proofs.Digits
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ZMod.Basic

/-!
# Statements

One theorem per formalized claim of the paper
*Potential automorphy in rank three without self-duality and Galois base change for GL(3)*.
Each docstring names the section of the paper. Theorems A and B require weakly compatible systems or
automorphic representations and local comparison results beyond the library. The claim map
`CLAIM_MAP.tsv` records what is outside the formalization.
-/

@[expose] public section

open Matrix

namespace RankThree

/-! ## §1.2 Centering -/

/-- §1.2. Three distinct integer labels that are symmetric under `h ↦ w - h` have the form
`a - m, a, a + m` with `w = 2a` and `m > 0`. -/
theorem sec1_2_centering (w : ℤ) (H : Finset ℤ) (hcard : H.card = 3)
    (hsymm : ∀ h ∈ H, w - h ∈ H) :
    ∃ a m : ℤ, 0 < m ∧ w = 2 * a ∧ H = {a - m, a, a + m} :=
  sec1_2_centering_proof w H hcard hsymm

/-! ## §2.1 Irreducible constituents -/

/-- §2.1, degree step. A field extension of degree three has no intermediate field of even degree
(used to show that a cubic extension of `F` contains no imaginary CM field). -/
theorem sec2_1_cubic_no_even_subfield {F K : Type*} [Field F] [Field K] [Algebra F K]
    (hK : Module.finrank F K = 3) (L : IntermediateField F K)
    (hL : Even (Module.finrank F L)) : False :=
  sec2_1_cubic_no_even_subfield_proof hK L hL

/-! ## §3 Two local types at split primes -/

/-- §3.1. If `4 N t d` divides `p + 1`, then `(p - 1) / 2` is odd and coprime to `d`,
`p ≡ 3 mod 4`, `p ≡ -1 mod N`, and `p ≥ 4 N t d - 1`. -/
theorem sec3_1_prime_arithmetic (N t d p : ℕ) (hN : 0 < N) (ht : 0 < t) (hd : 0 < d)
    (hp : 4 * N * t * d ∣ p + 1) :
    Odd ((p - 1) / 2) ∧ Nat.Coprime ((p - 1) / 2) d ∧ p % 4 = 3 ∧ N ∣ p + 1 ∧
      4 * N * t * d ≤ p + 1 :=
  sec3_1_prime_arithmetic_proof N t d p hN ht hd hp

/-- §3.2, digit uniqueness. If `2m + 1 < p`, two digit vectors with entries in `[-m, m]` whose
weighted sums `∑_{j<f} x_j p^j` agree modulo `p^f - 1` are equal. -/
theorem sec3_2_digit_uniqueness {p m : ℤ} {f : ℕ} (hp : 2 * m + 1 < p) (hf : 0 < f)
    (x y : ℕ → ℤ) (hx : ∀ j < f, -m ≤ x j ∧ x j ≤ m) (hy : ∀ j < f, -m ≤ y j ∧ y j ≤ m)
    (hd : p ^ f - 1 ∣ weightSum p f x - weightSum p f y) :
    ∀ j < f, x j = y j :=
  sec3_2_digit_uniqueness_proof hp hf x y hx hy hd

/-- §3.3, the permutations commuting with reversal. On three rows, the permutations commuting with
the interchange of the two extreme rows are the identity and that interchange. -/
theorem sec3_3_centralizer (σ : Equiv.Perm (Fin 3)) :
    σ * Equiv.swap 0 2 = Equiv.swap 0 2 * σ ↔ σ = 1 ∨ σ = Equiv.swap 0 2 :=
  sec3_3_centralizer_proof σ

/-- Lemma 3.1 (combinatorial core of §§3.2–3.3). Rows `h i : ℕ → ℤ` of jumps, periodic of period
`f`, take values in `{-m, 0, m}`, are distinguished by their jump at column `0`, and one row has
jump `m` there. Suppose the exponents `∑_{j<f} h_i(j) p^j` modulo `p^f - 1` are permuted by
multiplication by `p` (tame Frobenius) and by negation (the Hermitian identity), and `2m + 1 < p`.
Then every row is constant, or every row alternates: `h_i(j) = (-1)^j h_i(0)`. -/
theorem lem_3_1_two_patterns {ι : Type*} {m p : ℤ} {f : ℕ}
    (hm : 0 < m) (hp : 2 * m + 1 < p) (hf : 0 < f) (h : ι → ℕ → ℤ)
    (period : ∀ i j, h i (j + f) = h i j)
    (values : ∀ i j, h i j = m ∨ h i j = -m ∨ h i j = 0)
    (pos : ∃ i, h i 0 = m)
    (inj : Function.Injective fun i => h i 0)
    (frob : ∀ i, ∃ k, p ^ f - 1 ∣ weightSum p f (h i) - p * weightSum p f (h k))
    (dual : ∀ i, ∃ k, p ^ f - 1 ∣ weightSum p f (h i) + weightSum p f (h k)) :
    (∀ i j, h i j = h i 0) ∨ (∀ i (j : ℕ), h i j = (-1 : ℤ) ^ j * h i 0) :=
  lem_3_1_two_patterns_proof hm hp hf h period values pos inj frob dual

/-! ## §4 Filling the gaps by cyclic induction -/

/-- §4.1, determinant of the residual mark. If `det^{b₀} = 1`, `b₀ ∣ d`, `β² = c^{n-1}`,
`n = k d` and `n` is even, then `det^d β^{k d} = c^{n(n-1)/2}`. -/
theorem sec4_1_determinant {G : Type*} [CommMonoid G] (det β c : G) (b₀ d k n : ℕ)
    (hdet : det ^ b₀ = 1) (hb : b₀ ∣ d) (hβ : β ^ 2 = c ^ (n - 1)) (hn : n = k * d)
    (heven : Even n) :
    det ^ d * β ^ (k * d) = c ^ (n * (n - 1) / 2) :=
  sec4_1_determinant_proof det β c b₀ d k n hdet hb hβ hn heven

/-- §4.1, determinant of `Ind(κω)`. For even `d`, the sign of a `d`-cycle times the value `-1` of
the sign character is `1`. -/
theorem sec4_1_induction_sign (d : ℕ) (hd : Even d) (hd0 : 0 < d) :
    Equiv.Perm.sign (finRotate d) * (-1) = 1 :=
  sec4_1_induction_sign_proof d hd hd0

/-- §4.2, the shift set. For `k ∈ {2, 3}`, `m > 0` and `2m ∣ d > 0`: the set of shifts has `d`
elements and is stable under `s ↦ n - 1 - s` (`n = k d`); every integer from `0` to `n - 1` is
exactly once a sum of a shift and a centered label; and all such sums lie in `[0, n - 1]`. -/
theorem sec4_2_shift_set (k m d : ℕ) (hk : k = 2 ∨ k = 3) (hm : 0 < m) (hd : 0 < d)
    (hmd : 2 * m ∣ d) :
    (shiftSet k m d).card = d ∧
      (∀ s ∈ shiftSet k m d, (k : ℤ) * d - 1 - s ∈ shiftSet k m d) ∧
      (∀ x : ℤ, 0 ≤ x → x < (k : ℤ) * d →
        ∃! y : ℤ × ℤ, y.1 ∈ shiftSet k m d ∧ y.2 ∈ centeredLabels k m ∧ y.1 + y.2 = x) ∧
      (∀ s ∈ shiftSet k m d, ∀ a ∈ centeredLabels k m, 0 ≤ s + a ∧ s + a < (k : ℤ) * d) :=
  sec4_2_shift_set_proof k m d hk hm hd hmd

/-- §4.2 and §7.2, the product identity
`(∑_{a∈A} X^a)(∑_{s∈S_v} X^s) = 1 + X + ⋯ + X^{n-1}` in `ℤ[X, X⁻¹]`, for the centered labels `A`
and the shift set `S_v`. -/
theorem sec4_2_laurent_identity (k m d : ℕ) (hk : k = 2 ∨ k = 3) (hm : 0 < m) (hd : 0 < d)
    (hmd : 2 * m ∣ d) :
    (∑ a ∈ centeredLabels k m, (LaurentPolynomial.T a : LaurentPolynomial ℤ)) *
        (∑ s ∈ shiftSet k m d, (LaurentPolynomial.T s : LaurentPolynomial ℤ)) =
      ∑ i ∈ Finset.range (k * d), (LaurentPolynomial.T (i : ℤ) : LaurentPolynomial ℤ) :=
  sec4_2_laurent_identity_proof k m d hk hm hd hmd

/-! ## §5 Simultaneous spectra over the CM compositum -/

/-- §5.1. If `p ≥ 3` is prime, `2 ≤ N`, `N - 1 < p` and `0 < d < p`, then no divisor of
`4 (N - 1) d (p - 1)` is divisible by `p`. -/
theorem sec5_1_prime_to_p (p N d x : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hN : 2 ≤ N)
    (hNp : N - 1 < p) (hd : 0 < d) (hdp : d < p) (hx : x ∣ 4 * (N - 1) * d * (p - 1)) :
    ¬ p ∣ x :=
  sec5_1_prime_to_p_proof p N d x hp hp3 hN hNp hd hdp hx

/-- §5.3, the commutator trace. Let `P = u f` be a rank-one projector (`f(u) = 1`) on a
three-dimensional space and `c = 2P - 1` (the chosen involution, up to sign). Then `c² = 1`, and for
invertible `h` the commutator `c h c⁻¹ h⁻¹ = c h c h⁻¹` has trace `-1 + 4 f(hu) f(h⁻¹u)`. -/
theorem sec5_3_commutator_trace {K : Type*} [Field K] (u f : Fin 3 → K) (hfu : f ⬝ᵥ u = 1)
    (h : Matrix (Fin 3) (Fin 3) K) (hh : IsUnit h.det) :
    (2 • vecMulVec u f - 1) * (2 • vecMulVec u f - 1) = (1 : Matrix (Fin 3) (Fin 3) K) ∧
      Matrix.trace ((2 • vecMulVec u f - 1) * h * (2 • vecMulVec u f - 1) * h⁻¹) =
        -1 + 4 * ((f ⬝ᵥ (h *ᵥ u)) * (f ⬝ᵥ (h⁻¹ *ᵥ u))) :=
  sec5_3_commutator_trace_proof u f hfu h hh

/-- §5.3. A three-dimensional element of `p`-power order in characteristic `p` is unipotent:
`(U - 1)^3 = 0`. -/
theorem sec5_3_p_element_unipotent {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (U : Matrix (Fin 3) (Fin 3) K) (e : ℕ) (hU : U ^ (p ^ e) = 1) :
    (U - 1) ^ 3 = 0 :=
  sec5_3_p_element_unipotent_proof p U e hU

/-- §5.3. If `(U - 1)^3 = 0`, then `U^x = 1 + x (U - 1) + binom(x, 2) (U - 1)^2`. -/
theorem sec5_3_unipotent_power {R : Type*} [CommRing R] (U : Matrix (Fin 3) (Fin 3) R)
    (hU : (U - 1) ^ 3 = 0) (x : ℕ) :
    U ^ x = 1 + (x : R) • (U - 1) + ((x.choose 2 : ℕ) : R) • (U - 1) ^ 2 :=
  sec5_3_unipotent_power_proof U hU x

/-- §5.3, specialization in the prime field. Over a field of characteristic `p`, a nonzero
polynomial in finitely many variables of degree less than `p` in each variable has a nonzero value
at some point with coordinates in the prime field. -/
theorem sec5_3_nonvanishing_point {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {σ : Type*} [Fintype σ] (Q : MvPolynomial σ K) (hQ : Q ≠ 0)
    (hdeg : ∀ i, Q.degreeOf i < p) :
    ∃ x : σ → ZMod p, MvPolynomial.eval (fun i => ZMod.castHom (dvd_refl p) K (x i)) Q ≠ 0 :=
  sec5_3_nonvanishing_point_proof p Q hQ hdeg

/-- §5.3, excluding the forbidden traces. For each coordinate `i` let `F i` and `G i` be the
polynomials `f(hu)` and `f(h⁻¹u)` in the exponent variables, of degree at most two in each variable,
with `F i` nonconstant and `G i` nonzero. If `p > 16 t² · #coordinates` is the characteristic and
`4 ≠ 0`, some point with coordinates in the prime field makes every trace `-1 + 4 f(hu) f(h⁻¹u)`
differ from every `1 + z + z⁻¹` with `z^{4t²} = 1`. -/
theorem sec5_3_exclude_traces {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι] {p t : ℕ}
    [CharP K p] (ht : 0 < t) (hp : 16 * t ^ 2 * Fintype.card ι < p) (hfour : (4 : K) ≠ 0)
    (F G : ι → MvPolynomial (Fin n) K)
    (hf : ∀ i c, F i ≠ MvPolynomial.C c) (hg : ∀ i, G i ≠ 0)
    (df : ∀ i j, MvPolynomial.degreeOf j (F i) ≤ 2)
    (dg : ∀ i j, MvPolynomial.degreeOf j (G i) ≤ 2) :
    ∃ x : Fin n → K, (∀ j, ∃ a : ZMod p, ZMod.castHom (dvd_refl p) K a = x j) ∧
      ∀ i (z : K), z ^ (4 * t ^ 2) = 1 →
        4 * (MvPolynomial.eval x (F i) * MvPolynomial.eval x (G i)) - 1 ≠ 1 + z + z⁻¹ :=
  sec5_3_exclude_traces_proof ht hp hfour F G hf hg df dg

/-- §5.4, the separating element `u₁`. Index the fibres by a finite set with a fixed-point-free
involution `c` (complex conjugation on the embeddings of `K`), each fibre carrying `d` marker
coordinates in a field of characteristic `t > d`, `2 ≠ 0`. There are exponent vectors `a` such that,
after taking the difference with the `c`-partner and then the cyclic difference, the `d` entries on
every fibre are pairwise distinct. -/
theorem sec5_4_paired_markers {K : Type*} [Field K] {d t : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
    [CharP K t] (c : ι → ι) (hinv : Function.Involutive c) (hfree : ∀ i, c i ≠ i)
    (ht : d < t) (htwo : (2 : K) ≠ 0) :
    ∃ a : ι → Fin d → K, ∀ i, Function.Injective (fun j =>
      (a i j - a (c i) j) - (a i (j + 1) - a (c i) (j + 1))) :=
  sec5_4_paired_markers_proof c hinv hfree ht htwo

/-- §5.4, the cyclic difference. On vectors indexed by `ℤ/d`, a vector `w` is a cyclic difference
`v_j - v_{j+1}` exactly when its entries sum to zero. -/
theorem sec5_4_cyclic_difference {K : Type*} [CommRing K] (d : ℕ) [NeZero d] (w : Fin d → K) :
    (∃ v : Fin d → K, ∀ j, v j - v (j + 1) = w j) ↔ ∑ j, w j = 0 :=
  sec5_4_cyclic_difference_proof d w

/-- §5.4, the kernel of the cyclic difference consists of the constant vectors. -/
theorem sec5_4_cyclic_kernel {K : Type*} [CommRing K] (d : ℕ) [NeZero d] (v : Fin d → K)
    (hv : ∀ j, v j - v (j + 1) = 0) : ∀ j, v j = v 0 :=
  sec5_4_cyclic_kernel_proof d v hv

/-- §5.4, the entries `j - (d - 1)/2` in `𝔽_t`, `0 ≤ j < d`, for an odd prime `t > d`: they are
pairwise distinct, they sum to zero, and their negatives are the same entries in reverse order. -/
theorem sec5_4_distinct_entries (t d : ℕ) [Fact t.Prime] (ht : t ≠ 2) (hdt : d < t) :
    Function.Injective (fun j : Fin d => ((j : ℕ) : ZMod t) - ((d : ZMod t) - 1) / 2) ∧
      ∑ j : Fin d, (((j : ℕ) : ZMod t) - ((d : ZMod t) - 1) / 2) = 0 ∧
      ∀ j : Fin d, -(((j : ℕ) : ZMod t) - ((d : ZMod t) - 1) / 2) =
        (((Fin.rev j : ℕ) : ZMod t) - ((d : ZMod t) - 1) / 2) :=
  sec5_4_distinct_entries_proof t d ht hdt

/-- §5.4, simple spectrum of `u₀ u₁`. In one coordinate the commutator `[c, h]` has eigenvalues
`1, z, z⁻¹`, so `u₀ = [c, h]^{2t}` has eigenvalues `1, z^{2t}, z^{-2t}`. If `z ≠ 0`,
`z^{4t²} ≠ 1` (the trace exclusion of §5.3) and the multipliers `b_1, …, b_d` of `u₁` on the `d`
blocks are pairwise distinct `t`-th roots of unity, the `3d` eigenvalues of `u₀ u₁` on the induced
space are pairwise distinct. -/
theorem sec5_4_simple_spectrum {K : Type*} [Field K] {t d : ℕ}
    (z : K) (hz : z ≠ 0) (hex : z ^ (4 * t ^ 2) ≠ 1)
    (b : Fin d → K) (hb : Function.Injective b) (ht : ∀ j, b j ^ t = 1) :
    Function.Injective (fun a : Fin 3 × Fin d =>
      (if a.1 = 0 then 1 else if a.1 = 1 then z ^ (2 * t) else (z ^ (2 * t))⁻¹) * b a.2) :=
  sec5_4_simple_spectrum_proof z hz hex b hb ht

/-! ## §6 Two lifting steps on a single Dwork fibre -/

/-- §6.1, the auxiliary prime `l'`. For a prime `q ≠ 2, 7` there are arbitrarily large primes
`l' ≡ 3 mod 4` such that `-l'` is a nonsquare modulo both `7` and `q` (Dirichlet's theorem with the
Chinese remainder theorem). -/
theorem sec6_1_auxiliary_prime (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq7 : q ≠ 7) (M : ℕ) :
    ∃ l : ℕ, l.Prime ∧ M < l ∧ l % 4 = 3 ∧ ¬ IsSquare (-(l : ZMod 7)) ∧
      ¬ IsSquare (-(l : ZMod q)) :=
  sec6_1_auxiliary_prime_proof q hq2 hq7 M

/-- §6.1, the Hasse invariant of `y² = x³ - x` at a prime `q ≡ 1 mod 4`: the coefficient of
`x^{q-1}` in `(x³ - x)^{(q-1)/2}` is nonzero modulo `q`, so the reduction is ordinary. -/
theorem sec6_1_hasse_invariant (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1) :
    ((Polynomial.X ^ 3 - Polynomial.X : Polynomial (ZMod q)) ^ ((q - 1) / 2)).coeff (q - 1) ≠ 0 :=
  sec6_1_hasse_invariant_proof q hq

/-- §6.1, the trace of Frobenius of `y² = x³ - x` at a prime `l ≡ 3 mod 4` is zero: pairing `x`
with `-x`, the sum `∑_x χ(x³ - x)` of the quadratic character vanishes. -/
theorem sec6_1_trace_zero (l : ℕ) [Fact l.Prime] (hl : l % 4 = 3) :
    ∑ x : ZMod l, quadraticChar (ZMod l) (x ^ 3 - x) = 0 :=
  sec6_1_trace_zero_proof l hl

/-- §6.2, the paired jumps. On `n` lines, if the jumps `x_ℓ` and `y_ℓ` at the two embeddings each
add up to the determinant jump `n(n-1)/2` and `x_ℓ + y_ℓ = C` for every line, then `C = n - 1` and
`y_ℓ = n - 1 - x_ℓ`. -/
theorem sec6_2_pair_sum (n : ℕ) (hn : 0 < n) (x y : Fin n → ℤ) (C : ℤ)
    (hx : ∑ l, x l = (n : ℤ) * (n - 1) / 2) (hy : ∑ l, y l = (n : ℤ) * (n - 1) / 2)
    (hC : ∀ l, x l + y l = C) :
    C = n - 1 ∧ ∀ l, y l = n - 1 - x l :=
  sec6_2_pair_sum_proof n hn x y C hx hy hC

/-- §6.3, the degree survives adjoining `ζ_p`. If `[E₁ : T] = d` and `[E₂ : T]` divides a number
coprime to `d`, then `[E₁E₂ : T] = d · [E₂ : T]`, that is `[E₁E₂ : E₂] = d`. -/
theorem sec6_3_degree_survives {T Ω : Type*} [Field T] [Field Ω] [Algebra T Ω]
    (E₁ E₂ : IntermediateField T Ω) [FiniteDimensional T E₁] [FiniteDimensional T E₂]
    (d e : ℕ) (hE₁ : Module.finrank T E₁ = d) (hE₂ : Module.finrank T E₂ ∣ e)
    (hcop : Nat.Coprime e d) :
    Module.finrank T ↥(E₁ ⊔ E₂) = d * Module.finrank T E₂ :=
  sec6_3_degree_survives_proof E₁ E₂ d e hE₁ hE₂ hcop

/-! ## §8 Good polynomials and strong base change -/

/-- §8.2. The fixed field of a Sylow `2`-subgroup of the Galois group of a finite Galois extension
has odd degree. -/
theorem sec8_2_sylow_odd_degree {K J : Type*} [Field K] [Field J] [Algebra K J]
    [FiniteDimensional K J] [IsGalois K J] (P : Sylow 2 (J ≃ₐ[K] J)) :
    Odd (Module.finrank K (IntermediateField.fixedField (P : Subgroup (J ≃ₐ[K] J)))) :=
  sec8_2_sylow_odd_degree_proof P

/-- §8.3, nesting. Two strings whose starting exponents differ by an integer and whose centers lie
in `(-1/2, 1/2)` are nested. -/
theorem sec8_3_nested {ι : Type*} (s s' : ι × ℝ × ℕ) (hs : |stringCenter s| < 1 / 2)
    (hs' : |stringCenter s'| < 1 / 2) (hint : ∃ z : ℤ, s'.2.1 - s.2.1 = z) :
    (s.2.1 ≤ s'.2.1 ∧ s'.2.1 + s'.2.2 ≤ s.2.1 + s.2.2) ∨
      (s'.2.1 ≤ s.2.1 ∧ s.2.1 + s.2.2 ≤ s'.2.1 + s'.2.2) :=
  sec8_3_nested_proof s s' hs hs' hint

/-- §8.3, uniqueness of the strings. Two finite multisets of strings with centers in `(-1/2, 1/2)`
and the same multiset of points (bounded type and real exponent) are equal. -/
theorem sec8_3_string_uniqueness {ι : Type*} (S S' : Multiset (ι × ℝ × ℕ))
    (hS : ∀ s ∈ S, |stringCenter s| < 1 / 2) (hS' : ∀ s ∈ S', |stringCenter s| < 1 / 2)
    (hpts : S.bind stringPoints = S'.bind stringPoints) : S = S' :=
  sec8_3_string_uniqueness_proof S S' hS hS' hpts

/-! ## §7.2 Recovering each label -/

/-- §7.2, cancellation in `ℤ[X, X⁻¹]`. If `(∑_{h∈B} X^h) Q = (∑_{h∈A} X^h) Q` for the nonzero
`Q = ∑_{s∈S} X^s`, then the multisets `A` and `B` are equal. -/
theorem sec7_2_cancel (A B : Multiset ℤ) (S : Finset ℤ) (hS : S.Nonempty)
    (h : (B.map (LaurentPolynomial.T : ℤ → LaurentPolynomial ℤ)).sum *
          ∑ s ∈ S, (LaurentPolynomial.T s : LaurentPolynomial ℤ) =
        (A.map (LaurentPolynomial.T : ℤ → LaurentPolynomial ℤ)).sum *
          ∑ s ∈ S, (LaurentPolynomial.T s : LaurentPolynomial ℤ)) :
    B = A :=
  sec7_2_cancel_proof A B S hS h

/-- §7.2, recovering each label. If a multiset `B` of labels satisfies
`(∑_{h∈B} X^h)(∑_{s∈S_v} X^s) = 1 + X + ⋯ + X^{n-1}`, then `B` is the set of centered labels,
with every multiplicity. -/
theorem sec7_2_label_recovery (k m d : ℕ) (hk : k = 2 ∨ k = 3) (hm : 0 < m) (hd : 0 < d)
    (hmd : 2 * m ∣ d) (B : Multiset ℤ)
    (hB : (B.map (LaurentPolynomial.T : ℤ → LaurentPolynomial ℤ)).sum *
          ∑ s ∈ shiftSet k m d, (LaurentPolynomial.T s : LaurentPolynomial ℤ) =
        ∑ i ∈ Finset.range (k * d), (LaurentPolynomial.T (i : ℤ) : LaurentPolynomial ℤ)) :
    B = (centeredLabels k m).val :=
  sec7_2_label_recovery_proof k m d hk hm hd hmd B hB

end RankThree
