import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import PPTBose.Multipartite

/-!
# Definitions for Appendix A (upper bounds)

The objects in which the two-party versions of Lemma 9 and Proposition 12, Lemma 10 and
Lemma 11 are stated.

## Polynomials in the entries of `u`, `v` and their conjugates (two parties)

For `A = ℂ^{d_A}` and `B = ℂ^{d_B}`, polynomials in the entries of `u ∈ A`, `v ∈ B` and their
complex conjugates are elements of `BPoly dA dB = MvPolynomial (BVar dA dB) ℂ`. The variables
are `Sum.inl (Sum.inl i)` for `u_i`, `Sum.inl (Sum.inr i)` for `ū_i`, `Sum.inr (Sum.inl j)` for
`v_j` and `Sum.inr (Sum.inr j)` for `v̄_j` (`polU`, `polUbar`, `polV`, `polVbar`).

* `degA f`, `degB f`: the combined degree of `f` in the entries of `u` and `ū`, respectively
  of `v` and `v̄` (the paper's `deg_i`);
* `conjB f`: complex conjugation, so that `conjB q * q` is `|q|²`;
* `normSqA`, `normSqB`: the polynomials `‖u‖²` and `‖v‖²`;
* `formPolyB M`: the polynomial `⟨u ⊗ v| M |u ⊗ v⟩`;
* `monU I`, `monUbar J`, `monV I'`, `monVbar J'`: the monomials `u_I`, `ū_J`, `v_{I'}`,
  `v̄_{J'}` for lists of basis labels;
* `IsMomentFunctionalTwo X L`: `L` takes the values of the moment functional `L_X` of the paper
  on monomials.

## Polynomials for `m` parties

`UPoly d = MvPolynomial (UVar d) ℂ` with the variables `⟨i, Sum.inl c⟩` for `u_{i,c}` and
`⟨i, Sum.inr c⟩` for its conjugate; `partyDegree`, `conjPoly`, `normSqPoly`, `formPoly`, `uMon`,
`ubarMon` and `IsMomentFunctional` are the `m`-party versions of the objects above.

## Kernels on the sphere

`sphereProb D` is the uniform probability measure on the unit sphere of `ℝ^D`, and
`kernelMass`, `kernelFourthMoment` are the two integrals of Lemma 10.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

/-! ## Polynomials in `u`, `ū`, `v`, `v̄` -/

/-- The variables `u_i`, `ū_i`, `v_j`, `v̄_j`. -/
abbrev BVar (dA dB : ℕ) := (Fin dA ⊕ Fin dA) ⊕ (Fin dB ⊕ Fin dB)

/-- Polynomials in the entries of `u ∈ ℂ^{d_A}`, `v ∈ ℂ^{d_B}` and their conjugates. -/
abbrev BPoly (dA dB : ℕ) := MvPolynomial (BVar dA dB) ℂ

section poly

variable {dA dB : ℕ}

/-- The entry `u_i` as a polynomial. -/
def polU (i : Fin dA) : BPoly dA dB := MvPolynomial.X (Sum.inl (Sum.inl i))

/-- The conjugate entry `ū_i` as a polynomial. -/
def polUbar (i : Fin dA) : BPoly dA dB := MvPolynomial.X (Sum.inl (Sum.inr i))

/-- The entry `v_j` as a polynomial. -/
def polV (j : Fin dB) : BPoly dA dB := MvPolynomial.X (Sum.inr (Sum.inl j))

/-- The conjugate entry `v̄_j` as a polynomial. -/
def polVbar (j : Fin dB) : BPoly dA dB := MvPolynomial.X (Sum.inr (Sum.inr j))

/-- The combined degree of `f` in the entries of `u` and their conjugates. -/
def degA (f : BPoly dA dB) : ℕ :=
  f.support.sup fun s => ∑ x : Fin dA ⊕ Fin dA, s (Sum.inl x)

/-- The combined degree of `f` in the entries of `v` and their conjugates. -/
def degB (f : BPoly dA dB) : ℕ :=
  f.support.sup fun s => ∑ y : Fin dB ⊕ Fin dB, s (Sum.inr y)

/-- Complex conjugation of a polynomial: the coefficients are conjugated, and every entry of
`u` and of `v` is exchanged with its conjugate. -/
def conjB (f : BPoly dA dB) : BPoly dA dB :=
  MvPolynomial.rename (Sum.map Sum.swap Sum.swap) (MvPolynomial.map (starRingEnd ℂ) f)

/-- The polynomial `‖u‖² = ∑_i u_i ū_i`. -/
def normSqA : BPoly dA dB := ∑ i, polU i * polUbar i

/-- The polynomial `‖v‖² = ∑_j v_j v̄_j`. -/
def normSqB : BPoly dA dB := ∑ j, polV j * polVbar j

/-- The polynomial `⟨u ⊗ v| M |u ⊗ v⟩ = ∑_{p,q} M_{pq} ū_{p₁} v̄_{p₂} u_{q₁} v_{q₂}`. -/
def formPolyB (M : Op₁ dA dB) : BPoly dA dB :=
  ∑ p, ∑ q, MvPolynomial.C (M p q) * (polUbar p.1 * polVbar p.2 * (polU q.1 * polV q.2))

/-- The monomial `u_I` for a list `I` of basis labels of `A`. -/
def monU {ι : Type*} [Fintype ι] (I : ι → Fin dA) : BPoly dA dB := ∏ k, polU (I k)

/-- The monomial `ū_J` for a list `J` of basis labels of `A`. -/
def monUbar {ι : Type*} [Fintype ι] (J : ι → Fin dA) : BPoly dA dB := ∏ k, polUbar (J k)

/-- The monomial `v_I` for a list `I` of basis labels of `B`. -/
def monV {ι : Type*} [Fintype ι] (I : ι → Fin dB) : BPoly dA dB := ∏ k, polV (I k)

/-- The monomial `v̄_J` for a list `J` of basis labels of `B`. -/
def monVbar {ι : Type*} [Fintype ι] (J : ι → Fin dB) : BPoly dA dB := ∏ k, polVbar (J k)

/-- `L` is the moment functional `L_X` of the paper on monomials, for two parties: on
`u_I v_{I'} ū_J v̄_{J'}` it takes the value `⟨I, I'| X_{r,s} |J, J'⟩` if `I`, `J` are lists of
`r ≤ a` labels and `I'`, `J'` are lists of `s ≤ b` labels, where `X_{r,s}` is the reduced
operator of `X` on `r` copies of `A` and `s` copies of `B`; and it takes the value `0` if the
lengths of `I` and `J`, or of `I'` and `J'`, differ. -/
def IsMomentFunctionalTwo {a b : ℕ} (X : Op dA dB a b) (L : BPoly dA dB →ₗ[ℂ] ℂ) : Prop :=
  (∀ (r s : ℕ) (hr : r ≤ a) (hs : s ≤ b) (I J : Fin r → Fin dA) (I' J' : Fin s → Fin dB),
      L (monU I * monV I' * (monUbar J * monVbar J')) =
        (ptrace (Fin.castLEEmb hr) (Fin.castLEEmb hs) X) (I, I') (J, J')) ∧
  (∀ (r r₂ s s₂ : ℕ) (I : Fin r → Fin dA) (J : Fin r₂ → Fin dA) (I' : Fin s → Fin dB)
      (J' : Fin s₂ → Fin dB), (r ≠ r₂ ∨ s ≠ s₂) →
      L (monU I * monV I' * (monUbar J * monVbar J')) = 0)

end poly

/-! ## Polynomials for `m` parties (Lemma 9) -/

section multi

variable {m : ℕ}

/-- The variables of Lemma 9: `⟨i, Sum.inl c⟩` is the entry `c` of `u_i`, and
`⟨i, Sum.inr c⟩` is its complex conjugate. -/
abbrev UVar (d : Fin m → ℕ) := (i : Fin m) × (Fin (d i) ⊕ Fin (d i))

/-- Polynomials in the entries of `u_1, …, u_m` and their conjugates. -/
abbrev UPoly (d : Fin m → ℕ) := MvPolynomial (UVar d) ℂ

variable {d k : Fin m → ℕ}

/-- The entry `u_{i,c}` as a polynomial. -/
def uX (i : Fin m) (c : Fin (d i)) : UPoly d := MvPolynomial.X ⟨i, Sum.inl c⟩

/-- The conjugate entry `ū_{i,c}` as a polynomial. -/
def ubarX (i : Fin m) (c : Fin (d i)) : UPoly d := MvPolynomial.X ⟨i, Sum.inr c⟩

/-- The monomial `u_I` for lists `I_i` of `r_i` basis labels of `A_i`. -/
def uMon {r : Fin m → ℕ} (I : ∀ i, Fin (r i) → Fin (d i)) : UPoly d :=
  ∏ i, ∏ c, uX i (I i c)

/-- The monomial `ū_J` for lists `J_i` of `r_i` basis labels of `A_i`. -/
def ubarMon {r : Fin m → ℕ} (J : ∀ i, Fin (r i) → Fin (d i)) : UPoly d :=
  ∏ i, ∏ c, ubarX i (J i c)

/-- `deg_i f`: the combined degree of `f` in the entries of `u_i` and their conjugates. -/
def partyDegree (i : Fin m) (f : UPoly d) : ℕ :=
  f.support.sup fun s => ∑ c : Fin (d i) ⊕ Fin (d i), s ⟨i, c⟩

/-- Complex conjugation of a polynomial: the coefficients are conjugated and every entry of
`u_i` is exchanged with its conjugate. -/
def conjPoly (f : UPoly d) : UPoly d :=
  MvPolynomial.rename (fun v : UVar d => (⟨v.1, v.2.swap⟩ : UVar d))
    (MvPolynomial.map (starRingEnd ℂ) f)

/-- The polynomial `‖u_i‖² = ∑_c u_{i,c} ū_{i,c}`. -/
def normSqPoly (i : Fin m) : UPoly d := ∑ c, uX i c * ubarX i c

/-- The polynomial `⟨u_1 ⊗ ⋯ ⊗ u_m| M |u_1 ⊗ ⋯ ⊗ u_m⟩`. -/
def formPoly (M : MOp₁ d) : UPoly d :=
  ∑ p, ∑ q, MvPolynomial.C (M p q) * ∏ i, (ubarX i (p i) * uX i (q i))

/-- `L` is the moment functional `L_X` of the paper on the monomials `u_I ū_J`: it takes the
value `⟨I| X_r |J⟩` if `I` and `J` have the same type `r ≤ k`, where `X_r` is the reduced
operator of `X` on `r_i` copies of each `A_i`, and the value `0` if `I` and `J` have different
types. -/
def IsMomentFunctional (X : MOpN d k) (L : UPoly d →ₗ[ℂ] ℂ) : Prop :=
  (∀ (r : Fin m → ℕ) (hr : ∀ i, r i ≤ k i) (I J : ∀ i, Fin (r i) → Fin (d i)),
      L (uMon I * ubarMon J) =
        (mptrace (ι' := fun i => Fin (r i)) (fun i => Fin.castLEEmb (hr i)) X) I J) ∧
  (∀ (r r' : Fin m → ℕ) (I : ∀ i, Fin (r i) → Fin (d i)) (J : ∀ i, Fin (r' i) → Fin (d i)),
      r ≠ r' → L (uMon I * ubarMon J) = 0)

end multi

/-! ## Real polynomials -/

/-- The polynomial `‖t‖² = ∑_i t_i²` in `N` real variables. -/
def sqNormPoly (N : ℕ) : MvPolynomial (Fin N) ℝ := ∑ i, MvPolynomial.X i ^ 2

/-! ## Kernels on the sphere (Lemma 10) -/

section kernels

open MeasureTheory

/-- The uniform probability measure on the unit sphere `S^{D-1}` of `ℝ^D`. -/
def sphereProb (D : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin D))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin D))).toSphere

/-- `∫ K(u,c) dc` for the kernel `K(u,c) = g(u·c)²`. -/
def kernelMass (D : ℕ) (g : Polynomial ℝ) (u : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∫ c, (g.eval (inner ℝ u (c : EuclideanSpace ℝ (Fin D)))) ^ 2 ∂sphereProb D

/-- `∫ K(u,c) ‖u - c‖⁴ dc` for the kernel `K(u,c) = g(u·c)²`. -/
def kernelFourthMoment (D : ℕ) (g : Polynomial ℝ) (u : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∫ c, (g.eval (inner ℝ u (c : EuclideanSpace ℝ (Fin D)))) ^ 2 *
    ‖u - (c : EuclideanSpace ℝ (Fin D))‖ ^ 4 ∂sphereProb D

end kernels

end PPTBose
