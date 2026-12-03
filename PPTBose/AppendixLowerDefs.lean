import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.UniformSpace.UniformConvergence
import PPTBose.States

/-!
# Definitions for Appendix B (lower bound)

The objects in which Lemmas 13 to 16 of the paper are stated: real polynomials in the real and
imaginary coordinates of two complex vectors, the two witnesses of Appendix B 2, the affine
chart, the set `K`, the cone `𝒞` of sums of squares of biaffine polynomials, trigonometric
polynomials, and the filters and caps of Appendix B 3.

## Encoding of polynomials

Real polynomials in the real and imaginary coordinates of `u ∈ ℂ^{n₁}` and `v ∈ ℂ^{n₂}` are
elements of `RPoly n₁ n₂ = MvPolynomial (RVar n₁ n₂) ℝ`. The variables are
`Sum.inl (Sum.inl i)` for `Re u_i`, `Sum.inl (Sum.inr i)` for `Im u_i`,
`Sum.inr (Sum.inl j)` for `Re v_j` and `Sum.inr (Sum.inr j)` for `Im v_j`, and
`realCoords u v` is the corresponding point of evaluation. A finite vector of polynomials is a
family `Q : Fin N → RPoly n₁ n₂`, and `‖Q(u,v)‖²` is the sum of the squares of its entries.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

/-! ## Real polynomials in the coordinates of two complex vectors -/

/-- The variables: real and imaginary parts of the entries of `u ∈ ℂ^{n₁}` and `v ∈ ℂ^{n₂}`. -/
abbrev RVar (n₁ n₂ : ℕ) := (Fin n₁ ⊕ Fin n₁) ⊕ (Fin n₂ ⊕ Fin n₂)

/-- Real polynomials in the real and imaginary coordinates of `u ∈ ℂ^{n₁}` and `v ∈ ℂ^{n₂}`. -/
abbrev RPoly (n₁ n₂ : ℕ) := MvPolynomial (RVar n₁ n₂) ℝ

variable {n₁ n₂ : ℕ}

/-- The real coordinates of the pair `(u, v)`. -/
def realCoords (u : Fin n₁ → ℂ) (v : Fin n₂ → ℂ) : RVar n₁ n₂ → ℝ :=
  Sum.elim (Sum.elim (fun i => (u i).re) (fun i => (u i).im))
    (Sum.elim (fun j => (v j).re) (fun j => (v j).im))

/-- `q` is homogeneous of degree `a` in the coordinates of `u` and of degree `b` in the
coordinates of `v`. -/
def IsBihomogeneous (q : RPoly n₁ n₂) (a b : ℕ) : Prop :=
  ∀ s ∈ q.support, (∑ x : Fin n₁ ⊕ Fin n₁, s (Sum.inl x)) = a ∧
    (∑ y : Fin n₂ ⊕ Fin n₂, s (Sum.inr y)) = b

/-- `q` is biaffine: of degree at most `1` in the coordinates of `u` and of degree at most `1`
in the coordinates of `v`. -/
def IsBiaffine (q : RPoly n₁ n₂) : Prop :=
  ∀ s ∈ q.support, (∑ x : Fin n₁ ⊕ Fin n₁, s (Sum.inl x)) ≤ 1 ∧
    (∑ y : Fin n₂ ⊕ Fin n₂, s (Sum.inr y)) ≤ 1

/-! ## The two witnesses of Appendix B 2 -/

/-- The Choi witness `W₃ = 2 ∑_j (|jj⟩⟨jj| + |j,j+1⟩⟨j,j+1|) - |Ω⟩⟨Ω|` on `ℂ³ ⊗ ℂ³`, with
`|Ω⟩ = ∑_j |jj⟩` and indices modulo `3` (here `j ∈ {0, 1, 2}`). -/
def choiW : Op₁ 3 3 :=
  Matrix.of fun p q =>
    (if p = q ∧ (p.2 = p.1 ∨ p.2 = p.1 + 1) then (2 : ℂ) else 0) -
      (if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℂ) else 0)

/-- The coefficient matrices of the Ha–Kye form: `M(v) = ∑_{j,j'} conj(v_j) v_{j'} A_{j j'}`,
that is, `A₀₀`, `A₁₁`, `A₀₁`, `A₁₀` are the coefficients of `α = |v₁|²`, `β = |v₂|²`,
`conj γ = conj(v₁) v₂` and `γ = v₁ conj(v₂)` in the matrix `M(v)` of the paper. -/
def haKyeA : Fin 2 → Fin 2 → Matrix (Fin 4) (Fin 4) ℂ
  | 0, 0 => !![4, -2, 0, 0; -2, 2, 0, 0; 0, 0, 0, 0; 0, 0, 0, 4]
  | 1, 1 => !![3, 0, 0, 0; 0, 0, 0, 0; 0, 0, 2, -1; 0, 0, -1, 2]
  | 0, 1 => !![-2, 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, -2; 0, 0, 0, 0]
  | 1, 0 => !![-2, 0, 0, 0; 2, 0, 0, 0; 0, 1, 0, 0; 0, 0, -2, 0]

/-- The Ha–Kye witness `W_{4,2}` on `ℂ⁴ ⊗ ℂ²`, defined by
`p_{W_{4,2}}(u,v) = u† M(v) u` (see `pW_haKyeW`). -/
def haKyeW : Op₁ 4 2 := Matrix.of fun p q => haKyeA p.2 q.2 p.1 q.1

/-- The Hermitian tridiagonal matrix `M(v)` of the paper, with `α = |v₁|²`, `β = |v₂|²` and
`γ = v₁ conj(v₂)` (so that `4 Re γ = 2γ + 2 conj γ`). -/
def haKyeM (v : Fin 2 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let α : ℂ := v 0 * star (v 0)
  let β : ℂ := v 1 * star (v 1)
  let γ : ℂ := v 0 * star (v 1)
  !![4 * α + 3 * β - (2 * γ + 2 * star γ), 2 * star γ - 2 * α, 0, 0;
     2 * γ - 2 * α, 2 * α, star γ, 0;
     0, γ, 2 * β, -β - 2 * star γ;
     0, 0, -β - 2 * γ, 4 * α + 2 * β]

/-- The operator `haKyeW` represents the Ha–Kye form of the paper:
`⟨u ⊗ v| W_{4,2} |u ⊗ v⟩ = u† M(v) u`. -/
theorem haKyeW_form (u : Fin 4 → ℂ) (v : Fin 2 → ℂ) :
    star (tprod u v) ⬝ᵥ (haKyeW *ᵥ tprod u v) = star u ⬝ᵥ (haKyeM v *ᵥ u) := by
  simp only [haKyeW, haKyeM, dotProduct, mulVec, Fintype.sum_prod_type,
    Fin.sum_univ_four, Fin.sum_univ_two, of_apply, Pi.star_apply, haKyeA, tprod_apply]
  simp [Matrix.cons_val']
  ring

theorem pW_haKyeW (u : Fin 4 → ℂ) (v : Fin 2 → ℂ) :
    pW haKyeW u v = (star u ⬝ᵥ (haKyeM v *ᵥ u)).re := by
  unfold pW
  rw [haKyeW_form]

section normalize

open scoped Matrix.Norms.L2Operator

/-- `W / ‖W‖_∞`, where `‖·‖_∞` is the operator norm. -/
def opNormalize {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) : Matrix n n ℂ :=
  ((‖W‖⁻¹ : ℝ) : ℂ) • W

end normalize

/-- The affine restriction `f(ξ,ζ) = p_W((1,ξ),(1,ζ))` of the form of `W`, in the chart where
the first coordinate of both vectors equals `1`. -/
def chartForm (W : Op₁ (n₁ + 1) (n₂ + 1)) (x : (Fin n₁ → ℂ) × (Fin n₂ → ℂ)) : ℝ :=
  pW W (Fin.cons 1 x.1) (Fin.cons 1 x.2)

/-- The set `K = {(ξ,ζ) : ‖ξ‖ ≤ 1, ‖ζ‖ ≤ 1}`. -/
def ballK (n₁ n₂ : ℕ) : Set ((Fin n₁ → ℂ) × (Fin n₂ → ℂ)) :=
  {x | ∑ i, Complex.normSq (x.1 i) ≤ 1 ∧ ∑ j, Complex.normSq (x.2 j) ≤ 1}

/-- The cone `𝒞` of functions that agree on `K` with `‖P(ξ,ζ)‖²` for a finite vector `P` of
biaffine polynomials. -/
def biaffineCone (n₁ n₂ : ℕ) : Set ((Fin n₁ → ℂ) × (Fin n₂ → ℂ) → ℝ) :=
  {g | ∃ (N : ℕ) (Pv : Fin N → RPoly n₁ n₂), (∀ j, IsBiaffine (Pv j)) ∧
    ∀ x ∈ ballK n₁ n₂, g x = ∑ j, MvPolynomial.eval (realCoords x.1 x.2) (Pv j) ^ 2}

/-! ## Trigonometric polynomials (Lemma 15) -/

/-- A trigonometric polynomial of degree at most `n` with coefficients `A k`, `B k` in a real
vector space: `t ↦ ∑_{k=0}^{n} (cos(kt) A_k + sin(kt) B_k)`. -/
def trigPoly {E : Type*} [AddCommGroup E] [Module ℝ E] (n : ℕ) (A B : ℕ → E) (t : ℝ) : E :=
  ∑ k ∈ Finset.range (n + 1), (Real.cos (k * t) • A k + Real.sin (k * t) • B k)

/-- The assertion of Lemma 15 for trigonometric polynomials with values in `ℝ^N`, for all
`N`. Lemma 16 is proved from this assertion. -/
def TrigBernsteinStatement : Prop :=
  ∀ (N n : ℕ), 1 ≤ n → ∀ M ϱ : ℝ, 0 < M → 0 < ϱ → ϱ ≤ 1 / (n : ℝ) →
    ∀ A B : ℕ → EuclideanSpace ℝ (Fin N),
      (∀ t, trigPoly n A B (t + Real.pi) = (-1 : ℝ) ^ n • trigPoly n A B t) →
      (∀ t, ‖trigPoly n A B t‖ ≤ M * (ϱ + |Real.sin t|)) →
      ∀ t : ℝ, ‖trigPoly n A B t - trigPoly n A B 0 -
        Real.sin t • deriv (trigPoly n A B) 0‖ ≤ 16 * (n : ℝ) * M * t ^ 2

/-! ## Filters and caps (Lemma 16) -/

/-- The Euclidean norm of a complex vector. -/
def vecNorm {n : ℕ} (u : Fin n → ℂ) : ℝ := Real.sqrt (∑ i, Complex.normSq (u i))

/-- The Euclidean norm of a real vector. -/
def euclNorm {N : ℕ} (w : Fin N → ℝ) : ℝ := Real.sqrt (∑ j, w j ^ 2)

/-- `F_r u` for the filter `F_r = diag(r, 1, …, 1)`. -/
def filterVec {n : ℕ} (r : ℝ) (u : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  Fin.cons ((r : ℂ) * u 0) fun i => u i.succ

/-- The unit vector `u_ξ = (√(1 - r²‖ξ‖²), rξ)`. -/
def capVec {n : ℕ} (r : ℝ) (ξ : Fin n → ℂ) : Fin (n + 1) → ℂ :=
  Fin.cons ((Real.sqrt (1 - r ^ 2 * ∑ i, Complex.normSq (ξ i)) : ℝ) : ℂ) fun i => (r : ℂ) * ξ i

/-- The conclusion of Lemma 16 with the constant `C`. -/
def ApproxConst (n₁ n₂ : ℕ) (C : ℝ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
    ∀ (N : ℕ) (Q : Fin N → RPoly (n₁ + 1) (n₂ + 1)), (∀ j, IsBihomogeneous (Q j) a b) →
    (∀ (u : Fin (n₁ + 1) → ℂ) (v : Fin (n₂ + 1) → ℂ), IsUnitVec u → IsUnitVec v →
      euclNorm (fun j => MvPolynomial.eval (realCoords u v) (Q j)) ≤
        vecNorm (filterVec (η / a) u) * vecNorm (filterVec (η / b) v) +
          Real.sqrt 2 * (η / a) * (η / b)) →
    ∃ Paff : Fin N → RPoly n₁ n₂, (∀ j, IsBiaffine (Paff j)) ∧
      ∀ x ∈ ballK n₁ n₂,
        euclNorm (fun j =>
          MvPolynomial.eval (realCoords (capVec (η / a) x.1) (capVec (η / b) x.2)) (Q j) /
              ((η / a) * (η / b)) -
            MvPolynomial.eval (realCoords x.1 x.2) (Paff j)) ≤ C * η

end PPTBose
