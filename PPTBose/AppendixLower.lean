import PPTBose.AppendixLowerDefs
import PPTBose.BiaffineApprox
import PPTBose.BiaffineClosed
import PPTBose.BiaffineDist
import PPTBose.DualityPoly
import PPTBose.TrigBernstein

/-!
# Statements of Appendix B (lower bound)

Lemma 13 (`lem:duality`), Lemma 14 (`lem:biaffine-dist`), Lemma 15 (`lem:trig-bernstein`) and
Lemma 16 (`lem:biaffine-approx`). The definitions are in `PPTBose.AppendixLowerDefs`.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

variable {n₁ n₂ : ℕ}

/-! ## Lemma 13 (`lem:duality`): dual sum-of-squares certificates -/

/-- **Lemma 13** (`lem:duality`). Let `V` be Hermitian and let `μ` be a lower bound on
`Tr(Vρ)` over `ρ ∈ D^all_{a,b}`. For every `δ > 0` there is a finite vector `Q` of real
polynomials, homogeneous of degree `a` in `u` and of degree `b` in `v`, with
`p_V(u,v) - μ + δ = ‖Q(u,v)‖²` for all unit vectors `u`, `v`.

The paper takes `μ = min_ρ Tr(Vρ)`. The statement for all lower bounds is equivalent, since
on unit vectors a nonnegative constant is a sum of squares of polynomials homogeneous of
degrees `(a,b)`. Proved in `PPTBose.Duality` (operator side, by the Hahn–Banach theorem
instead of Slater's condition) and `PPTBose.DualityPoly` (polynomial side). -/
theorem lem_duality {dA dB a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (V : Op₁ dA dB)
    (hV : V.IsHermitian) (μ : ℝ) (hμ : ∀ ρ ∈ Dall dA dB a b, μ ≤ ((V * ρ).trace).re)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (Q : Fin N → RPoly dA dB), (∀ j, IsBihomogeneous (Q j) a b) ∧
      ∀ (u : Fin dA → ℂ) (v : Fin dB → ℂ), IsUnitVec u → IsUnitVec v →
        pW V u v - μ + δ = ∑ j, MvPolynomial.eval (realCoords u v) (Q j) ^ 2 :=
  duality_sos ha hb V hV μ hμ δ hδ

/-! ## Lemma 14 (`lem:biaffine-dist`) -/

/-- **Lemma 14** (`lem:biaffine-dist`), first claim: the cone `𝒞` is closed in the uniform
norm on `K`. Proved in `PPTBose.BiaffineClosed`. -/
theorem lem_biaffine_cone_closed (n₁ n₂ : ℕ) (g : ℕ → (Fin n₁ → ℂ) × (Fin n₂ → ℂ) → ℝ)
    (g' : (Fin n₁ → ℂ) × (Fin n₂ → ℂ) → ℝ) (hg : ∀ n, g n ∈ biaffineCone n₁ n₂)
    (hlim : TendstoUniformlyOn g g' Filter.atTop (ballK n₁ n₂)) :
    g' ∈ biaffineCone n₁ n₂ :=
  biaffine_cone_closed n₁ n₂ g g' hg hlim

/-- **Lemma 14** (`lem:biaffine-dist`), Eq. (positive-dist) for the normalized Choi witness:
the affine restriction `f` has uniform distance at least `d₀ > 0` on `K` from the cone `𝒞`.
The chart sets the first coordinates to `1`; the paper sets the third coordinates to `1` and
then reorders the bases, and `W₃` is invariant under the simultaneous cyclic shift of both
bases (`pW_choiW_snoc`). Proved in `PPTBose.BiaffineDist` from the closedness of `𝒞` and from
Fawzi's result that the affine restriction is not a sum of squares, which is the hypothesis
`Fawzi_ChoiNotSOS`. -/
theorem lem_biaffine_dist_choi (hF : Fawzi_ChoiNotSOS) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ g ∈ biaffineCone 2 2, ∃ x ∈ ballK 2 2,
      d₀ ≤ |chartForm (opNormalize choiW) x - g x| :=
  biaffine_dist_choi hF

/-- **Lemma 14** (`lem:biaffine-dist`), Eq. (positive-dist) for the normalized Ha–Kye witness
in the chart `u₁ = v₁ = 1`. Proved in `PPTBose.BiaffineDist` from the closedness of `𝒞` and
from Fawzi's result that the affine restriction is not a sum of squares, which is the
hypothesis `Fawzi_HaKyeNotSOS`. -/
theorem lem_biaffine_dist_haKye (hF : Fawzi_HaKyeNotSOS) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ g ∈ biaffineCone 3 1, ∃ x ∈ ballK 3 1,
      d₀ ≤ |chartForm (opNormalize haKyeW) x - g x| :=
  biaffine_dist_haKye hF

/-! ## Lemma 15 (`lem:trig-bernstein`) -/

/-- **Lemma 15** (`lem:trig-bernstein`). Let `n ≥ 1`, `M > 0` and `0 < ϱ ≤ 1/n`, and let `G`
be a trigonometric polynomial of degree at most `n` with values in a real Euclidean space
such that `G(t + π) = (-1)^n G(t)` and `‖G(t)‖ ≤ M(ϱ + |sin t|)` for all `t`. Then
`‖G(t) - G(0) - G'(0) sin t‖ ≤ 16 n M t²` for all `t`. Proved in `PPTBose.TrigBernstein`. -/
theorem lem_trig_bernstein {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) (hn : 1 ≤ n) (M ϱ : ℝ) (hM : 0 < M) (hϱ : 0 < ϱ)
    (hϱn : ϱ ≤ 1 / (n : ℝ)) (A B : ℕ → E)
    (hpar : ∀ t, trigPoly n A B (t + Real.pi) = (-1 : ℝ) ^ n • trigPoly n A B t)
    (hbound : ∀ t, ‖trigPoly n A B t‖ ≤ M * (ϱ + |Real.sin t|)) (t : ℝ) :
    ‖trigPoly n A B t - trigPoly n A B 0 - Real.sin t • deriv (trigPoly n A B) 0‖ ≤
      16 * (n : ℝ) * M * t ^ 2 :=
  trig_bernstein n hn M ϱ hM hϱ hϱn A B hpar hbound t

/-! ## Lemma 16 (`lem:biaffine-approx`) -/

/-- **Lemma 16** (`lem:biaffine-approx`). Let `d_A = n₁ + 1`, `d_B = n₂ + 1`, `0 < η ≤ 1/2`,
`r = η/a` and `s = η/b`. Let `Q` be a finite vector of real polynomials, homogeneous of degree
`a` in `u` and of degree `b` in `v`, with `‖Q(u,v)‖ ≤ ‖F_r u‖ ‖F_s v‖ + √2 r s` for all unit
vectors `u`, `v`, and put `Φ(ξ,ζ) = Q(u_ξ, v_ζ)/(rs)` on `K`. Then there is a vector `Π` of
biaffine polynomials with `‖Φ - Π‖_{∞,K} ≤ C_app η`, where `C_app` depends only on
`(d_A, d_B)`. Proved in `PPTBose.BiaffineApprox` from Lemma 15. -/
theorem lem_biaffine_approx (n₁ n₂ : ℕ) :
    ∃ C : ℝ, ApproxConst n₁ n₂ C :=
  biaffine_approx_of_bernstein
    (fun _ n hn M ϱ hM hϱ hϱn A B hpar hbound t =>
      lem_trig_bernstein n hn M ϱ hM hϱ hϱn A B hpar hbound t) n₁ n₂

end PPTBose
