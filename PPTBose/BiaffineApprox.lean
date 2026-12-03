import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import PPTBose.AppendixLowerDefs

/-!
# Lemma 16 (`lem:biaffine-approx`): biaffine approximation on small caps

This file proves Lemma 16 of the paper from Lemma 15 (`lem:trig-bernstein`). Lemma 15 enters
only as the hypothesis `TrigBernsteinStatement` of the main theorem
`biaffine_approx_of_bernstein`.

## Statement

Let `d_A = n₁ + 1`, `d_B = n₂ + 1`, `a, b ≥ 1`, `0 < η ≤ 1/2`, `r = η/a` and `s = η/b`. Let `Q`
be a vector of `N` real polynomials in the real coordinates of `u ∈ ℂ^{d_A}` and
`v ∈ ℂ^{d_B}`, homogeneous of degree `a` in `u` and of degree `b` in `v`, such that
`‖Q(u,v)‖ ≤ ‖F_r u‖ ‖F_s v‖ + √2 r s` for all unit vectors `u`, `v`, where
`F_r = diag(r, 1, …, 1)`. Put `u_ξ = (√(1 - r²‖ξ‖²), rξ)`, `v_ζ = (√(1 - s²‖ζ‖²), sζ)` and
`Φ(ξ,ζ) = Q(u_ξ, v_ζ)/(rs)`. Then there is a vector `Π` of `N` biaffine polynomials with
`‖Φ(ξ,ζ) - Π(ξ,ζ)‖ ≤ C η` for all `‖ξ‖ ≤ 1` and `‖ζ‖ ≤ 1`, where the constant

`C = 128 √2 ((1 + Λ₁) + Λ₁ (1 + Λ₂))`, with `Λ_i = 1 + 2 √(2 n_i)`,

depends only on `(n₁, n₂)`.

## Proof

The proof is the one given in the paper. The auxiliary definitions and lemmas are in the
namespace `PPTBose.BiaffineApprox`.

* *Trigonometric polynomials.* `IsTrigPoly d G` says that `G = trigPoly d A B` for some
  coefficients `A`, `B`. This class is closed under sums, under multiplication by scalars and
  under an increase of `d`, and multiplication by `cos t` or `sin t` raises the degree by one
  (product-to-sum formulas). Therefore a polynomial that is homogeneous of degree `a` in a
  group of variables, evaluated at `cos t · P₀ + sin t · P₁` in these variables, is a
  trigonometric polynomial of degree at most `a` (`isTrigPoly_eval_trigCurve`). It is
  multiplied by `(-1)^a` under `t ↦ t + π` (`eval_trigCurve_add_pi`), and its derivative at
  `t = 0` is computed by the chain rule (`hasDerivAt_eval`, `hasDerivAt_eval_trigCurve`).
* *Step (a).* For a unit vector `ν` and a fixed second argument `w`, Lemma 15 is applied to
  `G(t) = Q(e₀ cos t + (0,ν) sin t, w)` (`bernstein_trigCurve`, `bernstein_step`). If
  `‖Q(u,w)‖ ≤ M (‖F_r u‖ + r)` for all unit vectors `u`, then `‖G(t)‖ ≤ 2M (r + |sin t|)` and
  hence `‖G(t) - G(0) - G'(0) sin t‖ ≤ 32 a M t²`, where `G'(0) = ∑_x ν_x ∂_x Q(e₀, w)` and
  `x` ranges over the real coordinates of `ν`.
* *Step (b).* For `ξ ≠ 0` with `‖ξ‖ ≤ 1`, the choice `ν = ξ/‖ξ‖` and
  `t = arcsin(r‖ξ‖) ≤ 2r` gives `e₀ cos t + (0,ν) sin t = u_ξ` and therefore
  `‖Q(u_ξ, w) - Q(e₀, w) - r ∑_x ξ_x ∂_x Q(e₀, w)‖ ≤ 128 a M r²` (`cap_affine_approx`).
* *Step (c).* The interpolation operator `(I Ψ)(ξ) = ∑_p λ_p(ξ) Ψ(b_p)` has the nodes `0` and
  the vectors of the real standard basis of `ℂ^n` (`nodePt`), with the weights `1 - ∑_x ξ_x`
  and `ξ_x` (`nodeWt`). It reproduces affine functions (`interp_affine`), and
  `∑_p |λ_p(ξ)| ≤ 1 + 2√(2n)` on the unit ball (`sum_abs_nodeWt_le`), so a function that is
  `ε`-close to an affine function is `(2 + 2√(2n)) ε`-close to its interpolant
  (`interp_error`). The second variable is treated by exchanging the two groups of variables
  (`swapPoly`, `interp_error_right`). The two estimates are combined through
  `Φ - I_A I_B Φ = (Φ - I_A Φ) + I_A (Φ - I_B Φ)` (`interp2_error`), and `I_A I_B Φ` is the
  vector of the biaffine polynomials `interpPoly`.
-/

noncomputable section

namespace PPTBose

namespace BiaffineApprox

/-! ## Trigonometric polynomials -/

section Trig

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `G` is a trigonometric polynomial of degree at most `d`. -/
def IsTrigPoly (d : ℕ) (G : ℝ → E) : Prop :=
  ∃ A B : ℕ → E, ∀ t, G t = trigPoly d A B t

lemma IsTrigPoly.congr {d : ℕ} {G H : ℝ → E} (hG : IsTrigPoly d G) (h : ∀ t, H t = G t) :
    IsTrigPoly d H := by
  obtain ⟨A, B, hG⟩ := hG
  exact ⟨A, B, fun t => (h t).trans (hG t)⟩

lemma isTrigPoly_cos (k : ℕ) (v : E) : IsTrigPoly k fun t => Real.cos (k * t) • v := by
  refine ⟨fun m => if m = k then v else 0, fun _ => 0, fun t => ?_⟩
  simp [trigPoly, Finset.sum_ite_eq']

lemma isTrigPoly_sin (k : ℕ) (v : E) : IsTrigPoly k fun t => Real.sin (k * t) • v := by
  refine ⟨fun _ => 0, fun m => if m = k then v else 0, fun t => ?_⟩
  simp [trigPoly, Finset.sum_ite_eq']

lemma isTrigPoly_zero (d : ℕ) : IsTrigPoly d fun _ => (0 : E) :=
  ⟨fun _ => 0, fun _ => 0, fun t => by simp [trigPoly]⟩

lemma IsTrigPoly.mono {d d' : ℕ} {G : ℝ → E} (h : IsTrigPoly d G) (hd : d ≤ d') :
    IsTrigPoly d' G := by
  obtain ⟨A, B, hG⟩ := h
  refine ⟨fun m => if m ≤ d then A m else 0, fun m => if m ≤ d then B m else 0, fun t => ?_⟩
  rw [hG t]
  unfold trigPoly
  calc ∑ k ∈ Finset.range (d + 1), (Real.cos (k * t) • A k + Real.sin (k * t) • B k)
      = ∑ k ∈ Finset.range (d + 1), (Real.cos (k * t) • (if k ≤ d then A k else 0) +
          Real.sin (k * t) • (if k ≤ d then B k else 0)) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp [this]
    _ = _ := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd)) fun m _ hm => ?_
        have : ¬ m ≤ d := fun h => hm (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        simp [this]

lemma IsTrigPoly.add {d : ℕ} {G H : ℝ → E} (hG : IsTrigPoly d G) (hH : IsTrigPoly d H) :
    IsTrigPoly d fun t => G t + H t := by
  obtain ⟨A, B, hG⟩ := hG
  obtain ⟨A', B', hH⟩ := hH
  refine ⟨fun m => A m + A' m, fun m => B m + B' m, fun t => ?_⟩
  beta_reduce
  rw [hG t, hH t]
  unfold trigPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_add, smul_add]
  abel

lemma IsTrigPoly.smul {d : ℕ} {G : ℝ → E} (hG : IsTrigPoly d G) (c : ℝ) :
    IsTrigPoly d fun t => c • G t := by
  obtain ⟨A, B, hG⟩ := hG
  refine ⟨fun m => c • A m, fun m => c • B m, fun t => ?_⟩
  beta_reduce
  rw [hG t]
  unfold trigPoly
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_add, smul_comm c, smul_comm c]

lemma IsTrigPoly.sum {ι : Type*} {d : ℕ} (s : Finset ι) {G : ι → ℝ → E}
    (h : ∀ i ∈ s, IsTrigPoly d (G i)) : IsTrigPoly d fun t => ∑ i ∈ s, G i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTrigPoly_zero (E := E) d
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma IsTrigPoly.smul_const {d : ℕ} {f : ℝ → ℝ} (hf : IsTrigPoly d f) (v : E) :
    IsTrigPoly d fun t => f t • v := by
  obtain ⟨A, B, hf⟩ := hf
  refine ⟨fun m => A m • v, fun m => B m • v, fun t => ?_⟩
  beta_reduce
  rw [hf t]
  unfold trigPoly
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [add_smul, smul_assoc, smul_assoc]

/-! The product-to-sum formulas for the frequencies `1` and `j + 1`. -/

lemma cos_mul_cos_succ (j : ℕ) (t : ℝ) :
    Real.cos t * Real.cos ((j + 1 : ℕ) * t) =
      (1 / 2) * Real.cos ((j + 2 : ℕ) * t) + (1 / 2) * Real.cos ((j : ℕ) * t) := by
  have h1 : ((j + 2 : ℕ) : ℝ) * t = ((j + 1 : ℕ) : ℝ) * t + t := by push_cast; ring
  have h2 : (j : ℝ) * t = ((j + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring

lemma cos_mul_sin_succ (j : ℕ) (t : ℝ) :
    Real.cos t * Real.sin ((j + 1 : ℕ) * t) =
      (1 / 2) * Real.sin ((j + 2 : ℕ) * t) + (1 / 2) * Real.sin ((j : ℕ) * t) := by
  have h1 : ((j + 2 : ℕ) : ℝ) * t = ((j + 1 : ℕ) : ℝ) * t + t := by push_cast; ring
  have h2 : (j : ℝ) * t = ((j + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

lemma sin_mul_cos_succ (j : ℕ) (t : ℝ) :
    Real.sin t * Real.cos ((j + 1 : ℕ) * t) =
      (1 / 2) * Real.sin ((j + 2 : ℕ) * t) + (-(1 / 2)) * Real.sin ((j : ℕ) * t) := by
  have h1 : ((j + 2 : ℕ) : ℝ) * t = ((j + 1 : ℕ) : ℝ) * t + t := by push_cast; ring
  have h2 : (j : ℝ) * t = ((j + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

lemma sin_mul_sin_succ (j : ℕ) (t : ℝ) :
    Real.sin t * Real.sin ((j + 1 : ℕ) * t) =
      (-(1 / 2)) * Real.cos ((j + 2 : ℕ) * t) + (1 / 2) * Real.cos ((j : ℕ) * t) := by
  have h1 : ((j + 2 : ℕ) : ℝ) * t = ((j + 1 : ℕ) : ℝ) * t + t := by push_cast; ring
  have h2 : (j : ℝ) * t = ((j + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring

lemma isTrigPoly_cos_mul_cos (k : ℕ) :
    IsTrigPoly (k + 1) fun t : ℝ => Real.cos t * Real.cos (k * t) := by
  rcases k with _ | j
  · exact (isTrigPoly_cos 1 (1 : ℝ)).congr fun t => by simp
  · refine IsTrigPoly.congr (((isTrigPoly_cos (j + 2) (1 : ℝ)).smul (1 / 2)).add
      (((isTrigPoly_cos j (1 : ℝ)).smul (1 / 2)).mono (by omega))) fun t => ?_
    simp only [smul_eq_mul, mul_one]
    exact cos_mul_cos_succ j t

lemma isTrigPoly_cos_mul_sin (k : ℕ) :
    IsTrigPoly (k + 1) fun t : ℝ => Real.cos t * Real.sin (k * t) := by
  rcases k with _ | j
  · exact (isTrigPoly_zero 1).congr fun t => by simp
  · refine IsTrigPoly.congr (((isTrigPoly_sin (j + 2) (1 : ℝ)).smul (1 / 2)).add
      (((isTrigPoly_sin j (1 : ℝ)).smul (1 / 2)).mono (by omega))) fun t => ?_
    simp only [smul_eq_mul, mul_one]
    exact cos_mul_sin_succ j t

lemma isTrigPoly_sin_mul_cos (k : ℕ) :
    IsTrigPoly (k + 1) fun t : ℝ => Real.sin t * Real.cos (k * t) := by
  rcases k with _ | j
  · exact (isTrigPoly_sin 1 (1 : ℝ)).congr fun t => by simp
  · refine IsTrigPoly.congr (((isTrigPoly_sin (j + 2) (1 : ℝ)).smul (1 / 2)).add
      (((isTrigPoly_sin j (1 : ℝ)).smul (-(1 / 2))).mono (by omega))) fun t => ?_
    simp only [smul_eq_mul, mul_one]
    exact sin_mul_cos_succ j t

lemma isTrigPoly_sin_mul_sin (k : ℕ) :
    IsTrigPoly (k + 1) fun t : ℝ => Real.sin t * Real.sin (k * t) := by
  rcases k with _ | j
  · exact (isTrigPoly_zero 1).congr fun t => by simp
  · refine IsTrigPoly.congr (((isTrigPoly_cos (j + 2) (1 : ℝ)).smul (-(1 / 2))).add
      (((isTrigPoly_cos j (1 : ℝ)).smul (1 / 2)).mono (by omega))) fun t => ?_
    simp only [smul_eq_mul, mul_one]
    exact sin_mul_sin_succ j t

/-- Multiplication by `cos t` raises the degree of a trigonometric polynomial by one. -/
lemma IsTrigPoly.cos_smul {d : ℕ} {G : ℝ → E} (hG : IsTrigPoly d G) :
    IsTrigPoly (d + 1) fun t => Real.cos t • G t := by
  obtain ⟨A, B, hG⟩ := hG
  refine IsTrigPoly.congr (IsTrigPoly.sum (Finset.range (d + 1))
    (G := fun k t => (Real.cos t * Real.cos (k * t)) • A k +
      (Real.cos t * Real.sin (k * t)) • B k) fun k hk => ?_) fun t => ?_
  · exact (((isTrigPoly_cos_mul_cos k).smul_const (A k)).add
      ((isTrigPoly_cos_mul_sin k).smul_const (B k))).mono (Finset.mem_range.mp hk)
  · rw [hG t]
    unfold trigPoly
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_add, smul_smul, smul_smul]

/-- Multiplication by `sin t` raises the degree of a trigonometric polynomial by one. -/
lemma IsTrigPoly.sin_smul {d : ℕ} {G : ℝ → E} (hG : IsTrigPoly d G) :
    IsTrigPoly (d + 1) fun t => Real.sin t • G t := by
  obtain ⟨A, B, hG⟩ := hG
  refine IsTrigPoly.congr (IsTrigPoly.sum (Finset.range (d + 1))
    (G := fun k t => (Real.sin t * Real.cos (k * t)) • A k +
      (Real.sin t * Real.sin (k * t)) • B k) fun k hk => ?_) fun t => ?_
  · exact (((isTrigPoly_sin_mul_cos k).smul_const (A k)).add
      ((isTrigPoly_sin_mul_sin k).smul_const (B k))).mono (Finset.mem_range.mp hk)
  · rw [hG t]
    unfold trigPoly
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_add, smul_smul, smul_smul]

lemma IsTrigPoly.lin_mul {d : ℕ} {f : ℝ → ℝ} (hf : IsTrigPoly d f) (α β : ℝ) :
    IsTrigPoly (d + 1) fun t => (Real.cos t * α + Real.sin t * β) * f t := by
  refine IsTrigPoly.congr ((hf.cos_smul.smul α).add (hf.sin_smul.smul β)) fun t => ?_
  simp only [smul_eq_mul]
  ring

lemma IsTrigPoly.lin_pow_mul {d : ℕ} {f : ℝ → ℝ} (hf : IsTrigPoly d f) (α β : ℝ) (n : ℕ) :
    IsTrigPoly (d + n) fun t => (Real.cos t * α + Real.sin t * β) ^ n * f t := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    refine IsTrigPoly.congr (ih.lin_mul α β) fun t => ?_
    ring

/-- A product of powers of functions `α cos t + β sin t` is a trigonometric polynomial whose
degree is at most the sum of the exponents. -/
lemma isTrigPoly_prod_lin {ι : Type*} (s : Finset ι) (α β : ι → ℝ) (e : ι → ℕ) :
    IsTrigPoly (∑ x ∈ s, e x) fun t : ℝ =>
      ∏ x ∈ s, (Real.cos t * α x + Real.sin t * β x) ^ e x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact IsTrigPoly.congr (isTrigPoly_cos 0 (1 : ℝ)) fun t => by simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm]
    refine IsTrigPoly.congr (ih.lin_pow_mul (α i) (β i) (e i)) fun t => ?_
    rw [Finset.prod_insert hi]

end Trig

/-! ## Polynomials along the curve `cos t · P₀ + sin t · P₁` -/

section Curve

variable {σ τ : Type*}

/-- The point with the coordinates `cos t * P₀ x + sin t * P₁ x` in the variables `Sum.inl x`
and the constant coordinates `w y` in the variables `Sum.inr y`. -/
def trigCurve (P₀ P₁ : σ → ℝ) (w : τ → ℝ) (t : ℝ) : σ ⊕ τ → ℝ :=
  Sum.elim (fun x => Real.cos t * P₀ x + Real.sin t * P₁ x) w

lemma trigCurve_zero (P₀ P₁ : σ → ℝ) (w : τ → ℝ) : trigCurve P₀ P₁ w 0 = Sum.elim P₀ w := by
  unfold trigCurve
  simp

variable [Fintype σ] [Fintype τ]

lemma eval_split (P : σ → ℝ) (w : τ → ℝ) (q : MvPolynomial (σ ⊕ τ) ℝ) :
    MvPolynomial.eval (Sum.elim P w) q =
      ∑ s ∈ q.support, (q.coeff s * ∏ y, w y ^ s (Sum.inr y)) * ∏ x, P x ^ s (Sum.inl x) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

/-- A polynomial that is homogeneous of degree `a` in the variables `Sum.inl x` is a
trigonometric polynomial of degree at most `a` along `trigCurve`. -/
lemma isTrigPoly_eval_trigCurve (P₀ P₁ : σ → ℝ) (w : τ → ℝ) {q : MvPolynomial (σ ⊕ τ) ℝ}
    {a : ℕ} (hq : ∀ s ∈ q.support, ∑ x, s (Sum.inl x) = a) :
    IsTrigPoly a fun t => MvPolynomial.eval (trigCurve P₀ P₁ w t) q := by
  refine IsTrigPoly.congr (IsTrigPoly.sum q.support
    (G := fun s t => (q.coeff s * ∏ y, w y ^ s (Sum.inr y)) •
      ∏ x, (Real.cos t * P₀ x + Real.sin t * P₁ x) ^ s (Sum.inl x)) fun s hs => ?_) fun t => ?_
  · have h := (isTrigPoly_prod_lin Finset.univ P₀ P₁ fun x => s (Sum.inl x)).smul
      (q.coeff s * ∏ y, w y ^ s (Sum.inr y))
    rwa [hq s hs] at h
  · unfold trigCurve
    rw [eval_split]
    rfl

lemma eval_scale_inl (c : ℝ) (P : σ → ℝ) (w : τ → ℝ) {q : MvPolynomial (σ ⊕ τ) ℝ} {a : ℕ}
    (hq : ∀ s ∈ q.support, ∑ x, s (Sum.inl x) = a) :
    MvPolynomial.eval (Sum.elim (fun x => c * P x) w) q =
      c ^ a * MvPolynomial.eval (Sum.elim P w) q := by
  rw [eval_split, eval_split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hq s hs]
  ring

lemma eval_trigCurve_add_pi (P₀ P₁ : σ → ℝ) (w : τ → ℝ) {q : MvPolynomial (σ ⊕ τ) ℝ} {a : ℕ}
    (hq : ∀ s ∈ q.support, ∑ x, s (Sum.inl x) = a) (t : ℝ) :
    MvPolynomial.eval (trigCurve P₀ P₁ w (t + Real.pi)) q =
      (-1) ^ a * MvPolynomial.eval (trigCurve P₀ P₁ w t) q := by
  have h : trigCurve P₀ P₁ w (t + Real.pi) =
      Sum.elim (fun x => (-1) * (Real.cos t * P₀ x + Real.sin t * P₁ x)) w := by
    unfold trigCurve
    rw [Real.cos_add_pi, Real.sin_add_pi]
    congr 1
    funext x
    ring
  rw [h, eval_scale_inl _ _ _ hq]
  rfl

/-- The chain rule for the evaluation of a polynomial along a differentiable curve. -/
lemma hasDerivAt_eval {ι : Type*} [Fintype ι] (c : ℝ → ι → ℝ) (c' : ι → ℝ) (t₀ : ℝ)
    (hc : ∀ x, HasDerivAt (fun t => c t x) (c' x) t₀) (q : MvPolynomial ι ℝ) :
    HasDerivAt (fun t => MvPolynomial.eval (c t) q)
      (∑ x, MvPolynomial.eval (c t₀) (MvPolynomial.pderiv x q) * c' x) t₀ := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t₀ a
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (hc i)
    have hx : ∀ x,
        MvPolynomial.eval (c t₀) (MvPolynomial.pderiv x (p * MvPolynomial.X i)) * c' x =
          MvPolynomial.eval (c t₀) (MvPolynomial.pderiv x p) * c' x * c t₀ i +
            (if x = i then MvPolynomial.eval (c t₀) p * c' i else 0) := by
      intro x
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases hxi : x = i
      · subst hxi
        simp
        ring
      · simp [hxi, Ne.symm hxi]
        ring
    simp only [hx, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.sum_mul, map_mul, MvPolynomial.eval_X]
    exact h

lemma hasDerivAt_eval_trigCurve (P₀ P₁ : σ → ℝ) (w : τ → ℝ) (q : MvPolynomial (σ ⊕ τ) ℝ) :
    HasDerivAt (fun t => MvPolynomial.eval (trigCurve P₀ P₁ w t) q)
      (∑ x, MvPolynomial.eval (Sum.elim P₀ w) (MvPolynomial.pderiv (Sum.inl x) q) * P₁ x) 0 := by
  have hc : ∀ z, HasDerivAt (fun t => trigCurve P₀ P₁ w t z) (Sum.elim P₁ (fun _ => 0) z) 0 := by
    intro z
    rcases z with x | y
    · simpa [trigCurve] using
        ((Real.hasDerivAt_cos 0).mul_const (P₀ x)).add ((Real.hasDerivAt_sin 0).mul_const (P₁ x))
    · simpa [trigCurve] using hasDerivAt_const (0 : ℝ) (w y)
  have h := hasDerivAt_eval (fun t => trigCurve P₀ P₁ w t) (Sum.elim P₁ fun _ => 0) 0 hc q
  simpa [Fintype.sum_sum_type, trigCurve_zero] using h

end Curve

/-! ## Vectors of `ℝ^N` -/

section Vectors

variable {N : ℕ}

/-- The vector of `ℝ^N` with the entries `w j`. -/
def euclVec (w : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) :=
  ∑ j, w j • EuclideanSpace.single j (1 : ℝ)

lemma euclVec_eq (w : Fin N → ℝ) : euclVec w = WithLp.toLp 2 w := by
  simpa using (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr (WithLp.toLp 2 w)

lemma norm_euclVec (w : Fin N → ℝ) : ‖euclVec w‖ = euclNorm w := by
  rw [euclVec_eq, EuclideanSpace.norm_eq]
  simp [euclNorm]

lemma euclVec_sub (w w' : Fin N → ℝ) :
    euclVec (fun j => w j - w' j) = euclVec w - euclVec w' := by
  simp [euclVec, sub_smul, Finset.sum_sub_distrib]

lemma euclVec_smul (c : ℝ) (w : Fin N → ℝ) : euclVec (fun j => c * w j) = c • euclVec w := by
  simp [euclVec, mul_smul, Finset.smul_sum]

lemma euclVec_sum {ι : Type*} (s : Finset ι) (W : ι → Fin N → ℝ) :
    euclVec (fun j => ∑ x ∈ s, W x j) = ∑ x ∈ s, euclVec (W x) := by
  unfold euclVec
  rw [Finset.sum_comm]
  simp [Finset.sum_smul]

lemma isTrigPoly_euclVec {d : ℕ} {f : Fin N → ℝ → ℝ} (h : ∀ j, IsTrigPoly d (f j)) :
    IsTrigPoly d fun t => euclVec fun j => f j t :=
  IsTrigPoly.sum Finset.univ fun j _ => (h j).smul_const _

lemma hasDerivAt_euclVec {f : Fin N → ℝ → ℝ} {f' : Fin N → ℝ} {t₀ : ℝ}
    (h : ∀ j, HasDerivAt (f j) (f' j) t₀) :
    HasDerivAt (fun t => euclVec fun j => f j t) (euclVec f') t₀ :=
  HasDerivAt.fun_sum fun j _ => (h j).smul_const _

lemma euclVec_interp (c : ℝ) (A : Fin N → ℝ) {ι κ : Type*} (t : Finset ι) (t' : Finset κ)
    (wt : ι → κ → ℝ) (B : ι → κ → Fin N → ℝ) :
    euclVec (fun j => A j / c - ∑ p ∈ t, ∑ q ∈ t', wt p q * (B p q j / c)) =
      c⁻¹ • (euclVec A - ∑ p ∈ t, ∑ q ∈ t', wt p q • euclVec (B p q)) := by
  have h1 : ∑ p ∈ t, ∑ q ∈ t', wt p q • euclVec (B p q) =
      euclVec fun j => ∑ p ∈ t, ∑ q ∈ t', wt p q * B p q j := by
    rw [euclVec_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [euclVec_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [euclVec_smul]
  rw [h1, ← euclVec_sub, ← euclVec_smul]
  congr 1
  funext j
  rw [mul_sub, Finset.mul_sum, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- Lemma 15 applied to a vector of polynomials along `trigCurve`: if the polynomials `q j`
are homogeneous of degree `a` in the variables `Sum.inl x` and
`‖q(cos t · P₀ + sin t · P₁, w)‖ ≤ M (r + |sin t|)` for all `t`, then
`‖q(cos t · P₀ + sin t · P₁, w) - q(P₀, w) - sin t ∑_x P₁ x ∂_x q(P₀, w)‖ ≤ 16 a M t²`. -/
lemma bernstein_trigCurve (hB : TrigBernsteinStatement) {σ τ : Type*} [Fintype σ] [Fintype τ]
    (q : Fin N → MvPolynomial (σ ⊕ τ) ℝ) {a : ℕ} (ha : 1 ≤ a)
    (hq : ∀ j, ∀ s ∈ (q j).support, ∑ x, s (Sum.inl x) = a) (P₀ P₁ : σ → ℝ) (w : τ → ℝ)
    {r M : ℝ} (hM : 0 < M) (hr : 0 < r) (hra : r ≤ 1 / a)
    (hbound : ∀ t, ‖euclVec fun j => MvPolynomial.eval (trigCurve P₀ P₁ w t) (q j)‖ ≤
      M * (r + |Real.sin t|)) (t : ℝ) :
    ‖(euclVec fun j => MvPolynomial.eval (trigCurve P₀ P₁ w t) (q j)) -
        (euclVec fun j => MvPolynomial.eval (Sum.elim P₀ w) (q j)) -
        Real.sin t • ∑ x, P₁ x • euclVec fun j =>
          MvPolynomial.eval (Sum.elim P₀ w) (MvPolynomial.pderiv (Sum.inl x) (q j))‖ ≤
      16 * a * M * t ^ 2 := by
  obtain ⟨A, B, hAB⟩ : IsTrigPoly a fun t => euclVec fun j =>
      MvPolynomial.eval (trigCurve P₀ P₁ w t) (q j) :=
    isTrigPoly_euclVec fun j => isTrigPoly_eval_trigCurve P₀ P₁ w (hq j)
  have hfun : trigPoly a A B = fun t => euclVec fun j =>
      MvPolynomial.eval (trigCurve P₀ P₁ w t) (q j) :=
    funext fun t => (hAB t).symm
  have hpar : ∀ t, trigPoly a A B (t + Real.pi) = (-1 : ℝ) ^ a • trigPoly a A B t := by
    intro t
    have hpi : ∀ j, MvPolynomial.eval (trigCurve P₀ P₁ w (t + Real.pi)) (q j) =
        (-1) ^ a * MvPolynomial.eval (trigCurve P₀ P₁ w t) (q j) :=
      fun j => eval_trigCurve_add_pi P₀ P₁ w (hq j) t
    rw [hfun]
    simp only [hpi, euclVec_smul]
  have hbd : ∀ t, ‖trigPoly a A B t‖ ≤ M * (r + |Real.sin t|) := by
    intro t
    rw [hfun]
    exact hbound t
  have h := hB N a ha M r hM hr hra A B hpar hbd t
  have hd : HasDerivAt (fun t => euclVec fun j => MvPolynomial.eval (trigCurve P₀ P₁ w t) (q j))
      (euclVec fun j => ∑ x, MvPolynomial.eval (Sum.elim P₀ w)
        (MvPolynomial.pderiv (Sum.inl x) (q j)) * P₁ x) 0 :=
    hasDerivAt_euclVec fun j => hasDerivAt_eval_trigCurve P₀ P₁ w (q j)
  have hderiv : (euclVec fun j => ∑ x, MvPolynomial.eval (Sum.elim P₀ w)
      (MvPolynomial.pderiv (Sum.inl x) (q j)) * P₁ x) =
      ∑ x, P₁ x • euclVec fun j =>
        MvPolynomial.eval (Sum.elim P₀ w) (MvPolynomial.pderiv (Sum.inl x) (q j)) := by
    rw [euclVec_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← euclVec_smul]
    congr 1
    funext j
    ring
  rw [hfun, hd.deriv, hderiv] at h
  simpa only [trigCurve_zero] using h

end Vectors

/-! ## Complex vectors, great circles and caps -/

section Caps

variable {n : ℕ}

/-- The real coordinates of a complex vector: the real parts, then the imaginary parts. -/
def coords (u : Fin n → ℂ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i => (u i).re) (fun i => (u i).im)

lemma realCoords_eq {n₁ n₂ : ℕ} (u : Fin n₁ → ℂ) (v : Fin n₂ → ℂ) :
    realCoords u v = Sum.elim (coords u) (coords v) := rfl

lemma coords_zero : coords (0 : Fin n → ℂ) = 0 := by
  funext x
  rcases x with i | i <;> simp [coords]

lemma coords_ofReal_mul (c : ℝ) (ξ : Fin n → ℂ) (x : Fin n ⊕ Fin n) :
    coords (fun i => (c : ℂ) * ξ i) x = c * coords ξ x := by
  rcases x with i | i <;> simp [coords]

lemma sum_coords_sq (u : Fin n → ℂ) : ∑ x, coords u x ^ 2 = ∑ i, Complex.normSq (u i) := by
  simp [coords, Fintype.sum_sum_type, Complex.normSq_apply, ← Finset.sum_add_distrib, sq]

lemma isUnitVec_iff (u : Fin n → ℂ) : IsUnitVec u ↔ ∑ i, Complex.normSq (u i) = 1 := by
  have h : dotProduct (star u) u = ((∑ i, Complex.normSq (u i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
  unfold IsUnitVec
  rw [h]
  exact Complex.ofReal_eq_one

lemma sum_normSq_cons (z : ℂ) (f : Fin n → ℂ) :
    ∑ i, Complex.normSq ((Fin.cons z f : Fin (n + 1) → ℂ) i) =
      Complex.normSq z + ∑ i, Complex.normSq (f i) := by
  rw [Fin.sum_univ_succ]
  simp

/-- The vector `e₀ = (1, 0, …, 0)`. -/
def baseVec (n : ℕ) : Fin (n + 1) → ℂ := Fin.cons 1 fun _ => 0

/-- The point `e₀ cos t + (0, ν) sin t` of the great circle through `e₀` in the direction
`(0, ν)`. -/
def circVec (ν : Fin n → ℂ) (t : ℝ) : Fin (n + 1) → ℂ :=
  Fin.cons ((Real.cos t : ℝ) : ℂ) fun i => ((Real.sin t : ℝ) : ℂ) * ν i

lemma capVec_zero (r : ℝ) : capVec r (0 : Fin n → ℂ) = baseVec n := by
  simp [capVec, baseVec]

lemma coords_circVec (ν : Fin n → ℂ) (t : ℝ) (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    coords (circVec ν t) x = Real.cos t * coords (baseVec n) x +
      Real.sin t * coords (Fin.cons 0 ν : Fin (n + 1) → ℂ) x := by
  rcases x with i | i <;> refine Fin.cases ?_ (fun k => ?_) i <;>
    simp [coords, circVec, baseVec, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]

lemma sum_coords_cons_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (ν : Fin n → ℂ)
    (M : Fin (n + 1) ⊕ Fin (n + 1) → E) :
    ∑ x, coords (Fin.cons 0 ν : Fin (n + 1) → ℂ) x • M x =
      ∑ x, coords ν x • M (Sum.map Fin.succ Fin.succ x) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, coords]

lemma sum_normSq_circVec {ν : Fin n → ℂ} (hν : ∑ i, Complex.normSq (ν i) = 1) (t : ℝ) :
    ∑ i, Complex.normSq (circVec ν t i) = 1 := by
  unfold circVec
  rw [sum_normSq_cons]
  simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum, hν]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- `‖F_r (e₀ cos t + (0, ν) sin t)‖ ≤ r + |sin t|` for a unit vector `ν`. -/
lemma vecNorm_filterVec_circVec_le {ν : Fin n → ℂ} (hν : ∑ i, Complex.normSq (ν i) = 1)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    vecNorm (filterVec r (circVec ν t)) ≤ r + |Real.sin t| := by
  unfold vecNorm filterVec circVec
  rw [sum_normSq_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, Complex.normSq_mul, Complex.normSq_ofReal,
    ← Finset.mul_sum, hν]
  have h1 := Real.sin_sq_add_cos_sq t
  have h2 : 0 ≤ |Real.sin t| := abs_nonneg _
  have h3 : |Real.sin t| ^ 2 = Real.sin t ^ 2 := sq_abs _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg hr h2, mul_nonneg (sq_nonneg r) (sq_nonneg (Real.sin t))]

/-- The vector `u_ξ` is a unit vector. -/
lemma sum_normSq_capVec {r : ℝ} {ξ : Fin n → ℂ} (h : r ^ 2 * ∑ i, Complex.normSq (ξ i) ≤ 1) :
    ∑ i, Complex.normSq (capVec r ξ i) = 1 := by
  unfold capVec
  rw [sum_normSq_cons]
  simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
  rw [Real.mul_self_sqrt (by linarith)]
  ring

/-- `‖F_s v_ζ‖ ≤ √2 s` for `‖ζ‖ ≤ 1`. -/
lemma vecNorm_filterVec_capVec_le {s : ℝ} (hs : 0 ≤ s) {ζ : Fin n → ℂ}
    (hζ : ∑ i, Complex.normSq (ζ i) ≤ 1) (h : s ^ 2 * ∑ i, Complex.normSq (ζ i) ≤ 1) :
    vecNorm (filterVec s (capVec s ζ)) ≤ Real.sqrt 2 * s := by
  have hS : 0 ≤ ∑ i, Complex.normSq (ζ i) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  unfold vecNorm filterVec capVec
  rw [sum_normSq_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, Complex.normSq_mul, Complex.normSq_ofReal,
    ← Finset.mul_sum]
  rw [Real.mul_self_sqrt (by linarith)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg s) (sq_nonneg s)) hS,
    mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hζ)]

lemma sum_normSq_normalize {ξ : Fin n → ℂ} (hξ : 0 < ∑ i, Complex.normSq (ξ i)) :
    ∑ i, Complex.normSq ((((Real.sqrt (∑ i, Complex.normSq (ξ i)))⁻¹ : ℝ) : ℂ) * ξ i) = 1 := by
  simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
  rw [← mul_inv, Real.mul_self_sqrt hξ.le, inv_mul_cancel₀ hξ.ne']

/-- For `ξ ≠ 0`, the vector `u_ξ` is the point of the great circle in the direction `ξ/‖ξ‖`
with the parameter `t = arcsin(r‖ξ‖)`. -/
lemma circVec_arcsin {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) {ξ : Fin n → ℂ}
    (hξ : ∑ i, Complex.normSq (ξ i) ≤ 1) (hξ0 : 0 < ∑ i, Complex.normSq (ξ i)) :
    circVec (fun i => (((Real.sqrt (∑ i, Complex.normSq (ξ i)))⁻¹ : ℝ) : ℂ) * ξ i)
      (Real.arcsin (r * Real.sqrt (∑ i, Complex.normSq (ξ i)))) = capVec r ξ := by
  have hρ : 0 < Real.sqrt (∑ i, Complex.normSq (ξ i)) := Real.sqrt_pos.mpr hξ0
  have hρ1 : Real.sqrt (∑ i, Complex.normSq (ξ i)) ≤ 1 := Real.sqrt_le_one.mpr hξ
  have h0 : 0 ≤ r * Real.sqrt (∑ i, Complex.normSq (ξ i)) := by positivity
  have h1 : r * Real.sqrt (∑ i, Complex.normSq (ξ i)) ≤ 1 := by nlinarith
  have hne : ((Real.sqrt (∑ i, Complex.normSq (ξ i)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hρ.ne'
  unfold circVec capVec
  rw [Real.cos_arcsin, Real.sin_arcsin (by linarith) h1, mul_pow, Real.sq_sqrt hξ0.le]
  congr 1
  funext i
  push_cast
  field_simp

lemma arcsin_le_two_mul {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.arcsin y ≤ 2 * y := by
  have ht0 : 0 ≤ Real.arcsin y := Real.arcsin_nonneg.mpr h0
  have h := Real.mul_le_sin ht0 (Real.arcsin_le_pi_div_two y)
  rw [Real.sin_arcsin (by linarith) h1] at h
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have h2 : Real.arcsin y = Real.pi / 2 * (2 / Real.pi * Real.arcsin y) := by field_simp
  rw [h2]
  calc Real.pi / 2 * (2 / Real.pi * Real.arcsin y) ≤ Real.pi / 2 * y := by gcongr
    _ ≤ 2 * y := by nlinarith

end Caps

/-! ## Steps (a) and (b): affine approximation in one variable -/

section OneSided

variable {n N : ℕ} {τ : Type*} [Fintype τ]

/-- The partial derivatives of `Q(·, w)` at `e₀` with respect to the real coordinates of
`ξ`, where `u = (u₀, ξ)`. -/
def derivVec (q : Fin N → MvPolynomial ((Fin (n + 1) ⊕ Fin (n + 1)) ⊕ τ) ℝ) (w : τ → ℝ)
    (x : Fin n ⊕ Fin n) : EuclideanSpace ℝ (Fin N) :=
  euclVec fun j => MvPolynomial.eval (Sum.elim (coords (baseVec n)) w)
    (MvPolynomial.pderiv (Sum.inl (Sum.map Fin.succ Fin.succ x)) (q j))

/-- Step (a) of the proof of Lemma 16: the estimate of Lemma 15 for
`G(t) = Q(e₀ cos t + (0, ν) sin t, w)`, where `ν` is a unit vector and
`‖Q(u, w)‖ ≤ M (‖F_r u‖ + r)` for all unit vectors `u`. -/
lemma bernstein_step (hB : TrigBernsteinStatement)
    (q : Fin N → MvPolynomial ((Fin (n + 1) ⊕ Fin (n + 1)) ⊕ τ) ℝ) {a : ℕ} (ha : 1 ≤ a)
    (hq : ∀ j, ∀ s ∈ (q j).support, ∑ x, s (Sum.inl x) = a)
    (w : τ → ℝ) {r M : ℝ} (hr : 0 < r) (hra : r ≤ 1 / a) (hM : 0 < M)
    (hbound : ∀ u : Fin (n + 1) → ℂ, IsUnitVec u →
      ‖euclVec fun j => MvPolynomial.eval (Sum.elim (coords u) w) (q j)‖ ≤
        M * (vecNorm (filterVec r u) + r))
    {ν : Fin n → ℂ} (hν : ∑ i, Complex.normSq (ν i) = 1) (t : ℝ) :
    ‖(euclVec fun j => MvPolynomial.eval (Sum.elim (coords (circVec ν t)) w) (q j)) -
        (euclVec fun j => MvPolynomial.eval (Sum.elim (coords (baseVec n)) w) (q j)) -
        Real.sin t • ∑ x, coords ν x • derivVec q w x‖ ≤ 16 * a * (2 * M) * t ^ 2 := by
  have hcurve : ∀ t, Sum.elim (coords (circVec ν t)) w =
      trigCurve (coords (baseVec n)) (coords (Fin.cons 0 ν : Fin (n + 1) → ℂ)) w t := by
    intro t
    unfold trigCurve
    congr 1
    funext x
    exact coords_circVec ν t x
  have hbd : ∀ t, ‖euclVec fun j => MvPolynomial.eval (trigCurve (coords (baseVec n))
      (coords (Fin.cons 0 ν : Fin (n + 1) → ℂ)) w t) (q j)‖ ≤ 2 * M * (r + |Real.sin t|) := by
    intro t
    have h1 := hbound (circVec ν t) ((isUnitVec_iff _).mpr (sum_normSq_circVec hν t))
    rw [hcurve] at h1
    have h2 := vecNorm_filterVec_circVec_le hν hr.le t
    have h3 : 0 ≤ |Real.sin t| := abs_nonneg _
    refine h1.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h2 hM.le, mul_nonneg hM.le h3]
  have h := bernstein_trigCurve hB q ha hq (coords (baseVec n))
    (coords (Fin.cons 0 ν : Fin (n + 1) → ℂ)) w (by positivity : 0 < 2 * M) hr hra hbd t
  rw [sum_coords_cons_smul] at h
  rw [hcurve]
  exact h

/-- Step (b) of the proof of Lemma 16: for a fixed second argument `w`, the function
`ξ ↦ Q(u_ξ, w)` differs on the unit ball by at most `128 a M r²` from the affine function
`ξ ↦ Q(e₀, w) + r ∑_x ξ_x ∂_x Q(e₀, w)` of the real coordinates of `ξ`. -/
lemma cap_affine_approx (hB : TrigBernsteinStatement)
    (q : Fin N → MvPolynomial ((Fin (n + 1) ⊕ Fin (n + 1)) ⊕ τ) ℝ) {a : ℕ} (ha : 1 ≤ a)
    (hq : ∀ j, ∀ s ∈ (q j).support, ∑ x, s (Sum.inl x) = a)
    (w : τ → ℝ) {r M : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hra : r ≤ 1 / a) (hM : 0 < M)
    (hbound : ∀ u : Fin (n + 1) → ℂ, IsUnitVec u →
      ‖euclVec fun j => MvPolynomial.eval (Sum.elim (coords u) w) (q j)‖ ≤
        M * (vecNorm (filterVec r u) + r))
    {ξ : Fin n → ℂ} (hξ : ∑ i, Complex.normSq (ξ i) ≤ 1) :
    ‖(euclVec fun j => MvPolynomial.eval (Sum.elim (coords (capVec r ξ)) w) (q j)) -
        ((euclVec fun j => MvPolynomial.eval (Sum.elim (coords (capVec r 0)) w) (q j)) +
          ∑ x, coords ξ x • r • derivVec q w x)‖ ≤ 128 * a * M * r ^ 2 := by
  have hS0 : 0 ≤ ∑ i, Complex.normSq (ξ i) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  rcases hS0.eq_or_lt with hS | hS
  · have hξ0 : ξ = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (ξ i)).mp
        hS.symm i (Finset.mem_univ i)
      simpa using this
    subst hξ0
    simp only [coords_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, sub_self,
      norm_zero]
    positivity
  · set ρ := Real.sqrt (∑ i, Complex.normSq (ξ i))
    have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hS
    have hρ1 : ρ ≤ 1 := Real.sqrt_le_one.mpr hξ
    have h0 : 0 ≤ r * ρ := by positivity
    have h1 : r * ρ ≤ 1 := by nlinarith
    have h := bernstein_step hB q ha hq w hr hra hM hbound (sum_normSq_normalize hS)
      (Real.arcsin (r * ρ))
    rw [circVec_arcsin hr.le hr1 hξ hS, ← capVec_zero r, Real.sin_arcsin (by linarith) h1] at h
    have hsum : (r * ρ) • ∑ x, coords (fun i => ((ρ⁻¹ : ℝ) : ℂ) * ξ i) x • derivVec q w x =
        ∑ x, coords ξ x • r • derivVec q w x := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [coords_ofReal_mul, smul_smul, smul_smul]
      congr 1
      field_simp
    rw [hsum, sub_sub] at h
    refine h.trans ?_
    have ht0 : 0 ≤ Real.arcsin (r * ρ) := Real.arcsin_nonneg.mpr h0
    have ht : Real.arcsin (r * ρ) ≤ 2 * r := (arcsin_le_two_mul h0 h1).trans (by nlinarith)
    have ht2 : Real.arcsin (r * ρ) ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ ht0 ht 2
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc 16 * (a : ℝ) * (2 * M) * Real.arcsin (r * ρ) ^ 2
        ≤ 16 * (a : ℝ) * (2 * M) * (2 * r) ^ 2 := by gcongr
      _ = 128 * a * M * r ^ 2 := by ring

end OneSided

/-! ## Step (c): the interpolation operator -/

section Interpolation

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The interpolation nodes: `0` and the vectors of the real standard basis of `ℂ^n`. -/
def nodePt : Option (Fin n ⊕ Fin n) → Fin n → ℂ
  | none => 0
  | some (Sum.inl i) => Pi.single i 1
  | some (Sum.inr i) => Pi.single i Complex.I

/-- The weights of the interpolation operator: `1 - ∑_x ξ_x` at the node `0` and the real
coordinate `ξ_x` at the node `b_x`. -/
def nodeWt (ξ : Fin n → ℂ) : Option (Fin n ⊕ Fin n) → ℝ
  | none => 1 - ∑ x, coords ξ x
  | some x => coords ξ x

/-- The bound `Λ = 1 + 2√(2n)` for the norm of the interpolation operator on the unit
ball. -/
def interpConst (n : ℕ) : ℝ := 1 + 2 * Real.sqrt (2 * n)

lemma nodePt_none : nodePt (none : Option (Fin n ⊕ Fin n)) = 0 := rfl

lemma coords_nodePt_some (x y : Fin n ⊕ Fin n) :
    coords (nodePt (some y)) x = if x = y then 1 else 0 := by
  rcases y with i | i <;> rcases x with k | k <;>
    simp [coords, nodePt, Pi.single_apply, apply_ite Complex.re, apply_ite Complex.im]

/-- The interpolation nodes are in the unit ball. -/
lemma nodePt_mem (p : Option (Fin n ⊕ Fin n)) : ∑ i, Complex.normSq (nodePt p i) ≤ 1 := by
  rcases p with _ | i | i
  · simp [nodePt]
  · simp [nodePt, Pi.single_apply, apply_ite Complex.normSq]
  · simp [nodePt, Pi.single_apply, apply_ite Complex.normSq]

/-- The interpolation operator reproduces affine functions. -/
lemma interp_affine (c : E) (m : Fin n ⊕ Fin n → E) (ξ : Fin n → ℂ) :
    ∑ p, nodeWt ξ p • (c + ∑ x, coords (nodePt p) x • m x) = c + ∑ x, coords ξ x • m x := by
  rw [Fintype.sum_option]
  simp only [nodeWt, nodePt_none, coords_zero, coords_nodePt_some, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero, ite_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, smul_add, Finset.sum_add_distrib, sub_smul, ← Finset.sum_smul]
  abel

/-- On the unit ball, the sum of the absolute values of the weights is at most
`1 + 2√(2n)`. -/
lemma sum_abs_nodeWt_le {ξ : Fin n → ℂ} (hξ : ∑ i, Complex.normSq (ξ i) ≤ 1) :
    ∑ p, |nodeWt ξ p| ≤ interpConst n := by
  have h1 : ∑ x, |coords ξ x| ≤ Real.sqrt (2 * n) := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (∑ x, |coords ξ x|) ^ 2
        ≤ ((Finset.univ : Finset (Fin n ⊕ Fin n)).card : ℝ) * ∑ x, |coords ξ x| ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = 2 * n * ∑ i, Complex.normSq (ξ i) := by
          simp only [sq_abs, sum_coords_sq, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
          push_cast
          ring
      _ ≤ 2 * n := by
          have : (0 : ℝ) ≤ 2 * n := by positivity
          nlinarith
  have h2 : |1 - ∑ x, coords ξ x| ≤ 1 + ∑ x, |coords ξ x| := by
    have h3 := abs_sub (1 : ℝ) (∑ x, coords ξ x)
    have h4 := Finset.abs_sum_le_sum_abs (fun x => coords ξ x) Finset.univ
    rw [abs_one] at h3
    linarith
  rw [Fintype.sum_option]
  simp only [nodeWt]
  unfold interpConst
  linarith

/-- Step (c) of the proof of Lemma 16 in one variable: a function that is `ε`-close on the
unit ball to an affine function is `(1 + Λ) ε`-close to its interpolant. -/
lemma interp_error {Ψ : (Fin n → ℂ) → E} {c : E} {m : Fin n ⊕ Fin n → E} {ε : ℝ}
    (h : ∀ ξ, ∑ i, Complex.normSq (ξ i) ≤ 1 → ‖Ψ ξ - (c + ∑ x, coords ξ x • m x)‖ ≤ ε)
    {ξ : Fin n → ℂ} (hξ : ∑ i, Complex.normSq (ξ i) ≤ 1) :
    ‖Ψ ξ - ∑ p, nodeWt ξ p • Ψ (nodePt p)‖ ≤ (1 + interpConst n) * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h ξ hξ)
  have key : Ψ ξ - ∑ p, nodeWt ξ p • Ψ (nodePt p) =
      (Ψ ξ - (c + ∑ x, coords ξ x • m x)) -
        ∑ p, nodeWt ξ p • (Ψ (nodePt p) - (c + ∑ x, coords (nodePt p) x • m x)) := by
    simp only [smul_sub, Finset.sum_sub_distrib, interp_affine]
    abel
  rw [key]
  have hsum : ‖∑ p, nodeWt ξ p • (Ψ (nodePt p) - (c + ∑ x, coords (nodePt p) x • m x))‖ ≤
      interpConst n * ε := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ => ?_).trans
      ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (sum_abs_nodeWt_le hξ) hε))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h _ (nodePt_mem p)) (abs_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  linarith [h ξ hξ]

/-- Step (c) of the proof of Lemma 16 in two variables:
`Φ - I_A I_B Φ = (Φ - I_A Φ) + I_A (Φ - I_B Φ)`. -/
lemma interp2_error {n₁ n₂ : ℕ} {Φ : (Fin n₁ → ℂ) → (Fin n₂ → ℂ) → E} {ε₁ ε₂ : ℝ}
    (h₁ : ∀ ξ ζ, ∑ i, Complex.normSq (ξ i) ≤ 1 → ∑ i, Complex.normSq (ζ i) ≤ 1 →
      ‖Φ ξ ζ - ∑ p, nodeWt ξ p • Φ (nodePt p) ζ‖ ≤ ε₁)
    (h₂ : ∀ ξ ζ, ∑ i, Complex.normSq (ξ i) ≤ 1 → ∑ i, Complex.normSq (ζ i) ≤ 1 →
      ‖Φ ξ ζ - ∑ q, nodeWt ζ q • Φ ξ (nodePt q)‖ ≤ ε₂)
    {ξ : Fin n₁ → ℂ} {ζ : Fin n₂ → ℂ} (hξ : ∑ i, Complex.normSq (ξ i) ≤ 1)
    (hζ : ∑ i, Complex.normSq (ζ i) ≤ 1) :
    ‖Φ ξ ζ - ∑ p, ∑ q, (nodeWt ξ p * nodeWt ζ q) • Φ (nodePt p) (nodePt q)‖ ≤
      ε₁ + interpConst n₁ * ε₂ := by
  have hε₂ : 0 ≤ ε₂ := (norm_nonneg _).trans (h₂ ξ ζ hξ hζ)
  have key : Φ ξ ζ - ∑ p, ∑ q, (nodeWt ξ p * nodeWt ζ q) • Φ (nodePt p) (nodePt q) =
      (Φ ξ ζ - ∑ p, nodeWt ξ p • Φ (nodePt p) ζ) +
        ∑ p, nodeWt ξ p • (Φ (nodePt p) ζ - ∑ q, nodeWt ζ q • Φ (nodePt p) (nodePt q)) := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    abel
  rw [key]
  have hsum : ‖∑ p, nodeWt ξ p •
      (Φ (nodePt p) ζ - ∑ q, nodeWt ζ q • Φ (nodePt p) (nodePt q))‖ ≤ interpConst n₁ * ε₂ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ => ?_).trans
      ((Finset.sum_mul _ _ _).symm.le.trans
        (mul_le_mul_of_nonneg_right (sum_abs_nodeWt_le hξ) hε₂))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h₂ _ ζ (nodePt_mem p) hζ) (abs_nonneg _)
  refine (norm_add_le _ _).trans ?_
  linarith [h₁ ξ ζ hξ hζ]

end Interpolation

/-! ## Biaffine polynomials and the exchange of the two groups of variables -/

section Biaffine

open MvPolynomial

variable {n₁ n₂ : ℕ}

/-- `q` has degree at most `d` in the coordinates of the first vector and at most `e` in the
coordinates of the second vector. -/
def HasBidegLE (q : RPoly n₁ n₂) (d e : ℕ) : Prop :=
  ∀ s ∈ q.support, (∑ x : Fin n₁ ⊕ Fin n₁, s (Sum.inl x)) ≤ d ∧
    (∑ y : Fin n₂ ⊕ Fin n₂, s (Sum.inr y)) ≤ e

lemma hasBidegLE_C (c : ℝ) : HasBidegLE (C c : RPoly n₁ n₂) 0 0 := by
  intro s hs
  have h0 : s = 0 := by
    classical
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hs) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  simp

lemma hasBidegLE_X_inl (x : Fin n₁ ⊕ Fin n₁) :
    HasBidegLE (X (Sum.inl x) : RPoly n₁ n₂) 1 0 := by
  intro s hs
  have h0 : s = Finsupp.single (Sum.inl x) 1 := by
    classical
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hs) (by rw [coeff_X', if_neg (Ne.symm h)])
  subst h0
  simp [Finsupp.single_apply]

lemma hasBidegLE_X_inr (y : Fin n₂ ⊕ Fin n₂) :
    HasBidegLE (X (Sum.inr y) : RPoly n₁ n₂) 0 1 := by
  intro s hs
  have h0 : s = Finsupp.single (Sum.inr y) 1 := by
    classical
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hs) (by rw [coeff_X', if_neg (Ne.symm h)])
  subst h0
  simp [Finsupp.single_apply]

lemma HasBidegLE.mono {q : RPoly n₁ n₂} {d e d' e' : ℕ} (h : HasBidegLE q d e) (hd : d ≤ d')
    (he : e ≤ e') : HasBidegLE q d' e' :=
  fun s hs => ⟨(h s hs).1.trans hd, (h s hs).2.trans he⟩

lemma HasBidegLE.add {p q : RPoly n₁ n₂} {d e : ℕ} (hp : HasBidegLE p d e)
    (hq : HasBidegLE q d e) : HasBidegLE (p + q) d e := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
  · exact hp s h
  · exact hq s h

lemma HasBidegLE.sub {p q : RPoly n₁ n₂} {d e : ℕ} (hp : HasBidegLE p d e)
    (hq : HasBidegLE q d e) : HasBidegLE (p - q) d e := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_sub _ p q hs) with h | h
  · exact hp s h
  · exact hq s h

lemma HasBidegLE.mul {p q : RPoly n₁ n₂} {d e d' e' : ℕ} (hp : HasBidegLE p d e)
    (hq : HasBidegLE q d' e') : HasBidegLE (p * q) (d + d') (e + e') := by
  classical
  intro s hs
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hs)
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]
  exact ⟨add_le_add (hp s₁ hs₁).1 (hq s₂ hs₂).1, add_le_add (hp s₁ hs₁).2 (hq s₂ hs₂).2⟩

lemma hasBidegLE_sum {ι : Type*} (t : Finset ι) {f : ι → RPoly n₁ n₂} {d e : ℕ}
    (h : ∀ i ∈ t, HasBidegLE (f i) d e) : HasBidegLE (∑ i ∈ t, f i) d e := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro s hs
    simp at hs
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The weights `nodeWt ξ p` as polynomials in the real coordinates of `ξ`. -/
def wtPolyL : Option (Fin n₁ ⊕ Fin n₁) → RPoly n₁ n₂
  | none => C 1 - ∑ x, X (Sum.inl x)
  | some x => X (Sum.inl x)

/-- The weights `nodeWt ζ q` as polynomials in the real coordinates of `ζ`. -/
def wtPolyR : Option (Fin n₂ ⊕ Fin n₂) → RPoly n₁ n₂
  | none => C 1 - ∑ y, X (Sum.inr y)
  | some y => X (Sum.inr y)

lemma eval_wtPolyL (ξ : Fin n₁ → ℂ) (ζ : Fin n₂ → ℂ) (p : Option (Fin n₁ ⊕ Fin n₁)) :
    eval (realCoords ξ ζ) (wtPolyL p) = nodeWt ξ p := by
  rcases p with _ | x <;> simp [wtPolyL, nodeWt, realCoords_eq]

lemma eval_wtPolyR (ξ : Fin n₁ → ℂ) (ζ : Fin n₂ → ℂ) (q : Option (Fin n₂ ⊕ Fin n₂)) :
    eval (realCoords ξ ζ) (wtPolyR q) = nodeWt ζ q := by
  rcases q with _ | y <;> simp [wtPolyR, nodeWt, realCoords_eq]

lemma hasBidegLE_wtPolyL (p : Option (Fin n₁ ⊕ Fin n₁)) :
    HasBidegLE (wtPolyL p : RPoly n₁ n₂) 1 0 := by
  rcases p with _ | x
  · exact ((hasBidegLE_C 1).mono (Nat.zero_le 1) le_rfl).sub
      (hasBidegLE_sum _ fun x _ => hasBidegLE_X_inl x)
  · exact hasBidegLE_X_inl x

lemma hasBidegLE_wtPolyR (q : Option (Fin n₂ ⊕ Fin n₂)) :
    HasBidegLE (wtPolyR q : RPoly n₁ n₂) 0 1 := by
  rcases q with _ | y
  · exact ((hasBidegLE_C 1).mono le_rfl (Nat.zero_le 1)).sub
      (hasBidegLE_sum _ fun y _ => hasBidegLE_X_inr y)
  · exact hasBidegLE_X_inr y

/-- The biaffine polynomial `∑_{p,q} c_{p,q} λ_p(ξ) λ_q(ζ)`: the interpolant in both variables
of a function with the values `c p q` at the pairs of nodes. -/
def interpPoly (c : Option (Fin n₁ ⊕ Fin n₁) → Option (Fin n₂ ⊕ Fin n₂) → ℝ) : RPoly n₁ n₂ :=
  ∑ p, ∑ q, C (c p q) * (wtPolyL p * wtPolyR q)

lemma isBiaffine_interpPoly (c : Option (Fin n₁ ⊕ Fin n₁) → Option (Fin n₂ ⊕ Fin n₂) → ℝ) :
    IsBiaffine (interpPoly c) :=
  hasBidegLE_sum _ fun p _ => hasBidegLE_sum _ fun q _ =>
    (hasBidegLE_C (c p q)).mul ((hasBidegLE_wtPolyL p).mul (hasBidegLE_wtPolyR q))

lemma eval_interpPoly (c : Option (Fin n₁ ⊕ Fin n₁) → Option (Fin n₂ ⊕ Fin n₂) → ℝ)
    (ξ : Fin n₁ → ℂ) (ζ : Fin n₂ → ℂ) :
    eval (realCoords ξ ζ) (interpPoly c) = ∑ p, ∑ q, (nodeWt ξ p * nodeWt ζ q) * c p q := by
  unfold interpPoly
  simp only [map_sum, map_mul, eval_C, eval_wtPolyL, eval_wtPolyR]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-- The polynomial with the two groups of variables exchanged. -/
def swapPoly (q : RPoly n₁ n₂) : RPoly n₂ n₁ := rename Sum.swap q

lemma eval_swapPoly (u : Fin n₁ → ℂ) (v : Fin n₂ → ℂ) (q : RPoly n₁ n₂) :
    eval (realCoords v u) (swapPoly q) = eval (realCoords u v) q := by
  have h : realCoords v u ∘ Sum.swap = realCoords u v := by
    funext z
    rcases z with x | y <;> rfl
  unfold swapPoly
  rw [eval_rename, h]

lemma isBihomogeneous_swapPoly {q : RPoly n₁ n₂} {a b : ℕ} (h : IsBihomogeneous q a b) :
    IsBihomogeneous (swapPoly q) b a := by
  classical
  have hinj : Function.Injective (Sum.swap : RVar n₁ n₂ → RVar n₂ n₁) :=
    Sum.swap_leftInverse.injective
  intro s hs
  unfold swapPoly at hs
  rw [support_rename_of_injective hinj, Finset.mem_image] at hs
  obtain ⟨s', hs', rfl⟩ := hs
  obtain ⟨h1, h2⟩ := h s' hs'
  refine ⟨?_, ?_⟩
  · rw [← h2]
    exact Finset.sum_congr rfl fun y _ => Finsupp.mapDomain_apply hinj s' (Sum.inr y)
  · rw [← h1]
    exact Finset.sum_congr rfl fun x _ => Finsupp.mapDomain_apply hinj s' (Sum.inl x)

end Biaffine

/-! ## The interpolation error in each of the two variables -/

section TwoSided

variable {n₁ n₂ N : ℕ}

/-- Steps (a) to (c) of the proof of Lemma 16 in the first variable: for `‖ξ‖ ≤ 1` and
`‖ζ‖ ≤ 1`, the vector `Q(u_ξ, v_ζ)` differs from its interpolant in `ξ` by at most
`(1 + Λ₁) · 128 a (√2 s) r²`. -/
lemma interp_error_left (hB : TrigBernsteinStatement) {a b : ℕ} (ha : 1 ≤ a)
    (Q : Fin N → RPoly (n₁ + 1) (n₂ + 1)) (hQ : ∀ j, IsBihomogeneous (Q j) a b)
    {r s : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hra : r ≤ 1 / a) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbound : ∀ (u : Fin (n₁ + 1) → ℂ) (v : Fin (n₂ + 1) → ℂ), IsUnitVec u → IsUnitVec v →
      euclNorm (fun j => MvPolynomial.eval (realCoords u v) (Q j)) ≤
        vecNorm (filterVec r u) * vecNorm (filterVec s v) + Real.sqrt 2 * r * s)
    {ξ : Fin n₁ → ℂ} {ζ : Fin n₂ → ℂ} (hξ : ∑ i, Complex.normSq (ξ i) ≤ 1)
    (hζ : ∑ i, Complex.normSq (ζ i) ≤ 1) :
    ‖(euclVec fun j => MvPolynomial.eval (realCoords (capVec r ξ) (capVec s ζ)) (Q j)) -
        ∑ p, nodeWt ξ p • euclVec fun j =>
          MvPolynomial.eval (realCoords (capVec r (nodePt p)) (capVec s ζ)) (Q j)‖ ≤
      (1 + interpConst n₁) * (128 * a * (Real.sqrt 2 * s) * r ^ 2) := by
  have hS : 0 ≤ ∑ i, Complex.normSq (ζ i) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hsζ : s ^ 2 * ∑ i, Complex.normSq (ζ i) ≤ 1 := by
    have h1 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
    nlinarith
  have hcap : IsUnitVec (capVec s ζ) := (isUnitVec_iff _).mpr (sum_normSq_capVec hsζ)
  have hM : 0 < Real.sqrt 2 * s := by positivity
  have hQu : ∀ u : Fin (n₁ + 1) → ℂ, IsUnitVec u →
      ‖euclVec fun j => MvPolynomial.eval (Sum.elim (coords u) (coords (capVec s ζ))) (Q j)‖ ≤
        Real.sqrt 2 * s * (vecNorm (filterVec r u) + r) := by
    intro u hu
    rw [norm_euclVec]
    have h1 := hbound u (capVec s ζ) hu hcap
    have h2 := vecNorm_filterVec_capVec_le hs.le hζ hsζ
    have h3 : 0 ≤ vecNorm (filterVec r u) := Real.sqrt_nonneg _
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    rw [realCoords_eq] at h1
    linarith
  exact interp_error (Ψ := fun ξ => euclVec fun j =>
      MvPolynomial.eval (realCoords (capVec r ξ) (capVec s ζ)) (Q j))
    (fun ξ hξ => cap_affine_approx hB Q ha (fun j t ht => (hQ j t ht).1) (coords (capVec s ζ))
      hr hr1 hra hM hQu hξ) hξ

/-- Steps (a) to (c) of the proof of Lemma 16 in the second variable, obtained from
`interp_error_left` by exchanging the two groups of variables. -/
lemma interp_error_right (hB : TrigBernsteinStatement) {a b : ℕ} (hb : 1 ≤ b)
    (Q : Fin N → RPoly (n₁ + 1) (n₂ + 1)) (hQ : ∀ j, IsBihomogeneous (Q j) a b)
    {r s : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hsb : s ≤ 1 / b)
    (hbound : ∀ (u : Fin (n₁ + 1) → ℂ) (v : Fin (n₂ + 1) → ℂ), IsUnitVec u → IsUnitVec v →
      euclNorm (fun j => MvPolynomial.eval (realCoords u v) (Q j)) ≤
        vecNorm (filterVec r u) * vecNorm (filterVec s v) + Real.sqrt 2 * r * s)
    {ξ : Fin n₁ → ℂ} {ζ : Fin n₂ → ℂ} (hξ : ∑ i, Complex.normSq (ξ i) ≤ 1)
    (hζ : ∑ i, Complex.normSq (ζ i) ≤ 1) :
    ‖(euclVec fun j => MvPolynomial.eval (realCoords (capVec r ξ) (capVec s ζ)) (Q j)) -
        ∑ q, nodeWt ζ q • euclVec fun j =>
          MvPolynomial.eval (realCoords (capVec r ξ) (capVec s (nodePt q))) (Q j)‖ ≤
      (1 + interpConst n₂) * (128 * b * (Real.sqrt 2 * r) * s ^ 2) := by
  have h := interp_error_left hB hb (fun j => swapPoly (Q j))
    (fun j => isBihomogeneous_swapPoly (hQ j)) hs hs1 hsb hr hr1
    (fun v u hv hu => by
      simp only [eval_swapPoly]
      have h1 := hbound u v hu hv
      linarith) hζ hξ
  simpa only [eval_swapPoly] using h

/-- The two interpolation errors, divided by `rs`, add up to `C η`. -/
lemma final_arith {a b η L₁ L₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hη : 0 < η) :
    (η / a * (η / b))⁻¹ * ((1 + L₁) * (128 * a * (Real.sqrt 2 * (η / b)) * (η / a) ^ 2) +
      L₁ * ((1 + L₂) * (128 * b * (Real.sqrt 2 * (η / a)) * (η / b) ^ 2))) =
    128 * Real.sqrt 2 * ((1 + L₁) + L₁ * (1 + L₂)) * η := by
  field_simp

end TwoSided

end BiaffineApprox

open BiaffineApprox in
/-- **Lemma 16** (`lem:biaffine-approx`), proved from Lemma 15 (`TrigBernsteinStatement`).
Let `d_A = n₁ + 1`, `d_B = n₂ + 1`, `a, b ≥ 1`, `0 < η ≤ 1/2`, `r = η/a` and `s = η/b`. Let `Q`
be a finite vector of real polynomials, homogeneous of degree `a` in `u` and of degree `b` in
`v`, with `‖Q(u,v)‖ ≤ ‖F_r u‖ ‖F_s v‖ + √2 r s` for all unit vectors `u`, `v`, and put
`Φ(ξ,ζ) = Q(u_ξ, v_ζ)/(rs)` on `K`. Then there is a vector `Π` of biaffine polynomials with
`‖Φ - Π‖_{∞,K} ≤ C η`. The constant is `C = 128 √2 ((1 + Λ₁) + Λ₁ (1 + Λ₂))` with
`Λ_i = 1 + 2√(2 n_i)`; it depends only on `(n₁, n₂)`. -/
theorem biaffine_approx_of_bernstein (hB : TrigBernsteinStatement) (n₁ n₂ : ℕ) :
    ∃ C : ℝ, ApproxConst n₁ n₂ C := by
  refine ⟨128 * Real.sqrt 2 *
    ((1 + interpConst n₁) + interpConst n₁ * (1 + interpConst n₂)), ?_⟩
  intro a b ha hb η hη hη2 N Q hQ hbound
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have hr : 0 < η / a := div_pos hη ha0
  have hs : 0 < η / b := div_pos hη hb0
  have hra : η / a ≤ 1 / a := div_le_div_of_nonneg_right (by linarith) ha0.le
  have hsb : η / b ≤ 1 / b := div_le_div_of_nonneg_right (by linarith) hb0.le
  have hr1 : η / a ≤ 1 := hra.trans ((div_le_one ha0).mpr ha1)
  have hs1 : η / b ≤ 1 := hsb.trans ((div_le_one hb0).mpr hb1)
  have hrs : 0 < η / a * (η / b) := mul_pos hr hs
  refine ⟨fun j => interpPoly fun p q => MvPolynomial.eval
    (realCoords (capVec (η / a) (nodePt p)) (capVec (η / b) (nodePt q))) (Q j) /
      (η / a * (η / b)), fun j => isBiaffine_interpPoly _, ?_⟩
  rintro ⟨ξ, ζ⟩ ⟨hξ, hζ⟩
  have h := interp2_error (Φ := fun ξ ζ => euclVec fun j =>
      MvPolynomial.eval (realCoords (capVec (η / a) ξ) (capVec (η / b) ζ)) (Q j))
    (fun ξ ζ hξ hζ => interp_error_left hB ha Q hQ hr hr1 hra hs hs1 hbound hξ hζ)
    (fun ξ ζ hξ hζ => interp_error_right hB hb Q hQ hr hr1 hs hs1 hsb hbound hξ hζ) hξ hζ
  have hvec : (euclVec fun j =>
      MvPolynomial.eval (realCoords (capVec (η / a) ξ) (capVec (η / b) ζ)) (Q j) /
        (η / a * (η / b)) -
      MvPolynomial.eval (realCoords ξ ζ) (interpPoly fun p q => MvPolynomial.eval
        (realCoords (capVec (η / a) (nodePt p)) (capVec (η / b) (nodePt q))) (Q j) /
          (η / a * (η / b)))) =
      (η / a * (η / b))⁻¹ • ((euclVec fun j =>
        MvPolynomial.eval (realCoords (capVec (η / a) ξ) (capVec (η / b) ζ)) (Q j)) -
        ∑ p, ∑ q, (nodeWt ξ p * nodeWt ζ q) • euclVec fun j => MvPolynomial.eval
          (realCoords (capVec (η / a) (nodePt p)) (capVec (η / b) (nodePt q))) (Q j)) := by
    simp only [eval_interpPoly]
    exact euclVec_interp _ _ _ _ _ _
  rw [← norm_euclVec, hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrs),
    ← final_arith ha0 hb0 hη]
  exact mul_le_mul_of_nonneg_left h (inv_pos.mpr hrs).le

end PPTBose
