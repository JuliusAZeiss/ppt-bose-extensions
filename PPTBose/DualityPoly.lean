import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import PPTBose.AppendixLowerDefs
import PPTBose.Duality

/-!
# Lemma 13: dual sum-of-squares certificates

`duality_sos` is Lemma 13 (`lem:duality`) of the paper. The operator side is
`exists_dual_certificate` in `PPTBose.Duality`: for `t` below the minimum of `Tr(Vρ)` over
`D^all_{a,b}` there are operators `B_S` with `p_V(u,v) - t = ∑_S ‖B_S Ψ_S‖²` on unit vectors,
where `Ψ_S` is `u^{⊗a} ⊗ v^{⊗b}` with the factors in `S` conjugated. This file turns the
right-hand side into a sum of squares of real polynomials:

* every entry of `B_S Ψ_S` is the value of a polynomial with complex coefficients in the real
  and imaginary parts of the entries of `u` and `v` (`certPoly`, `eval_certPoly`), homogeneous
  of degree `a` in the coordinates of `u` and of degree `b` in those of `v`
  (`certPoly_homogeneous`);
* the real and imaginary parts of such a polynomial are real polynomials (`reP`, `imP`) with
  the same supports, hence with the same bidegree.
-/

open scoped ComplexOrder
open Matrix MvPolynomial

noncomputable section

namespace PPTBose

/-! ### Real and imaginary parts of complex polynomials -/

section parts

variable {σ : Type*}

/-- The polynomial whose coefficients are the real parts of the coefficients of `q`. -/
def reP (q : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ q.support, monomial s (q.coeff s).re

/-- The polynomial whose coefficients are the imaginary parts of the coefficients of `q`. -/
def imP (q : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ q.support, monomial s (q.coeff s).im

lemma support_sum_monomial_subset (q : MvPolynomial σ ℂ) (c : (σ →₀ ℕ) → ℝ) :
    (∑ s ∈ q.support, monomial s (c s)).support ⊆ q.support := by
  classical
  intro d hd
  rw [mem_support_iff, coeff_sum] at hd
  by_contra hnot
  apply hd
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [coeff_monomial, if_neg]
  rintro rfl
  exact hnot hs

lemma support_reP_subset (q : MvPolynomial σ ℂ) : (reP q).support ⊆ q.support :=
  support_sum_monomial_subset q _

lemma support_imP_subset (q : MvPolynomial σ ℂ) : (imP q).support ⊆ q.support :=
  support_sum_monomial_subset q _

lemma eval_sum_monomial (ξ : σ → ℝ) (q : MvPolynomial σ ℂ) (c : (σ →₀ ℕ) → ℝ) :
    eval ξ (∑ s ∈ q.support, monomial s (c s)) =
      ∑ s ∈ q.support, c s * ∏ i ∈ s.support, ξ i ^ s i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval_monomial]
  rfl

lemma eval_ofReal (ξ : σ → ℝ) (q : MvPolynomial σ ℂ) :
    eval (fun k => (ξ k : ℂ)) q =
      ∑ s ∈ q.support, q.coeff s * ((∏ i ∈ s.support, ξ i ^ s i : ℝ) : ℂ) := by
  rw [eval_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  push_cast
  rfl

/-- At real points, `reP q` takes the real part of the value of `q`. -/
lemma eval_reP (ξ : σ → ℝ) (q : MvPolynomial σ ℂ) :
    eval ξ (reP q) = (eval (fun k => (ξ k : ℂ)) q).re := by
  rw [reP, eval_sum_monomial, eval_ofReal, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.re_mul_ofReal]

/-- At real points, `imP q` takes the imaginary part of the value of `q`. -/
lemma eval_imP (ξ : σ → ℝ) (q : MvPolynomial σ ℂ) :
    eval ξ (imP q) = (eval (fun k => (ξ k : ℂ)) q).im := by
  rw [imP, eval_sum_monomial, eval_ofReal, Complex.im_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.im_mul_ofReal]

end parts

/-! ### Bidegrees -/

section bidegree

variable {n₁ n₂ : ℕ}

/-- The weight `(1,0)` for the coordinates of `u` and `(0,1)` for the coordinates of `v`. -/
def biWeight (n₁ n₂ : ℕ) : RVar n₁ n₂ → ℕ × ℕ := Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

lemma weight_biWeight (s : RVar n₁ n₂ →₀ ℕ) :
    Finsupp.weight (biWeight n₁ n₂) s =
      (∑ x : Fin n₁ ⊕ Fin n₁, s (Sum.inl x), ∑ y : Fin n₂ ⊕ Fin n₂, s (Sum.inr y)) := by
  rw [Finsupp.weight_apply,
    Finsupp.sum_fintype s (fun i c => c • biWeight n₁ n₂ i) (fun i => zero_smul ℕ _),
    Fintype.sum_sum_type]
  ext <;> simp [biWeight, Prod.fst_sum, Prod.snd_sum]

/-- A real polynomial whose support lies in the support of a complex polynomial of bidegree
`(a, b)` is bihomogeneous of degrees `(a, b)`. -/
lemma isBihomogeneous_of_support_subset {a b : ℕ} {q : RPoly n₁ n₂}
    {p : MvPolynomial (RVar n₁ n₂) ℂ}
    (hp : p.IsWeightedHomogeneous (biWeight n₁ n₂) (a, b)) (hsub : q.support ⊆ p.support) :
    IsBihomogeneous q a b := by
  intro s hs
  have h := hp (mem_support_iff.mp (hsub hs))
  rw [weight_biWeight] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The linear form `Re u_c + ε Im u_c`: for `ε = i` it is `u_c`, for `ε = -i` its
conjugate. -/
def linA (ε : ℂ) (c : Fin n₁) : MvPolynomial (RVar n₁ n₂) ℂ :=
  X (Sum.inl (Sum.inl c)) + C ε * X (Sum.inl (Sum.inr c))

/-- The linear form `Re v_c + ε Im v_c`. -/
def linB (ε : ℂ) (c : Fin n₂) : MvPolynomial (RVar n₁ n₂) ℂ :=
  X (Sum.inr (Sum.inl c)) + C ε * X (Sum.inr (Sum.inr c))

lemma linA_homogeneous (ε : ℂ) (c : Fin n₁) :
    (linA (n₂ := n₂) ε c).IsWeightedHomogeneous (biWeight n₁ n₂) (1, 0) := by
  have h1 : (X (Sum.inl (Sum.inl c)) : MvPolynomial (RVar n₁ n₂) ℂ).IsWeightedHomogeneous
      (biWeight n₁ n₂) (1, 0) := isWeightedHomogeneous_X ℂ (biWeight n₁ n₂) _
  have h2 : (X (Sum.inl (Sum.inr c)) : MvPolynomial (RVar n₁ n₂) ℂ).IsWeightedHomogeneous
      (biWeight n₁ n₂) (1, 0) := isWeightedHomogeneous_X ℂ (biWeight n₁ n₂) _
  exact h1.add (h2.C_mul ε)

lemma linB_homogeneous (ε : ℂ) (c : Fin n₂) :
    (linB (n₁ := n₁) ε c).IsWeightedHomogeneous (biWeight n₁ n₂) (0, 1) := by
  have h1 : (X (Sum.inr (Sum.inl c)) : MvPolynomial (RVar n₁ n₂) ℂ).IsWeightedHomogeneous
      (biWeight n₁ n₂) (0, 1) := isWeightedHomogeneous_X ℂ (biWeight n₁ n₂) _
  have h2 : (X (Sum.inr (Sum.inr c)) : MvPolynomial (RVar n₁ n₂) ℂ).IsWeightedHomogeneous
      (biWeight n₁ n₂) (0, 1) := isWeightedHomogeneous_X ℂ (biWeight n₁ n₂) _
  exact h1.add (h2.C_mul ε)

/-- The coefficient `-i` on the copies in `S` and `i` on the other copies. -/
def epsOn {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) : ℂ :=
  if i ∈ S then -Complex.I else Complex.I

lemma eval_linA_epsOn {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) (u : Fin n₁ → ℂ)
    (v : Fin n₂ → ℂ) (c : Fin n₁) :
    eval (fun k => ((realCoords u v k : ℝ) : ℂ)) (linA (epsOn S i) c) = conjOn S u i c := by
  by_cases hi : i ∈ S
  · simp only [linA, epsOn, conjOn, hi, if_true, map_add, map_mul, eval_X, eval_C, realCoords,
      Sum.elim_inl, Sum.elim_inr, Pi.star_apply]
    apply Complex.ext <;> simp
  · simp only [linA, epsOn, conjOn, hi, if_false, map_add, map_mul, eval_X, eval_C, realCoords,
      Sum.elim_inl, Sum.elim_inr]
    apply Complex.ext <;> simp

lemma eval_linB_epsOn {ι : Type*} [DecidableEq ι] (S : Finset ι) (j : ι) (u : Fin n₁ → ℂ)
    (v : Fin n₂ → ℂ) (c : Fin n₂) :
    eval (fun k => ((realCoords u v k : ℝ) : ℂ)) (linB (epsOn S j) c) = conjOn S v j c := by
  by_cases hj : j ∈ S
  · simp only [linB, epsOn, conjOn, hj, if_true, map_add, map_mul, eval_X, eval_C, realCoords,
      Sum.elim_inl, Sum.elim_inr, Pi.star_apply]
    apply Complex.ext <;> simp
  · simp only [linB, epsOn, conjOn, hj, if_false, map_add, map_mul, eval_X, eval_C, realCoords,
      Sum.elim_inl, Sum.elim_inr]
    apply Complex.ext <;> simp

end bidegree

/-! ### The polynomials of a dual certificate -/

variable {dA dB a b : ℕ}

/-- The entry `x` of `B Ψ_S` as a polynomial in the real coordinates of `u` and `v`. -/
def certPoly (B : Op dA dB a b) (S₁ : Finset (Fin a)) (S₂ : Finset (Fin b))
    (x : (Fin a → Fin dA) × (Fin b → Fin dB)) : MvPolynomial (RVar dA dB) ℂ :=
  ∑ P : (Fin a → Fin dA) × (Fin b → Fin dB), C (B x P) *
    ((∏ i, linA (epsOn S₁ i) (P.1 i)) * ∏ j, linB (epsOn S₂ j) (P.2 j))

lemma certPoly_homogeneous (B : Op dA dB a b) (S₁ : Finset (Fin a)) (S₂ : Finset (Fin b))
    (x : (Fin a → Fin dA) × (Fin b → Fin dB)) :
    (certPoly B S₁ S₂ x).IsWeightedHomogeneous (biWeight dA dB) (a, b) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun P _ => ?_
  refine IsWeightedHomogeneous.C_mul ?_ _
  have hA : (∏ i, linA (n₂ := dB) (epsOn S₁ i) (P.1 i)).IsWeightedHomogeneous
      (biWeight dA dB) (a, 0) := by
    have h := IsWeightedHomogeneous.prod Finset.univ
      (fun i => linA (n₂ := dB) (epsOn S₁ i) (P.1 i)) (fun _ => ((1, 0) : ℕ × ℕ))
      (w := biWeight dA dB) (fun i _ => linA_homogeneous _ _)
    simpa using h
  have hB : (∏ j, linB (n₁ := dA) (epsOn S₂ j) (P.2 j)).IsWeightedHomogeneous
      (biWeight dA dB) (0, b) := by
    have h := IsWeightedHomogeneous.prod Finset.univ
      (fun j => linB (n₁ := dA) (epsOn S₂ j) (P.2 j)) (fun _ => ((0, 1) : ℕ × ℕ))
      (w := biWeight dA dB) (fun j _ => linB_homogeneous _ _)
    simpa using h
  have h := hA.mul hB
  simpa using h

lemma eval_certPoly (B : Op dA dB a b) (S₁ : Finset (Fin a)) (S₂ : Finset (Fin b))
    (x : (Fin a → Fin dA) × (Fin b → Fin dB)) (u : Fin dA → ℂ) (v : Fin dB → ℂ) :
    eval (fun k => ((realCoords u v k : ℝ) : ℂ)) (certPoly B S₁ S₂ x) =
      (B *ᵥ prodVec (conjOn S₁ u) (conjOn S₂ v)) x := by
  simp only [certPoly, map_sum, map_mul, map_prod, eval_C, eval_linA_epsOn, eval_linB_epsOn,
    mulVec, dotProduct, prodVec]

/-- The index set of the family of real polynomials: a cut `S`, an entry `x`, and a flag for
the real or the imaginary part. -/
abbrev CertIdx (dA dB a b : ℕ) :=
  (Finset (Fin a) × Finset (Fin b)) × ((Fin a → Fin dA) × (Fin b → Fin dB)) × Bool

/-- The real and imaginary parts of the polynomials `certPoly (B S) S x`. -/
def certFamily (B : Finset (Fin a) × Finset (Fin b) → Op dA dB a b)
    (t : CertIdx dA dB a b) : RPoly dA dB :=
  cond t.2.2 (imP (certPoly (B t.1) t.1.1 t.1.2 t.2.1))
    (reP (certPoly (B t.1) t.1.1 t.1.2 t.2.1))

lemma certFamily_bihomogeneous (B : Finset (Fin a) × Finset (Fin b) → Op dA dB a b)
    (t : CertIdx dA dB a b) : IsBihomogeneous (certFamily B t) a b := by
  obtain ⟨S, x, _ | _⟩ := t
  · exact isBihomogeneous_of_support_subset (certPoly_homogeneous _ _ _ _)
      (support_reP_subset _)
  · exact isBihomogeneous_of_support_subset (certPoly_homogeneous _ _ _ _)
      (support_imP_subset _)

lemma sum_sq_eval_certFamily (B : Finset (Fin a) × Finset (Fin b) → Op dA dB a b)
    (u : Fin dA → ℂ) (v : Fin dB → ℂ) :
    ∑ t : CertIdx dA dB a b, eval (realCoords u v) (certFamily B t) ^ 2 =
      ∑ S, ∑ x, Complex.normSq ((B S *ᵥ prodVec (conjOn S.1 u) (conjOn S.2 v)) x) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  simp only [certFamily, cond_true, cond_false, eval_reP, eval_imP, eval_certPoly]
  rw [Complex.normSq_apply]
  ring

/-- **Lemma 13** (`lem:duality`). Let `V` be Hermitian and let `μ` be a lower bound on
`Tr(Vρ)` over `ρ ∈ D^all_{a,b}`. For every `δ > 0` there is a finite vector `Q` of real
polynomials, homogeneous of degree `a` in `u` and of degree `b` in `v`, with
`p_V(u,v) - μ + δ = ‖Q(u,v)‖²` for all unit vectors `u`, `v`. -/
theorem duality_sos (ha : 1 ≤ a) (hb : 1 ≤ b) (V : Op₁ dA dB) (hV : V.IsHermitian) (μ : ℝ)
    (hμ : ∀ ρ ∈ Dall dA dB a b, μ ≤ ((V * ρ).trace).re) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (Q : Fin N → RPoly dA dB), (∀ j, IsBihomogeneous (Q j) a b) ∧
      ∀ (u : Fin dA → ℂ) (v : Fin dB → ℂ), IsUnitVec u → IsUnitVec v →
        pW V u v - μ + δ = ∑ j, MvPolynomial.eval (realCoords u v) (Q j) ^ 2 := by
  obtain ⟨B, hB⟩ := exists_dual_certificate (Nat.lt_of_lt_of_le Nat.zero_lt_one ha)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hb) hV hμ (show μ - δ < μ by linarith)
  refine ⟨Fintype.card (CertIdx dA dB a b),
    fun j => certFamily B ((Fintype.equivFin (CertIdx dA dB a b)).symm j),
    fun j => certFamily_bihomogeneous B _, fun u v hu hv => ?_⟩
  rw [Equiv.sum_comp (Fintype.equivFin (CertIdx dA dB a b)).symm
    (fun t => eval (realCoords u v) (certFamily B t) ^ 2), sum_sq_eval_certFamily,
    ← hB u v hu hv]
  ring

end PPTBose
