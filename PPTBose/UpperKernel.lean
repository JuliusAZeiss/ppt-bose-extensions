import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Algebra.MvPolynomial.Funext
import PPTBose.UpperShift
import PPTBose.SphereCubature

/-!
# Localisation kernels as polynomials in `u`, `ū`, `v`, `v̄` (Appendix A)

The kernel `K_l(u, c) = g_l(u · c)²` of Lemma 10, with `u · c = Re⟨c, u⟩` the real inner product
of `ℂ^d = ℝ^{2d}`, and the fourth power `‖u - c‖⁴`, as elements of `BPoly dA dB`. Everything is
stated for one party at a time, with the variables of the party given as two families `U`, `Ub`
(`U = polU`, `Ub = polUbar` for the first party and `U = polV`, `Ub = polVbar` for the second).

* `eq_of_evalB_eq`: two polynomials with the same values at all vectors `u`, `v` are equal.
* `realVec`, `cplxVec`: the identification `ℂ^d = ℝ^{2d}` (`inner_realVec`, `norm_sq_realVec`).
* `dotS`, `kerS`, `ndS`, `nsS`, `embS`: the polynomials `u · c`, `g(u · c)`, `‖u - c‖²`, `‖u‖²`,
  and real polynomials in the real coordinates of `u`; their values, conjugates and degrees.
* `avg_kernel_mass`, `avg_kernel_fourth`: averaged over the points of a cubature formula of the
  sphere, the kernel and the kernel times `‖u - c‖⁴` are `1` and `β` modulo `‖u‖² - 1`, as
  polynomials. This is Eq. (kernel-poly-id) of the paper with the integral over the centre
  replaced by a finite average.
-/

open scoped ComplexOrder
open Matrix MvPolynomial MeasureTheory

noncomputable section

namespace PPTBose

variable {dA dB : ℕ}

/-! ### Real scalars -/

/-- Complex conjugation of polynomials as a homomorphism of real algebras. -/
def conjBAlg : BPoly dA dB →ₐ[ℝ] BPoly dA dB :=
  { conjBHom with
    commutes' := fun r => by
      show conjB (algebraMap ℝ (BPoly dA dB) r) = algebraMap ℝ (BPoly dA dB) r
      rw [MvPolynomial.algebraMap_apply, conjB_C]
      simp }

lemma conjBAlg_apply (f : BPoly dA dB) : conjBAlg f = conjB f := rfl

/-- Evaluation at `u`, `v` as a homomorphism of real algebras. -/
def evalBR (u : Fin dA → ℂ) (v : Fin dB → ℂ) : BPoly dA dB →ₐ[ℝ] ℂ :=
  (evalB u v).restrictScalars ℝ

lemma evalBR_apply (u : Fin dA → ℂ) (v : Fin dB → ℂ) (f : BPoly dA dB) :
    evalBR u v f = evalB u v f := rfl

lemma wdeg_smul_le {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra S R]
    (w : σ → ℕ) (s : S) (f : MvPolynomial σ R) : wdeg w (s • f) ≤ wdeg w f := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply]
  exact wdeg_C_mul_le w _ f

/-- The degree of `g(x)` for a polynomial `g` in one variable. -/
lemma wdeg_polyAeval_le {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra S R]
    (w : σ → ℕ) (x : MvPolynomial σ R) (g : Polynomial S) :
    wdeg w (Polynomial.aeval x g) ≤ g.natDegree * wdeg w x := by
  rw [Polynomial.aeval_eq_sum_range]
  refine wdeg_sum_le w _ _ _ fun i hi => ?_
  refine (wdeg_smul_le w _ _).trans ((wdeg_pow_le w x i).trans ?_)
  have : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact Nat.mul_le_mul_right _ this

lemma wdeg_const_weight_le {σ R : Type*} [CommSemiring R] (m : ℕ) (f : MvPolynomial σ R) :
    wdeg (fun _ => m) f ≤ m * f.totalDegree := by
  rw [wdeg_le_iff]
  intro s hs
  have h := MvPolynomial.le_totalDegree hs
  rw [Finsupp.weight_apply]
  calc (s.sum fun i c => c • m) = m * s.sum fun _ e => e := by
        rw [Finsupp.mul_sum]
        exact Finsupp.sum_congr fun i _ => by rw [smul_eq_mul, mul_comm]
    _ ≤ m * f.totalDegree := Nat.mul_le_mul_left _ h

/-! ### Polynomials are determined by their values -/

/-- Two polynomials in `u`, `ū`, `v`, `v̄` that agree at all vectors `u`, `v` are equal. -/
theorem eq_of_evalB_eq {P Q : BPoly dA dB} (h : ∀ u v, evalB u v P = evalB u v Q) : P = Q := by
  have h0 : ∀ u v, evalB u v (P - Q) = 0 := fun u v => by rw [map_sub, h, sub_self]
  have hre : reP (toReal (P - Q)) = 0 := by
    refine MvPolynomial.funext fun t => ?_
    rw [eval_reP, eval_toReal, h0, map_zero]
    simp
  have him : imP (toReal (P - Q)) = 0 := by
    refine MvPolynomial.funext fun t => ?_
    rw [eval_imP, eval_toReal, h0, map_zero]
    simp
  have ht : toReal (P - Q) = 0 := by
    rw [← map_reP_add_imP (toReal (P - Q)), hre, him]
    simp
  have := embRC_toReal (P - Q)
  rw [ht, map_zero] at this
  exact sub_eq_zero.mp this.symm

/-! ### `ℂ^d` as `ℝ^{2d}` -/

section real

variable {d : ℕ}

/-- The real coordinates `(Re x_1, …, Re x_d, Im x_1, …, Im x_d)` of a complex vector. -/
def realVec (x : Fin d → ℂ) : EuclideanSpace ℝ (Fin (d + d)) :=
  WithLp.toLp 2 fun k => Sum.elim (fun i => (x i).re) (fun i => (x i).im) (finSumFinEquiv.symm k)

/-- The complex vector with the real coordinates `y`. -/
def cplxVec (y : EuclideanSpace ℝ (Fin (d + d))) : Fin d → ℂ :=
  fun i => (y (finSumFinEquiv (Sum.inl i)) : ℂ) + (y (finSumFinEquiv (Sum.inr i)) : ℂ) * Complex.I

lemma realVec_apply_inl (x : Fin d → ℂ) (i : Fin d) :
    realVec x (finSumFinEquiv (Sum.inl i)) = (x i).re := by
  simp only [realVec, PiLp.toLp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

lemma realVec_apply_inr (x : Fin d → ℂ) (i : Fin d) :
    realVec x (finSumFinEquiv (Sum.inr i)) = (x i).im := by
  simp only [realVec, PiLp.toLp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

lemma sum_fin_add {M : Type*} [AddCommMonoid M] (f : Fin (d + d) → M) :
    ∑ k, f k = ∑ i : Fin d, f (finSumFinEquiv (Sum.inl i)) +
      ∑ i : Fin d, f (finSumFinEquiv (Sum.inr i)) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]

/-- `u · y = Re⟨c, u⟩` for the complex vector `c` with real coordinates `y`. -/
lemma inner_realVec (x : Fin d → ℂ) (y : EuclideanSpace ℝ (Fin (d + d))) :
    inner ℝ (realVec x) y = (∑ i, star (cplxVec y i) * x i).re := by
  rw [PiLp.inner_apply, sum_fin_add, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [realVec_apply_inl, realVec_apply_inr, RCLike.inner_apply, conj_trivial, cplxVec,
    Complex.mul_re, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  ring

lemma norm_sq_euclidean {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ^ 2 = ∑ k, z k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- `‖x - c‖² = ‖realVec x - y‖²` for the complex vector `c` with real coordinates `y`. -/
lemma norm_sq_realVec_sub (x : Fin d → ℂ) (y : EuclideanSpace ℝ (Fin (d + d))) :
    ‖realVec x - y‖ ^ 2 = ∑ i, ‖x i - cplxVec y i‖ ^ 2 := by
  rw [norm_sq_euclidean, sum_fin_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.sub_apply, PiLp.sub_apply, realVec_apply_inl, realVec_apply_inr, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [cplxVec, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

lemma norm_sq_realVec (x : Fin d → ℂ) : ‖realVec x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [norm_sq_euclidean, sum_fin_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [realVec_apply_inl, realVec_apply_inr, Complex.sq_norm, Complex.normSq_apply]
  ring

end real

/-! ### One party -/

section side

variable {d : ℕ} (U Ub : Fin d → BPoly dA dB)

/-- The polynomial `x · c = Re⟨c, x⟩ = ∑_i (c̄_i x_i + c_i x̄_i)/2` in the variables `x_i = U i`,
`x̄_i = Ub i`. -/
def dotS (c : Fin d → ℂ) : BPoly dA dB :=
  ∑ i, C (1 / 2 : ℂ) * (C (star (c i)) * U i + C (c i) * Ub i)

/-- The kernel root `g(x · c)`. -/
def kerS (g : Polynomial ℝ) (c : Fin d → ℂ) : BPoly dA dB := Polynomial.aeval (dotS U Ub c) g

/-- The polynomial `‖x - c‖² = ∑_i (x_i - c_i)(x̄_i - c̄_i)`. -/
def ndS (c : Fin d → ℂ) : BPoly dA dB := ∑ i, (U i - C (c i)) * (Ub i - C (star (c i)))

/-- The polynomial `‖x‖² = ∑_i x_i x̄_i`. -/
def nsS : BPoly dA dB := ∑ i, U i * Ub i

/-- A real polynomial in the real coordinates `(Re x, Im x)` of `x`, as an element of
`BPoly dA dB`. -/
def embS : MvPolynomial (Fin (d + d)) ℝ →ₐ[ℝ] BPoly dA dB :=
  aeval fun k => Sum.elim (fun i => C (1 / 2 : ℂ) * (U i + Ub i))
    (fun i => C (-Complex.I / 2) * (U i - Ub i)) (finSumFinEquiv.symm k)

/-! #### Values -/

section values

variable {U Ub} {u : Fin dA → ℂ} {v : Fin dB → ℂ} {x : Fin d → ℂ}
  (hU : ∀ i, evalB u v (U i) = x i) (hUb : ∀ i, evalB u v (Ub i) = star (x i))
include hU hUb

lemma evalB_dotS (c : Fin d → ℂ) :
    evalB u v (dotS U Ub c) = (((∑ i, star (c i) * x i).re : ℝ) : ℂ) := by
  simp only [dotS, map_sum, map_mul, map_add, evalB_C, hU, hUb]
  rw [Complex.re_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : c i * star (x i) = (starRingEnd ℂ) (star (c i) * x i) := by
    rw [← Complex.star_def, star_mul', star_star, mul_comm]
  rw [h, Complex.add_conj]
  push_cast
  ring

lemma evalB_kerS (g : Polynomial ℝ) (c : Fin d → ℂ) :
    evalB u v (kerS U Ub g c) = ((g.eval (∑ i, star (c i) * x i).re : ℝ) : ℂ) := by
  rw [kerS, ← evalBR_apply, ← Polynomial.aeval_algHom_apply, evalBR_apply, evalB_dotS hU hUb,
    ← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]

lemma evalB_ndS (c : Fin d → ℂ) :
    evalB u v (ndS U Ub c) = ((∑ i, ‖x i - c i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [ndS, map_sum, map_mul, map_sub, evalB_C, hU, hUb]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← star_sub, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma evalB_nsS : evalB u v (nsS U Ub) = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [nsS, map_sum, map_mul, hU, hUb]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma evalB_embS (h : MvPolynomial (Fin (d + d)) ℝ) :
    evalB u v (embS U Ub h) = ((MvPolynomial.eval (coords (realVec x)) h : ℝ) : ℂ) := by
  rw [← evalBR_apply, embS, comp_aeval_apply]
  have hgen : ∀ k : Fin (d + d), evalBR u v (Sum.elim (fun i => C (1 / 2 : ℂ) * (U i + Ub i))
      (fun i => C (-Complex.I / 2) * (U i - Ub i)) (finSumFinEquiv.symm k)) =
        algebraMap ℝ ℂ (coords (realVec x) k) := by
    intro k
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective k
    rcases j with i | i
    · rw [Equiv.symm_apply_apply, Sum.elim_inl, evalBR_apply, map_mul, map_add, evalB_C, hU i,
        hUb i, coords, realVec_apply_inl, Complex.coe_algebraMap, Complex.star_def,
        Complex.add_conj]
      push_cast
      ring
    · rw [Equiv.symm_apply_apply, Sum.elim_inr, evalBR_apply, map_mul, map_sub, evalB_C, hU i,
        hUb i, coords, realVec_apply_inr, Complex.coe_algebraMap, Complex.star_def,
        Complex.sub_conj]
      push_cast
      linear_combination (-((x i).im : ℂ)) * Complex.I_mul_I
  rw [show (fun k => evalBR u v (Sum.elim (fun i => C (1 / 2 : ℂ) * (U i + Ub i))
      (fun i => C (-Complex.I / 2) * (U i - Ub i)) (finSumFinEquiv.symm k))) =
      algebraMap ℝ ℂ ∘ coords (realVec x) from funext hgen, MvPolynomial.aeval_algebraMap_apply,
    MvPolynomial.aeval_eq_eval, Complex.coe_algebraMap]

end values

/-! #### Conjugates -/

section conj

variable {U Ub} (hcU : ∀ i, conjB (U i) = Ub i) (hcUb : ∀ i, conjB (Ub i) = U i)
include hcU hcUb

lemma conjB_dotS (c : Fin d → ℂ) : conjB (dotS U Ub c) = dotS U Ub c := by
  simp only [dotS, conjB_sum, conjB_mul, conjB_add, conjB_C, hcU, hcUb, star_star]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (1 / 2 : ℂ) = 1 / 2 by simp, add_comm]

lemma conjB_kerS (g : Polynomial ℝ) (c : Fin d → ℂ) : conjB (kerS U Ub g c) = kerS U Ub g c := by
  rw [kerS, ← conjBAlg_apply, ← Polynomial.aeval_algHom_apply, conjBAlg_apply,
    conjB_dotS hcU hcUb]

end conj

/-! #### Degrees -/

section deg

variable {U Ub} {w : BVar dA dB → ℕ} {m : ℕ} (hwU : ∀ i, wdeg w (U i) ≤ m)
  (hwUb : ∀ i, wdeg w (Ub i) ≤ m)
include hwU hwUb

lemma wdeg_dotS (c : Fin d → ℂ) : wdeg w (dotS U Ub c) ≤ m :=
  wdeg_sum_le _ _ _ _ fun i _ => (wdeg_C_mul_le _ _ _).trans
    (wdeg_add_le_of _ ((wdeg_C_mul_le _ _ _).trans (hwU i))
      ((wdeg_C_mul_le _ _ _).trans (hwUb i)))

lemma wdeg_kerS (g : Polynomial ℝ) (c : Fin d → ℂ) :
    wdeg w (kerS U Ub g c) ≤ g.natDegree * m :=
  (wdeg_polyAeval_le w _ g).trans (Nat.mul_le_mul_left _ (wdeg_dotS hwU hwUb c))

lemma wdeg_ndS (c : Fin d → ℂ) : wdeg w (ndS U Ub c) ≤ m + m :=
  wdeg_sum_le _ _ _ _ fun i _ =>
    wdeg_mul_le_of _ (wdeg_sub_le_of _ (hwU i) (by simp)) (wdeg_sub_le_of _ (hwUb i) (by simp))

lemma wdeg_nsS : wdeg w (nsS U Ub) ≤ m + m :=
  wdeg_sum_le _ _ _ _ fun i _ => wdeg_mul_le_of _ (hwU i) (hwUb i)

lemma wdeg_embS (h : MvPolynomial (Fin (d + d)) ℝ) :
    wdeg w (embS U Ub h) ≤ m * h.totalDegree := by
  refine (wdeg_aeval_le w (fun _ => m) _ (fun k => ?_) h).trans (wdeg_const_weight_le m h)
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective k
  rcases j with i | i
  · rw [Equiv.symm_apply_apply, Sum.elim_inl]
    exact (wdeg_C_mul_le _ _ _).trans (wdeg_add_le_of _ (hwU i) (hwUb i))
  · rw [Equiv.symm_apply_apply, Sum.elim_inr]
    exact (wdeg_C_mul_le _ _ _).trans (wdeg_sub_le_of _ (hwU i) (hwUb i))

end deg

end side

/-! ### Averaging over a cubature formula -/

section average

/-- The linear form `z · y = ∑_j z_j y_j` as a polynomial in `y`. -/
def linPoly {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : MvPolynomial (Fin n) ℝ := ∑ j, C (z j) * X j

/-- The polynomial `‖z - y‖² = ∑_j (z_j - y_j)²` in `y`. -/
def distPoly {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∑ j, (C (z j) - X j) ^ 2

lemma eval_linPoly {n : ℕ} (z c : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (coords c) (linPoly z) = inner ℝ z c := by
  simp only [linPoly, map_sum, map_mul, eval_C, eval_X, coords, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma eval_distPoly {n : ℕ} (z c : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (coords c) (distPoly z) = ‖z - c‖ ^ 2 := by
  rw [norm_sq_euclidean]
  simp [distPoly, coords, PiLp.sub_apply]

lemma totalDegree_linPoly {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    (linPoly z).totalDegree ≤ 1 := by
  rw [totalDegree_eq_wdeg]
  exact wdeg_sum_le _ _ _ _ fun j _ => (wdeg_C_mul_le _ _ _).trans (wdeg_X_le _ _)

lemma totalDegree_distPoly {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    (distPoly z).totalDegree ≤ 2 := by
  rw [totalDegree_eq_wdeg]
  refine wdeg_sum_le _ _ _ _ fun j _ => (wdeg_pow_le _ _ _).trans ?_
  have : wdeg (fun _ => 1) (C (z j) - X j : MvPolynomial (Fin n) ℝ) ≤ 1 :=
    wdeg_sub_le_of _ (by simp) (wdeg_X_le _ _)
  omega

lemma eval_polyAeval_linPoly {n : ℕ} (g : Polynomial ℝ) (z c : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (coords c) (Polynomial.aeval (linPoly z) g) = g.eval (inner ℝ z c) := by
  rw [← MvPolynomial.aeval_eq_eval, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_eq_eval,
    eval_linPoly, Polynomial.coe_aeval_eq_eval]

lemma wdeg_linPoly {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    wdeg (fun _ => 1) (linPoly z) ≤ 1 := by
  rw [← totalDegree_eq_wdeg]; exact totalDegree_linPoly z

lemma wdeg_distPoly {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    wdeg (fun _ => 1) (distPoly z) ≤ 2 := by
  rw [← totalDegree_eq_wdeg]; exact totalDegree_distPoly z

lemma wdeg_polyAeval_linPoly {n : ℕ} (g : Polynomial ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    wdeg (fun _ => 1) (Polynomial.aeval (linPoly z) g) ≤ g.natDegree :=
  (wdeg_polyAeval_le _ _ g).trans ((Nat.mul_le_mul_left _ (wdeg_linPoly z)).trans (by simp))

lemma totalDegree_kernelPoly {n : ℕ} (g : Polynomial ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    (Polynomial.aeval (linPoly z) g ^ 2).totalDegree ≤ 2 * g.natDegree + 4 := by
  rw [totalDegree_eq_wdeg]
  have h₁ := wdeg_pow_le (fun _ => 1) (Polynomial.aeval (linPoly z) g) 2
  have h₂ := wdeg_polyAeval_linPoly g z
  omega

lemma totalDegree_kernelPoly4 {n : ℕ} (g : Polynomial ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    (Polynomial.aeval (linPoly z) g ^ 2 * distPoly z ^ 2).totalDegree ≤ 2 * g.natDegree + 4 := by
  rw [totalDegree_eq_wdeg]
  have h₀ := wdeg_mul_le (fun _ => 1) (Polynomial.aeval (linPoly z) g ^ 2) (distPoly z ^ 2)
  have h₁ := wdeg_pow_le (fun _ => 1) (Polynomial.aeval (linPoly z) g) 2
  have h₂ := wdeg_polyAeval_linPoly g z
  have h₃ := wdeg_pow_le (fun _ => 1) (distPoly z) 2
  have h₄ := wdeg_distPoly z
  omega

variable {d : ℕ} {U Ub : Fin d → BPoly dA dB}

/-- **Averaged kernel mass.** If the cubature formula `(w, y)` integrates polynomials of degree
at most `2 deg g + 4` exactly, then the average of the kernels `g(x · c_k)²` over the centres
`c_k = cplxVec (y k)` is `1 + (‖x‖² - 1) h₀` as a polynomial. -/
theorem avg_kernel_mass
    (hx : ∀ u v, ∃ x : Fin d → ℂ, (∀ i, evalB u v (U i) = x i) ∧
      (∀ i, evalB u v (Ub i) = star (x i)))
    (g : Polynomial ℝ) (h₀ : MvPolynomial (Fin (d + d)) ℝ)
    (hmass : ∀ z : EuclideanSpace ℝ (Fin (d + d)),
      kernelMass (d + d) g z - 1 = (‖z‖ ^ 2 - 1) * MvPolynomial.eval (fun i => z i) h₀)
    {K : ℕ} (w : Fin K → ℝ) (y : Fin K → EuclideanSpace ℝ (Fin (d + d)))
    (hcub : ∀ P : MvPolynomial (Fin (d + d)) ℝ, P.totalDegree ≤ 2 * g.natDegree + 4 →
      ∫ c, MvPolynomial.eval (coords (c : EuclideanSpace ℝ (Fin (d + d)))) P
          ∂sphereProb (d + d) = ∑ k, w k * MvPolynomial.eval (coords (y k)) P) :
    ∑ k, C ((w k : ℂ)) * kerS U Ub g (cplxVec (y k)) ^ 2 = 1 + (nsS U Ub - 1) * embS U Ub h₀ := by
  refine eq_of_evalB_eq fun u v => ?_
  obtain ⟨x, hU, hUb⟩ := hx u v
  have hP := hcub _ (totalDegree_kernelPoly g (realVec x))
  simp only [map_pow, eval_polyAeval_linPoly] at hP
  have hm := hmass (realVec x)
  unfold kernelMass at hm
  rw [hP] at hm
  rw [map_add, map_mul, map_sub, map_one, evalB_nsS hU hUb, evalB_embS hU hUb, map_sum]
  simp only [map_mul, map_pow, evalB_C, evalB_kerS hU hUb, ← inner_realVec, ← norm_sq_realVec]
  have hc : coords (realVec x) = fun i => realVec x i := rfl
  rw [hc]
  have hm' : ∑ k, w k * Polynomial.eval (inner ℝ (realVec x) (y k)) g ^ 2 =
      1 + (‖realVec x‖ ^ 2 - 1) * MvPolynomial.eval (fun i => realVec x i) h₀ := by linarith
  exact_mod_cast hm'

/-- **Averaged fourth moment.** Under the same assumptions, the average of `g(x · c_k)² ‖x - c_k‖⁴`
is `β + (‖x‖² - 1) h₄` as a polynomial. -/
theorem avg_kernel_fourth
    (hx : ∀ u v, ∃ x : Fin d → ℂ, (∀ i, evalB u v (U i) = x i) ∧
      (∀ i, evalB u v (Ub i) = star (x i)))
    (g : Polynomial ℝ) (β : ℝ) (h₄ : MvPolynomial (Fin (d + d)) ℝ)
    (hfourth : ∀ z : EuclideanSpace ℝ (Fin (d + d)),
      kernelFourthMoment (d + d) g z - β = (‖z‖ ^ 2 - 1) * MvPolynomial.eval (fun i => z i) h₄)
    {K : ℕ} (w : Fin K → ℝ) (y : Fin K → EuclideanSpace ℝ (Fin (d + d)))
    (hcub : ∀ P : MvPolynomial (Fin (d + d)) ℝ, P.totalDegree ≤ 2 * g.natDegree + 4 →
      ∫ c, MvPolynomial.eval (coords (c : EuclideanSpace ℝ (Fin (d + d)))) P
          ∂sphereProb (d + d) = ∑ k, w k * MvPolynomial.eval (coords (y k)) P) :
    ∑ k, C ((w k : ℂ)) * kerS U Ub g (cplxVec (y k)) ^ 2 * ndS U Ub (cplxVec (y k)) ^ 2 =
      C (β : ℂ) + (nsS U Ub - 1) * embS U Ub h₄ := by
  refine eq_of_evalB_eq fun u v => ?_
  obtain ⟨x, hU, hUb⟩ := hx u v
  have hP := hcub _ (totalDegree_kernelPoly4 g (realVec x))
  simp only [map_mul, map_pow, eval_polyAeval_linPoly, eval_distPoly] at hP
  have hm := hfourth (realVec x)
  unfold kernelFourthMoment at hm
  have h4 : ∀ c : EuclideanSpace ℝ (Fin (d + d)), ‖realVec x - c‖ ^ 4 = (‖realVec x - c‖ ^ 2) ^ 2 :=
    fun c => by ring
  simp only [h4] at hm
  rw [hP] at hm
  rw [map_add, map_mul, map_sub, map_one, evalB_nsS hU hUb, evalB_embS hU hUb, evalB_C, map_sum]
  simp only [map_mul, map_pow, evalB_C, evalB_kerS hU hUb, evalB_ndS hU hUb, ← inner_realVec]
  simp only [← norm_sq_realVec_sub]
  rw [← norm_sq_realVec]
  have hc : coords (realVec x) = fun i => realVec x i := rfl
  rw [hc]
  have hm' : ∑ k, w k * (Polynomial.eval (inner ℝ (realVec x) (y k)) g ^ 2 *
      (‖realVec x - y k‖ ^ 2) ^ 2) =
      β + (‖realVec x‖ ^ 2 - 1) * MvPolynomial.eval (fun i => realVec x i) h₄ := by linarith
  have hm'' : ∑ k, w k * Polynomial.eval (inner ℝ (realVec x) (y k)) g ^ 2 *
      (‖realVec x - y k‖ ^ 2) ^ 2 =
      β + (‖realVec x‖ ^ 2 - 1) * MvPolynomial.eval (fun i => realVec x i) h₄ := by
    rw [← hm']; exact Finset.sum_congr rfl fun k _ => by ring
  exact_mod_cast hm''

end average

end PPTBose
