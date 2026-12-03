import PPTBose.SphereMeasure
import Mathlib.Algebra.Polynomial.Div


/-!
# Zonal integrals of polynomials on the sphere

Let `E` be a nontrivial finite-dimensional real inner product space with uniform probability
measure `σ = sphereUnif E` on its unit sphere, and let `e` be a unit vector. Write
`m_j = ∫ ⟪e, c⟫^j dσ(c)` for the moments of `⟪e, c⟫`.

* By invariance under the reflection that maps `u` to `‖u‖ e`, for every `u ∈ E` (not only for
  unit vectors) `∫ ⟪u, c⟫^j dσ = m_j ‖u‖^j`, and `m_j = 0` for odd `j` by the symmetry
  `c ↦ -c`. Hence for a real polynomial `P` there is a polynomial `G` of degree at most
  `deg P / 2` with `∫ P(⟪u, c⟫) dσ(c) = G(‖u‖²)` for all `u` (`exists_zonal`).
* For a polynomial `g`: `∫ g(⟪u, c⟫)² dσ(c) = G(‖u‖²)` with `deg G ≤ deg g` (`exists_mass`), and,
  since `‖u - c‖² = ‖u‖² + 1 - 2⟪u, c⟫` on the sphere,
  `∫ g(⟪u, c⟫)² ‖u - c‖⁴ dσ(c) = G₄(‖u‖²)` with `deg G₄ ≤ deg g + 2` (`exists_fourth`).
* If `G(1) = b`, then `G(s) - b = (s - 1) H(s)` with `deg H ≤ deg G - 1`, and `H = 0` if `G` is
  constant (`exists_quotient`).
* On `ℝ^D`, `radialPoly D H` is the polynomial `H(‖u‖²) = H(∑ u_i²)` in the coordinates; its
  total degree is at most `2 deg H` (`eval_radialPoly`, `totalDegree_radialPoly`).
-/

open MeasureTheory Metric Polynomial

noncomputable section

namespace PPTBose

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The moments `m_j = ∫ ⟪e, c⟫^j dσ(c)`. -/
def sphereMoment (e : E) (j : ℕ) : ℝ :=
  ∫ c : sphere (0 : E) 1, inner ℝ e (c : E) ^ j ∂sphereUnif E

/-- The odd moments vanish. -/
theorem sphereMoment_odd (e : E) {j : ℕ} (hj : Odd j) : sphereMoment e j = 0 := by
  have h := integral_neg_inner (fun t => t ^ j) e
  simp only [hj.neg_pow, integral_neg] at h
  unfold sphereMoment
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `c ↦ ⟪u, c⟫` is continuous on the sphere. -/
theorem continuous_inner_sphere (u : E) :
    Continuous fun c : sphere (0 : E) 1 => inner ℝ u (c : E) :=
  continuous_const.inner continuous_subtype_val

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `‖u - c‖⁴ = (‖u‖² + 1 - 2⟪u, c⟫)²` for `c` on the unit sphere. -/
theorem norm_sub_pow_four (u : E) (c : sphere (0 : E) 1) :
    ‖u - (c : E)‖ ^ 4 = (‖u‖ ^ 2 + 1 - 2 * inner ℝ u (c : E)) ^ 2 := by
  rw [show ‖u - (c : E)‖ ^ 4 = (‖u - (c : E)‖ ^ 2) ^ 2 by ring, norm_sub_sq_real,
    norm_eq_of_mem_sphere c]
  ring

variable [Nontrivial E]

/-- `c ↦ P(⟪u, c⟫)` is integrable on the sphere. -/
theorem integrable_eval_inner (P : ℝ[X]) (u : E) :
    Integrable (fun c : sphere (0 : E) 1 => P.eval (inner ℝ u (c : E))) (sphereUnif E) :=
  integrable_sphereUnif_of_continuous (P.continuous.comp (continuous_inner_sphere u))

/-- `∫ P(⟪u, c⟫) dσ(c) = ∑_j P_j m_j ‖u‖^j`. -/
theorem integral_eval_inner_eq_sum (P : ℝ[X]) (e : E) (he : ‖e‖ = 1) (u : E) :
    ∫ c : sphere (0 : E) 1, P.eval (inner ℝ u (c : E)) ∂sphereUnif E =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * sphereMoment e j * ‖u‖ ^ j := by
  have hnorm : ‖u‖ = ‖‖u‖ • e‖ := by rw [norm_smul, norm_norm, he, mul_one]
  rw [← integral_inner_eq_of_norm_eq (fun t => P.eval t) hnorm]
  simp_rw [real_inner_smul_left, eval_eq_sum_range]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_pow]
    have e1 : ∀ c : sphere (0 : E) 1, P.coeff j * (‖u‖ ^ j * inner ℝ e (c : E) ^ j) =
        (P.coeff j * ‖u‖ ^ j) * inner ℝ e (c : E) ^ j := fun c => by ring
    simp_rw [e1]
    rw [integral_const_mul, sphereMoment]
    ring
  · intro j _
    exact integrable_sphereUnif_of_continuous
      (continuous_const.mul ((continuous_const.mul (continuous_inner_sphere e)).pow j))

/-- The zonal integral of a polynomial: `∫ P(⟪u, c⟫) dσ(c) = G(‖u‖²)` for all `u`, with
`deg G ≤ deg P / 2`. -/
theorem exists_zonal (e : E) (he : ‖e‖ = 1) (P : ℝ[X]) :
    ∃ G : ℝ[X], G.natDegree ≤ P.natDegree / 2 ∧
      ∀ u : E, ∫ c : sphere (0 : E) 1, P.eval (inner ℝ u (c : E)) ∂sphereUnif E =
        G.eval (‖u‖ ^ 2) := by
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), C (P.coeff j * sphereMoment e j) * X ^ (j / 2),
    ?_, fun u => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    exact Nat.div_le_div_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · rw [integral_eval_inner_eq_sum P e he u, eval_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X]
    rcases Nat.even_or_odd j with hj | hj
    · rw [← pow_mul, Nat.two_mul_div_two_of_even hj]
    · rw [sphereMoment_odd e hj]
      simp

/-- `∫ g(⟪u, c⟫)² dσ(c) = G(‖u‖²)` for all `u`, with `deg G ≤ deg g`. -/
theorem exists_mass (e : E) (he : ‖e‖ = 1) (g : ℝ[X]) :
    ∃ G : ℝ[X], G.natDegree ≤ g.natDegree ∧
      ∀ u : E, ∫ c : sphere (0 : E) 1, (g.eval (inner ℝ u (c : E))) ^ 2 ∂sphereUnif E =
        G.eval (‖u‖ ^ 2) := by
  obtain ⟨G, hG, hGu⟩ := exists_zonal e he (g ^ 2)
  refine ⟨G, hG.trans ?_, fun u => ?_⟩
  · have := natDegree_pow_le (p := g) (n := 2)
    omega
  · simp_rw [← eval_pow]
    exact hGu u

/-- `∫ g(⟪u, c⟫)² ‖u - c‖⁴ dσ(c) = G₄(‖u‖²)` for all `u`, with `deg G₄ ≤ deg g + 2`. -/
theorem exists_fourth (e : E) (he : ‖e‖ = 1) (g : ℝ[X]) :
    ∃ G : ℝ[X], G.natDegree ≤ g.natDegree + 2 ∧
      ∀ u : E, ∫ c : sphere (0 : E) 1,
        (g.eval (inner ℝ u (c : E))) ^ 2 * ‖u - (c : E)‖ ^ 4 ∂sphereUnif E = G.eval (‖u‖ ^ 2) := by
  obtain ⟨G₀, hG₀, h₀⟩ := exists_zonal e he (g ^ 2)
  obtain ⟨G₁, hG₁, h₁⟩ := exists_zonal e he (X * g ^ 2)
  obtain ⟨G₂, hG₂, h₂⟩ := exists_zonal e he (X ^ 2 * g ^ 2)
  have hg2 : (g ^ 2).natDegree ≤ 2 * g.natDegree := natDegree_pow_le
  have hXg2 : (X * g ^ 2).natDegree ≤ 1 + 2 * g.natDegree :=
    natDegree_mul_le_of_le natDegree_X_le hg2
  have hX2g2 : (X ^ 2 * g ^ 2).natDegree ≤ 2 + 2 * g.natDegree :=
    natDegree_mul_le_of_le (natDegree_X_pow_le 2) hg2
  have hXC : (X + C (1 : ℝ)).natDegree ≤ 1 := (natDegree_X_add_C (1 : ℝ)).le
  refine ⟨(X + C 1) ^ 2 * G₀ - C 4 * ((X + C 1) * G₁) + C 4 * G₂, ?_, fun u => ?_⟩
  · have d0 : ((X + C (1 : ℝ)) ^ 2 * G₀).natDegree ≤ g.natDegree + 2 := by
      have := natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 hXC) hG₀
      omega
    have d1 : (C (4 : ℝ) * ((X + C 1) * G₁)).natDegree ≤ g.natDegree + 2 := by
      have := natDegree_mul_le_of_le hXC hG₁
      exact (natDegree_C_mul_le _ _).trans (by omega)
    have d2 : (C (4 : ℝ) * G₂).natDegree ≤ g.natDegree + 2 :=
      (natDegree_C_mul_le _ _).trans (by omega)
    refine natDegree_add_le_of_degree_le ?_ d2
    exact (natDegree_sub_le_of_le d0 d1).trans (by simp)
  · set s := ‖u‖ ^ 2
    have hpt : ∀ c : sphere (0 : E) 1,
        (g.eval (inner ℝ u (c : E))) ^ 2 * ‖u - (c : E)‖ ^ 4 =
          (s + 1) ^ 2 * (g ^ 2).eval (inner ℝ u (c : E)) -
            4 * (s + 1) * (X * g ^ 2).eval (inner ℝ u (c : E)) +
            4 * (X ^ 2 * g ^ 2).eval (inner ℝ u (c : E)) := by
      intro c
      rw [norm_sub_pow_four]
      simp only [eval_pow, eval_mul, eval_X]
      ring
    simp_rw [hpt]
    have i0 := (integrable_eval_inner (g ^ 2) u).const_mul ((s + 1) ^ 2)
    have i1 := (integrable_eval_inner (X * g ^ 2) u).const_mul (4 * (s + 1))
    have i2 := (integrable_eval_inner (X ^ 2 * g ^ 2) u).const_mul 4
    have i01 : Integrable (fun c : sphere (0 : E) 1 =>
        (s + 1) ^ 2 * (g ^ 2).eval (inner ℝ u (c : E)) -
          4 * (s + 1) * (X * g ^ 2).eval (inner ℝ u (c : E))) (sphereUnif E) := i0.sub i1
    rw [integral_add i01 i2, integral_sub i0 i1, integral_const_mul, integral_const_mul,
      integral_const_mul, h₀, h₁, h₂]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    ring

end general

/-! ## Division by `X - 1` -/

/-- If `G(1) = b`, then `G(s) - b = (s - 1) H(s)` with `deg H ≤ deg G - 1`, and `H = 0` if `G`
is constant. -/
theorem exists_quotient (G : ℝ[X]) (b : ℝ) (hb : G.eval 1 = b) :
    ∃ H : ℝ[X], H.natDegree ≤ G.natDegree - 1 ∧ (G.natDegree = 0 → H = 0) ∧
      ∀ s : ℝ, G.eval s - b = (s - 1) * H.eval s := by
  refine ⟨(G - C b) /ₘ (X - C 1), ?_, fun h0 => ?_, fun s => ?_⟩
  · rw [natDegree_divByMonic _ (monic_X_sub_C 1), natDegree_X_sub_C, natDegree_sub_C]
  · have h1 : G = C (G.coeff 0) := eq_C_of_natDegree_eq_zero h0
    have h2 : G.coeff 0 = b := by
      rw [h1, eval_C] at hb
      exact hb
    rw [h1, h2, sub_self, zero_divByMonic]
  · have h := mul_divByMonic_eq_iff_isRoot.mpr
      (show (G - C b).IsRoot 1 by simp [IsRoot, hb])
    have h' := congrArg (eval s) h
    simp only [eval_mul, eval_sub, eval_X, eval_C] at h'
    linarith

/-! ## Radial polynomials on `ℝ^D` -/

/-- The polynomial `u ↦ H(‖u‖²) = H(∑ u_i²)` on `ℝ^D`. -/
def radialPoly (D : ℕ) (H : ℝ[X]) : MvPolynomial (Fin D) ℝ :=
  Polynomial.aeval (sqNormPoly D) H

/-- `∑ u_i² = ‖u‖²`. -/
theorem eval_sqNormPoly (D : ℕ) (u : EuclideanSpace ℝ (Fin D)) :
    MvPolynomial.eval (fun i => u i) (sqNormPoly D) = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [sqNormPoly, Real.norm_eq_abs, sq_abs]

/-- `radialPoly D H` evaluated at `u` is `H(‖u‖²)`. -/
theorem eval_radialPoly (D : ℕ) (H : ℝ[X]) (u : EuclideanSpace ℝ (Fin D)) :
    MvPolynomial.eval (fun i => u i) (radialPoly D H) = H.eval (‖u‖ ^ 2) := by
  rw [radialPoly, aeval_eq_sum_range, map_sum, eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.smul_eval, map_pow, eval_sqNormPoly]

theorem totalDegree_sqNormPoly (D : ℕ) : (sqNormPoly D).totalDegree ≤ 2 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)

/-- The total degree of `H(‖u‖²)` is at most `2 deg H`. -/
theorem totalDegree_radialPoly (D : ℕ) (H : ℝ[X]) :
    (radialPoly D H).totalDegree ≤ 2 * H.natDegree := by
  rw [radialPoly, aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have hi' : i ≤ H.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc i * (sqNormPoly D).totalDegree ≤ H.natDegree * 2 :=
        Nat.mul_le_mul hi' (totalDegree_sqNormPoly D)
    _ = 2 * H.natDegree := mul_comm _ _

end PPTBose
