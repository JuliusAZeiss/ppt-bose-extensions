import PPTBose.Multipartite
import PPTBose.TraceDuality

/-!
# Several parties: compactness of the fully separable states and trace-norm duality

* `isCompact_MSep`: the fully separable states `Sep(A_1 : ⋯ : A_m)` form a compact set. It is
  the convex hull of the image of the compact set of families of unit vectors under the
  continuous map `u ↦ |u_1 ⊗ ⋯ ⊗ u_m⟩⟨u_1 ⊗ ⋯ ⊗ u_m|`.
* `exists_msep_traceNorm_le`: if every `W` with `-1 ≤ W ≤ 1` that is nonnegative on product
  vectors satisfies `Tr(Wρ) ≥ -ε`, then `ρ` is within trace-norm distance `2ε` of a fully
  separable state. This is the `m`-party version of `exists_sep_traceNorm_le`.
* `exists_msep_traceNorm_le_two`: every state is within trace-norm distance `2` of a fully
  separable state.

The duality is first proved for an arbitrary compact convex set `S` of Hermitian matrices of
unit trace that contains a state (`MultiDuality.exists_mem_traceNorm_le` in
`PPTBose.TraceDuality`): if no element of `S` is within distance `2ε` of `ρ`, the Hahn–Banach
theorem separates `S` from the trace-norm ball `dualBall ρ (2ε)`, and the separating functional,
shifted and rescaled, is a `W` with `-1 ≤ W ≤ 1`, `Tr(Wσ) ≥ 0` on `S` and `Tr(Wρ) < -ε`. For
`S = Sep(A_1 : ⋯ : A_m)`, `Tr(Wσ) ≥ 0` holds for all `σ ∈ S` if and only if `W` is nonnegative
on product vectors (`MultiDuality.re_mtprod_nonneg_of_unit` and
`MultiDuality.re_trace_mul_nonneg_of_mem_MSep`).
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

namespace MultiDuality

/-! ### Product vectors and fully separable states -/

variable {m : ℕ} {d : Fin m → ℕ}

/-- `⟨u_1 ⊗ ⋯ ⊗ u_m | u_1 ⊗ ⋯ ⊗ u_m⟩ = ∏_i ⟨u_i|u_i⟩`. -/
lemma star_mtprod_dotProduct (u : ∀ i, Fin (d i) → ℂ) :
    star (mtprod u) ⬝ᵥ mtprod u = ∏ i, star (u i) ⬝ᵥ u i := by
  simp only [dotProduct, mtprod, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i j => star (u i j) * u i j).symm

/-- A product of unit vectors is a unit vector. -/
lemma isUnitVec_mtprod {u : ∀ i, Fin (d i) → ℂ} (hu : ∀ i, IsUnitVec (u i)) :
    IsUnitVec (mtprod u) := by
  unfold IsUnitVec
  rw [star_mtprod_dotProduct]
  exact Finset.prod_eq_one fun i _ => hu i

/-- Fully separable states are states. -/
lemma isState_of_mem_MSep {σ : MOp₁ d} (hσ : σ ∈ MSep fun i => Fin (d i)) : IsState σ := by
  have hconv : Convex ℝ {τ : MOp₁ d | IsState τ} := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · rw [← Complex.coe_smul a x, ← Complex.coe_smul b y]
      exact (hx.1.smul (Complex.zero_le_real.mpr ha)).add (hy.1.smul (Complex.zero_le_real.mpr hb))
    · rw [trace_add, trace_smul, trace_smul, hx.2, hy.2, Complex.real_smul, Complex.real_smul,
        mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  refine convexHull_min ?_ hconv hσ
  rintro _ ⟨u, hu, rfl⟩
  exact isState_proj (isUnitVec_mtprod hu)

/-- If the dimensions are positive, there is a fully separable state. -/
lemma exists_mem_MSep_isState [Nonempty (∀ i, Fin (d i))] :
    ∃ σ ∈ MSep (fun i => Fin (d i)), IsState σ := by
  obtain ⟨p⟩ := ‹Nonempty (∀ i, Fin (d i))›
  have hu : ∀ i, IsUnitVec (Pi.single (p i) (1 : ℂ)) := fun i => by simp [IsUnitVec]
  exact ⟨_, subset_convexHull ℝ _ ⟨_, hu, rfl⟩, isState_proj (isUnitVec_mtprod hu)⟩

/-- If `Re⟨u_1 ⊗ ⋯ ⊗ u_m| W |u_1 ⊗ ⋯ ⊗ u_m⟩ ≥ 0` for all unit vectors `u_i`, then the same
holds for all vectors `u_i`: the form is homogeneous of degree `2` in each `u_i`. -/
lemma re_mtprod_nonneg_of_unit {W : MOp₁ d}
    (h : ∀ u : ∀ i, Fin (d i) → ℂ, (∀ i, IsUnitVec (u i)) →
      0 ≤ (star (mtprod u) ⬝ᵥ (W *ᵥ mtprod u)).re)
    (u : ∀ i, Fin (d i) → ℂ) : 0 ≤ (star (mtprod u) ⬝ᵥ (W *ᵥ mtprod u)).re := by
  by_cases hz : ∃ i, u i = 0
  · obtain ⟨i, hi⟩ := hz
    have h0 : mtprod u = 0 := by
      funext p
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; rfl)
    simp [h0]
  push_neg at hz
  choose a u' hu' hu using fun i => exists_unit_smul (u i) (hz i)
  have hprod : mtprod u = ((∏ i, a i : ℝ) : ℂ) • mtprod u' := by
    funext p
    simp only [mtprod, Pi.smul_apply, smul_eq_mul, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hu i]; rfl
  set c : ℝ := ∏ i, a i
  rw [hprod, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  exact mul_nonneg (mul_self_nonneg c) (h u' hu')

/-- An operator that is nonnegative on product vectors has nonnegative expectation in every
fully separable state. -/
lemma re_trace_mul_nonneg_of_mem_MSep {W σ : MOp₁ d}
    (hW : ∀ u : ∀ i, Fin (d i) → ℂ, 0 ≤ (star (mtprod u) ⬝ᵥ (W *ᵥ mtprod u)).re)
    (hσ : σ ∈ MSep fun i => Fin (d i)) : 0 ≤ ((W * σ).trace).re := by
  have hconv : Convex ℝ {τ : MOp₁ d | 0 ≤ ((W * τ).trace).re} := by
    intro x hx y hy s t hs ht _
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    positivity
  refine convexHull_min ?_ hconv hσ
  rintro _ ⟨u, -, rfl⟩
  simp only [Set.mem_setOf_eq, trace_mul_proj]
  exact hW u

end MultiDuality

/-- The fully separable states form a compact set. -/
theorem isCompact_MSep {m : ℕ} (d : Fin m → ℕ) : IsCompact (MSep fun i => Fin (d i)) := by
  have himg : {σ : MOp₁ d | ∃ u : ∀ i, Fin (d i) → ℂ, (∀ i, IsUnitVec (u i)) ∧
      σ = proj (mtprod u)} = (fun u : ∀ i, Fin (d i) → ℂ => proj (mtprod u)) ''
        Set.univ.pi fun i => {v : Fin (d i) → ℂ | IsUnitVec v} := by
    ext σ
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, fun i _ => hu i, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, fun i => hu i (Set.mem_univ i), rfl⟩
  have hprod : ∀ p : ∀ i, Fin (d i),
      Continuous fun u : ∀ i, Fin (d i) → ℂ => ∏ i, u i (p i) := fun p =>
    continuous_finset_prod _ fun i _ => (continuous_apply (p i)).comp (continuous_apply i)
  have hcont : Continuous fun u : ∀ i, Fin (d i) → ℂ => proj (mtprod u) :=
    continuous_matrix fun p q => (hprod p).mul (hprod q).star
  unfold MSep
  rw [himg]
  exact isCompact_convexHull_of_isCompact
    ((isCompact_univ_pi fun i => isCompact_unitVec).image hcont)

/-- Trace-norm duality for the distance to the fully separable states: if every `W` with
`-1 ≤ W ≤ 1` that is nonnegative on product vectors satisfies `Tr(Wρ) ≥ -ε`, then `ρ` is within
trace-norm distance `2ε` of a fully separable state. -/
theorem exists_msep_traceNorm_le {m : ℕ} {d : Fin m → ℕ} {ρ : MOp₁ d} (hρ : IsState ρ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ W : MOp₁ d, (1 - W).PosSemidef → (1 + W).PosSemidef →
      (∀ u : ∀ i, Fin (d i) → ℂ, 0 ≤ (star (mtprod u) ⬝ᵥ (W *ᵥ mtprod u)).re) →
        -ε ≤ ((W * ρ).trace).re) :
    ∃ σ ∈ MSep (fun i => Fin (d i)), traceNorm (ρ - σ) ≤ 2 * ε := by
  haveI : Nonempty (∀ i, Fin (d i)) := nonempty_of_isState hρ
  refine MultiDuality.exists_mem_traceNorm_le (isCompact_MSep d) (convex_convexHull ℝ _)
    (fun σ hσ => (MultiDuality.isState_of_mem_MSep hσ).1.isHermitian)
    (fun σ hσ => (MultiDuality.isState_of_mem_MSep hσ).2) MultiDuality.exists_mem_MSep_isState
    hρ hε fun W h₁ h₂ hW => h W h₁ h₂ ?_
  -- nonnegativity on `Sep(A_1 : ⋯ : A_m)` gives nonnegativity on all product vectors
  refine MultiDuality.re_mtprod_nonneg_of_unit fun u hu => ?_
  have hmem : proj (mtprod u) ∈ MSep fun i => Fin (d i) := subset_convexHull ℝ _ ⟨u, hu, rfl⟩
  have h0 := hW _ hmem
  rwa [trace_mul_proj] at h0

/-- Every state is within trace-norm distance `2` of a fully separable state. -/
theorem exists_msep_traceNorm_le_two {m : ℕ} {d : Fin m → ℕ} {ρ : MOp₁ d} (hρ : IsState ρ) :
    ∃ σ ∈ MSep (fun i => Fin (d i)), traceNorm (ρ - σ) ≤ 2 := by
  obtain ⟨σ, hσ, hle⟩ := exists_msep_traceNorm_le hρ zero_le_one fun W h₁ h₂ _ =>
    (abs_le.mp (abs_re_trace_mul_le_of_isState (c := 1) hρ (by simpa using h₁)
      (by simpa using h₂))).1
  exact ⟨σ, hσ, by linarith⟩

end PPTBose
