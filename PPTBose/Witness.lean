import Mathlib.Analysis.LocallyConvex.Separation
import PPTBose.SepCompact

/-!
# Existence of entanglement witnesses

`exists_witness_of_not_mem_Sep`: a state `τ` that is not separable has a block-positive
witness `W` with `-1 ≤ W ≤ 1` and `Tr(Wτ) < 0`. This is the nontrivial direction of the
duality Eq. (duality) of the paper for a single state. The proof separates `τ` from the
compact convex set `Sep` by a real-linear functional (Hahn–Banach), writes the functional as
`σ ↦ Re Tr(Hσ)`, replaces `H` by its Hermitian part shifted by a multiple of the identity, and
rescales.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

section functional

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every real-linear functional on complex matrices has the form `σ ↦ Re Tr(Hσ)`. -/
lemma exists_matrix_of_real_functional (f : Matrix n n ℂ →ₗ[ℝ] ℝ) :
    ∃ H : Matrix n n ℂ, ∀ σ, f σ = ((H * σ).trace).re := by
  refine ⟨Matrix.of fun q p => ((f (single p q 1) : ℝ) : ℂ) -
    Complex.I * ((f (single p q Complex.I) : ℝ) : ℂ), fun σ => ?_⟩
  have hσ : σ = ∑ p, ∑ q,
      ((σ p q).re • single p q (1 : ℂ) + (σ p q).im • single p q Complex.I) := by
    conv_lhs => rw [matrix_eq_sum_single σ]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [smul_single, smul_single, ← single_add]
    congr 1
    simp only [Complex.real_smul, mul_one]
    exact (Complex.re_add_im _).symm
  conv_lhs => rw [hσ]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, Matrix.trace, diag_apply, mul_apply,
    of_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- For a Hermitian matrix `A` whose eigenvalues are bounded by `c` in absolute value,
`-c ≤ A ≤ c`. -/
lemma posSemidef_smul_one_sub_add {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ)
    (hc : ∀ i, |hA.eigenvalues i| ≤ c) :
    ((c : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef ∧
      ((c : ℂ) • (1 : Matrix n n ℂ) + A).PosSemidef := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUs : (star hA.eigenvectorUnitary : Matrix n n ℂ) = Uᴴ := rfl
  have hUU : U * Uᴴ = 1 := by
    rw [← hUs]; exact Unitary.coe_mul_star_self _
  have hs : A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues : n → ℂ) * Uᴴ := by
    have := hA.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at this
  have hd1 : diagonal (fun i => ((c - hA.eigenvalues i : ℝ) : ℂ)) =
      (c : ℂ) • (1 : Matrix n n ℂ) - diagonal (RCLike.ofReal ∘ hA.eigenvalues : n → ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hd2 : diagonal (fun i => ((c + hA.eigenvalues i : ℝ) : ℂ)) =
      (c : ℂ) • (1 : Matrix n n ℂ) + diagonal (RCLike.ofReal ∘ hA.eigenvalues : n → ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have h1 : (c : ℂ) • (1 : Matrix n n ℂ) - A =
      U * diagonal (fun i => ((c - hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    rw [hd1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hUU, ← hs]
  have h2 : (c : ℂ) • (1 : Matrix n n ℂ) + A =
      U * diagonal (fun i => ((c + hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    rw [hd2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hUU, ← hs]
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact (PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (by
      have := abs_le.mp (hc i); linarith)).mul_mul_conjTranspose_same U
  · rw [h2]
    exact (PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (by
      have := abs_le.mp (hc i); linarith)).mul_mul_conjTranspose_same U

/-- Every nonzero vector is a positive multiple of a unit vector. -/
lemma exists_unit_smul {m : Type*} [Fintype m] (u : m → ℂ) (hu : u ≠ 0) :
    ∃ (a : ℝ) (u' : m → ℂ), IsUnitVec u' ∧ u = (a : ℂ) • u' := by
  set r : ℝ := ∑ j, ‖u j‖ ^ 2 with hr
  have hrpos : 0 < r := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    have hj' : 0 < ‖u j‖ ^ 2 := by
      have : 0 < ‖u j‖ := norm_pos_iff.mpr hj
      positivity
    exact lt_of_lt_of_le hj' (Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  refine ⟨Real.sqrt r, ((Real.sqrt r : ℝ) : ℂ)⁻¹ • u, ?_, ?_⟩
  · unfold IsUnitVec
    rw [star_dotProduct_self]
    have h1 : ∑ j, ‖(((Real.sqrt r : ℝ) : ℂ)⁻¹ • u) j‖ ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs, mul_pow, ← Finset.mul_sum]
      rw [← hr, inv_pow, Real.sq_sqrt hrpos.le, inv_mul_cancel₀ hrpos.ne']
    rw [h1]
    simp
  · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hs.ne'), one_smul]

end functional

section witness

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Homogeneity of the form `p_W`. -/
lemma pW_smul (W : Matrix (α × β) (α × β) ℂ) (c c' : ℂ) (u : α → ℂ) (v : β → ℂ) :
    pW W (c • u) (c' • v) = Complex.normSq (c * c') * pW W u v := by
  have h : tprod (c • u) (c' • v) = (c * c') • tprod u v := by
    funext p
    simp only [tprod_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold pW
  rw [h, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  have hns : star (c * c') * (c * c') = ((Complex.normSq (c * c') : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
  rw [hns, Complex.re_ofReal_mul]

/-- A Hermitian form that is nonnegative on products of unit vectors is nonnegative on all
product vectors. -/
lemma pW_nonneg_of_unit {W : Matrix (α × β) (α × β) ℂ}
    (h : ∀ (u : α → ℂ) (v : β → ℂ), IsUnitVec u → IsUnitVec v → 0 ≤ pW W u v)
    (u : α → ℂ) (v : β → ℂ) : 0 ≤ pW W u v := by
  by_cases hu : u = 0
  · subst hu
    have h0 : tprod (0 : α → ℂ) v = 0 := by
      funext p; simp
    simp [pW, h0]
  by_cases hv : v = 0
  · subst hv
    have h0 : tprod u (0 : β → ℂ) = 0 := by
      funext p; simp
    simp [pW, h0]
  obtain ⟨a, u', hu', rfl⟩ := exists_unit_smul u hu
  obtain ⟨b, v', hv', rfl⟩ := exists_unit_smul v hv
  rw [pW_smul]
  exact mul_nonneg (Complex.normSq_nonneg _) (h u' v' hu' hv')

/-- **Existence of an entanglement witness.** A state `τ` that is not separable has a
block-positive witness `W` with `-1 ≤ W ≤ 1` and `Tr(Wτ) < 0`. -/
theorem exists_witness_of_not_mem_Sep [DecidableEq α] [DecidableEq β]
    {τ : Matrix (α × β) (α × β) ℂ} (hτ : IsState τ) (hns : τ ∉ Sep α β) :
    ∃ W : Matrix (α × β) (α × β) ℂ, (1 - W).PosSemidef ∧ (1 + W).PosSemidef ∧
      (∀ (u : α → ℂ) (v : β → ℂ), 0 ≤ pW W u v) ∧ ((W * τ).trace).re < 0 := by
  haveI : LocallyConvexSpace ℝ (Matrix (α × β) (α × β) ℂ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (α × β → α × β → ℂ))
  obtain ⟨f, s, hfτ, hfσ⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (isCompact_Sep (α := α) (β := β)).isClosed hns
  obtain ⟨H, hH⟩ := exists_matrix_of_real_functional
    (f : Matrix (α × β) (α × β) ℂ →ₗ[ℝ] ℝ)
  -- the Hermitian part of `H`, shifted by `s`
  set W' : Matrix (α × β) (α × β) ℂ := (1 / 2 : ℂ) • (H + Hᴴ) - (s : ℂ) • 1 with hW'
  have hW'H : W'.IsHermitian := by
    unfold IsHermitian
    rw [hW', conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_add,
      conjTranspose_conjTranspose, conjTranspose_one, add_comm Hᴴ H]
    simp
  have hval : ∀ σ : Matrix (α × β) (α × β) ℂ, σ.IsHermitian →
      ((W' * σ).trace).re = f σ - s * (σ.trace).re := by
    intro σ hσ
    have h1 : (Hᴴ * σ).trace = star ((H * σ).trace) := by
      rw [← trace_conjTranspose, conjTranspose_mul, hσ.eq, trace_mul_comm]
    have h2 : f σ = ((H * σ).trace).re := hH σ
    rw [h2, hW', Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.one_mul, trace_sub, trace_smul, trace_add, trace_smul, h1]
    simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
    ring
  have hposU : ∀ (u : α → ℂ) (v : β → ℂ), IsUnitVec u → IsUnitVec v → 0 ≤ pW W' u v := by
    intro u v hu hv
    have hmem : proj (tprod u v) ∈ Sep α β := subset_convexHull ℝ _ ⟨u, v, hu, hv, rfl⟩
    have h := hval _ (isHermitian_of_mem_Sep hmem)
    rw [trace_eq_one_of_mem_Sep hmem, trace_mul_proj] at h
    have hlt := hfσ _ hmem
    unfold pW
    rw [h]
    simp only [Complex.one_re, mul_one]
    linarith
  have hpos : ∀ (u : α → ℂ) (v : β → ℂ), 0 ≤ pW W' u v := pW_nonneg_of_unit hposU
  have hneg : ((W' * τ).trace).re < 0 := by
    rw [hval τ hτ.1.isHermitian, hτ.2]
    simp only [Complex.one_re, mul_one]
    linarith
  -- rescale to a contraction
  set c : ℝ := 1 + ∑ i, |hW'H.eigenvalues i| with hc
  have hsum : 0 ≤ ∑ i, |hW'H.eigenvalues i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcpos : 0 < c := by linarith
  have hcb : ∀ i, |hW'H.eigenvalues i| ≤ c := fun i => by
    have := Finset.single_le_sum (f := fun i => |hW'H.eigenvalues i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    simp only at this
    linarith
  obtain ⟨hm, hp⟩ := posSemidef_smul_one_sub_add hW'H c hcb
  have hcinv : (0 : ℂ) ≤ ((c⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr hcpos.le)
  have hcc : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hcpos.ne', Complex.ofReal_one]
  refine ⟨((c⁻¹ : ℝ) : ℂ) • W', ?_, ?_, ?_, ?_⟩
  · have h := hm.smul hcinv
    rwa [smul_sub, smul_smul, hcc, one_smul] at h
  · have h := hp.smul hcinv
    rwa [smul_add, smul_smul, hcc, one_smul] at h
  · intro u v
    have h : pW (((c⁻¹ : ℝ) : ℂ) • W') u v = c⁻¹ * pW W' u v := by
      unfold pW
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [h]
    exact mul_nonneg (inv_nonneg.mpr hcpos.le) (hpos u v)
  · rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hcpos) hneg

end witness

end PPTBose
