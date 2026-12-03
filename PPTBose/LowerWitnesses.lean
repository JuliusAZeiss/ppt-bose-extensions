import PPTBose.AppendixLowerDefs
import PPTBose.ChoiLam
import PPTBose.Witness

/-!
# The two witnesses of Appendix B 2 are block-positive contractions after normalisation

* `choiW_isHermitian`, `choiW_blockPositive`: the Choi witness `W₃`. Its form is the form of the
  Choi–Lam witness of Appendix C plus `∑_j |u_j|² |v_{j+1}|²`.
* `haKyeW_isHermitian`, `haKyeW_blockPositive`: the Ha–Kye witness `W_{4,2}`. With `x = v₁`,
  `y = v₂`, `P = 2|x|² + |y|²` and `D = |2x - y|² + 2|y|²` (the entry `M₁₁`), the form satisfies
  `2 P D · u† M(v) u = 2P |D u₁ + M₁₂ u₂|² + D |2P u₄ + M₄₃ u₃|² + |2P x u₂ + D y u₃|²`.
* `opNormalize_isHermitian`, `opNormalize_blockPositive`, `opNormalize_contraction`: dividing a
  Hermitian block-positive operator by its operator norm gives a block-positive operator `W`
  with `-1 ≤ W ≤ 1`.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

/-! ### The Choi witness -/

/-- The diagonal part of the Choi witness. -/
def choiDiag : Fin 3 × Fin 3 → ℂ := fun p => if p.2 = p.1 ∨ p.2 = p.1 + 1 then 2 else 0

lemma choiW_eq : choiW = diagonal choiDiag - proj omegaVec := by
  ext p q
  simp only [choiW, of_apply, sub_apply, diagonal_apply, proj, vecMulVec_apply, omegaVec,
    choiDiag, Pi.star_apply]
  by_cases hpq : p = q
  · subst hpq
    by_cases h1 : p.2 = p.1 ∨ p.2 = p.1 + 1 <;> by_cases h2 : p.1 = p.2 <;> simp [h1, h2]
  · by_cases h2 : p.1 = p.2 <;> by_cases h3 : q.1 = q.2 <;> simp [hpq, h2, h3]

lemma star_choiDiag (p : Fin 3 × Fin 3) : star (choiDiag p) = choiDiag p := by
  unfold choiDiag
  split_ifs <;> simp

lemma choiW_isHermitian : choiW.IsHermitian := by
  rw [choiW_eq]
  refine IsHermitian.sub ?_ (conjTranspose_proj _)
  unfold IsHermitian
  rw [diagonal_conjTranspose]
  congr 1
  funext p
  exact star_choiDiag p

/-- The form of the Choi witness is the form of the Choi–Lam witness plus
`∑_j |u_j|² |v_{j+1}|²`. -/
lemma pW_choiW (u v : Fin 3 → ℂ) :
    pW choiW u v =
      pW choiLam u v + ∑ j : Fin 3, Complex.normSq (u j) * Complex.normSq (v (j + 1)) := by
  have h20 : (2 : Fin 3) + 1 = 0 := by decide
  have h01 : (0 : Fin 3) + 1 = 1 := by decide
  have h12 : (1 : Fin 3) + 1 = 2 := by decide
  have hd : star (tprod u v) ⬝ᵥ (diagonal choiDiag *ᵥ tprod u v) =
      ((∑ j : Fin 3, (2 * Complex.normSq (u j * v j) + 2 * Complex.normSq (u j * v (j + 1))) :
        ℝ) : ℂ) := by
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, tprod_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, choiDiag, h20, h01, h12]
    simp +decide
    simp only [Complex.normSq_eq_conj_mul_self]
    ring
  unfold pW
  rw [choiW_eq, sub_mulVec, dotProduct_sub, hd, star_dot_proj_mulVec, choiLam_quad,
    star_omegaVec_dot]
  simp only [Complex.sub_re, Complex.ofReal_re, tprod_apply, Complex.normSq_mul,
    Fin.sum_univ_three]
  ring

/-- The form of the Choi witness written out. -/
lemma pW_choiW_eq (u v : Fin 3 → ℂ) :
    pW choiW u v =
      ∑ j : Fin 3, (2 * Complex.normSq (u j * v j) + 2 * Complex.normSq (u j * v (j + 1))) -
        Complex.normSq (∑ j : Fin 3, u j * v j) := by
  have h20 : (2 : Fin 3) + 1 = 0 := by decide
  have h01 : (0 : Fin 3) + 1 = 1 := by decide
  have h12 : (1 : Fin 3) + 1 = 2 := by decide
  have hd : star (tprod u v) ⬝ᵥ (diagonal choiDiag *ᵥ tprod u v) =
      ((∑ j : Fin 3, (2 * Complex.normSq (u j * v j) + 2 * Complex.normSq (u j * v (j + 1))) :
        ℝ) : ℂ) := by
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, tprod_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, choiDiag, h20, h01, h12]
    simp +decide
    simp only [Complex.normSq_eq_conj_mul_self]
    ring
  unfold pW
  rw [choiW_eq, sub_mulVec, dotProduct_sub, hd, star_dot_proj_mulVec, star_omegaVec_dot]
  simp only [Complex.sub_re, Complex.ofReal_re, tprod_apply]

lemma choiW_ne_zero : choiW ≠ 0 := by
  intro h
  have h1 : choiW (0, 1) (0, 1) = 2 := by simp [choiW]
  rw [h] at h1
  simp at h1

theorem choiW_blockPositive (u v : Fin 3 → ℂ) : 0 ≤ pW choiW u v := by
  rw [pW_choiW]
  exact add_nonneg (choiLam_blockPositive u v)
    (Finset.sum_nonneg fun j _ => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

/-! ### The Ha–Kye witness -/

lemma haKyeW_isHermitian : haKyeW.IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [haKyeW, haKyeA, conjTranspose_apply]

lemma haKyeW_ne_zero : haKyeW ≠ 0 := by
  intro h
  have h1 : haKyeW (0, 0) (0, 0) = 4 := by simp [haKyeW, haKyeA]
  rw [h] at h1
  simp at h1

/-- The form `u† M(v) u` written out. -/
lemma haKyeM_quad (u : Fin 4 → ℂ) (v : Fin 2 → ℂ) :
    star u ⬝ᵥ (haKyeM v *ᵥ u) =
      star (u 0) * ((4 * (v 0 * star (v 0)) + 3 * (v 1 * star (v 1)) -
            (2 * (v 0 * star (v 1)) + 2 * (star (v 0) * v 1))) * u 0 +
          (2 * (star (v 0) * v 1) - 2 * (v 0 * star (v 0))) * u 1) +
        star (u 1) * ((2 * (v 0 * star (v 1)) - 2 * (v 0 * star (v 0))) * u 0 +
          2 * (v 0 * star (v 0)) * u 1 + star (v 0) * v 1 * u 2) +
        star (u 2) * (v 0 * star (v 1) * u 1 + 2 * (v 1 * star (v 1)) * u 2 +
          (-(v 1 * star (v 1)) - 2 * (star (v 0) * v 1)) * u 3) +
        star (u 3) * ((-(v 1 * star (v 1)) - 2 * (v 0 * star (v 1))) * u 2 +
          (4 * (v 0 * star (v 0)) + 2 * (v 1 * star (v 1))) * u 3) := by
  simp only [haKyeM, dotProduct, mulVec, Fin.sum_univ_four, Pi.star_apply]
  simp [Matrix.cons_val', mul_comm]

/-- **Block-positivity of the Ha–Kye witness.** With `x = v₁`, `y = v₂`, `P = 2|x|² + |y|²` and
`D = |2x - y|² + 2|y|² = M₁₁`,
`2 P D · u† M(v) u = 2P |D u₁ + M₁₂ u₂|² + D |2P u₄ + M₄₃ u₃|² + |2P x u₂ + D y u₃|²`. -/
theorem haKyeW_blockPositive (u : Fin 4 → ℂ) (v : Fin 2 → ℂ) : 0 ≤ pW haKyeW u v := by
  rw [pW_haKyeW]
  by_cases hv : v 0 = 0 ∧ v 1 = 0
  · rw [haKyeM_quad, hv.1, hv.2]
    simp
  set P : ℝ := 2 * Complex.normSq (v 0) + Complex.normSq (v 1) with hP
  set D : ℝ := Complex.normSq (2 * v 0 - v 1) + 2 * Complex.normSq (v 1) with hD
  have hPc : (P : ℂ) = 2 * (v 0 * star (v 0)) + v 1 * star (v 1) := by
    rw [hP]
    push_cast
    rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj]
  have hDc : (D : ℂ) = 4 * (v 0 * star (v 0)) + 3 * (v 1 * star (v 1)) -
      (2 * (v 0 * star (v 1)) + 2 * (star (v 0) * v 1)) := by
    rw [hD]
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    simp only [Complex.star_def, map_sub, map_mul, map_ofNat]
    ring
  have hP1 : 0 < P := by
    rw [hP]
    rcases not_and_or.mp hv with h | h
    · have h1 := Complex.normSq_pos.mpr h
      have h2 := Complex.normSq_nonneg (v 1)
      linarith
    · have h1 := Complex.normSq_pos.mpr h
      have h2 := Complex.normSq_nonneg (v 0)
      linarith
  have hD1 : 0 < D := by
    rw [hD]
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := fun h0 => hv ⟨h0, h1⟩
      have h2 : 0 < Complex.normSq (2 * v 0 - v 1) :=
        Complex.normSq_pos.mpr (by rw [h1, sub_zero]; exact mul_ne_zero two_ne_zero h0)
      have h3 := Complex.normSq_nonneg (v 1)
      linarith
    · have h2 := Complex.normSq_pos.mpr h1
      have h3 := Complex.normSq_nonneg (2 * v 0 - v 1)
      linarith
  have key : ((2 * P * D : ℝ) : ℂ) * (star u ⬝ᵥ (haKyeM v *ᵥ u)) =
      ((2 * P * Complex.normSq ((D : ℂ) * u 0 +
            (2 * (star (v 0) * v 1) - 2 * (v 0 * star (v 0))) * u 1) +
          D * Complex.normSq (2 * (P : ℂ) * u 3 +
            (-(v 1 * star (v 1)) - 2 * (v 0 * star (v 1))) * u 2) +
          Complex.normSq (2 * (P : ℂ) * v 0 * u 1 + (D : ℂ) * v 1 * u 2) : ℝ) : ℂ) := by
    rw [haKyeM_quad]
    push_cast
    simp only [← Complex.mul_conj]
    simp only [hPc, hDc, Complex.star_def, map_add, map_mul, map_sub, map_neg, map_ofNat,
      Complex.conj_conj]
    ring
  have hre := congrArg Complex.re key
  rw [Complex.re_ofReal_mul, Complex.ofReal_re] at hre
  have hnn : 0 ≤ 2 * P * D * (star u ⬝ᵥ (haKyeM v *ᵥ u)).re := by
    rw [hre]
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hP1.le)
      (Complex.normSq_nonneg _)) (mul_nonneg hD1.le (Complex.normSq_nonneg _)))
      (Complex.normSq_nonneg _)
  have h2PD : 0 < 2 * P * D := mul_pos (mul_pos two_pos hP1) hD1
  exact (mul_nonneg_iff_of_pos_left h2PD).mp hnn

/-! ### Normalisation by the operator norm -/

section normalize

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma opNormalize_isHermitian {W : Matrix n n ℂ} (hW : W.IsHermitian) :
    (opNormalize W).IsHermitian := by
  unfold opNormalize IsHermitian
  rw [conjTranspose_smul, hW.eq, Complex.star_def, Complex.conj_ofReal]

/-- The eigenvalues of a Hermitian matrix are bounded by its operator norm. -/
lemma abs_eigenvalues_le_norm [Nonempty n] {W : Matrix n n ℂ} (hW : W.IsHermitian) (i : n) :
    |hW.eigenvalues i| ≤ ‖W‖ := by
  have hmem : ((hW.eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ W := by
    rw [hW.spectrum_eq_image_range]
    exact ⟨_, ⟨i, rfl⟩, rfl⟩
  have h := spectrum.norm_le_norm_of_mem hmem
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

/-- `-1 ≤ W/‖W‖ ≤ 1` for Hermitian `W`. -/
lemma opNormalize_contraction [Nonempty n] {W : Matrix n n ℂ} (hW : W.IsHermitian) :
    (1 - opNormalize W).PosSemidef ∧ (1 + opNormalize W).PosSemidef := by
  unfold opNormalize
  by_cases h0 : ‖W‖ = 0
  · rw [h0]
    simp [PosSemidef.one]
  · have hpos : 0 < ‖W‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨hm, hp⟩ := posSemidef_smul_one_sub_add hW ‖W‖ (abs_eigenvalues_le_norm hW)
    have hinv : (0 : ℂ) ≤ ((‖W‖⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le)
    have hcc : ((‖W‖⁻¹ : ℝ) : ℂ) * ((‖W‖ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
    refine ⟨?_, ?_⟩
    · have h := hm.smul hinv
      rwa [smul_sub, smul_smul, hcc, one_smul] at h
    · have h := hp.smul hinv
      rwa [smul_add, smul_smul, hcc, one_smul] at h

lemma pW_opNormalize {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (W : Matrix (α × β) (α × β) ℂ) (u : α → ℂ) (v : β → ℂ) :
    pW (opNormalize W) u v = ‖W‖⁻¹ * pW W u v := by
  unfold pW opNormalize
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma opNormalize_blockPositive {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {W : Matrix (α × β) (α × β) ℂ} (h : ∀ u v, 0 ≤ pW W u v) (u : α → ℂ)
    (v : β → ℂ) : 0 ≤ pW (opNormalize W) u v := by
  rw [pW_opNormalize]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (h u v)

end normalize

end PPTBose
