import Mathlib.Analysis.LocallyConvex.Separation
import PPTBose.Witness

/-!
# Trace-norm duality and the distance to the separable states

* `exists_contraction_trace_eq_traceNorm`: for a Hermitian matrix `Y` there is a Hermitian `H`
  with `-1 ≤ H ≤ 1` and `Tr(HY) = ‖Y‖₁`. Together with `re_trace_mul_le_traceNorm` this is the
  duality `‖Y‖₁ = max {Tr(HY) : -1 ≤ H ≤ 1}`. The matrix `H` is the sign of `Y`: if
  `Y = U diag(λ) U†`, then `H = U diag(sgn λ) U†`.
* `exists_sep_traceNorm_le`: if every block-positive `W` with `-1 ≤ W ≤ 1` satisfies
  `Tr(Wρ) ≥ -ε`, then some separable state `σ` satisfies `‖ρ - σ‖₁ ≤ 2ε`. Up to the factor `2`
  this is the converse of `le_traceNorm_sub_of_witness`.

The second statement is proved by contradiction. If no separable state is within distance `2ε`
of `ρ`, then the compact convex set `Sep` is disjoint from the closed convex set
`dualBall ρ (2ε)` of all Hermitian `τ` with `Tr(K(ρ - τ)) ≤ 2ε` for every `-1 ≤ K ≤ 1`; by the
first statement these `τ` satisfy `‖ρ - τ‖₁ ≤ 2ε`. The Hahn–Banach theorem gives a Hermitian `H`
and reals `s₁ < s₂` with `Tr(Hσ) < s₁` on `Sep` and `Tr(Hτ) > s₂` on `dualBall ρ (2ε)`. Let `ν`
be the largest absolute value of an eigenvalue of `H` and `w` a unit eigenvector for it. Then
`-ν ≤ H ≤ ν`, and `ρ ∓ 2ε |w⟩⟨w|` lies in `dualBall ρ (2ε)`, so that `s₂ < Tr(Hρ) - 2εν`.
Evaluating `H` on a product state and on `ρ` gives `-ν < s₁ < ν`. Hence `ν > 0`, and
`W = (s₁ - H)/(2ν)` satisfies `-1 ≤ W ≤ 1`. It is block-positive because `Tr(Hσ) < s₁` on
product states, and `Tr(Wρ) = (s₁ - Tr(Hρ))/(2ν) < -ε`, which contradicts the hypothesis.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

/-! ### Traces against positive semidefinite matrices -/

section trace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Tr(HY) = ∑ᵢ (U†HU)ᵢᵢ λᵢ` for a Hermitian matrix `Y = U diag(λ) U†`. -/
lemma trace_mul_eq_sum_diag_mul_eigenvalues (H : Matrix n n ℂ) {Y : Matrix n n ℂ}
    (hY : Y.IsHermitian) :
    (H * Y).trace = ∑ i, ((hY.eigenvectorUnitary : Matrix n n ℂ)ᴴ * H *
      (hY.eigenvectorUnitary : Matrix n n ℂ)) i i * (hY.eigenvalues i : ℂ) := by
  set U : Matrix n n ℂ := (hY.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hs : Y = U * diagonal (RCLike.ofReal ∘ hY.eigenvalues : n → ℂ) * Uᴴ := by
    have := hY.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at this
  conv_lhs => rw [hs]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply, mul_diagonal, Function.comp_apply]
  rfl

/-- `Tr(Px) ≥ 0` for positive semidefinite `P` and `x`. -/
lemma re_trace_mul_nonneg_of_posSemidef {P x : Matrix n n ℂ} (hP : P.PosSemidef)
    (hx : x.PosSemidef) : 0 ≤ ((P * x).trace).re := by
  rw [trace_mul_eq_sum_diag_mul_eigenvalues P hx.1, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.re_mul_ofReal]
  exact mul_nonneg
    (Complex.nonneg_iff.mp (hP.conjTranspose_mul_mul_same _).diag_nonneg).1
    (hx.eigenvalues_nonneg i)

/-- For a state `x` and `-c ≤ H ≤ c`, `|Tr(Hx)| ≤ c`. -/
lemma abs_re_trace_mul_le_of_isState {H x : Matrix n n ℂ} {c : ℝ} (hx : IsState x)
    (hm : ((c : ℂ) • (1 : Matrix n n ℂ) - H).PosSemidef)
    (hp : ((c : ℂ) • (1 : Matrix n n ℂ) + H).PosSemidef) : |((H * x).trace).re| ≤ c := by
  have h1 := re_trace_mul_nonneg_of_posSemidef hm hx.1
  have h2 := re_trace_mul_nonneg_of_posSemidef hp hx.1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, hx.2, smul_eq_mul,
    mul_one, Complex.sub_re, Complex.ofReal_re] at h1
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul, hx.2, smul_eq_mul,
    mul_one, Complex.add_re, Complex.ofReal_re] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [DecidableEq n] in
/-- The rank-one projector onto a unit vector is a state. -/
lemma isState_proj {w : n → ℂ} (hw : IsUnitVec w) : IsState (proj w) := by
  refine ⟨posSemidef_vecMulVec_self_star w, ?_⟩
  rw [proj, trace_vecMulVec, dotProduct_comm]
  exact hw

omit [DecidableEq n] in
/-- A state lives on a space of positive dimension. -/
lemma nonempty_of_isState {ρ : Matrix n n ℂ} (hρ : IsState ρ) : Nonempty n := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have h0 : ρ.trace = 0 := by simp [Matrix.trace]
  rw [hρ.2] at h0
  exact one_ne_zero h0

end trace

/-! ### Trace-norm duality for a Hermitian matrix -/

/-- The hard direction of trace-norm duality for a Hermitian matrix: some Hermitian `H` with
`-1 ≤ H ≤ 1` attains `Tr(HY) = ‖Y‖₁`. -/
theorem exists_contraction_trace_eq_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    ∃ H : Matrix n n ℂ, H.IsHermitian ∧ (1 - H).PosSemidef ∧ (1 + H).PosSemidef ∧
      ((H * Y).trace).re = traceNorm Y := by
  set U : Matrix n n ℂ := (hY.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUs : (star hY.eigenvectorUnitary : Matrix n n ℂ) = Uᴴ := rfl
  have hUU : U * Uᴴ = 1 := by
    rw [← hUs]; exact Unitary.coe_mul_star_self _
  have hUU' : Uᴴ * U = 1 := by
    rw [← hUs]; exact Unitary.coe_star_mul_self _
  -- the signs of the eigenvalues of `Y`
  set s : n → ℝ := fun i => if 0 ≤ hY.eigenvalues i then 1 else -1 with hs
  have hs1 : ∀ i, s i ≤ 1 := fun i => by
    simp only [hs]; split_ifs <;> norm_num
  have hs2 : ∀ i, -1 ≤ s i := fun i => by
    simp only [hs]; split_ifs <;> norm_num
  have hsl : ∀ i, s i * hY.eigenvalues i = |hY.eigenvalues i| := fun i => by
    simp only [hs]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  -- `H = U diag(s) U†`
  set D : Matrix n n ℂ := diagonal (fun i => ((s i : ℝ) : ℂ)) with hD
  set H : Matrix n n ℂ := U * D * Uᴴ with hH
  have hd1 : diagonal (fun i => ((1 - s i : ℝ) : ℂ)) = 1 - D := by
    ext i j
    by_cases hij : i = j <;> simp [hD, hij]
  have hd2 : diagonal (fun i => ((1 + s i : ℝ) : ℂ)) = 1 + D := by
    ext i j
    by_cases hij : i = j <;> simp [hD, hij]
  have h1 : 1 - H = U * diagonal (fun i => ((1 - s i : ℝ) : ℂ)) * Uᴴ := by
    rw [hd1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
  have h2 : 1 + H = U * diagonal (fun i => ((1 + s i : ℝ) : ℂ)) * Uᴴ := by
    rw [hd2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU]
  have hP1 : (1 - H).PosSemidef := by
    rw [h1]
    exact (PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (by
      have := hs1 i; linarith)).mul_mul_conjTranspose_same U
  have hP2 : (1 + H).PosSemidef := by
    rw [h2]
    exact (PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (by
      have := hs2 i; linarith)).mul_mul_conjTranspose_same U
  have hM : Uᴴ * H * U = D := by
    rw [hH, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU', Matrix.one_mul, Matrix.mul_assoc, hUU',
      Matrix.mul_one]
  refine ⟨H, ?_, hP1, hP2, ?_⟩
  · have h : H = 1 - (1 - H) := (sub_sub_cancel 1 H).symm
    rw [h]
    exact isHermitian_one.sub hP1.isHermitian
  · rw [trace_mul_eq_sum_diag_mul_eigenvalues H hY, traceNorm_eq_sum_abs_eigenvalues hY, ← hU, hM,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hD, diagonal_apply_eq, ← Complex.ofReal_mul, Complex.ofReal_re, hsl i]

/-! ### The trace-norm ball in dual form -/

section ball

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The closed trace-norm ball of radius `δ` around `ρ` inside the Hermitian matrices, in dual
form: the Hermitian `τ` with `Tr(H(ρ - τ)) ≤ δ` for every `-1 ≤ H ≤ 1`. -/
def dualBall (ρ : Matrix n n ℂ) (δ : ℝ) : Set (Matrix n n ℂ) :=
  {τ | τ.IsHermitian ∧ ∀ H : Matrix n n ℂ, (1 - H).PosSemidef → (1 + H).PosSemidef →
    ((H * (ρ - τ)).trace).re ≤ δ}

/-- The dual ball is convex. -/
lemma convex_dualBall (ρ : Matrix n n ℂ) (δ : ℝ) : Convex ℝ (dualBall ρ δ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun H h₁ h₂ => ?_⟩
  · have hx1 := hx.1
    have hy1 := hy.1
    simp only [IsHermitian, conjTranspose_add, conjTranspose_smul] at hx1 hy1 ⊢
    rw [hx1, hy1]
    simp
  · have hx2 := hx.2 H h₁ h₂
    have hy2 := hy.2 H h₁ h₂
    have hsplit : ρ - (a • x + b • y) = a • (ρ - x) + b • (ρ - y) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [hsplit, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have h1 : a * ((H * (ρ - x)).trace).re ≤ a * δ := mul_le_mul_of_nonneg_left hx2 ha
    have h2 : b * ((H * (ρ - y)).trace).re ≤ b * δ := mul_le_mul_of_nonneg_left hy2 hb
    have h3 : a * δ + b * δ = δ := by rw [← add_mul, hab, one_mul]
    linarith

/-- The dual ball is closed: it is the intersection of the closed set of Hermitian matrices with
closed half-spaces. -/
lemma isClosed_dualBall (ρ : Matrix n n ℂ) (δ : ℝ) : IsClosed (dualBall ρ δ) := by
  have h1 : IsClosed {τ : Matrix n n ℂ | τ.IsHermitian} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  have h2 : ∀ H : Matrix n n ℂ, IsClosed {τ : Matrix n n ℂ | ((H * (ρ - τ)).trace).re ≤ δ} :=
    fun H => isClosed_le (Complex.continuous_re.comp
      (continuous_const.matrix_mul (continuous_const.sub continuous_id)).matrix_trace)
      continuous_const
  have h3 : dualBall ρ δ = {τ : Matrix n n ℂ | τ.IsHermitian} ∩
      ⋂ (H : Matrix n n ℂ) (_ : (1 - H).PosSemidef) (_ : (1 + H).PosSemidef),
        {τ : Matrix n n ℂ | ((H * (ρ - τ)).trace).re ≤ δ} := by
    ext τ
    simp [dualBall]
  rw [h3]
  exact h1.inter (isClosed_iInter fun H => isClosed_iInter fun _ => isClosed_iInter fun _ => h2 H)

/-- The elements of the dual ball are within trace-norm distance `δ` of the centre. -/
lemma traceNorm_sub_le_of_mem_dualBall {ρ τ : Matrix n n ℂ} {δ : ℝ} (hρ : ρ.IsHermitian)
    (hτ : τ ∈ dualBall ρ δ) : traceNorm (ρ - τ) ≤ δ := by
  obtain ⟨H, -, h₁, h₂, hH⟩ := exists_contraction_trace_eq_traceNorm (hρ.sub hτ.1)
  rw [← hH]
  exact hτ.2 H h₁ h₂

/-- For a unit vector `w` and `|c| ≤ δ`, the matrix `ρ - c |w⟩⟨w|` lies in the dual ball of
radius `δ` around `ρ`. -/
lemma sub_smul_proj_mem_dualBall {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) {w : n → ℂ}
    (hw : IsUnitVec w) {c δ : ℝ} (hc : |c| ≤ δ) : ρ - (c : ℂ) • proj w ∈ dualBall ρ δ := by
  have hst := isState_proj hw
  refine ⟨hρ.sub ?_, fun H h₁ h₂ => ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_smul, hst.1.isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  · have hle : |((H * proj w).trace).re| ≤ 1 :=
      abs_re_trace_mul_le_of_isState hst (by simpa using h₁) (by simpa using h₂)
    rw [sub_sub_cancel, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    calc c * ((H * proj w).trace).re ≤ |c * ((H * proj w).trace).re| := le_abs_self _
      _ = |c| * |((H * proj w).trace).re| := abs_mul _ _
      _ ≤ δ * 1 := mul_le_mul hc hle (abs_nonneg _) ((abs_nonneg c).trans hc)
      _ = δ := mul_one δ

end ball

/-! ### Separating functionals -/

section functional

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every real-linear functional agrees on the Hermitian matrices with `σ ↦ Re Tr(Hσ)` for a
Hermitian matrix `H`. -/
lemma exists_isHermitian_of_real_functional (f : Matrix n n ℂ →ₗ[ℝ] ℝ) :
    ∃ H : Matrix n n ℂ, H.IsHermitian ∧
      ∀ σ : Matrix n n ℂ, σ.IsHermitian → f σ = ((H * σ).trace).re := by
  obtain ⟨G, hG⟩ := exists_matrix_of_real_functional f
  refine ⟨(1 / 2 : ℂ) • (G + Gᴴ), ?_, fun σ hσ => ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm Gᴴ G]
    simp
  · have h1 : (Gᴴ * σ).trace = star ((G * σ).trace) := by
      rw [← trace_conjTranspose, conjTranspose_mul, hσ.eq, trace_mul_comm]
    rw [hG σ, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, h1]
    simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    norm_num
    ring

/-- The operator norm of a Hermitian matrix is attained on a unit vector: there are `ν` and a
unit vector `w` with `-ν ≤ H ≤ ν` and `|⟨w|H|w⟩| = ν`. -/
lemma exists_isUnitVec_abs_re_trace_mul_proj_eq [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) :
    ∃ (ν : ℝ) (w : n → ℂ), IsUnitVec w ∧ ((ν : ℂ) • (1 : Matrix n n ℂ) - H).PosSemidef ∧
      ((ν : ℂ) • (1 : Matrix n n ℂ) + H).PosSemidef ∧ |((H * proj w).trace).re| = ν := by
  -- an eigenvalue `λ_{i₀}` of largest absolute value and the eigenvector `w` of the eigenbasis
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |hH.eigenvalues i|)
    Finset.univ_nonempty
  obtain ⟨hm, hp⟩ := posSemidef_smul_one_sub_add hH |hH.eigenvalues i₀|
    fun i => hi₀ i (Finset.mem_univ i)
  refine ⟨|hH.eigenvalues i₀|, ⇑(hH.eigenvectorBasis i₀), ?_, hm, hp, ?_⟩
  · unfold IsUnitVec
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hH.eigenvectorBasis.orthonormal.1 i₀]
    simp
  · rw [trace_mul_proj, hH.eigenvalues_eq i₀]
    rfl

end functional

namespace MultiDuality

/-! ### Duality for a compact convex set of Hermitian matrices of unit trace -/

section general

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- From a bound on a Hermitian matrix to a contraction: if `-ν ≤ H ≤ ν` with `ν > 0` and
`|μ| ≤ ν`, then `W = (μ - H)/(2ν)` satisfies `-1 ≤ W ≤ 1` and `Tr(Wx) = (μ - Tr(Hx))/(2ν)` for
every `x` of unit trace. -/
lemma exists_contraction_of_bound {H : Matrix n n ℂ} {ν μ : ℝ} (hν : 0 < ν) (hμ : |μ| ≤ ν)
    (hm : ((ν : ℂ) • (1 : Matrix n n ℂ) - H).PosSemidef)
    (hp : ((ν : ℂ) • (1 : Matrix n n ℂ) + H).PosSemidef) :
    ∃ W : Matrix n n ℂ, (1 - W).PosSemidef ∧ (1 + W).PosSemidef ∧
      ∀ x : Matrix n n ℂ, x.trace = 1 →
        ((W * x).trace).re = (μ - ((H * x).trace).re) / (2 * ν) := by
  obtain ⟨hμ1, hμ2⟩ := abs_le.mp hμ
  have h2ν : 0 < 2 * ν := by linarith
  have hc0 : (0 : ℂ) ≤ (((2 * ν)⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr h2ν.le)
  have hcc : (((2 * ν)⁻¹ : ℝ) : ℂ) * ((2 * ν : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ h2ν.ne', Complex.ofReal_one]
  -- `X = μ - H` satisfies `-2ν ≤ X ≤ 2ν`, and `W = X/(2ν)`
  set X : Matrix n n ℂ := (μ : ℂ) • 1 - H with hX
  set W : Matrix n n ℂ := (((2 * ν)⁻¹ : ℝ) : ℂ) • X with hW
  have hval : ∀ x : Matrix n n ℂ, x.trace = 1 →
      ((W * x).trace).re = (μ - ((H * x).trace).re) / (2 * ν) := by
    intro x hx
    rw [hW, hX, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      trace_sub, trace_smul, hx]
    simp only [smul_eq_mul, mul_one, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
    rw [div_eq_inv_mul]
  have e1 : ((2 * ν : ℝ) : ℂ) • (1 : Matrix n n ℂ) - X =
      ((ν - μ : ℝ) : ℂ) • (1 : Matrix n n ℂ) + ((ν : ℂ) • 1 + H) := by
    rw [hX]
    push_cast
    module
  have e2 : ((2 * ν : ℝ) : ℂ) • (1 : Matrix n n ℂ) + X =
      ((ν + μ : ℝ) : ℂ) • (1 : Matrix n n ℂ) + ((ν : ℂ) • 1 - H) := by
    rw [hX]
    push_cast
    module
  have hP1 : (((2 * ν : ℝ) : ℂ) • (1 : Matrix n n ℂ) - X).PosSemidef := by
    rw [e1]
    exact (PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith))).add hp
  have hP2 : (((2 * ν : ℝ) : ℂ) • (1 : Matrix n n ℂ) + X).PosSemidef := by
    rw [e2]
    exact (PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith))).add hm
  refine ⟨W, ?_, ?_, hval⟩
  · have h := hP1.smul hc0
    rwa [smul_sub, smul_smul, hcc, one_smul] at h
  · have h := hP2.smul hc0
    rwa [smul_add, smul_smul, hcc, one_smul] at h

/-- Trace-norm duality for the distance to a compact convex set `S` of Hermitian matrices of
unit trace that contains a state: if every `W` with `-1 ≤ W ≤ 1` and `Tr(Wσ) ≥ 0` for all
`σ ∈ S` satisfies `Tr(Wρ) ≥ -ε`, then `ρ` is within trace-norm distance `2ε` of an element
of `S`. -/
theorem exists_mem_traceNorm_le {S : Set (Matrix n n ℂ)} (hSc : IsCompact S)
    (hSconv : Convex ℝ S) (hSH : ∀ σ ∈ S, σ.IsHermitian) (hStr : ∀ σ ∈ S, σ.trace = 1)
    (hSst : ∃ σ ∈ S, IsState σ) {ρ : Matrix n n ℂ} (hρ : IsState ρ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ W : Matrix n n ℂ, (1 - W).PosSemidef → (1 + W).PosSemidef →
      (∀ σ ∈ S, 0 ≤ ((W * σ).trace).re) → -ε ≤ ((W * ρ).trace).re) :
    ∃ σ ∈ S, traceNorm (ρ - σ) ≤ 2 * ε := by
  by_contra hcon
  push_neg at hcon
  haveI : LocallyConvexSpace ℝ (Matrix n n ℂ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (n → n → ℂ))
  haveI : Nonempty n := nonempty_of_isState hρ
  -- separate `S` from the trace-norm ball of radius `2ε` around `ρ`
  have hdisj : Disjoint S (dualBall ρ (2 * ε)) :=
    Set.disjoint_left.mpr fun σ hσ hσt =>
      not_le.mpr (hcon σ hσ) (traceNorm_sub_le_of_mem_dualBall hρ.1.isHermitian hσt)
  obtain ⟨f, s₁, s₂, hf₁, h12, hf₂⟩ := geometric_hahn_banach_compact_closed
    hSconv hSc (convex_dualBall ρ (2 * ε)) (isClosed_dualBall ρ (2 * ε)) hdisj
  obtain ⟨H, hH, hfH⟩ := exists_isHermitian_of_real_functional (f : Matrix n n ℂ →ₗ[ℝ] ℝ)
  have hfσ : ∀ σ ∈ S, ((H * σ).trace).re < s₁ := fun σ hσ => by
    have hval : f σ = ((H * σ).trace).re := hfH σ (hSH σ hσ)
    rw [← hval]
    exact hf₁ σ hσ
  -- the operator norm `ν` of `H` and a unit vector `w` attaining it
  obtain ⟨ν, w, hw, hm, hp, hνw⟩ := exists_isUnitVec_abs_re_trace_mul_proj_eq hH
  -- `ρ ∓ 2ε |w⟩⟨w|` lies in the ball, hence `s₂ < Tr(Hρ) - 2εν`
  have hball : s₂ < ((H * ρ).trace).re - 2 * ε * ν := by
    have key : ∀ c : ℝ, |c| ≤ 2 * ε →
        s₂ < ((H * ρ).trace).re - c * ((H * proj w).trace).re := by
      intro c hc
      have hmem := sub_smul_proj_mem_dualBall hρ.1.isHermitian hw hc
      have hlt := hf₂ _ hmem
      have hval : f (ρ - (c : ℂ) • proj w) = ((H * (ρ - (c : ℂ) • proj w)).trace).re :=
        hfH _ hmem.1
      rw [hval, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul,
        Complex.sub_re, Complex.re_ofReal_mul] at hlt
      exact hlt
    have h1 := key (2 * ε) (by rw [abs_of_nonneg (by linarith)])
    have h2 := key (-(2 * ε)) (by rw [abs_neg, abs_of_nonneg (by linarith)])
    rcases abs_cases ((H * proj w).trace).re with ⟨habs, -⟩ | ⟨habs, -⟩
    · rw [← hνw, habs]
      linarith
    · rw [← hνw, habs]
      linarith
  -- `-ν < s₁ < ν`, by evaluating `H` on a state in `S` and on `ρ`; in particular `ν > 0`
  obtain ⟨σ₀, hσ₀, hσ₀st⟩ := hSst
  have hσν := abs_le.mp (abs_re_trace_mul_le_of_isState hσ₀st hm hp)
  have hρν := abs_le.mp (abs_re_trace_mul_le_of_isState hρ hm hp)
  have hσ₀lt := hfσ σ₀ hσ₀
  have hν0 : 0 ≤ ν := hνw ▸ abs_nonneg _
  have hεν : 0 ≤ 2 * ε * ν := by positivity
  have hνpos : 0 < ν := by linarith [hσν.1, hρν.2]
  -- the witness `W = (s₁ - H)/(2ν)`
  obtain ⟨W, hW1, hW2, hWval⟩ := exists_contraction_of_bound (μ := s₁) hνpos
    (abs_le.mpr ⟨by linarith [hσν.1], by linarith [hρν.2]⟩) hm hp
  have hWS : ∀ σ ∈ S, 0 ≤ ((W * σ).trace).re := fun σ hσ => by
    rw [hWval σ (hStr σ hσ)]
    exact div_nonneg (sub_nonneg.mpr (hfσ σ hσ).le) (by linarith)
  have hfinal := h W hW1 hW2 hWS
  rw [hWval ρ hρ.2] at hfinal
  have hlt : (s₁ - ((H * ρ).trace).re) / (2 * ν) < -ε := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith

end general

end MultiDuality

/-! ### The distance to the separable states -/

section witness

variable {α β : Type*} [Fintype α] [Fintype β]

/-- If `A ⊗ B` has positive dimension, there is a separable state. -/
lemma exists_mem_Sep_isState [Nonempty (α × β)] : ∃ σ ∈ Sep α β, IsState σ := by
  classical
  obtain ⟨⟨a, b⟩⟩ := ‹Nonempty (α × β)›
  have hu : IsUnitVec (Pi.single a (1 : ℂ)) := by simp [IsUnitVec]
  have hv : IsUnitVec (Pi.single b (1 : ℂ)) := by simp [IsUnitVec]
  have hmem : proj (tprod (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ))) ∈ Sep α β :=
    subset_convexHull ℝ _ ⟨_, _, hu, hv, rfl⟩
  exact ⟨_, hmem, posSemidef_vecMulVec_self_star _, trace_eq_one_of_mem_Sep hmem⟩

variable [DecidableEq α] [DecidableEq β]

/-- From a separating functional to a witness: if `-ν ≤ H ≤ ν` with `ν > 0`, `|μ| ≤ ν` and
`Tr(Hσ) ≤ μ` for all separable `σ`, then `W = (μ - H)/(2ν)` satisfies `-1 ≤ W ≤ 1`, is
block-positive, and `Tr(Wx) = (μ - Tr(Hx))/(2ν)` for every `x` of unit trace. -/
lemma exists_witness_of_re_trace_le_on_Sep {H : Matrix (α × β) (α × β) ℂ} {ν μ : ℝ}
    (hν : 0 < ν) (hμ : |μ| ≤ ν)
    (hm : ((ν : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) - H).PosSemidef)
    (hp : ((ν : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) + H).PosSemidef)
    (hsep : ∀ σ ∈ Sep α β, ((H * σ).trace).re ≤ μ) :
    ∃ W : Matrix (α × β) (α × β) ℂ, (1 - W).PosSemidef ∧ (1 + W).PosSemidef ∧
      (∀ (u : α → ℂ) (v : β → ℂ), 0 ≤ pW W u v) ∧
      ∀ x : Matrix (α × β) (α × β) ℂ, x.trace = 1 →
        ((W * x).trace).re = (μ - ((H * x).trace).re) / (2 * ν) := by
  obtain ⟨W, hW₁, hW₂, hval⟩ := MultiDuality.exists_contraction_of_bound hν hμ hm hp
  refine ⟨W, hW₁, hW₂, pW_nonneg_of_unit fun u v hu hv => ?_, hval⟩
  have hmem : proj (tprod u v) ∈ Sep α β := subset_convexHull ℝ _ ⟨u, v, hu, hv, rfl⟩
  have h := hval _ (trace_eq_one_of_mem_Sep hmem)
  rw [trace_mul_proj W] at h
  exact h.ge.trans' (div_nonneg (sub_nonneg.mpr (hsep _ hmem)) (by linarith))

/-- Trace-norm duality for the distance to the separable states: if every block-positive `W`
with `-1 ≤ W ≤ 1` satisfies `Tr(Wρ) ≥ -ε`, then `ρ` is within trace-norm distance `2ε` of a
separable state. -/
theorem exists_sep_traceNorm_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ W : Matrix (α × β) (α × β) ℂ, (1 - W).PosSemidef → (1 + W).PosSemidef →
      (∀ (u : α → ℂ) (v : β → ℂ), 0 ≤ pW W u v) → -ε ≤ ((W * ρ).trace).re) :
    ∃ σ ∈ Sep α β, traceNorm (ρ - σ) ≤ 2 * ε := by
  haveI : Nonempty (α × β) := nonempty_of_isState hρ
  refine MultiDuality.exists_mem_traceNorm_le isCompact_Sep (convex_convexHull ℝ _)
    (fun _ hσ => isHermitian_of_mem_Sep hσ) (fun _ hσ => trace_eq_one_of_mem_Sep hσ)
    exists_mem_Sep_isState hρ hε fun W h₁ h₂ hW => h W h₁ h₂ ?_
  refine pW_nonneg_of_unit fun u v hu hv => ?_
  have hmem : proj (tprod u v) ∈ Sep α β := subset_convexHull ℝ _ ⟨u, v, hu, hv, rfl⟩
  simpa only [trace_mul_proj, pW] using hW _ hmem

end witness

end PPTBose
