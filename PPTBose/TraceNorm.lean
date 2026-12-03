import Mathlib.Analysis.Matrix.PosDef
import PPTBose.States

/-!
# The trace norm of a Hermitian matrix and entanglement witnesses

* `traceNorm_eq_sum_abs_eigenvalues`: for Hermitian `Y`, `‖Y‖₁` is the sum of the absolute
  values of the eigenvalues of `Y`.
* `re_trace_mul_le_traceNorm`: for Hermitian `Y` and `-1 ≤ H ≤ 1`, `Tr(HY) ≤ ‖Y‖₁`
  (the easy direction of trace-norm duality).
* `le_traceNorm_sub_of_witness`: if `W` is block-positive with `-1 ≤ W ≤ 1`, then every
  separable state `σ` satisfies `‖ρ - σ‖₁ ≥ -Tr(Wρ)`. This is the step
  "`‖ρ - σ‖₁ ≥ Tr[W(σ - ρ)]`" used in all lower bounds of the paper.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The eigenvalues of `Y†Y` for Hermitian `Y` are the squares of the eigenvalues of `Y`, as
multisets of complex numbers. -/
lemma eigenvalues_conjTranspose_mul_self_map {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    Multiset.map (fun i => ((isHermitian_conjTranspose_mul_self Y).eigenvalues i : ℂ))
        Finset.univ.val =
      Multiset.map (fun i => ((hY.eigenvalues i : ℂ)) ^ 2) Finset.univ.val := by
  have h1 := (isHermitian_conjTranspose_mul_self Y).roots_charpoly_eq_eigenvalues
  have h2 : (Yᴴ * Y).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (((hY.eigenvalues i : ℂ)) ^ 2)) := by
    have hD : Yᴴ * Y = (hY.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => ((hY.eigenvalues i : ℂ)) ^ 2) *
          (star hY.eigenvectorUnitary : Matrix n n ℂ) := by
      have hs := hY.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      have hUU : (star hY.eigenvectorUnitary : Matrix n n ℂ) *
          (hY.eigenvectorUnitary : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self _
      have hdd : diagonal (RCLike.ofReal ∘ hY.eigenvalues : n → ℂ) *
          diagonal (RCLike.ofReal ∘ hY.eigenvalues : n → ℂ) =
            diagonal (fun i => ((hY.eigenvalues i : ℂ)) ^ 2) := by
        rw [diagonal_mul_diagonal]
        congr 1
        funext i
        simp [sq]
      rw [hY.eq]
      conv_lhs => rw [hs]
      calc (hY.eigenvectorUnitary : Matrix n n ℂ) *
              diagonal (RCLike.ofReal ∘ hY.eigenvalues : n → ℂ) *
              (star hY.eigenvectorUnitary : Matrix n n ℂ) *
            ((hY.eigenvectorUnitary : Matrix n n ℂ) *
              diagonal (RCLike.ofReal ∘ hY.eigenvalues : n → ℂ) *
              (star hY.eigenvectorUnitary : Matrix n n ℂ))
          = (hY.eigenvectorUnitary : Matrix n n ℂ) *
              (diagonal (RCLike.ofReal ∘ hY.eigenvalues : n → ℂ) *
                ((star hY.eigenvectorUnitary : Matrix n n ℂ) *
                  (hY.eigenvectorUnitary : Matrix n n ℂ)) *
                diagonal (RCLike.ofReal ∘ hY.eigenvalues : n → ℂ)) *
              (star hY.eigenvectorUnitary : Matrix n n ℂ) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU, Matrix.mul_one, hdd]
    rw [hD, charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
      charpoly_diagonal]
  have h3 : (∏ i, (Polynomial.X - Polynomial.C (((hY.eigenvalues i : ℂ)) ^ 2))).roots =
      Multiset.map (fun i => ((hY.eigenvalues i : ℂ)) ^ 2) Finset.univ.val := by
    rw [Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [h2, h3] at h1
  simpa [Function.comp_def] using h1.symm

/-- For a Hermitian matrix, the trace norm is the sum of the absolute values of the
eigenvalues. -/
theorem traceNorm_eq_sum_abs_eigenvalues {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    traceNorm Y = ∑ i, |hY.eigenvalues i| := by
  have h := congrArg (fun s => (Multiset.map (fun z : ℂ => Real.sqrt z.re) s).sum)
    (eigenvalues_conjTranspose_mul_self_map hY)
  simp only [Multiset.map_map, Function.comp_def] at h
  have h' : ∑ i, Real.sqrt (((isHermitian_conjTranspose_mul_self Y).eigenvalues i : ℂ)).re =
      ∑ i, Real.sqrt ((((hY.eigenvalues i : ℂ)) ^ 2).re) := h
  unfold traceNorm
  simp only [Complex.ofReal_re] at h'
  rw [h']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq_eq_abs]

/-- The trace norm in terms of the roots of the characteristic polynomial of `Y†Y`. -/
lemma traceNorm_eq_roots (Y : Matrix n n ℂ) :
    traceNorm Y = (Multiset.map (fun z : ℂ => Real.sqrt z.re) (Yᴴ * Y).charpoly.roots).sum := by
  rw [(isHermitian_conjTranspose_mul_self Y).roots_charpoly_eq_eigenvalues, Multiset.map_map]
  unfold traceNorm
  rw [Finset.sum_eq_multiset_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun i _ => ?_)
  simp

/-- The trace norm does not change when rows and columns are relabelled. -/
theorem traceNorm_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (Y : Matrix n n ℂ) : traceNorm (Matrix.reindex e e Y) = traceNorm Y := by
  rw [traceNorm_eq_roots, traceNorm_eq_roots]
  have h : (Matrix.reindex e e Y)ᴴ * Matrix.reindex e e Y = Matrix.reindex e e (Yᴴ * Y) := by
    simp only [Matrix.reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
  rw [h, charpoly_reindex]

/-- The easy direction of trace-norm duality: `Tr(HY) ≤ ‖Y‖₁` for Hermitian `Y` and
`-1 ≤ H ≤ 1`. -/
theorem re_trace_mul_le_traceNorm {H Y : Matrix n n ℂ} (hY : Y.IsHermitian)
    (h₁ : (1 - H).PosSemidef) (h₂ : (1 + H).PosSemidef) :
    ((H * Y).trace).re ≤ traceNorm Y := by
  rw [traceNorm_eq_sum_abs_eigenvalues hY]
  set U : Matrix n n ℂ := (hY.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUs : (star hY.eigenvectorUnitary : Matrix n n ℂ) = Uᴴ := rfl
  have hUU : Uᴴ * U = 1 := by
    rw [← hUs]; exact Unitary.coe_star_mul_self _
  have hs : Y = U * diagonal (RCLike.ofReal ∘ hY.eigenvalues : n → ℂ) * Uᴴ := by
    have := hY.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at this
  -- the matrix `M = U† H U` has diagonal entries with real part in `[-1, 1]`
  set M : Matrix n n ℂ := Uᴴ * H * U with hM
  have hM1 : (1 - M).PosSemidef := by
    have := h₁.conjTranspose_mul_mul_same U
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU] at this
  have hM2 : (1 + M).PosSemidef := by
    have := h₂.conjTranspose_mul_mul_same U
    rwa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU] at this
  have hle : ∀ i, (M i i).re ≤ 1 := fun i => by
    have := (Complex.nonneg_iff.mp (hM1.diag_nonneg (i := i))).1
    simpa using this
  have hge : ∀ i, -1 ≤ (M i i).re := fun i => by
    have := (Complex.nonneg_iff.mp (hM2.diag_nonneg (i := i))).1
    simp only [add_apply, one_apply_eq, Complex.add_re, Complex.one_re] at this
    linarith
  have htr : (H * Y).trace = ∑ i, M i i * (hY.eigenvalues i : ℂ) := by
    conv_lhs => rw [hs]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, hM, mul_diagonal, Function.comp_apply]
    rfl
  rw [htr, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.re_mul_ofReal]
  have h1 := hle i
  have h2 := hge i
  rcases abs_cases (hY.eigenvalues i) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs] <;> nlinarith

/-! ### Separable states and witnesses -/

section witness

variable {α β : Type*} [Fintype α] [Fintype β]

/-- `Tr(W |w⟩⟨w|) = ⟨w| W |w⟩`. -/
lemma trace_mul_proj {m : Type*} [Fintype m] (W : Matrix m m ℂ) (w : m → ℂ) :
    (W * proj w).trace = star w ⬝ᵥ (W *ᵥ w) := by
  simp only [proj, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
    dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Separable states are Hermitian. -/
lemma isHermitian_of_mem_Sep {σ : Matrix (α × β) (α × β) ℂ} (hσ : σ ∈ Sep α β) :
    σ.IsHermitian := by
  have hconv : Convex ℝ {τ : Matrix (α × β) (α × β) ℂ | τ.IsHermitian} := by
    intro x hx y hy s t _ _ _
    simp only [Set.mem_setOf_eq, IsHermitian, conjTranspose_add, conjTranspose_smul] at hx hy ⊢
    rw [hx, hy]
    simp
  refine convexHull_min ?_ hconv hσ
  rintro _ ⟨u, v, -, -, rfl⟩
  simp [proj, IsHermitian, conjTranspose_vecMulVec]

/-- A block-positive operator has nonnegative expectation in every separable state. -/
lemma re_trace_mul_nonneg_of_mem_Sep {W σ : Matrix (α × β) (α × β) ℂ}
    (hW : ∀ (u : α → ℂ) (v : β → ℂ), 0 ≤ pW W u v) (hσ : σ ∈ Sep α β) :
    0 ≤ ((W * σ).trace).re := by
  have hconv : Convex ℝ {τ : Matrix (α × β) (α × β) ℂ | 0 ≤ ((W * τ).trace).re} := by
    intro x hx y hy s t hs ht _
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    positivity
  refine convexHull_min ?_ hconv hσ
  rintro _ ⟨u, v, -, -, rfl⟩
  simp only [Set.mem_setOf_eq, trace_mul_proj]
  exact hW u v

/-- The witness bound: if `W` satisfies `-1 ≤ W ≤ 1` and `p_W ≥ 0`, then
`‖ρ - σ‖₁ ≥ -Tr(Wρ)` for every Hermitian `ρ` and every separable state `σ`. -/
theorem le_traceNorm_sub_of_witness [DecidableEq α] [DecidableEq β]
    {W ρ σ : Matrix (α × β) (α × β) ℂ}
    (h₁ : (1 - W).PosSemidef) (h₂ : (1 + W).PosSemidef)
    (hW : ∀ (u : α → ℂ) (v : β → ℂ), 0 ≤ pW W u v) (hρ : ρ.IsHermitian) (hσ : σ ∈ Sep α β) :
    -((W * ρ).trace).re ≤ traceNorm (ρ - σ) := by
  have hH := re_trace_mul_le_traceNorm (H := -W) (hρ.sub (isHermitian_of_mem_Sep hσ))
    (by simpa [sub_neg_eq_add] using h₂) (by simpa [← sub_eq_add_neg] using h₁)
  have hnn := re_trace_mul_nonneg_of_mem_Sep hW hσ
  have : ((-W * (ρ - σ)).trace).re = -((W * ρ).trace).re + ((W * σ).trace).re := by
    simp [Matrix.mul_sub, Matrix.trace_sub]
    ring
  linarith

/-- `Δ ≥ ε`, certified by a witness: some Hermitian element `ρ` of `D` and some block-positive
`W` with `-1 ≤ W ≤ 1` satisfy `-Tr(Wρ) ≥ ε`. All lower bounds of the paper are proved in this
form; it implies the bound on the distance (`WitnessGE.distGE`) and, unlike the distance, it is
transported directly by local embeddings. -/
def WitnessGE [DecidableEq α] [DecidableEq β] (D : Set (Matrix (α × β) (α × β) ℂ)) (ε : ℝ) :
    Prop :=
  ∃ ρ ∈ D, ρ.IsHermitian ∧ ∃ W : Matrix (α × β) (α × β) ℂ,
    (1 - W).PosSemidef ∧ (1 + W).PosSemidef ∧ (∀ (u : α → ℂ) (v : β → ℂ), 0 ≤ pW W u v) ∧
      ε ≤ -((W * ρ).trace).re

theorem WitnessGE.distGE [DecidableEq α] [DecidableEq β] {D : Set (Matrix (α × β) (α × β) ℂ)}
    {ε : ℝ} (h : WitnessGE D ε) : DistGE D (Sep α β) ε := by
  obtain ⟨ρ, hρ, hH, W, h₁, h₂, hbp, hε⟩ := h
  exact ⟨ρ, hρ, fun σ hσ => hε.trans (le_traceNorm_sub_of_witness h₁ h₂ hbp hH hσ)⟩

lemma WitnessGE.mono [DecidableEq α] [DecidableEq β] {D D' : Set (Matrix (α × β) (α × β) ℂ)}
    {ε ε' : ℝ} (h : WitnessGE D ε) (hD : D ⊆ D') (hε : ε' ≤ ε) : WitnessGE D' ε' := by
  obtain ⟨ρ, hρ, hH, W, h₁, h₂, hbp, hle⟩ := h
  exact ⟨ρ, hD hρ, hH, W, h₁, h₂, hbp, hε.trans hle⟩

/-- The partial transpose of a positive semidefinite operator is block-positive:
`⟨u ⊗ v| M^{T_B} |u ⊗ v⟩ = ⟨u ⊗ v̄| M |u ⊗ v̄⟩`. -/
lemma pW_transposeB (M : Matrix (α × β) (α × β) ℂ) (u : α → ℂ) (v : β → ℂ) :
    pW (transposeB M) u v = pW M u (star v) := by
  unfold pW
  congr 1
  simp only [dotProduct, mulVec, Pi.star_apply, tprod_apply, transposeB_apply,
    Fintype.sum_prod_type, Finset.mul_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma pW_nonneg_of_posSemidef {M : Matrix (α × β) (α × β) ℂ} (hM : M.PosSemidef) (u : α → ℂ)
    (v : β → ℂ) : 0 ≤ pW M u v :=
  (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg (tprod u v))).1

end witness

end PPTBose
