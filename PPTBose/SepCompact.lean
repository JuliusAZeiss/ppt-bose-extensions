import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import PPTBose.TraceNorm

/-!
# The set of separable states is compact

* `isCompact_convexHull_of_isCompact`: in a finite-dimensional real vector space the convex
  hull of a compact set is compact (by Carathéodory's theorem it is a continuous image of the
  product of a simplex and finitely many copies of the set).
* `isCompact_Sep`: `Sep(A:B)` is compact, hence closed.
* `trace_eq_one_of_mem_Sep`: separable states have unit trace.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

/-- In a finite-dimensional real topological vector space, the convex hull of a compact set is
compact. -/
theorem isCompact_convexHull_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  set N := Module.finrank ℝ E + 1 with hN
  let Φ : (Fin N → ℝ) × (Fin N → E) → E := fun p => ∑ i, p.1 i • p.2 i
  have hΦ : Continuous Φ :=
    continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have hK : IsCompact (stdSimplex ℝ (Fin N) ×ˢ (Set.univ.pi fun _ : Fin N => s)) :=
    (isCompact_stdSimplex (Fin N)).prod (isCompact_univ_pi fun _ => hs)
  have himg : convexHull ℝ s = Φ '' (stdSimplex ℝ (Fin N) ×ˢ (Set.univ.pi fun _ : Fin N => s)) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ N :=
        hai.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
      obtain ⟨e⟩ : Nonempty (ι ↪ Fin N) :=
        Function.Embedding.nonempty_of_card_le (by simpa using hcard)
      have hne : Nonempty ι := by
        by_contra h
        rw [not_nonempty_iff] at h
        simp at hw1
      obtain ⟨i₀⟩ := hne
      have hnn : ∀ j, 0 ≤ Function.extend e w 0 j := by
        intro j
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [e.injective.extend_apply]
          exact (hw i).le
        · rw [Function.extend_apply' _ _ _ hj]
          simp
      have hone : ∑ j, Function.extend e w 0 j = 1 := by
        rw [← hw1]
        symm
        exact Fintype.sum_of_injective e e.injective w _
          (fun j hj => Function.extend_apply' _ _ _ (by simpa using hj))
          (fun i => (e.injective.extend_apply _ _ _).symm)
      have hmem : ∀ j, Function.extend e z (fun _ => z i₀) j ∈ s := by
        intro j
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [e.injective.extend_apply]
          exact hz ⟨i, rfl⟩
        · rw [Function.extend_apply' _ _ _ hj]
          exact hz ⟨i₀, rfl⟩
      have hsum : ∑ j, Function.extend e w 0 j • Function.extend e z (fun _ => z i₀) j = x := by
        rw [← hx']
        symm
        refine Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) (fun i => ?_)
        · rw [Function.extend_apply' w _ _ (by simpa using hj)]
          simp
        · rw [e.injective.extend_apply, e.injective.extend_apply]
      exact ⟨(Function.extend e w 0, Function.extend e z fun _ => z i₀),
        ⟨⟨hnn, hone⟩, fun j _ => hmem j⟩, hsum⟩
    · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i)))
  rw [himg]
  exact hK.image hΦ

/-- `⟨u|u⟩` is the sum of the squared absolute values of the entries. -/
lemma star_dotProduct_self {n : Type*} [Fintype n] (u : n → ℂ) :
    star u ⬝ᵥ u = ((∑ j, ‖u j‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- The unit sphere of `ℂ^n` is compact. -/
lemma isCompact_unitVec {n : Type*} [Fintype n] : IsCompact {u : n → ℂ | IsUnitVec u} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq (Continuous.dotProduct (continuous_star.comp continuous_id) continuous_id)
      continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : n → ℂ)) (r := 1)).subset fun u hu => ?_
    have hu' : star u ⬝ᵥ u = 1 := hu
    rw [star_dotProduct_self] at hu'
    have hsum : ∑ j, ‖u j‖ ^ 2 = 1 := by exact_mod_cast hu'
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : ‖u i‖ ^ 2 ≤ 1 :=
      hsum ▸ Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (u i)]

section

variable {α β : Type*} [Fintype α] [Fintype β]

/-- `Sep(A:B)` is compact. -/
theorem isCompact_Sep [DecidableEq α] [DecidableEq β] : IsCompact (Sep α β) := by
  have himg : {σ : Matrix (α × β) (α × β) ℂ | ∃ (u : α → ℂ) (v : β → ℂ),
      IsUnitVec u ∧ IsUnitVec v ∧ σ = proj (tprod u v)} =
      (fun p : (α → ℂ) × (β → ℂ) => proj (tprod p.1 p.2)) ''
        ({u | IsUnitVec u} ×ˢ {v | IsUnitVec v}) := by
    ext σ
    constructor
    · rintro ⟨u, v, hu, hv, rfl⟩
      exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact ⟨u, v, hu, hv, rfl⟩
  have hcont : Continuous fun p : (α → ℂ) × (β → ℂ) => proj (tprod p.1 p.2) := by
    refine continuous_matrix fun i j => ?_
    simp only [proj, vecMulVec_apply, tprod_apply, Pi.star_apply]
    fun_prop
  unfold Sep
  rw [himg]
  exact isCompact_convexHull_of_isCompact ((isCompact_unitVec.prod isCompact_unitVec).image hcont)

/-- Separable states have unit trace. -/
lemma trace_eq_one_of_mem_Sep {σ : Matrix (α × β) (α × β) ℂ} (hσ : σ ∈ Sep α β) :
    σ.trace = 1 := by
  have hconv : Convex ℝ {τ : Matrix (α × β) (α × β) ℂ | τ.trace = 1} := by
    intro x hx y hy s t _ _ hst
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [trace_add, trace_smul, trace_smul, hx, hy, Complex.real_smul, Complex.real_smul,
      mul_one, mul_one, ← Complex.ofReal_add, hst, Complex.ofReal_one]
  refine convexHull_min ?_ hconv hσ
  rintro _ ⟨u, v, hu, hv, rfl⟩
  have hu' : star u ⬝ᵥ u = 1 := hu
  have hv' : star v ⬝ᵥ v = 1 := hv
  simp only [Set.mem_setOf_eq, proj, trace_vecMulVec, dotProduct, tprod_apply, Pi.star_apply,
    Fintype.sum_prod_type, star_mul']
  have h : ∀ (i : α) (j : β), u i * v j * (star (u i) * star (v j)) =
      (star (u i) * u i) * (star (v j) * v j) := fun i j => by ring
  simp only [h, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [dotProduct, Pi.star_apply] at hu' hv'
  rw [hu', hv', one_mul]

end

end PPTBose
