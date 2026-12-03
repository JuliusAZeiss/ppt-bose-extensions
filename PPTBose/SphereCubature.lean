import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Integral
import Mathlib.Data.Finsupp.Weight
import Mathlib.Topology.Algebra.MvPolynomial
import PPTBose.SepCompact
import PPTBose.SphereMeasure

/-!
# Cubature on the sphere

`exists_cubature`: for every degree `n` there are finitely many points `y_k` of the unit sphere
of `ℝ^D` and weights `w_k ≥ 0` with `∑_k w_k = 1` such that

`∫ P(c) dc = ∑_k w_k P(y_k)`

for every real polynomial `P` of total degree at most `n`, where `dc` is the uniform probability
measure on the sphere.

In the proof of Proposition 12 the integrals over the centres of the localisation kernels are
replaced by these finite averages, so that the moment functional can be exchanged with the
average by linearity. The proof: the vector of the values of all monomials of degree at most `n`
is a continuous function on the sphere; its integral lies in the closed convex hull of its
range (Jensen's inequality for convex sets, `Convex.integral_mem`); the convex hull of a compact
set in finite dimension is compact (`isCompact_convexHull_of_isCompact`), hence closed; and a
point of a convex hull is a finite convex combination of points of the set.
-/

open MeasureTheory Metric

noncomputable section

namespace PPTBose

/-- The exponents of the monomials of total degree at most `n` in `D` variables. -/
def lowExps (D n : ℕ) : Finset (Fin D →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := Fin D) n).toFinset

lemma mem_lowExps {D n : ℕ} {s : Fin D →₀ ℕ} : s ∈ lowExps D n ↔ s.degree ≤ n := by
  simp [lowExps]

/-- The values of all monomials of total degree at most `n` at a point. -/
def momentVec (D n : ℕ) (x : Fin D → ℝ) : lowExps D n → ℝ :=
  fun s => MvPolynomial.eval x (MvPolynomial.monomial (s : Fin D →₀ ℕ) 1)

lemma continuous_momentVec (D n : ℕ) : Continuous (momentVec D n) :=
  continuous_pi fun _ => MvPolynomial.continuous_eval _

/-- The coordinates of a point of `ℝ^D`. -/
def coords {D : ℕ} (c : EuclideanSpace ℝ (Fin D)) : Fin D → ℝ := fun i => c i

lemma continuous_coords (D : ℕ) : Continuous (coords (D := D)) :=
  continuous_pi fun i => PiLp.continuous_apply 2 _ i

/-- A polynomial is the sum of its monomials. -/
lemma eval_eq_sum_coeff_mul {D : ℕ} (x : Fin D → ℝ) (P : MvPolynomial (Fin D) ℝ) :
    MvPolynomial.eval x P =
      ∑ s ∈ P.support, P.coeff s * MvPolynomial.eval x (MvPolynomial.monomial s 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]

lemma degree_le_of_mem_support {D n : ℕ} {P : MvPolynomial (Fin D) ℝ} (hP : P.totalDegree ≤ n)
    {s : Fin D →₀ ℕ} (hs : s ∈ P.support) : s.degree ≤ n := by
  refine le_trans ?_ hP
  have h := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.degree_apply]

lemma nontrivial_euclideanSpace {D : ℕ} (hD : 1 ≤ D) : Nontrivial (EuclideanSpace ℝ (Fin D)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

/-- **Cubature on the sphere.** For every `n` there are finitely many points `y_k` of the unit
sphere of `ℝ^D` and weights `w_k ≥ 0` with `∑_k w_k = 1` such that `∫ P dσ = ∑_k w_k P(y_k)` for
every real polynomial `P` of total degree at most `n`. -/
theorem exists_cubature (D : ℕ) (hD : 1 ≤ D) (n : ℕ) :
    ∃ (K : ℕ) (w : Fin K → ℝ) (y : Fin K → EuclideanSpace ℝ (Fin D)),
      (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k, ‖y k‖ = 1) ∧
      ∀ P : MvPolynomial (Fin D) ℝ, P.totalDegree ≤ n →
        ∫ c, MvPolynomial.eval (coords (c : EuclideanSpace ℝ (Fin D))) P ∂sphereProb D =
          ∑ k, w k * MvPolynomial.eval (coords (y k)) P := by
  haveI := nontrivial_euclideanSpace hD
  haveI : IsProbabilityMeasure (sphereProb D) := by
    rw [sphereProb_eq_sphereUnif]; infer_instance
  set E := EuclideanSpace ℝ (Fin D)
  -- the moment map on the sphere
  set Φ : sphere (0 : E) 1 → (lowExps D n → ℝ) := fun c => momentVec D n (coords (c : E)) with hΦ
  have hΦc : Continuous Φ :=
    (continuous_momentVec D n).comp ((continuous_coords D).comp continuous_subtype_val)
  have hΦi : Integrable Φ (sphereProb D) :=
    hΦc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set S : Set (lowExps D n → ℝ) := convexHull ℝ (Set.range Φ) with hS
  have hSc : IsCompact S := isCompact_convexHull_of_isCompact (isCompact_range hΦc)
  have hmem : (∫ c, Φ c ∂sphereProb D) ∈ S :=
    (convex_convexHull ℝ _).integral_mem hSc.isClosed
      (Filter.Eventually.of_forall fun c => subset_convexHull ℝ _ ⟨c, rfl⟩) hΦi
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hmem
  choose c hc using hz
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k => w (e.symm k), fun k => (c (e.symm k) : E),
    fun k => hw0 _, ?_, fun k => by simp, fun P hP => ?_⟩
  · rw [← hw1]; exact Equiv.sum_comp e.symm w
  -- integrals of monomials are coordinates of the integral of `Φ`
  have hmon : ∀ s (hs : s ∈ lowExps D n),
      ∫ x, MvPolynomial.eval (coords (x : E)) (MvPolynomial.monomial s 1) ∂sphereProb D =
        ∑ i, w i * MvPolynomial.eval (coords (c i : E)) (MvPolynomial.monomial s 1) := by
    intro s hs
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : lowExps D n => ℝ)
      ⟨s, hs⟩).integral_comp_comm hΦi
    have h2 := congrFun hsum ⟨s, hs⟩
    simp only [ContinuousLinearMap.proj_apply] at h1
    rw [← h2, Finset.sum_apply] at h1
    rw [show (fun x : sphere (0 : E) 1 =>
        MvPolynomial.eval (coords (x : E)) (MvPolynomial.monomial s 1)) = fun x => Φ x ⟨s, hs⟩
      from rfl, h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← hc i]
    rfl
  have hint : ∀ s ∈ P.support, Integrable (fun x : sphere (0 : E) 1 =>
      P.coeff s * MvPolynomial.eval (coords (x : E)) (MvPolynomial.monomial s 1))
        (sphereProb D) := fun s _ =>
    ((continuous_const.mul ((MvPolynomial.continuous_eval _).comp
      ((continuous_coords D).comp continuous_subtype_val)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [eval_eq_sum_coeff_mul _ P]
  rw [integral_finset_sum _ hint]
  simp only [integral_const_mul]
  rw [Finset.sum_congr rfl fun s hs => by
    rw [hmon s (mem_lowExps.mpr (degree_le_of_mem_support hP hs))]]
  rw [Equiv.sum_comp e.symm (fun i => w i * ∑ s ∈ P.support,
    P.coeff s * MvPolynomial.eval (coords (c i : E)) (MvPolynomial.monomial s 1))]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  ring

end PPTBose
