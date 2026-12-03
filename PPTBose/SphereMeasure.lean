import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import PPTBose.AppendixUpperDefs

/-!
# The uniform measure on the unit sphere: invariance and measures of caps

Let `E` be a finite-dimensional real inner product space of dimension `p + 1 ≥ 1`, with unit
sphere `S` and Lebesgue measure `volume`. Mathlib defines the surface measure
`volume.toSphere` on `S` by `volume.toSphere s = dim E * volume (Ioo 0 1 • s)`, where
`Ioo 0 1 • s` is the open cone over `s`. This file studies its normalisation
`sphereUnif E`, which for `E = ℝ^D` is the measure `sphereProb D` of
`PPTBose/AppendixUpperDefs.lean`.

* `sphereUnif E` is a probability measure, and continuous functions on `S` are integrable.
* A linear isometry `R` of `E` induces a measurable equivalence `sphereIso R` of `S` that
  preserves `sphereUnif E` (`measurePreserving_sphereIso`, `integral_sphereIso`). Hence
  `∫ f ⟪u, c⟫ dc` depends on `u` only through `‖u‖` (`integral_inner_eq_of_norm_eq`, by the
  reflection that maps `u` to `u'`), and `∫ f (-⟪u, c⟫) dc = ∫ f ⟪u, c⟫ dc`
  (`integral_neg_inner`).
* For a unit vector `x` let `sphereCap x r = {c ∈ S | ‖c - x‖ ≤ r}`. The cone over the cap is
  covered by `⌊1/r⌋ + 1` balls of radius `2r` and, for `r = 1/n`, contains `n` disjoint balls
  of radius `r/8`. This gives `sphereUnif_cap_le : σ (sphereCap x r) ≤ 4 (2r)^p` for all
  `r > 0` and `sphereUnif_cap_ge : σ (sphereCap x (1/n)) ≥ (1/8) (1/(8n))^p`.
-/

open MeasureTheory Metric Set
open scoped Pointwise ENNReal

noncomputable section

namespace PPTBose

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The normalised surface measure -/

/-- The uniform probability measure on the unit sphere of a finite-dimensional real inner
product space: the surface measure `volume.toSphere` divided by its total mass. -/
def sphereUnif (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure (sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

/-- The measure `sphereProb D` is `sphereUnif` of `ℝ^D`. -/
theorem sphereProb_eq_sphereUnif (D : ℕ) :
    sphereProb D = sphereUnif (EuclideanSpace ℝ (Fin D)) := rfl

instance sphereUnif_isProbabilityMeasure [Nontrivial E] :
    IsProbabilityMeasure (sphereUnif E) := by
  haveI : NeZero (volume : Measure E).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  exact isProbabilityMeasureSMul

/-- Continuous functions on the unit sphere are integrable. -/
theorem integrable_sphereUnif_of_continuous [Nontrivial E] {f : sphere (0 : E) 1 → ℝ}
    (hf : Continuous f) : Integrable f (sphereUnif E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-! ## Invariance under linear isometries -/

/-- The map of the unit sphere induced by a linear isometry of `E`. -/
def sphereMap (R : E ≃ₗᵢ[ℝ] E) (c : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  ⟨R c, by rw [mem_sphere_zero_iff_norm, R.norm_map, norm_eq_of_mem_sphere]⟩

omit [FiniteDimensional ℝ E] in
theorem measurable_sphereMap (R : E ≃ₗᵢ[ℝ] E) : Measurable (sphereMap R) :=
  (R.continuous.comp continuous_subtype_val).measurable.subtype_mk

/-- The measurable equivalence of the unit sphere induced by a linear isometry of `E`. -/
def sphereIso (R : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 where
  toFun := sphereMap R
  invFun := sphereMap R.symm
  left_inv _ := Subtype.ext (R.symm_apply_apply _)
  right_inv _ := Subtype.ext (R.apply_symm_apply _)
  measurable_toFun := measurable_sphereMap R
  measurable_invFun := measurable_sphereMap R.symm

omit [FiniteDimensional ℝ E] in
@[simp]
theorem coe_sphereIso (R : E ≃ₗᵢ[ℝ] E) (c : sphere (0 : E) 1) :
    ((sphereIso R c : sphere (0 : E) 1) : E) = R c := rfl

omit [FiniteDimensional ℝ E] in
/-- The cone over the preimage of `s` under `sphereIso R` is the preimage of the cone over
`s` under `R`. -/
theorem cone_preimage_sphereIso (R : E ≃ₗᵢ[ℝ] E) (s : Set (sphere (0 : E) 1)) :
    Ioo (0 : ℝ) 1 • ((↑) '' (sphereIso R ⁻¹' s) : Set E) =
      R ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set E)) := by
  ext y
  constructor
  · rintro ⟨t, ht, _, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨t, ht, R c, ⟨sphereIso R c, hc, rfl⟩, by simp⟩
  · rintro ⟨t, ht, _, ⟨c, hc, rfl⟩, h⟩
    refine ⟨t, ht, R.symm c, ⟨(sphereIso R).symm c, ?_, rfl⟩, ?_⟩
    · simpa using hc
    · have h' : R (t • R.symm (c : E)) = R y := by simpa using h
      exact R.injective h'

/-- The surface measure is invariant under linear isometries. -/
theorem measurePreserving_sphereIso_toSphere (R : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereIso R) (volume : Measure E).toSphere
      (volume : Measure E).toSphere := by
  refine ⟨(sphereIso R).measurable, Measure.ext fun s hs => ?_⟩
  rw [(sphereIso R).map_apply, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ ((sphereIso R).measurable hs), cone_preimage_sphereIso]
  congr 1
  exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding _

/-- The uniform measure on the sphere is invariant under linear isometries. -/
theorem measurePreserving_sphereIso (R : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereIso R) (sphereUnif E) (sphereUnif E) :=
  (measurePreserving_sphereIso_toSphere R).smul_measure _

/-- Integrals over the sphere are invariant under linear isometries. -/
theorem integral_sphereIso (R : E ≃ₗᵢ[ℝ] E) (F : sphere (0 : E) 1 → ℝ) :
    ∫ c, F (sphereIso R c) ∂sphereUnif E = ∫ c, F c ∂sphereUnif E :=
  (measurePreserving_sphereIso R).integral_comp' F

/-- The integral of a function of `⟪u, c⟫` over the sphere depends on `u` only through its
norm. -/
theorem integral_inner_eq_of_norm_eq (f : ℝ → ℝ) {u u' : E} (h : ‖u‖ = ‖u'‖) :
    ∫ c : sphere (0 : E) 1, f (inner ℝ u' (c : E)) ∂sphereUnif E =
      ∫ c : sphere (0 : E) 1, f (inner ℝ u (c : E)) ∂sphereUnif E := by
  set R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (u - u'))ᗮ.reflection with hR
  have hRu : R u = u' := Submodule.reflection_sub h
  rw [← integral_sphereIso R (fun c' : sphere (0 : E) 1 => f (inner ℝ u (c' : E)))]
  congr 1 with c
  rw [coe_sphereIso, ← hRu, LinearIsometryEquiv.inner_map_eq_flip, hR,
    Submodule.reflection_symm]

/-- The distribution of `⟪u, c⟫` on the sphere is symmetric. -/
theorem integral_neg_inner (f : ℝ → ℝ) (u : E) :
    ∫ c : sphere (0 : E) 1, f (-inner ℝ u (c : E)) ∂sphereUnif E =
      ∫ c : sphere (0 : E) 1, f (inner ℝ u (c : E)) ∂sphereUnif E := by
  rw [← integral_sphereIso (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E)
    (fun c' : sphere (0 : E) 1 => f (inner ℝ u (c' : E)))]
  congr 1 with c
  rw [coe_sphereIso, LinearIsometryEquiv.coe_neg]
  show f (-inner ℝ u (c : E)) = f (inner ℝ u (-(c : E)))
  rw [inner_neg_right]

/-! ## Caps -/

/-- The cap of radius `r` (in the chordal distance) around `x` in the unit sphere. -/
def sphereCap (x : E) (r : ℝ) : Set (sphere (0 : E) 1) := {c | ‖(c : E) - x‖ ≤ r}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem mem_sphereCap {x : E} {r : ℝ} {c : sphere (0 : E) 1} :
    c ∈ sphereCap x r ↔ ‖(c : E) - x‖ ≤ r := Iff.rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurableSet_sphereCap (x : E) (r : ℝ) : MeasurableSet (sphereCap x r) :=
  (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const).measurableSet

/-- The measure of a measurable subset of the sphere is the volume of the cone over it
divided by the volume of the unit ball. -/
theorem sphereUnif_apply [Nontrivial E] {s : Set (sphere (0 : E) 1)} (hs : MeasurableSet s) :
    sphereUnif E s =
      volume (Ioo (0 : ℝ) 1 • ((↑) '' s : Set E)) / volume (ball (0 : E) 1) := by
  have hd0 : (Module.finrank ℝ E : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℝ) (M := E)).ne'
  rw [sphereUnif, Measure.smul_apply, Measure.toSphere_apply' _ hs, Measure.toSphere_apply_univ,
    smul_eq_mul, ← ENNReal.div_eq_inv_mul, ENNReal.mul_div_mul_left _ _ hd0 (by simp)]

/-- An upper bound for the volume of a cone gives an upper bound for the measure of its
base. -/
theorem sphereUnif_real_le_of_volume_le [Nontrivial E] {s : Set (sphere (0 : E) 1)}
    (hs : MeasurableSet s) {K : ℝ} (hK : 0 ≤ K)
    (h : volume (Ioo (0 : ℝ) 1 • ((↑) '' s : Set E)) ≤
      ENNReal.ofReal K * volume (ball (0 : E) 1)) :
    (sphereUnif E).real s ≤ K := by
  have hV0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hVt : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h1 : sphereUnif E s ≤ ENNReal.ofReal K := by
    rw [sphereUnif_apply hs]
    exact (ENNReal.div_le_iff hV0 hVt).2 h
  exact ENNReal.toReal_le_of_le_ofReal hK h1

/-- A lower bound for the volume of a cone gives a lower bound for the measure of its
base. -/
theorem le_sphereUnif_real_of_le_volume [Nontrivial E] {s : Set (sphere (0 : E) 1)}
    (hs : MeasurableSet s) {K : ℝ}
    (h : ENNReal.ofReal K * volume (ball (0 : E) 1) ≤
      volume (Ioo (0 : ℝ) 1 • ((↑) '' s : Set E))) :
    K ≤ (sphereUnif E).real s := by
  have hV0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hVt : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h1 : ENNReal.ofReal K ≤ sphereUnif E s := by
    rw [sphereUnif_apply hs]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hVt)).2 h
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h1

/-! ## The upper bound for caps -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cone over the cap of radius `r` around `x` is covered by the balls of radius `2r`
around the points `(j r) x`, `j = 0, …, ⌊1/r⌋`. -/
theorem cone_sphereCap_subset (x : E) (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r) :
    Ioo (0 : ℝ) 1 • ((↑) '' sphereCap x r : Set E) ⊆
      ⋃ j ∈ Finset.range (⌊1 / r⌋₊ + 1), ball (((j : ℝ) * r) • x) (2 * r) := by
  rintro _ ⟨t, ⟨ht0, ht1⟩, _, ⟨c, hc, rfl⟩, rfl⟩
  have hc' : ‖(c : E) - x‖ ≤ r := hc
  simp only [mem_iUnion, Finset.mem_range, mem_ball, exists_prop]
  refine ⟨⌊t / r⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor (by gcongr)), ?_⟩
  have h1 : (⌊t / r⌋₊ : ℝ) ≤ t / r := Nat.floor_le (by positivity)
  have h2 : t / r < ⌊t / r⌋₊ + 1 := Nat.lt_floor_add_one _
  have h1' : (⌊t / r⌋₊ : ℝ) * r ≤ t := (le_div_iff₀ hr).1 h1
  have h2' : t < ((⌊t / r⌋₊ : ℝ) + 1) * r := (div_lt_iff₀ hr).1 h2
  have hdecomp : t • (c : E) - ((⌊t / r⌋₊ : ℝ) * r) • x =
      t • ((c : E) - x) + (t - (⌊t / r⌋₊ : ℝ) * r) • x := by
    rw [smul_sub, sub_smul]
    abel
  have h3 : t * ‖(c : E) - x‖ ≤ ‖(c : E) - x‖ :=
    mul_le_of_le_one_left (norm_nonneg _) ht1.le
  rw [dist_eq_norm, hdecomp]
  calc ‖t • ((c : E) - x) + (t - (⌊t / r⌋₊ : ℝ) * r) • x‖
      ≤ ‖t • ((c : E) - x)‖ + ‖(t - (⌊t / r⌋₊ : ℝ) * r) • x‖ := norm_add_le _ _
    _ = t * ‖(c : E) - x‖ + (t - (⌊t / r⌋₊ : ℝ) * r) := by
        rw [norm_smul, norm_smul, hx, mul_one, Real.norm_of_nonneg ht0.le,
          Real.norm_of_nonneg (by linarith)]
    _ < 2 * r := by linarith

/-- The volume of the cone over a cap of radius `r` is at most `⌊1/r⌋ + 1` times the volume
of a ball of radius `2r`. -/
theorem volume_cone_sphereCap_le (x : E) (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r) :
    volume (Ioo (0 : ℝ) 1 • ((↑) '' sphereCap x r : Set E)) ≤
      ENNReal.ofReal (((⌊1 / r⌋₊ : ℝ) + 1) * (2 * r) ^ Module.finrank ℝ E) *
        volume (ball (0 : E) 1) := by
  refine (measure_mono (cone_sphereCap_subset x hx hr)).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  have h2r : 0 < 2 * r := by positivity
  simp_rw [Measure.addHaar_ball_of_pos volume _ h2r]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast]
  simp

/-- A cap of radius `r` in the unit sphere of a space of dimension `p + 1` has measure at
most `4 (2r)^p`. -/
theorem sphereUnif_cap_le [Nontrivial E] {p : ℕ} (hp : Module.finrank ℝ E = p + 1) (x : E)
    (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r) :
    (sphereUnif E).real (sphereCap x r) ≤ 4 * (2 * r) ^ p := by
  rcases le_or_gt 1 r with hr1 | hr1
  · calc (sphereUnif E).real (sphereCap x r) ≤ 1 := measureReal_le_one
      _ ≤ 4 * (2 * r) ^ p := by
          have : (1 : ℝ) ≤ (2 * r) ^ p := one_le_pow₀ (by linarith)
          linarith
  · refine sphereUnif_real_le_of_volume_le (measurableSet_sphereCap x r) (by positivity)
      ((volume_cone_sphereCap_le x hx hr).trans ?_)
    gcongr ?_ * _
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hp, pow_succ]
    have hfl : (⌊1 / r⌋₊ : ℝ) ≤ 1 / r := Nat.floor_le (by positivity)
    have h2 : ((⌊1 / r⌋₊ : ℝ) + 1) * (2 * r) ≤ 4 := by
      have : ((⌊1 / r⌋₊ : ℝ) + 1) * (2 * r) ≤ (1 / r + 1) * (2 * r) := by gcongr
      have e : (1 / r + 1) * (2 * r) = 2 + 2 * r := by field_simp
      linarith
    calc ((⌊1 / r⌋₊ : ℝ) + 1) * ((2 * r) ^ p * (2 * r))
        = (((⌊1 / r⌋₊ : ℝ) + 1) * (2 * r)) * (2 * r) ^ p := by ring
      _ ≤ 4 * (2 * r) ^ p := by gcongr

/-! ## The lower bound for caps -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `1/2 ≤ t ≤ 3/4` and `r ≤ 1`, the ball of radius `r/8` around `t x` lies in the cone
over the cap of radius `r` around `x`. -/
theorem ball_subset_cone_sphereCap (x : E) (hx : ‖x‖ = 1) {r t : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : 1 / 2 ≤ t) (ht' : t ≤ 3 / 4) :
    ball (t • x) (r / 8) ⊆ Ioo (0 : ℝ) 1 • ((↑) '' sphereCap x r : Set E) := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  have htx : ‖t • x‖ = t := by
    rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (by linarith)]
  have h1 : |‖y‖ - t| ≤ ‖y - t • x‖ := by
    have := abs_norm_sub_norm_le y (t • x)
    rwa [htx] at this
  have h1' := abs_le.mp h1
  have hy_lo : 3 / 8 ≤ ‖y‖ := by linarith [h1'.1]
  have hy_hi : ‖y‖ < 1 := by linarith [h1'.2]
  have hy0 : 0 < ‖y‖ := by linarith
  have hu1 : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
  have hyu : ‖y‖ • ‖y‖⁻¹ • y = y := smul_inv_smul₀ hy0.ne' y
  refine ⟨‖y‖, ⟨hy0, hy_hi⟩, ‖y‖⁻¹ • y,
    ⟨⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 hu1⟩, ?_, rfl⟩, hyu⟩
  show ‖‖y‖⁻¹ • y - x‖ ≤ r
  have h2 : ‖y‖ * ‖‖y‖⁻¹ • y - x‖ = ‖y - ‖y‖ • x‖ := by
    have : ‖y‖ • (‖y‖⁻¹ • y - x) = y - ‖y‖ • x := by rw [smul_sub, hyu]
    rw [← this, norm_smul, norm_norm]
  have h3 : ‖y - ‖y‖ • x‖ ≤ ‖y - t • x‖ + |‖y‖ - t| := by
    have : y - ‖y‖ • x = (y - t • x) - (‖y‖ - t) • x := by
      rw [sub_smul]
      abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hx, mul_one, Real.norm_eq_abs]
  have h4 : 3 / 8 * ‖‖y‖⁻¹ • y - x‖ ≤ ‖y‖ * ‖‖y‖⁻¹ • y - x‖ :=
    mul_le_mul_of_nonneg_right hy_lo (norm_nonneg _)
  linarith

/-- The volume of the cone over a cap of radius `1/n` is at least `n` times the volume of a
ball of radius `1/(8n)`. -/
theorem le_volume_cone_sphereCap (x : E) (hx : ‖x‖ = 1) {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal ((n : ℝ) * (1 / (8 * n)) ^ Module.finrank ℝ E) * volume (ball (0 : E) 1) ≤
      volume (Ioo (0 : ℝ) 1 • ((↑) '' sphereCap x (1 / n) : Set E)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : (0 : ℝ) < 1 / n := by positivity
  have hr1 : (1 : ℝ) / n ≤ 1 := by
    rw [div_le_one hn0]
    exact hn1
  set B : ℕ → Set E := fun j => ball ((1 / 2 + (j : ℝ) / (4 * n)) • x) (1 / n / 8) with hB
  have hsub : (⋃ j ∈ Finset.range n, B j) ⊆
      Ioo (0 : ℝ) 1 • ((↑) '' sphereCap x (1 / n) : Set E) := by
    refine iUnion₂_subset fun j hj => ?_
    have hj' : (j : ℝ) < n := by exact_mod_cast Finset.mem_range.1 hj
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / (4 * n) := by positivity
    have hj1 : (j : ℝ) / (4 * n) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact ball_subset_cone_sphereCap x hx hr hr1 (by linarith) (by linarith)
  have hdisj : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hij
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, hx, mul_one, Real.norm_eq_abs]
    have e : (1 / 2 + (i : ℝ) / (4 * n)) - (1 / 2 + (j : ℝ) / (4 * n)) =
        ((i : ℝ) - j) / (4 * n) := by ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * n)]
    have hij' : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases lt_or_gt_of_ne hij with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
    rw [le_div_iff₀ (by positivity)]
    have e2 : (1 / (n : ℝ) / 8 + 1 / n / 8) * (4 * n) = 1 := by field_simp; norm_num
    rw [e2]
    exact hij'
  calc ENNReal.ofReal ((n : ℝ) * (1 / (8 * n)) ^ Module.finrank ℝ E) * volume (ball (0 : E) 1)
      = ∑ j ∈ Finset.range n, volume (B j) := by
        have h8 : (0 : ℝ) < 1 / n / 8 := by positivity
        simp_rw [hB, Measure.addHaar_ball_of_pos volume _ h8]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        congr 3
        field_simp
    _ = volume (⋃ j ∈ Finset.range n, B j) :=
        (measure_biUnion_finset hdisj fun _ _ => measurableSet_ball).symm
    _ ≤ volume (Ioo (0 : ℝ) 1 • ((↑) '' sphereCap x (1 / n) : Set E)) := measure_mono hsub

/-- A cap of radius `1/n` in the unit sphere of a space of dimension `p + 1` has measure at
least `(1/8) (1/(8n))^p`. -/
theorem sphereUnif_cap_ge [Nontrivial E] {p : ℕ} (hp : Module.finrank ℝ E = p + 1) (x : E)
    (hx : ‖x‖ = 1) {n : ℕ} (hn : 1 ≤ n) :
    1 / 8 * (1 / (8 * (n : ℝ))) ^ p ≤ (sphereUnif E).real (sphereCap x (1 / n)) := by
  refine le_sphereUnif_real_of_le_volume (measurableSet_sphereCap x _) ?_
  refine le_trans ?_ (le_volume_cone_sphereCap x hx hn)
  gcongr ?_ * _
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hp, pow_succ]
  field_simp

end PPTBose
