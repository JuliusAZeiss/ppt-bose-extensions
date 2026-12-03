import PPTBose.UpperKernel
import PPTBose.Literature

/-!
# The main upper-bound estimate (Proposition 12 for two parties)

This file proves the estimate of Appendix A of the paper for two parties: if `L` is a linear
functional on the polynomials in `u`, `ū`, `v`, `v̄` with the properties (i) to (iii) of
Lemma 9 for copy counts `2 ≤ a ≤ b`, then `Re L(⟨u ⊗ v| W |u ⊗ v⟩) ≥ -C/(a² b²)` for every
block-positive `W` with `-1 ≤ W ≤ 1`, with `C` depending only on the local dimensions.

Lemma 10 enters as the hypothesis `KernelsStatement` (its assertion for all `D ≥ 2`), and
Lemma 11 as the hypothesis `ZhaoGan_Lemma10_6`.

The argument is the one of the paper for `m = 2`, with three simplifications.

* The lower bound `J(t) ≥ -‖t‖⁴/4` for the cubic part follows directly from block-positivity
  and `W ≤ 1`: `J(t) = p_W(λc + t₁, e + t₂) - p_W(t₁, t₂) ≥ -‖t₁‖²‖t₂‖²` (`JPoly_lower`).
* The quartic part `p_W(t₁, t₂)` is bounded below by `-‖t₁‖²‖t₂‖²` through the sum of squares
  `p_W + ‖t₁‖²‖t₂‖² = ⟨t₁ ⊗ t₂| (1 + W) |t₁ ⊗ t₂⟩`, instead of a Cauchy–Schwarz estimate for each
  monomial.
* The integral over the centres `c`, `e` is replaced by the average over the points of a
  cubature formula (`exists_cubature`), so that `L` commutes with it by linearity.
-/

open scoped ComplexOrder
open Matrix MvPolynomial

noncomputable section

namespace PPTBose

variable {dA dB : ℕ}

/-- Lemma 10 of the paper as a proposition: the assertion of `lem_kernels` for every `D ≥ 2`. -/
def KernelsStatement : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∃ C : ℝ, ∀ l : ℕ, ∃ (g : Polynomial ℝ) (β : ℝ)
    (h₀ h₄ : MvPolynomial (Fin D) ℝ),
      g.natDegree ≤ l ∧
      (∀ u : EuclideanSpace ℝ (Fin D), ‖u‖ = 1 → kernelMass D g u = 1) ∧
      (∀ u : EuclideanSpace ℝ (Fin D), ‖u‖ = 1 → kernelFourthMoment D g u = β) ∧
      β ≤ C * ((l : ℝ) + 1) ^ (-4 : ℤ) ∧
      h₀.totalDegree ≤ 2 * l - 2 ∧ (l = 0 → h₀ = 0) ∧ h₄.totalDegree ≤ 2 * l + 2 ∧
      (∀ u : EuclideanSpace ℝ (Fin D),
        kernelMass D g u - 1 = (‖u‖ ^ 2 - 1) * MvPolynomial.eval (fun i => u i) h₀) ∧
      (∀ u : EuclideanSpace ℝ (Fin D),
        kernelFourthMoment D g u - β = (‖u‖ ^ 2 - 1) * MvPolynomial.eval (fun i => u i) h₄)

/-- The properties (ii) and (iii) of Lemma 9 for two parties with copy counts `a`, `b`. -/
structure MomentProps (a b : ℕ) (L : BPoly dA dB →ₗ[ℂ] ℂ) : Prop where
  normA : ∀ g : BPoly dA dB, degA g + 2 ≤ 2 * a → degB g ≤ 2 * b → L ((normSqA - 1) * g) = 0
  normB : ∀ g : BPoly dA dB, degA g ≤ 2 * a → degB g + 2 ≤ 2 * b → L ((normSqB - 1) * g) = 0
  pos : ∀ q : BPoly dA dB, degA q ≤ a → degB q ≤ b → 0 ≤ L (conjB q * q)

/-! ### Elementary facts -/

lemma L_C_mul (L : BPoly dA dB →ₗ[ℂ] ℂ) (z : ℂ) (f : BPoly dA dB) : L (C z * f) = z * L f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

lemma re_L_C_ofReal_mul (L : BPoly dA dB →ₗ[ℂ] ℂ) (r : ℝ) (f : BPoly dA dB) :
    (L (C (r : ℂ) * f)).re = r * (L f).re := by
  rw [L_C_mul, Complex.re_ofReal_mul]

lemma embR_C (r : ℝ) : (embR (C r : RPoly dA dB)) = C (r : ℂ) := by
  rw [embR, aeval_C, MvPolynomial.algebraMap_apply, Complex.coe_algebraMap]

lemma conjB_normSqA' : conjB (normSqA : BPoly dA dB) = normSqA := by
  simp only [normSqA, conjB_sum, conjB_mul, conjB_polU, conjB_polUbar, mul_comm]

lemma conjB_normSqB' : conjB (normSqB : BPoly dA dB) = normSqB := by
  simp only [normSqB, conjB_sum, conjB_mul, conjB_polV, conjB_polVbar, mul_comm]

lemma wdegA_normSqA : wdeg (wtA dA dB) (normSqA : BPoly dA dB) ≤ 2 :=
  wdeg_sum_le _ _ _ _ fun i _ => wdeg_mul_le_of _ (wdegA_polU i) (wdegA_polUbar i)

lemma wdegB_normSqA : wdeg (wtB dA dB) (normSqA : BPoly dA dB) ≤ 0 :=
  wdeg_sum_le _ _ _ _ fun i _ => wdeg_mul_le_of _ (wdegB_polU i) (wdegB_polUbar i)

lemma wdegA_normSqB : wdeg (wtA dA dB) (normSqB : BPoly dA dB) ≤ 0 :=
  wdeg_sum_le _ _ _ _ fun j _ => wdeg_mul_le_of _ (wdegA_polV j) (wdegA_polVbar j)

lemma wdegB_normSqB : wdeg (wtB dA dB) (normSqB : BPoly dA dB) ≤ 2 :=
  wdeg_sum_le _ _ _ _ fun j _ => wdeg_mul_le_of _ (wdegB_polV j) (wdegB_polVbar j)

/-- The polynomial `‖t‖² = ∑_x t_x²` in the real coordinates of `(t₁, t₂)`. -/
def sqNormR (dA dB : ℕ) : RPoly dA dB := ∑ x, X x ^ 2

lemma embR_sqNormR : embR (sqNormR dA dB) = normSqA + normSqB := by
  simp only [sqNormR, map_sum, map_pow, embR, aeval_X]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [realGen, Sum.elim_inl, Sum.elim_inr]
  rw [normSqA, normSqB, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [reA_sq_add_imA_sq, reB_sq_add_imB_sq]

lemma shiftHom_normSqA (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ) :
    shiftHom lam c e (normSqA : BPoly dA dB) = C ((lam : ℂ) ^ 2) * ndS polU polUbar c := by
  simp only [normSqA, ndS, map_sum, map_mul, shiftHom_polU, shiftHom_polUbar, Finset.mul_sum,
    C_pow]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma shiftHom_normSqB (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ) :
    shiftHom lam c e (normSqB : BPoly dA dB) = ndS polV polVbar e := by
  simp only [normSqB, ndS, map_sum, map_mul, shiftHom_polV, shiftHom_polVbar]

/-! ### Lemma 11 in the real coordinates of `(t₁, t₂)` -/

/-- Lemma 11 for real polynomials in the variables of a finite type. -/
lemma zhaoGan_gen (hZG : ZhaoGan_Lemma10_6) {σ : Type*} [Fintype σ]
    (J : MvPolynomial σ ℝ) (hJ : J.totalDegree ≤ 3) (M : ℝ) (hM : 0 ≤ M)
    (hlow : ∀ t : σ → ℝ, -M * (∑ x, t x ^ 2) ^ 2 ≤ eval t J) :
    ∃ (n : ℕ) (q : Fin n → MvPolynomial σ ℝ), (∀ j, (q j).totalDegree ≤ 2) ∧
      J + C (6000 * (Fintype.card σ : ℝ) ^ 6 * M) * (∑ x, (X x : MvPolynomial σ ℝ) ^ 2) ^ 2 =
        ∑ j, q j ^ 2 := by
  rcases isEmpty_or_nonempty σ with h | h
  · letI := h
    obtain ⟨r, rfl⟩ := C_surjective σ J
    have hr : 0 ≤ r := by simpa using hlow (fun _ => 0)
    refine ⟨1, fun _ => C (Real.sqrt r), fun _ => by simp, ?_⟩
    simp [← map_pow, Real.sq_sqrt hr]
  letI := h
  set N := Fintype.card σ
  let e := Fintype.equivFin σ
  have hJ' : (rename e J).totalDegree ≤ 3 := (totalDegree_rename_le _ _).trans hJ
  have hlow' : ∀ t : Fin N → ℝ, -M * (∑ i, t i ^ 2) ^ 2 ≤ eval t (rename e J) := by
    intro t
    rw [eval_rename]
    have h := hlow (t ∘ e)
    rwa [show ∑ x, (t ∘ e) x ^ 2 = ∑ i, t i ^ 2 from Equiv.sum_comp e (fun i => t i ^ 2)] at h
  obtain ⟨n, q, hq, hsos⟩ := hZG N Fintype.card_pos (rename e J) hJ' M hM hlow'
  refine ⟨n, fun j => rename e.symm (q j), fun j => (totalDegree_rename_le _ _).trans (hq j), ?_⟩
  have h := congrArg (rename e.symm) hsos
  rw [map_add, map_mul, rename_C, map_pow, rename_rename, Equiv.symm_comp_self, rename_id,
    AlgHom.id_apply, map_sum] at h
  have hsq : rename e.symm (sqNormPoly N) = ∑ x, (X x : MvPolynomial σ ℝ) ^ 2 := by
    simp only [sqNormPoly, map_sum, map_pow, rename_X]
    exact Equiv.sum_comp e.symm (fun x => (X x : MvPolynomial σ ℝ) ^ 2)
  rw [hsq] at h
  rw [h]
  simp only [map_pow]

/-- Lemma 11 for real polynomials in the variables `RVar dA dB`. -/
lemma zhaoGan_rvar (hZG : ZhaoGan_Lemma10_6) (J : RPoly dA dB) (hJ : J.totalDegree ≤ 3)
    (M : ℝ) (hM : 0 ≤ M) (hlow : ∀ t : RVar dA dB → ℝ, -M * (∑ x, t x ^ 2) ^ 2 ≤ eval t J) :
    ∃ (n : ℕ) (q : Fin n → RPoly dA dB), (∀ j, (q j).totalDegree ≤ 2) ∧
      J + C (6000 * (Fintype.card (RVar dA dB) : ℝ) ^ 6 * M) * sqNormR dA dB ^ 2 =
        ∑ j, q j ^ 2 :=
  zhaoGan_gen hZG J hJ M hM hlow

/-! ### Localised positivity -/

section localised

variable {a b : ℕ} {L : BPoly dA dB →ₗ[ℂ] ℂ}

/-- Localised positivity: for a conjugation-invariant `k` of degrees at most `a - 2` and
`b - 2` and a polynomial `Q` of degrees at most `2` and `2`,
`L(k² |Q|²(λ(u - c), v - e)) ≥ 0`. -/
lemma loc_pos (hL : MomentProps a b L) (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ)
    {k : BPoly dA dB} (hk : conjB k = k) (hkA : degA k + 2 ≤ a) (hkB : degB k + 2 ≤ b)
    {Q : BPoly dA dB} (hQA : degA Q ≤ 2) (hQB : degB Q ≤ 2) :
    0 ≤ (L (k * k * shiftHom lam c e (conjB Q * Q))).re := by
  have h : k * k * shiftHom lam c e (conjB Q * Q) =
      conjB (k * shiftHom lam c e Q) * (k * shiftHom lam c e Q) := by
    rw [map_mul, conjB_mul, hk, conjB_shiftHom]
    ring
  rw [h]
  refine (Complex.nonneg_iff.mp (hL.pos _ ?_ ?_)).1
  · rw [degA_eq_wdeg] at hkA hQA ⊢
    have := wdeg_mul_le (wtA dA dB) k (shiftHom lam c e Q)
    have := wdegA_shiftHom_le lam c e Q
    omega
  · rw [degB_eq_wdeg] at hkB hQB ⊢
    have := wdeg_mul_le (wtB dA dB) k (shiftHom lam c e Q)
    have := wdegB_shiftHom_le lam c e Q
    omega

/-- Localised positivity for squares of real polynomials of degree at most `2` in the real
coordinates of `(t₁, t₂)`. -/
lemma loc_pos_real (hL : MomentProps a b L) (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ)
    {k : BPoly dA dB} (hk : conjB k = k) (hkA : degA k + 2 ≤ a) (hkB : degB k + 2 ≤ b)
    {q : RPoly dA dB} (hq : q.totalDegree ≤ 2) :
    0 ≤ (L (k * k * shiftHom lam c e (embR (q ^ 2)))).re := by
  have h := loc_pos hL lam c e hk hkA hkB (Q := embR q) ((degA_embR_le q).trans hq)
    ((degB_embR_le q).trans hq)
  rw [conjB_embR] at h
  rwa [map_pow, sq (embR q)]

end localised

/-! ### The local estimate -/

open scoped MatrixOrder in
/-- A positive semidefinite matrix is `B†B` for some `B`. -/
lemma exists_eq_conjTranspose_mul_self_of_psd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (h : A.PosSemidef) : ∃ B : Matrix n n ℂ, A = Bᴴ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨B, hB⟩

/-- The constant `2 · 6000 N⁶/4 + 1/2` of the local estimate, where `N = 2 d_A + 2 d_B` is the
number of real coordinates of `(t₁, t₂)`. -/
def upperConst (dA dB : ℕ) : ℝ := 3000 * (Fintype.card (RVar dA dB) : ℝ) ^ 6 + 1 / 2

lemma upperConst_nonneg : 0 ≤ upperConst dA dB := by unfold upperConst; positivity

section localBound

variable {a b : ℕ} {L : BPoly dA dB →ₗ[ℂ] ℂ}

lemma degA_normSq_sub : degA (normSqA - normSqB : BPoly dA dB) ≤ 2 := by
  rw [degA_eq_wdeg]
  exact wdeg_sub_le_of _ wdegA_normSqA (wdegA_normSqB.trans (by norm_num))

lemma degB_normSq_sub : degB (normSqA - normSqB : BPoly dA dB) ≤ 2 := by
  rw [degB_eq_wdeg]
  exact wdeg_sub_le_of _ (wdegB_normSqA.trans (by norm_num)) wdegB_normSqB

/-- **The local estimate.** Let `k` be conjugation invariant of degrees at most `a - 2` and
`b - 2`, and let `W` be block-positive with `-1 ≤ W ≤ 1`. For the displacements
`t₁ = λ(u - c)`, `t₂ = v - e`:
`λ² L(k² p_W) ≥ -C (λ⁴ L(k² ‖u - c‖⁴) + L(k² ‖v - e‖⁴))` in real parts, with `C = upperConst`. -/
theorem local_bound (hZG : ZhaoGan_Lemma10_6) (hL : MomentProps a b L) {W : Op₁ dA dB}
    (h1 : (1 - W).PosSemidef) (h2 : (1 + W).PosSemidef)
    (hbp : ∀ (u : Fin dA → ℂ) (v : Fin dB → ℂ), 0 ≤ pW W u v) (lam : ℝ) (c : Fin dA → ℂ)
    (e : Fin dB → ℂ) {k : BPoly dA dB} (hk : conjB k = k) (hkA : degA k + 2 ≤ a)
    (hkB : degB k + 2 ≤ b) :
    0 ≤ lam ^ 2 * (L (k * k * formPolyB W)).re +
      upperConst dA dB * (lam ^ 4 * (L (k * k * ndS polU polUbar c ^ 2)).re +
        (L (k * k * ndS polV polVbar e ^ 2)).re) := by
  have hW : W.IsHermitian := by
    have h : W = 1 - (1 - W) := by abel
    rw [h]
    exact isHermitian_one.sub h1.isHermitian
  -- the functional `f ↦ Re L(k² f(t₁, t₂))`
  set R : BPoly dA dB → ℝ := fun f => (L (k * k * shiftHom lam c e f)).re with hR
  have hRadd : ∀ f g, R (f + g) = R f + R g := fun f g => by
    simp only [hR, map_add, mul_add, Complex.add_re]
  have hRC : ∀ (r : ℝ) f, R (C (r : ℂ) * f) = r * R f := fun r f => by
    simp only [hR, map_mul, shiftHom_C]
    rw [show k * k * (C (r : ℂ) * shiftHom lam c e f) = C (r : ℂ) * (k * k * shiftHom lam c e f)
      by ring, re_L_C_ofReal_mul]
  have hRsum : ∀ {ι : Type} (s : Finset ι) (f : ι → BPoly dA dB),
      R (∑ i ∈ s, f i) = ∑ i ∈ s, R (f i) := fun s f => by
    simp only [hR, map_sum, Finset.mul_sum, Complex.re_sum]
  have hpos : ∀ Q : BPoly dA dB, degA Q ≤ 2 → degB Q ≤ 2 → 0 ≤ R (conjB Q * Q) :=
    fun Q hA hB => loc_pos hL lam c e hk hkA hkB hA hB
  -- (1) `λ² p(u, v) = J(t) + p(t)` after the substitution
  have e1 : lam ^ 2 * (L (k * k * formPolyB W)).re =
      R (embR (JPoly W lam c e)) + R (formPolyB W) := by
    simp only [hR]
    rw [shift_embR_JPoly hW lam c e, mul_sub, map_sub, Complex.sub_re,
      show k * k * (C ((lam : ℂ) ^ 2) * formPolyB W) =
        C (((lam ^ 2 : ℝ)) : ℂ) * (k * k * formPolyB W) by push_cast; ring,
      re_L_C_ofReal_mul]
    ring
  -- (2) Lemma 11 for `J`, with `M = 1/4`
  obtain ⟨n, q, hq, hJ⟩ := zhaoGan_rvar hZG (JPoly W lam c e) (totalDegree_JPoly W lam c e)
    (1 / 4) (by norm_num) (JPoly_lower h1 hbp lam c e)
  set κ₀ : ℝ := 6000 * (Fintype.card (RVar dA dB) : ℝ) ^ 6 * (1 / 4) with hκ₀
  set T : ℝ := R ((normSqA + normSqB) ^ 2) with hT
  have e2 : R (embR (JPoly W lam c e)) + κ₀ * T = ∑ j, R (embR (q j) ^ 2) := by
    have h := congrArg (fun f => R (embR f)) hJ
    simp only [map_add, map_mul, map_pow, embR_C, embR_sqNormR, map_sum] at h
    rw [hRadd, hRC, hRsum] at h
    exact h
  have e2' : 0 ≤ ∑ j, R (embR (q j) ^ 2) := Finset.sum_nonneg fun j _ => by
    have h := loc_pos_real hL lam c e hk hkA hkB (hq j)
    rwa [map_pow] at h
  -- (3) `p(t) + ‖t₁‖²‖t₂‖² = ⟨t₁ ⊗ t₂| (1 + W) |t₁ ⊗ t₂⟩` is a sum of squares
  obtain ⟨B, hB⟩ := exists_eq_conjTranspose_mul_self_of_psd h2
  set P1 : ℝ := R (normSqA * normSqB) with hP1
  have e3 : 0 ≤ R (formPolyB W) + P1 := by
    have hsum : formPolyB (1 + W) = ∑ i, conjB (rowPoly B i) * rowPoly B i := by
      rw [hB, formPolyB_conjTranspose_mul_self]
    rw [formPolyB_add, formPolyB_one] at hsum
    have h := congrArg R hsum
    rw [hRadd, hRsum] at h
    rw [add_comm, h]
    refine Finset.sum_nonneg fun i _ => hpos _ ?_ ?_
    · rw [degA_eq_wdeg]; exact (wdegA_rowPoly B i).trans (by norm_num)
    · rw [degB_eq_wdeg]; exact (wdegB_rowPoly B i).trans (by norm_num)
  -- (4) `(‖t₁‖² - ‖t₂‖²)² ≥ 0`
  set Dl : ℝ := R ((normSqA - normSqB) * (normSqA - normSqB)) with hDl
  have e4 : 0 ≤ Dl := by
    have h := hpos (normSqA - normSqB) degA_normSq_sub degB_normSq_sub
    rwa [conjB_sub, conjB_normSqA', conjB_normSqB'] at h
  have h4 : (C ((4 : ℝ) : ℂ) : BPoly dA dB) = 4 := by
    rw [show ((4 : ℝ) : ℂ) = 4 by norm_num]; exact map_ofNat C 4
  have h2c : (C ((2 : ℝ) : ℂ) : BPoly dA dB) = 2 := by
    rw [show ((2 : ℝ) : ℂ) = 2 by norm_num]; exact map_ofNat C 2
  have e5 : T = 4 * P1 + Dl := by
    have h : (normSqA + normSqB) ^ 2 = C ((4 : ℝ) : ℂ) * (normSqA * normSqB) +
        (normSqA - normSqB) * (normSqA - normSqB : BPoly dA dB) := by
      rw [h4]; ring
    rw [hT, h, hRadd, hRC]
  set SA : ℝ := R (normSqA ^ 2) with hSA
  set SB : ℝ := R (normSqB ^ 2) with hSB
  have e6 : 2 * (SA + SB) = T + Dl := by
    have h : C ((2 : ℝ) : ℂ) * (normSqA ^ 2 + normSqB ^ 2) =
        (normSqA + normSqB) ^ 2 + (normSqA - normSqB) * (normSqA - normSqB : BPoly dA dB) := by
      rw [h2c]; ring
    have h' := congrArg R h
    rw [hRC, hRadd, hRadd] at h'
    rw [hT, hDl, ← h']
  -- (5) `‖t₁‖⁴ = λ⁴ ‖u - c‖⁴`, `‖t₂‖⁴ = ‖v - e‖⁴`
  have e7 : SA = lam ^ 4 * (L (k * k * ndS polU polUbar c ^ 2)).re := by
    simp only [hSA, hR]
    rw [map_pow, shiftHom_normSqA, show k * k * (C ((lam : ℂ) ^ 2) * ndS polU polUbar c) ^ 2 =
      C (((lam ^ 4 : ℝ)) : ℂ) * (k * k * ndS polU polUbar c ^ 2) by
        rw [show (((lam ^ 4 : ℝ)) : ℂ) = ((lam : ℂ) ^ 2) ^ 2 by push_cast; ring]
        simp only [C_pow]
        ring, re_L_C_ofReal_mul]
  have e8 : SB = (L (k * k * ndS polV polVbar e ^ 2)).re := by
    simp only [hSB, hR, map_pow, shiftHom_normSqB]
  -- combination
  have hκ : 0 ≤ κ₀ := by rw [hκ₀]; positivity
  have hTle : T ≤ 2 * (SA + SB) := by linarith
  have hprod : κ₀ * T ≤ κ₀ * (2 * (SA + SB)) := mul_le_mul_of_nonneg_left hTle hκ
  have hconst : upperConst dA dB = 2 * κ₀ + 1 / 2 := by
    rw [upperConst, hκ₀]; ring
  rw [← e7, ← e8, hconst, e1]
  nlinarith

end localBound

/-! ### Averaging over the centres -/

lemma sum_sum_re_L (L : BPoly dA dB →ₗ[ℂ] ℂ) {KA KB : ℕ} (wA : Fin KA → ℝ) (wB : Fin KB → ℝ)
    (G : Fin KA → BPoly dA dB) (H : Fin KB → BPoly dA dB) (F : BPoly dA dB) :
    ∑ k, ∑ l, wA k * wB l * (L (G k * H l * F)).re =
      (L ((∑ k, C (wA k : ℂ) * G k) * (∑ l, C (wB l : ℂ) * H l) * F)).re := by
  rw [Finset.sum_mul_sum, Finset.sum_mul, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show C (wA k : ℂ) * G k * (C (wB l : ℂ) * H l) * F =
      C (((wA k * wB l : ℝ)) : ℂ) * (G k * H l * F) by push_cast; rw [C_mul]; ring,
    re_L_C_ofReal_mul]

lemma wdeg_one_add_mul_le {σ : Type*} (w : σ → ℕ) (P Q : MvPolynomial σ ℂ) :
    wdeg w (1 + P * Q) ≤ wdeg w P + wdeg w Q :=
  wdeg_add_le_of w (by simp) (wdeg_mul_le w P Q)

lemma wdeg_C_add_mul_le {σ : Type*} (w : σ → ℕ) (z : ℂ) (P Q : MvPolynomial σ ℂ) :
    wdeg w (C z + P * Q) ≤ wdeg w P + wdeg w Q :=
  wdeg_add_le_of w (by simp) (wdeg_mul_le w P Q)

lemma wdegA_normSqA_sub_one : wdeg (wtA dA dB) (normSqA - 1 : BPoly dA dB) ≤ 2 :=
  wdeg_sub_le_of _ wdegA_normSqA (by simp)

lemma wdegB_normSqA_sub_one : wdeg (wtB dA dB) (normSqA - 1 : BPoly dA dB) ≤ 0 :=
  wdeg_sub_le_of _ wdegB_normSqA (by simp)

lemma wdegA_normSqB_sub_one : wdeg (wtA dA dB) (normSqB - 1 : BPoly dA dB) ≤ 0 :=
  wdeg_sub_le_of _ wdegA_normSqB (by simp)

lemma wdegB_normSqB_sub_one : wdeg (wtB dA dB) (normSqB - 1 : BPoly dA dB) ≤ 2 :=
  wdeg_sub_le_of _ wdegB_normSqB (by simp)

/-- The averaged kernels are `1` and `β` modulo `‖u‖² - 1` and `‖v‖² - 1`, so by Lemma 9(ii)
the moment functional does not see them. -/
lemma reduce_avg {a b : ℕ} {L : BPoly dA dB →ₗ[ℂ] ℂ} (hL : MomentProps a b L) (hL1 : L 1 = 1)
    {HA0 HA4 HB0 HB4 : BPoly dA dB} (βA βB : ℝ)
    (hA0 : wdeg (wtA dA dB) HA0 + 4 ≤ 2 * a) (hA0' : wdeg (wtB dA dB) HA0 = 0)
    (hA4 : wdeg (wtA dA dB) HA4 + 2 ≤ 2 * a) (hA4' : wdeg (wtB dA dB) HA4 = 0)
    (hB0 : wdeg (wtB dA dB) HB0 + 4 ≤ 2 * b) (hB0' : wdeg (wtA dA dB) HB0 = 0)
    (hB4 : wdeg (wtB dA dB) HB4 + 2 ≤ 2 * b) (hB4' : wdeg (wtA dA dB) HB4 = 0)
    (F : BPoly dA dB) (hFA : wdeg (wtA dA dB) F ≤ 2) (hFB : wdeg (wtB dA dB) F ≤ 2) :
    (L ((1 + (normSqA - 1) * HA0) * (1 + (normSqB - 1) * HB0) * F)).re = (L F).re ∧
    (L ((C (βA : ℂ) + (normSqA - 1) * HA4) * (1 + (normSqB - 1) * HB0) * 1)).re = βA ∧
    (L ((1 + (normSqA - 1) * HA0) * (C (βB : ℂ) + (normSqB - 1) * HB4) * 1)).re = βB := by
  have nA := hL.normA
  have nB := hL.normB
  simp only [degA_eq_wdeg, degB_eq_wdeg] at nA nB
  have hBbarA := wdeg_one_add_mul_le (wtA dA dB) (normSqB - 1 : BPoly dA dB) HB0
  have hBbarB := wdeg_one_add_mul_le (wtB dA dB) (normSqB - 1 : BPoly dA dB) HB0
  have h1 := wdegA_normSqA_sub_one (dA := dA) (dB := dB)
  have h2 := wdegB_normSqA_sub_one (dA := dA) (dB := dB)
  have h3 := wdegA_normSqB_sub_one (dA := dA) (dB := dB)
  have h4 := wdegB_normSqB_sub_one (dA := dA) (dB := dB)
  refine ⟨?_, ?_, ?_⟩
  · have e : (1 + (normSqA - 1) * HA0) * (1 + (normSqB - 1) * HB0) * F =
        F + (normSqB - 1) * (HB0 * F) +
          (normSqA - 1) * (HA0 * (1 + (normSqB - 1) * HB0) * F) := by ring
    have z1 : L ((normSqB - 1) * (HB0 * F)) = 0 := by
      refine nB _ ?_ ?_
      · have := wdeg_mul_le (wtA dA dB) HB0 F; omega
      · have := wdeg_mul_le (wtB dA dB) HB0 F; omega
    have z2 : L ((normSqA - 1) * (HA0 * (1 + (normSqB - 1) * HB0) * F)) = 0 := by
      refine nA _ ?_ ?_
      · have := wdeg_mul_le (wtA dA dB) (HA0 * (1 + (normSqB - 1) * HB0)) F
        have := wdeg_mul_le (wtA dA dB) HA0 (1 + (normSqB - 1) * HB0)
        omega
      · have := wdeg_mul_le (wtB dA dB) (HA0 * (1 + (normSqB - 1) * HB0)) F
        have := wdeg_mul_le (wtB dA dB) HA0 (1 + (normSqB - 1) * HB0)
        omega
    rw [e, map_add, map_add, z1, z2]
    simp
  · have e : (C (βA : ℂ) + (normSqA - 1) * HA4) * (1 + (normSqB - 1) * HB0) * 1 =
        C (βA : ℂ) * 1 + C (βA : ℂ) * ((normSqB - 1) * HB0) +
          (normSqA - 1) * (HA4 * (1 + (normSqB - 1) * HB0)) := by ring
    have z1 : L ((normSqB - 1) * HB0) = 0 := by
      refine nB _ ?_ ?_ <;> omega
    have z2 : L ((normSqA - 1) * (HA4 * (1 + (normSqB - 1) * HB0))) = 0 := by
      refine nA _ ?_ ?_
      · have := wdeg_mul_le (wtA dA dB) HA4 (1 + (normSqB - 1) * HB0); omega
      · have := wdeg_mul_le (wtB dA dB) HA4 (1 + (normSqB - 1) * HB0); omega
    rw [e, map_add, map_add, z2, L_C_mul, L_C_mul, z1, hL1]
    simp
  · have e : (1 + (normSqA - 1) * HA0) * (C (βB : ℂ) + (normSqB - 1) * HB4) * 1 =
        C (βB : ℂ) * 1 + (normSqB - 1) * HB4 +
          (normSqA - 1) * (HA0 * (C (βB : ℂ) + (normSqB - 1) * HB4)) := by ring
    have hNA := wdeg_C_add_mul_le (wtA dA dB) (βB : ℂ) (normSqB - 1 : BPoly dA dB) HB4
    have hNB := wdeg_C_add_mul_le (wtB dA dB) (βB : ℂ) (normSqB - 1 : BPoly dA dB) HB4
    have z1 : L ((normSqB - 1) * HB4) = 0 := by
      refine nB _ ?_ ?_ <;> omega
    have z2 : L ((normSqA - 1) * (HA0 * (C (βB : ℂ) + (normSqB - 1) * HB4))) = 0 := by
      refine nA _ ?_ ?_
      · have := wdeg_mul_le (wtA dA dB) HA0 (C (βB : ℂ) + (normSqB - 1) * HB4); omega
      · have := wdeg_mul_le (wtB dA dB) HA0 (C (βB : ℂ) + (normSqB - 1) * HB4); omega
    rw [e, map_add, map_add, z1, z2, L_C_mul, hL1]
    simp

/-! ### The final arithmetic -/

lemma final_arith {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) {t βA βB CA CB κ : ℝ} (hκ : 0 ≤ κ)
    (hβA : βA ≤ CA * (((a - 2 : ℕ) : ℝ) + 1) ^ (-4 : ℤ))
    (hβB : βB ≤ CB * (((b - 2 : ℕ) : ℝ) + 1) ^ (-4 : ℤ))
    (hkey : 0 ≤ ((a : ℝ) / b) ^ 2 * t + κ * (((a : ℝ) / b) ^ 4 * βA + βB)) :
    -(16 * κ * (max CA 0 + max CB 0) / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) ≤ t := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast le_trans ha hab
  have hapos : (0 : ℝ) < a := by linarith
  have hbpos : (0 : ℝ) < b := by linarith
  -- `β ≤ max C 0 / (k - 1)⁴` and `k⁴ β ≤ 16 max C 0`
  have key4 : ∀ (k : ℕ) (β Ck : ℝ), 2 ≤ k → β ≤ Ck * (((k - 2 : ℕ) : ℝ) + 1) ^ (-4 : ℤ) →
      (k : ℝ) ^ 4 * β ≤ 16 * max Ck 0 := by
    intro k β Ck hk hβ
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hcast : (((k - 2 : ℕ) : ℝ) + 1) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]; push_cast; ring
    rw [hcast, _root_.zpow_neg, zpow_ofNat] at hβ
    have hpos : (0 : ℝ) < ((k : ℝ) - 1) ^ 4 := by
      have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      positivity
    have h1 : β ≤ max Ck 0 * (((k : ℝ) - 1) ^ 4)⁻¹ :=
      le_trans hβ (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hpos.le))
    have h2 : (k : ℝ) ^ 4 * (((k : ℝ) - 1) ^ 4)⁻¹ ≤ 16 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      have h0 : (0 : ℝ) ≤ k := by linarith
      have h3 : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by linarith
      have := pow_le_pow_left₀ h0 h3 4
      nlinarith
    calc (k : ℝ) ^ 4 * β ≤ (k : ℝ) ^ 4 * (max Ck 0 * (((k : ℝ) - 1) ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = max Ck 0 * ((k : ℝ) ^ 4 * (((k : ℝ) - 1) ^ 4)⁻¹) := by ring
      _ ≤ max Ck 0 * 16 := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ = 16 * max Ck 0 := by ring
  have hA := key4 a βA CA ha hβA
  have hB := key4 b βB CB (le_trans ha hab) hβB
  have hkey' : 0 ≤ (a : ℝ) ^ 2 * (b : ℝ) ^ 2 * t + κ * ((a : ℝ) ^ 4 * βA + (b : ℝ) ^ 4 * βB) := by
    have h := mul_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ 4) hkey
    have e : (b : ℝ) ^ 4 * (((a : ℝ) / b) ^ 2 * t + κ * (((a : ℝ) / b) ^ 4 * βA + βB)) =
        (a : ℝ) ^ 2 * (b : ℝ) ^ 2 * t + κ * ((a : ℝ) ^ 4 * βA + (b : ℝ) ^ 4 * βB) := by
      field_simp
    rwa [e] at h
  have hsum : κ * ((a : ℝ) ^ 4 * βA + (b : ℝ) ^ 4 * βB) ≤
      κ * (16 * max CA 0 + 16 * max CB 0) := mul_le_mul_of_nonneg_left (by linarith) hκ
  have hX : (0 : ℝ) < (a : ℝ) ^ 2 * (b : ℝ) ^ 2 := by positivity
  rw [← neg_div, div_le_iff₀ hX]
  nlinarith

/-! ### The main estimate -/

lemma wdegA_formPolyB (W : Op₁ dA dB) : wdeg (wtA dA dB) (formPolyB W) ≤ 2 :=
  wdeg_sum_le _ _ _ _ fun p _ => wdeg_sum_le _ _ _ _ fun q _ => (wdeg_C_mul_le _ _ _).trans
    (wdeg_mul_le_of _ (wdeg_mul_le_of _ (wdegA_polUbar p.1) (wdegA_polVbar p.2))
      (wdeg_mul_le_of _ (wdegA_polU q.1) (wdegA_polV q.2)))

lemma wdegB_formPolyB (W : Op₁ dA dB) : wdeg (wtB dA dB) (formPolyB W) ≤ 2 :=
  wdeg_sum_le _ _ _ _ fun p _ => wdeg_sum_le _ _ _ _ fun q _ => (wdeg_C_mul_le _ _ _).trans
    (wdeg_mul_le_of _ (wdeg_mul_le_of _ (wdegB_polUbar p.1) (wdegB_polVbar p.2))
      (wdeg_mul_le_of _ (wdegB_polU q.1) (wdegB_polV q.2)))

/-- **The main estimate of Appendix A for two parties.** Assume Lemma 10 (`KernelsStatement`)
and Lemma 11 (`ZhaoGan_Lemma10_6`). For local dimensions `d_A, d_B ≥ 1` there is a constant `C`
such that, whenever `2 ≤ a ≤ b` and `L` is a linear functional with `L(1) = 1`,
`L(⟨u ⊗ v| M |u ⊗ v⟩) = Tr(Mρ)` and the properties (ii) and (iii) of Lemma 9, every
block-positive `W` with `-1 ≤ W ≤ 1` satisfies `Re Tr(Wρ) ≥ -C/(a² b²)`. -/
theorem upper_core (hZG : ZhaoGan_Lemma10_6) (hK : KernelsStatement) (dA dB : ℕ)
    (hdA : 1 ≤ dA) (hdB : 1 ≤ dB) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℕ, 2 ≤ a → a ≤ b → ∀ (ρ : Op₁ dA dB) (L : BPoly dA dB →ₗ[ℂ] ℂ),
      L 1 = 1 → (∀ M : Op₁ dA dB, L (formPolyB M) = (M * ρ).trace) → MomentProps a b L →
      ∀ W : Op₁ dA dB, (1 - W).PosSemidef → (1 + W).PosSemidef →
        (∀ (u : Fin dA → ℂ) (v : Fin dB → ℂ), 0 ≤ pW W u v) →
          -(C / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) ≤ ((W * ρ).trace).re := by
  obtain ⟨CA, hCA⟩ := hK (dA + dA) (by omega)
  obtain ⟨CB, hCB⟩ := hK (dB + dB) (by omega)
  have hκ := upperConst_nonneg (dA := dA) (dB := dB)
  refine ⟨16 * upperConst dA dB * (max CA 0 + max CB 0),
    mul_nonneg (mul_nonneg (by norm_num) hκ) (add_nonneg (le_max_right _ _) (le_max_right _ _)),
    ?_⟩
  intro a b ha hab ρ L hL1 hLM hL W h1 h2 hbp
  have hb : 2 ≤ b := le_trans ha hab
  obtain ⟨gA, βA, h0A, h4A, hgA, -, -, hβA, hd0A, -, hd4A, hmA, h4mA⟩ := hCA (a - 2)
  obtain ⟨gB, βB, h0B, h4B, hgB, -, -, hβB, hd0B, -, hd4B, hmB, h4mB⟩ := hCB (b - 2)
  obtain ⟨KA, wA, yA, hwA, -, -, hcubA⟩ :=
    exists_cubature (dA + dA) (by omega) (2 * gA.natDegree + 4)
  obtain ⟨KB, wB, yB, hwB, -, -, hcubB⟩ :=
    exists_cubature (dB + dB) (by omega) (2 * gB.natDegree + 4)
  have hxA : ∀ (u : Fin dA → ℂ) (v : Fin dB → ℂ), ∃ x : Fin dA → ℂ,
      (∀ i, evalB u v (polU i) = x i) ∧ (∀ i, evalB u v (polUbar i) = star (x i)) :=
    fun u v => ⟨u, evalB_polU u v, evalB_polUbar u v⟩
  have hxB : ∀ (u : Fin dA → ℂ) (v : Fin dB → ℂ), ∃ x : Fin dB → ℂ,
      (∀ j, evalB u v (polV j) = x j) ∧ (∀ j, evalB u v (polVbar j) = star (x j)) :=
    fun u v => ⟨v, evalB_polV u v, evalB_polVbar u v⟩
  -- the averaged kernels
  have avA := avg_kernel_mass hxA gA h0A hmA wA yA hcubA
  have av4A := avg_kernel_fourth hxA gA βA h4A h4mA wA yA hcubA
  have avB := avg_kernel_mass hxB gB h0B hmB wB yB hcubB
  have av4B := avg_kernel_fourth hxB gB βB h4B h4mB wB yB hcubB
  have av4A' : ∑ k, C (wA k : ℂ) * (kerS (polU (dB := dB)) polUbar gA (cplxVec (yA k)) ^ 2 *
      ndS polU polUbar (cplxVec (yA k)) ^ 2) =
        C (βA : ℂ) + (nsS (polU (dB := dB)) polUbar - 1) * embS polU polUbar h4A := by
    rw [← av4A]; exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
  have av4B' : ∑ l, C (wB l : ℂ) * (kerS (polV (dA := dA)) polVbar gB (cplxVec (yB l)) ^ 2 *
      ndS polV polVbar (cplxVec (yB l)) ^ 2) =
        C (βB : ℂ) + (nsS (polV (dA := dA)) polVbar - 1) * embS polV polVbar h4B := by
    rw [← av4B]; exact Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm
  have hnsA : nsS (polU (dB := dB)) polUbar = (normSqA : BPoly dA dB) := rfl
  have hnsB : nsS (polV (dA := dA)) polVbar = (normSqB : BPoly dA dB) := rfl
  rw [hnsA] at avA av4A'
  rw [hnsB] at avB av4B'
  -- the local estimate at each pair of centres
  set lam : ℝ := (a : ℝ) / b with hlam
  have hloc : ∀ k l, 0 ≤ lam ^ 2 * (L (kerS polU polUbar gA (cplxVec (yA k)) ^ 2 *
        kerS polV polVbar gB (cplxVec (yB l)) ^ 2 * formPolyB W)).re +
      upperConst dA dB * (lam ^ 4 * (L ((kerS polU polUbar gA (cplxVec (yA k)) ^ 2 *
          ndS polU polUbar (cplxVec (yA k)) ^ 2) * kerS polV polVbar gB (cplxVec (yB l)) ^ 2 *
            1)).re +
        (L (kerS polU polUbar gA (cplxVec (yA k)) ^ 2 * (kerS polV polVbar gB (cplxVec (yB l)) ^ 2 *
          ndS polV polVbar (cplxVec (yB l)) ^ 2) * 1)).re) := by
    intro k l
    set kA := kerS polU polUbar gA (cplxVec (yA k)) with hkA
    set kB := kerS polV polVbar gB (cplxVec (yB l)) with hkB
    have hk : conjB (kA * kB) = kA * kB := by
      rw [conjB_mul, hkA, hkB, conjB_kerS (conjB_polU (dB := dB)) (conjB_polUbar (dB := dB)),
        conjB_kerS (conjB_polV (dA := dA)) (conjB_polVbar (dA := dA))]
    have hkdA : degA (kA * kB) + 2 ≤ a := by
      rw [degA_eq_wdeg]
      have h1 := wdeg_mul_le (wtA dA dB) kA kB
      have h2 : wdeg (wtA dA dB) kA ≤ gA.natDegree * 1 :=
        wdeg_kerS (wdegA_polU (dB := dB)) (wdegA_polUbar (dB := dB)) gA (cplxVec (yA k))
      have h3 : wdeg (wtA dA dB) kB ≤ gB.natDegree * 0 :=
        wdeg_kerS (wdegA_polV (dA := dA)) (wdegA_polVbar (dA := dA)) gB (cplxVec (yB l))
      rw [mul_one] at h2
      rw [mul_zero] at h3
      omega
    have hkdB : degB (kA * kB) + 2 ≤ b := by
      rw [degB_eq_wdeg]
      have h1 := wdeg_mul_le (wtB dA dB) kA kB
      have h2 : wdeg (wtB dA dB) kA ≤ gA.natDegree * 0 :=
        wdeg_kerS (wdegB_polU (dB := dB)) (wdegB_polUbar (dB := dB)) gA (cplxVec (yA k))
      have h3 : wdeg (wtB dA dB) kB ≤ gB.natDegree * 1 :=
        wdeg_kerS (wdegB_polV (dA := dA)) (wdegB_polVbar (dA := dA)) gB (cplxVec (yB l))
      rw [mul_zero] at h2
      rw [mul_one] at h3
      omega
    have h := local_bound hZG hL h1 h2 hbp lam (cplxVec (yA k)) (cplxVec (yB l)) hk hkdA hkdB
    have e1 : kA * kB * (kA * kB) * formPolyB W = kA ^ 2 * kB ^ 2 * formPolyB W := by ring
    have e2 : kA * kB * (kA * kB) * ndS polU polUbar (cplxVec (yA k)) ^ 2 =
        kA ^ 2 * ndS polU polUbar (cplxVec (yA k)) ^ 2 * kB ^ 2 * 1 := by ring
    have e3 : kA * kB * (kA * kB) * ndS polV polVbar (cplxVec (yB l)) ^ 2 =
        kA ^ 2 * (kB ^ 2 * ndS polV polVbar (cplxVec (yB l)) ^ 2) * 1 := by ring
    rwa [e1, e2, e3] at h
  -- average over the centres
  have hsum := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => Finset.sum_nonneg
    fun l (_ : l ∈ Finset.univ) => mul_nonneg (mul_nonneg (hwA k) (hwB l)) (hloc k l)
  have e : ∀ (k : Fin KA) (l : Fin KB) (x y z : ℝ),
      wA k * wB l * (lam ^ 2 * x + upperConst dA dB * (lam ^ 4 * y + z)) =
        lam ^ 2 * (wA k * wB l * x) + upperConst dA dB * lam ^ 4 * (wA k * wB l * y) +
          upperConst dA dB * (wA k * wB l * z) := fun k l x y z => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have s1 := sum_sum_re_L L wA wB (fun k => kerS polU polUbar gA (cplxVec (yA k)) ^ 2)
    (fun l => kerS polV polVbar gB (cplxVec (yB l)) ^ 2) (formPolyB W)
  have s2 := sum_sum_re_L L wA wB (fun k => kerS polU polUbar gA (cplxVec (yA k)) ^ 2 *
      ndS polU polUbar (cplxVec (yA k)) ^ 2)
    (fun l => kerS polV polVbar gB (cplxVec (yB l)) ^ 2) 1
  have s3 := sum_sum_re_L L wA wB (fun k => kerS polU polUbar gA (cplxVec (yA k)) ^ 2)
    (fun l => kerS polV polVbar gB (cplxVec (yB l)) ^ 2 *
      ndS polV polVbar (cplxVec (yB l)) ^ 2) 1
  simp only at s1 s2 s3
  rw [s1, s2, s3, avA, avB, av4A', av4B'] at hsum
  -- the averaged kernels are invisible to `L`
  have hA0 : wdeg (wtA dA dB) (embS polU polUbar h0A) + 4 ≤ 2 * a := by
    have := wdeg_embS (wdegA_polU (dB := dB)) (wdegA_polUbar (dB := dB)) h0A; omega
  have hA0' : wdeg (wtB dA dB) (embS polU polUbar h0A) = 0 := by
    have := wdeg_embS (wdegB_polU (dB := dB)) (wdegB_polUbar (dB := dB)) h0A; simpa using this
  have hA4 : wdeg (wtA dA dB) (embS polU polUbar h4A) + 2 ≤ 2 * a := by
    have := wdeg_embS (wdegA_polU (dB := dB)) (wdegA_polUbar (dB := dB)) h4A; omega
  have hA4' : wdeg (wtB dA dB) (embS polU polUbar h4A) = 0 := by
    have := wdeg_embS (wdegB_polU (dB := dB)) (wdegB_polUbar (dB := dB)) h4A; simpa using this
  have hB0 : wdeg (wtB dA dB) (embS polV polVbar h0B) + 4 ≤ 2 * b := by
    have := wdeg_embS (wdegB_polV (dA := dA)) (wdegB_polVbar (dA := dA)) h0B; omega
  have hB0' : wdeg (wtA dA dB) (embS polV polVbar h0B) = 0 := by
    have := wdeg_embS (wdegA_polV (dA := dA)) (wdegA_polVbar (dA := dA)) h0B; simpa using this
  have hB4 : wdeg (wtB dA dB) (embS polV polVbar h4B) + 2 ≤ 2 * b := by
    have := wdeg_embS (wdegB_polV (dA := dA)) (wdegB_polVbar (dA := dA)) h4B; omega
  have hB4' : wdeg (wtA dA dB) (embS polV polVbar h4B) = 0 := by
    have := wdeg_embS (wdegA_polV (dA := dA)) (wdegA_polVbar (dA := dA)) h4B; simpa using this
  obtain ⟨r1, r2, r3⟩ := reduce_avg hL hL1 βA βB hA0 hA0' hA4 hA4' hB0 hB0' hB4 hB4'
    (formPolyB W) (wdegA_formPolyB W) (wdegB_formPolyB W)
  rw [r1, r2, r3, hLM W] at hsum
  -- the final arithmetic
  refine final_arith ha hab hκ hβA hβB ?_
  rw [← hlam]
  linarith

end PPTBose
