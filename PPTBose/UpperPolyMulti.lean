import PPTBose.UpperPoly

/-!
# Polynomial tools for the upper bound with `m` parties

The `m`-party versions of the tools of `PPTBose.UpperPoly`, for the ring
`UPoly d = MvPolynomial (UVar d) ℂ` of polynomials in the entries of `u_1, …, u_m` and their
conjugates.

* `partyDegree i f` is the weighted degree `wdeg (wtP i) f` (`partyDegree_eq_wdeg`).
* `conjPoly` is a ring homomorphism (`conjPHom`), with the rules `conjPoly_mul`, ….
* `evalU u`: evaluation at vectors `u_i ∈ ℂ^{d_i}`; `evalU_formPoly`.
* Real coordinates: the real polynomials in `Re u_{i,c}`, `Im u_{i,c}` are
  `MvPolynomial (UVar d) ℝ`, where `⟨i, Sum.inl c⟩` stands for `Re u_{i,c}` and `⟨i, Sum.inr c⟩`
  for `Im u_{i,c}`; `embRM` embeds them into `UPoly d`, `toRealM` goes back, and
  `embRM (reP (toRealM G)) = G` when `G` is invariant under conjugation.
-/

open scoped ComplexOrder
open Matrix MvPolynomial

noncomputable section

namespace PPTBose

variable {m : ℕ} {d : Fin m → ℕ}

/-! ### Party degrees -/

/-- Weight `1` on the variables of party `i` and `0` on the others. -/
def wtP (i : Fin m) : UVar d → ℕ := fun v => if v.1 = i then 1 else 0

lemma weight_wtP (i : Fin m) (s : UVar d →₀ ℕ) :
    Finsupp.weight (wtP i) s = ∑ c : Fin (d i) ⊕ Fin (d i), s ⟨i, c⟩ := by
  rw [Finsupp.weight_apply,
    Finsupp.sum_fintype s (fun v c => c • wtP i v) (fun v => zero_smul ℕ _)]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp [wtP]
  · intro j _ hj
    simp [wtP, hj]
  · simp

lemma partyDegree_eq_wdeg (i : Fin m) (f : UPoly d) : partyDegree i f = wdeg (wtP i) f := by
  unfold partyDegree wdeg
  exact congrArg _ (funext fun s => (weight_wtP i s).symm)

lemma wdeg_wtP_X (i : Fin m) (v : UVar d) :
    wdeg (wtP i) (X v : UPoly d) ≤ if v.1 = i then 1 else 0 :=
  wdeg_X_le _ v

lemma wdeg_wtP_uX (i j : Fin m) (c : Fin (d j)) :
    wdeg (wtP i) (uX j c : UPoly d) ≤ if j = i then 1 else 0 :=
  wdeg_X_le _ _

lemma wdeg_wtP_ubarX (i j : Fin m) (c : Fin (d j)) :
    wdeg (wtP i) (ubarX j c : UPoly d) ≤ if j = i then 1 else 0 :=
  wdeg_X_le _ _

lemma wdeg_wtP_X_le_one (i : Fin m) (v : UVar d) : wdeg (wtP i) (X v : UPoly d) ≤ 1 :=
  (wdeg_wtP_X i v).trans (by split_ifs <;> norm_num)

/-- The party degree is at most the total degree. -/
lemma wdeg_wtP_le_totalDegree (i : Fin m) (f : UPoly d) : wdeg (wtP i) f ≤ f.totalDegree := by
  rw [totalDegree_eq_wdeg, wdeg_le_iff]
  intro s hs
  refine (le_of_eq_of_le rfl ?_).trans (weight_le_wdeg _ hs)
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  refine Finsupp.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul, wtP]
  split_ifs <;> simp

/-! ### Conjugation -/

/-- The exchange of `u_{i,c}` and its conjugate. -/
def swapVar (v : UVar d) : UVar d := ⟨v.1, v.2.swap⟩

@[simp] lemma swapVar_swapVar (v : UVar d) : swapVar (swapVar v) = v := by
  simp [swapVar]

/-- Complex conjugation of polynomials as a ring homomorphism. -/
def conjPHom : UPoly d →+* UPoly d :=
  (rename swapVar : UPoly d →ₐ[ℂ] UPoly d).toRingHom.comp (map (starRingEnd ℂ))

lemma conjPoly_eq (f : UPoly d) : conjPoly f = conjPHom f := rfl

lemma conjPoly_mul (f g : UPoly d) : conjPoly (f * g) = conjPoly f * conjPoly g := by
  simp only [conjPoly_eq, map_mul]

lemma conjPoly_add (f g : UPoly d) : conjPoly (f + g) = conjPoly f + conjPoly g := by
  simp only [conjPoly_eq, map_add]

lemma conjPoly_sub (f g : UPoly d) : conjPoly (f - g) = conjPoly f - conjPoly g := by
  simp only [conjPoly_eq, map_sub]

lemma conjPoly_neg (f : UPoly d) : conjPoly (-f) = -conjPoly f := by
  simp only [conjPoly_eq, map_neg]

lemma conjPoly_pow (f : UPoly d) (n : ℕ) : conjPoly (f ^ n) = conjPoly f ^ n := by
  simp only [conjPoly_eq, map_pow]

lemma conjPoly_sum {ι : Type*} (s : Finset ι) (f : ι → UPoly d) :
    conjPoly (∑ i ∈ s, f i) = ∑ i ∈ s, conjPoly (f i) := by
  simp only [conjPoly_eq, map_sum]

lemma conjPoly_prod {ι : Type*} (s : Finset ι) (f : ι → UPoly d) :
    conjPoly (∏ i ∈ s, f i) = ∏ i ∈ s, conjPoly (f i) := by
  simp only [conjPoly_eq, map_prod]

lemma conjPoly_C (z : ℂ) : conjPoly (C z : UPoly d) = C (star z) := by
  simp [conjPoly]

lemma conjPoly_one : conjPoly (1 : UPoly d) = 1 := by
  simp only [conjPoly_eq, map_one]

lemma conjPoly_X (v : UVar d) : conjPoly (X v : UPoly d) = X (swapVar v) := by
  simp [conjPoly, swapVar]

lemma conjPoly_uX (i : Fin m) (c : Fin (d i)) : conjPoly (uX i c : UPoly d) = ubarX i c := by
  simp [conjPoly, uX, ubarX]

lemma conjPoly_ubarX (i : Fin m) (c : Fin (d i)) : conjPoly (ubarX i c : UPoly d) = uX i c := by
  simp [conjPoly, uX, ubarX]

lemma conjPoly_conjPoly (f : UPoly d) : conjPoly (conjPoly f) = f := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [conjPoly_C, conjPoly_C, star_star]
  | add p q hp hq => rw [conjPoly_add, conjPoly_add, hp, hq]
  | mul_X p v hp => rw [conjPoly_mul, conjPoly_mul, hp, conjPoly_X, conjPoly_X, swapVar_swapVar]

lemma conjPoly_normSqPoly (i : Fin m) : conjPoly (normSqPoly i : UPoly d) = normSqPoly i := by
  simp only [normSqPoly, conjPoly_sum, conjPoly_mul, conjPoly_uX, conjPoly_ubarX, mul_comm]

lemma conjPoly_formPoly (M : MOp₁ d) : conjPoly (formPoly M) = formPoly Mᴴ := by
  simp only [formPoly, conjPoly_sum, conjPoly_mul, conjPoly_C, conjPoly_prod, conjPoly_uX,
    conjPoly_ubarX]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [conjTranspose_apply]
  congr 1
  exact Finset.prod_congr rfl fun i _ => mul_comm _ _

/-! ### Evaluation -/

/-- Evaluation of a polynomial at vectors `u_i`: the variable `⟨i, Sum.inr c⟩` takes the value
`conj (u_{i,c})`. -/
def evalU (u : ∀ i, Fin (d i) → ℂ) : UPoly d →ₐ[ℂ] ℂ :=
  aeval fun v => Sum.elim (u v.1) (fun c => star (u v.1 c)) v.2

section evalU

variable (u : ∀ i, Fin (d i) → ℂ)

@[simp] lemma evalU_C (z : ℂ) : evalU u (C z) = z := by simp [evalU]

@[simp] lemma evalU_uX (i : Fin m) (c : Fin (d i)) : evalU u (uX i c) = u i c := by
  simp [evalU, uX]

@[simp] lemma evalU_ubarX (i : Fin m) (c : Fin (d i)) : evalU u (ubarX i c) = star (u i c) := by
  simp [evalU, ubarX]

/-- The value of `formPoly W` at `u` is `⟨u_1 ⊗ ⋯ ⊗ u_m| W |u_1 ⊗ ⋯ ⊗ u_m⟩`. -/
lemma evalU_formPoly (W : MOp₁ d) :
    evalU u (formPoly W) = star (mtprod u) ⬝ᵥ (W *ᵥ mtprod u) := by
  simp only [formPoly, map_sum, map_mul, map_prod, evalU_C, evalU_uX, evalU_ubarX, dotProduct,
    mulVec, mtprod, Pi.star_apply, Finset.mul_sum, star_prod]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

end evalU

/-! ### Real coordinates -/

/-- `Re u_{i,c} = (u_{i,c} + ū_{i,c})/2` and `Im u_{i,c} = (u_{i,c} - ū_{i,c})/(2i)`, indexed by
the real variables. -/
def realGenM (v : UVar d) : UPoly d :=
  Sum.elim (fun c => C (1 / 2 : ℂ) * (uX v.1 c + ubarX v.1 c))
    (fun c => C (-Complex.I / 2) * (uX v.1 c - ubarX v.1 c)) v.2

/-- A real polynomial in the real coordinates of the `u_i`, as an element of `UPoly d`. -/
def embRM : MvPolynomial (UVar d) ℝ →ₐ[ℝ] UPoly d := aeval realGenM

/-- The same map for polynomials with complex coefficients. -/
def embRCM : MvPolynomial (UVar d) ℂ →ₐ[ℂ] UPoly d := aeval realGenM

/-- `u_{i,c} = Re u_{i,c} + i Im u_{i,c}` and `ū_{i,c} = Re u_{i,c} - i Im u_{i,c}`. -/
def toRealGen (v : UVar d) : MvPolynomial (UVar d) ℂ :=
  Sum.elim (fun c => X ⟨v.1, Sum.inl c⟩ + C Complex.I * X ⟨v.1, Sum.inr c⟩)
    (fun c => X ⟨v.1, Sum.inl c⟩ + C (-Complex.I) * X ⟨v.1, Sum.inr c⟩) v.2

/-- A polynomial in the entries and their conjugates as a polynomial with complex coefficients
in the real coordinates. -/
def toRealM : UPoly d →ₐ[ℂ] MvPolynomial (UVar d) ℂ := aeval toRealGen

lemma C_half_mul_two' : (C (1 / 2 : ℂ) : UPoly d) * 2 = 1 := by
  have h : (C (1 / 2 : ℂ) : UPoly d) * C 2 = 1 := by
    rw [← C_mul]; norm_num
  simpa using h

lemma embRCM_toRealGen (v : UVar d) : embRCM (toRealGen v) = X v := by
  obtain ⟨i, c | c⟩ := v
  · have hI : (C Complex.I : UPoly d) * C (-Complex.I / 2) = C (1 / 2) := by
      rw [← C_mul, I_mul_neg_I_div_two]
    simp only [toRealGen, embRCM, map_add, map_mul, aeval_X, aeval_C, realGenM, Sum.elim_inl,
      Sum.elim_inr, MvPolynomial.algebraMap_eq]
    have h2 := C_half_mul_two' (d := d)
    simp only [uX, ubarX] at *
    linear_combination (X ⟨i, Sum.inl c⟩ - X ⟨i, Sum.inr c⟩ : UPoly d) * hI +
      (X ⟨i, Sum.inl c⟩ : UPoly d) * h2
  · have hI : (C (-Complex.I) : UPoly d) * C (-Complex.I / 2) = -C (1 / 2) := by
      rw [← C_mul, neg_mul, I_mul_neg_I_div_two, C_neg]
    simp only [toRealGen, embRCM, map_add, map_mul, aeval_X, aeval_C, realGenM, Sum.elim_inl,
      Sum.elim_inr, MvPolynomial.algebraMap_eq]
    have h2 := C_half_mul_two' (d := d)
    simp only [uX, ubarX] at *
    linear_combination (X ⟨i, Sum.inl c⟩ - X ⟨i, Sum.inr c⟩ : UPoly d) * hI +
      (X ⟨i, Sum.inr c⟩ : UPoly d) * h2

/-- `toRealM` is a right inverse of `embRCM`. -/
lemma embRCM_toRealM (f : UPoly d) : embRCM (toRealM f) = f := by
  have h : (embRCM.comp toRealM : UPoly d →ₐ[ℂ] UPoly d) = AlgHom.id ℂ _ :=
    MvPolynomial.algHom_ext fun v => by
      simp only [AlgHom.comp_apply, toRealM, aeval_X, AlgHom.id_apply]
      exact embRCM_toRealGen v
  exact DFunLike.congr_fun h f

lemma embRCM_map (q : MvPolynomial (UVar d) ℝ) :
    embRCM (map (algebraMap ℝ ℂ) q) = embRM q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [embRCM, embRM, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, hp, map_X]
    simp [embRCM, embRM]

lemma conjPoly_realGenM (v : UVar d) : conjPoly (realGenM v) = realGenM v := by
  obtain ⟨i, c | c⟩ := v
  · simp only [realGenM, Sum.elim_inl, conjPoly_mul, conjPoly_C, conjPoly_add, conjPoly_uX,
      conjPoly_ubarX]
    rw [show star (1 / 2 : ℂ) = 1 / 2 by simp, add_comm]
  · simp only [realGenM, Sum.elim_inr, conjPoly_mul, conjPoly_C, conjPoly_sub, conjPoly_uX,
      conjPoly_ubarX, star_neg_I_div_two]
    rw [neg_div, C_neg]
    ring

/-- Images of real polynomials are invariant under conjugation. -/
lemma conjPoly_embRM (q : MvPolynomial (UVar d) ℝ) : conjPoly (embRM q) = embRM q := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [embRM, aeval_C, MvPolynomial.algebraMap_apply, conjPoly_C]
    simp
  | add p q hp hq => rw [map_add, conjPoly_add, hp, hq]
  | mul_X p v hp => rw [map_mul, conjPoly_mul, hp, embRM, aeval_X, conjPoly_realGenM]

/-- A polynomial that is invariant under conjugation is the image of the real part of its
expression in real coordinates. -/
lemma embRM_reP_toRealM (G : UPoly d) (hG : conjPoly G = G) :
    embRM (reP (toRealM G)) = G := by
  set R : UPoly d := embRM (reP (toRealM G)) with hR
  set S : UPoly d := embRM (imP (toRealM G)) with hS
  have h : G = R + C Complex.I * S := by
    have h1 := congrArg embRCM (map_reP_add_imP (toRealM G))
    rw [map_add, map_mul, embRCM_map, embRCM_map, embRCM_toRealM] at h1
    rw [← h1]
    simp [embRCM, hR, hS, MvPolynomial.algebraMap_eq]
  have hc : conjPoly G = R - C Complex.I * S := by
    rw [h, conjPoly_add, conjPoly_mul, conjPoly_C, hR, hS, conjPoly_embRM, conjPoly_embRM]
    simp
    ring
  have h3 : C Complex.I * S + C Complex.I * S = 0 := by
    linear_combination -h + hc - hG
  have fact : (C (-Complex.I / 2) : UPoly d) * C Complex.I * 2 = 1 := by
    have h' : (C (-Complex.I / 2) : UPoly d) * C Complex.I * C 2 = 1 := by
      rw [← C_mul, ← C_mul]
      have : -Complex.I / 2 * Complex.I * 2 = 1 := by
        rw [neg_div, neg_mul, neg_mul, div_mul_eq_mul_div, Complex.I_mul_I]
        norm_num
      rw [this, C_1]
    simpa using h'
  have hS0 : S = 0 := by
    linear_combination (C (-Complex.I / 2)) * h3 - S * fact
  rw [h, hS0, mul_zero, add_zero]

lemma embRM_C (r : ℝ) : embRM (C r : MvPolynomial (UVar d) ℝ) = C (r : ℂ) := by
  rw [embRM, aeval_C, MvPolynomial.algebraMap_apply, Complex.coe_algebraMap]

/-- The complex vector `u` with the real coordinates `t`. -/
def cvecM (t : UVar d → ℝ) : ∀ i, Fin (d i) → ℂ :=
  fun i c => (t ⟨i, Sum.inl c⟩ : ℂ) + (t ⟨i, Sum.inr c⟩ : ℂ) * Complex.I

lemma star_ofReal_add_mul_I (x y : ℝ) :
    star ((x : ℂ) + (y : ℂ) * Complex.I) = (x : ℂ) + -Complex.I * (y : ℂ) := by
  rw [star_add, star_mul', Complex.star_def]
  rw [Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- At a real point, `toRealM f` takes the value of `f` at the corresponding complex vectors. -/
lemma eval_toRealM (t : UVar d → ℝ) (f : UPoly d) :
    eval (fun v => (t v : ℂ)) (toRealM f) = evalU (cvecM t) f := by
  induction f using MvPolynomial.induction_on with
  | C z => simp [toRealM, evalU, MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    obtain ⟨i, c | c⟩ := v
    · simp [toRealM, toRealGen, evalU, cvecM, mul_comm]
    · simp only [toRealM, aeval_X, toRealGen, Sum.elim_inr, map_add, map_mul, eval_X, eval_C,
        evalU, Sum.elim_inr, cvecM]
      rw [star_ofReal_add_mul_I]

lemma eval_reP_toRealM (t : UVar d → ℝ) (f : UPoly d) :
    eval t (reP (toRealM f)) = (evalU (cvecM t) f).re := by
  rw [eval_reP, eval_toRealM]

/-- `‖t‖² = ∑_v t_v²` in terms of the complex vectors. -/
lemma sum_sq_eq_sum_norm_sq (t : UVar d → ℝ) :
    ∑ v, t v ^ 2 = ∑ i, ∑ c, ‖cvecM t i c‖ ^ 2 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.sq_norm, cvecM, Complex.normSq_add_mul_I]

/-! ### Degrees of real polynomials -/

lemma wdeg_realGenM (w : UVar d → ℕ) (n : ℕ) (hw : ∀ v, wdeg w (X v : UPoly d) ≤ n)
    (v : UVar d) : wdeg w (realGenM v) ≤ n := by
  obtain ⟨i, c | c⟩ := v
  · exact (wdeg_C_mul_le _ _ _).trans (wdeg_add_le_of _ (hw _) (hw _))
  · exact (wdeg_C_mul_le _ _ _).trans (wdeg_sub_le_of _ (hw _) (hw _))

lemma partyDegree_embRM_le (i : Fin m) (q : MvPolynomial (UVar d) ℝ) :
    partyDegree i (embRM q) ≤ q.totalDegree := by
  rw [partyDegree_eq_wdeg, totalDegree_eq_wdeg]
  exact wdeg_aeval_le _ _ _ (wdeg_realGenM _ 1 (wdeg_wtP_X_le_one i)) q

lemma totalDegree_embRM_le (q : MvPolynomial (UVar d) ℝ) :
    (embRM q : UPoly d).totalDegree ≤ q.totalDegree := by
  rw [totalDegree_eq_wdeg, totalDegree_eq_wdeg]
  exact wdeg_aeval_le _ _ _ (wdeg_realGenM _ 1 fun v => wdeg_X_le _ v) q

lemma totalDegree_toRealM_le (f : UPoly d) : (toRealM f).totalDegree ≤ f.totalDegree := by
  rw [totalDegree_eq_wdeg, totalDegree_eq_wdeg]
  refine wdeg_aeval_le _ _ _ (fun v => ?_) f
  obtain ⟨i, c | c⟩ := v
  · exact wdeg_add_le_of _ (wdeg_X_le _ _) ((wdeg_C_mul_le _ _ _).trans (wdeg_X_le _ _))
  · exact wdeg_add_le_of _ (wdeg_X_le _ _) ((wdeg_C_mul_le _ _ _).trans (wdeg_X_le _ _))

end PPTBose
