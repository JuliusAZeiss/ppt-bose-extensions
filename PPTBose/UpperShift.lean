import PPTBose.UpperPoly

/-!
# Displaced coordinates (Appendix A)

In the proof of Proposition 12 the vectors `u`, `v` are replaced by the displacements
`t₁ = λ (u - c)` and `t₂ = v - e` from centres `c`, `e`. This file provides the corresponding
substitutions of the polynomial ring `BPoly dA dB`:

* `shiftHom lam c e`: `u_i ↦ λ (u_i - c_i)`, `v_j ↦ v_j - e_j` (and the conjugate variables
  accordingly); `unshiftHom lam c e`: `u_i ↦ u_i + λ c_i`, `v_j ↦ v_j + e_j`; their composition
  is the scaling `u ↦ λ u` (`shift_unshift`), which multiplies `⟨u ⊗ v| W |u ⊗ v⟩` by `λ²`;
* `evalB u v`: evaluation at complex vectors;
* `JPoly W lam c e`: the real polynomial `J(t) = p_W(λ c + t₁, e + t₂) - p_W(t₁, t₂)` in the
  real coordinates of `t`. It has degree at most `3` (`totalDegree_JPoly`), value
  `eval_JPoly`, and in terms of `u`, `v` it is `λ² p_W(u, v) - p_W(t₁, t₂)` (`shift_embR_JPoly`);
* `formPolyB (Bᴴ * B)` is a sum of squared absolute values (`formPolyB_conjTranspose_mul_self`).
-/

open scoped ComplexOrder
open Matrix MvPolynomial

noncomputable section

namespace PPTBose

variable {dA dB : ℕ}

/-! ### The substitutions -/

/-- The images of the variables under `shiftHom`. -/
def shiftGen (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ) : BVar dA dB → BPoly dA dB :=
  Sum.elim
    (Sum.elim (fun i => C (lam : ℂ) * (polU i - C (c i)))
      (fun i => C (lam : ℂ) * (polUbar i - C (star (c i)))))
    (Sum.elim (fun j => polV j - C (e j)) (fun j => polVbar j - C (star (e j))))

/-- The substitution `u ↦ λ (u - c)`, `v ↦ v - e`. -/
def shiftHom (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ) : BPoly dA dB →ₐ[ℂ] BPoly dA dB :=
  aeval (shiftGen lam c e)

/-- The images of the variables under `unshiftHom`. -/
def unshiftGen (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ) : BVar dA dB → BPoly dA dB :=
  Sum.elim
    (Sum.elim (fun i => polU i + C ((lam : ℂ) * c i))
      (fun i => polUbar i + C ((lam : ℂ) * star (c i))))
    (Sum.elim (fun j => polV j + C (e j)) (fun j => polVbar j + C (star (e j))))

/-- The substitution `u ↦ u + λ c`, `v ↦ v + e`. -/
def unshiftHom (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ) : BPoly dA dB →ₐ[ℂ] BPoly dA dB :=
  aeval (unshiftGen lam c e)

/-- The images of the variables under `scaleHom`. -/
def scaleGen (lam : ℝ) : BVar dA dB → BPoly dA dB :=
  Sum.elim (Sum.elim (fun i => C (lam : ℂ) * polU i) (fun i => C (lam : ℂ) * polUbar i))
    (Sum.elim polV polVbar)

/-- The substitution `u ↦ λ u`. -/
def scaleHom (lam : ℝ) : BPoly dA dB →ₐ[ℂ] BPoly dA dB := aeval (scaleGen lam)

section simp

variable (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ)

@[simp] lemma shiftHom_C (z : ℂ) : shiftHom lam c e (C z) = C z := by
  simp [shiftHom, MvPolynomial.algebraMap_eq]

@[simp] lemma shiftHom_polU (i : Fin dA) :
    shiftHom lam c e (polU i) = C (lam : ℂ) * (polU i - C (c i)) := by
  simp [shiftHom, shiftGen, polU]

@[simp] lemma shiftHom_polUbar (i : Fin dA) :
    shiftHom lam c e (polUbar i) = C (lam : ℂ) * (polUbar i - C (star (c i))) := by
  simp [shiftHom, shiftGen, polUbar]

@[simp] lemma shiftHom_polV (j : Fin dB) : shiftHom lam c e (polV j) = polV j - C (e j) := by
  simp [shiftHom, shiftGen, polV]

@[simp] lemma shiftHom_polVbar (j : Fin dB) :
    shiftHom lam c e (polVbar j) = polVbar j - C (star (e j)) := by
  simp [shiftHom, shiftGen, polVbar]

@[simp] lemma unshiftHom_C (z : ℂ) : unshiftHom lam c e (C z) = C z := by
  simp [unshiftHom, MvPolynomial.algebraMap_eq]

@[simp] lemma unshiftHom_polU (i : Fin dA) :
    unshiftHom lam c e (polU i) = polU i + C ((lam : ℂ) * c i) := by
  simp [unshiftHom, unshiftGen, polU]

@[simp] lemma unshiftHom_polUbar (i : Fin dA) :
    unshiftHom lam c e (polUbar i) = polUbar i + C ((lam : ℂ) * star (c i)) := by
  simp [unshiftHom, unshiftGen, polUbar]

@[simp] lemma unshiftHom_polV (j : Fin dB) : unshiftHom lam c e (polV j) = polV j + C (e j) := by
  simp [unshiftHom, unshiftGen, polV]

@[simp] lemma unshiftHom_polVbar (j : Fin dB) :
    unshiftHom lam c e (polVbar j) = polVbar j + C (star (e j)) := by
  simp [unshiftHom, unshiftGen, polVbar]

@[simp] lemma scaleHom_polU (i : Fin dA) :
    scaleHom (dB := dB) lam (polU i) = C (lam : ℂ) * polU i := by
  simp [scaleHom, scaleGen, polU]

@[simp] lemma scaleHom_polUbar (i : Fin dA) :
    scaleHom (dB := dB) lam (polUbar i) = C (lam : ℂ) * polUbar i := by
  simp [scaleHom, scaleGen, polUbar]

@[simp] lemma scaleHom_polV (j : Fin dB) : scaleHom (dA := dA) lam (polV j) = polV j := by
  simp [scaleHom, scaleGen, polV]

@[simp] lemma scaleHom_polVbar (j : Fin dB) :
    scaleHom (dA := dA) lam (polVbar j) = polVbar j := by
  simp [scaleHom, scaleGen, polVbar]

end simp

/-- Shifting after unshifting is the scaling `u ↦ λ u`. -/
lemma shift_unshift (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ) (f : BPoly dA dB) :
    shiftHom lam c e (unshiftHom lam c e f) = scaleHom lam f := by
  have h : (shiftHom lam c e).comp (unshiftHom lam c e) = scaleHom lam := by
    refine MvPolynomial.algHom_ext fun x => ?_
    rcases x with (i | i) | (j | j)
    · have := unshiftHom_polU lam c e i
      simp only [polU] at this
      simp only [AlgHom.comp_apply, this]
      simp [scaleHom, scaleGen, shiftHom, shiftGen, polU, MvPolynomial.algebraMap_eq]
      ring
    · have := unshiftHom_polUbar lam c e i
      simp only [polUbar] at this
      simp only [AlgHom.comp_apply, this]
      simp [scaleHom, scaleGen, shiftHom, shiftGen, polUbar, MvPolynomial.algebraMap_eq]
      ring
    · have := unshiftHom_polV lam c e j
      simp only [polV] at this
      simp only [AlgHom.comp_apply, this]
      simp [scaleHom, scaleGen, shiftHom, shiftGen, polV, MvPolynomial.algebraMap_eq]
    · have := unshiftHom_polVbar lam c e j
      simp only [polVbar] at this
      simp only [AlgHom.comp_apply, this]
      simp [scaleHom, scaleGen, shiftHom, shiftGen, polVbar, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun h f

lemma scaleHom_formPolyB (lam : ℝ) (W : Op₁ dA dB) :
    scaleHom lam (formPolyB W) = C ((lam : ℂ) ^ 2) * formPolyB W := by
  simp only [formPolyB, map_sum, map_mul, scaleHom_polU, scaleHom_polUbar, scaleHom_polV,
    scaleHom_polVbar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hC : scaleHom (dA := dA) (dB := dB) lam (C (W p q)) = C (W p q) := by
    simp [scaleHom, MvPolynomial.algebraMap_eq]
  rw [hC, C_pow]
  ring

/-! ### Conjugation -/

lemma star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

lemma conjB_shiftHom (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ) (f : BPoly dA dB) :
    conjB (shiftHom lam c e f) = shiftHom lam c e (conjB f) := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [shiftHom_C, conjB_C, shiftHom_C]
  | add p q hp hq => rw [map_add, conjB_add, conjB_add, map_add, hp, hq]
  | mul_X p x hp =>
    rw [map_mul, conjB_mul, conjB_mul, map_mul, hp]
    congr 1
    rcases x with (i | i) | (j | j)
    · have h1 : (X (Sum.inl (Sum.inl i)) : BPoly dA dB) = polU i := rfl
      rw [h1, shiftHom_polU, conjB_polU, shiftHom_polUbar, conjB_mul, conjB_C, conjB_sub,
        conjB_polU, conjB_C, star_ofReal]
    · have h1 : (X (Sum.inl (Sum.inr i)) : BPoly dA dB) = polUbar i := rfl
      rw [h1, shiftHom_polUbar, conjB_polUbar, shiftHom_polU, conjB_mul, conjB_C, conjB_sub,
        conjB_polUbar, conjB_C, star_ofReal, star_star]
    · have h1 : (X (Sum.inr (Sum.inl j)) : BPoly dA dB) = polV j := rfl
      rw [h1, shiftHom_polV, conjB_polV, shiftHom_polVbar, conjB_sub, conjB_polV, conjB_C]
    · have h1 : (X (Sum.inr (Sum.inr j)) : BPoly dA dB) = polVbar j := rfl
      rw [h1, shiftHom_polVbar, conjB_polVbar, shiftHom_polV, conjB_sub, conjB_polVbar,
        conjB_C, star_star]

lemma conjB_unshiftHom (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ) (f : BPoly dA dB) :
    conjB (unshiftHom lam c e f) = unshiftHom lam c e (conjB f) := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [unshiftHom_C, conjB_C, unshiftHom_C]
  | add p q hp hq => rw [map_add, conjB_add, conjB_add, map_add, hp, hq]
  | mul_X p x hp =>
    rw [map_mul, conjB_mul, conjB_mul, map_mul, hp]
    congr 1
    rcases x with (i | i) | (j | j)
    · have h1 : (X (Sum.inl (Sum.inl i)) : BPoly dA dB) = polU i := rfl
      rw [h1, unshiftHom_polU, conjB_polU, unshiftHom_polUbar, conjB_add, conjB_polU, conjB_C,
        star_mul', star_ofReal]
    · have h1 : (X (Sum.inl (Sum.inr i)) : BPoly dA dB) = polUbar i := rfl
      rw [h1, unshiftHom_polUbar, conjB_polUbar, unshiftHom_polU, conjB_add, conjB_polUbar,
        conjB_C, star_mul', star_ofReal, star_star]
    · have h1 : (X (Sum.inr (Sum.inl j)) : BPoly dA dB) = polV j := rfl
      rw [h1, unshiftHom_polV, conjB_polV, unshiftHom_polVbar, conjB_add, conjB_polV, conjB_C]
    · have h1 : (X (Sum.inr (Sum.inr j)) : BPoly dA dB) = polVbar j := rfl
      rw [h1, unshiftHom_polVbar, conjB_polVbar, unshiftHom_polV, conjB_add, conjB_polVbar,
        conjB_C, star_star]

/-! ### The polynomial of an operator -/

lemma conjB_formPolyB (W : Op₁ dA dB) : conjB (formPolyB W) = formPolyB Wᴴ := by
  simp only [formPolyB, conjB_sum, conjB_mul, conjB_C, conjB_polU, conjB_polUbar, conjB_polV,
    conjB_polVbar]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [conjTranspose_apply]
  ring

lemma formPolyB_add (M N : Op₁ dA dB) : formPolyB (M + N) = formPolyB M + formPolyB N := by
  simp only [formPolyB, Matrix.add_apply, C_add, add_mul, Finset.sum_add_distrib]

/-- `⟨u ⊗ v| 1 |u ⊗ v⟩ = ‖u‖² ‖v‖²`. -/
lemma formPolyB_one : formPolyB (1 : Op₁ dA dB) = normSqA * normSqB := by
  have h : ∀ p : Fin dA × Fin dB,
      ∑ q, C ((1 : Op₁ dA dB) p q) * (polUbar p.1 * polVbar p.2 * (polU q.1 * polV q.2)) =
        polUbar p.1 * polVbar p.2 * (polU p.1 * polV p.2) := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  simp only [formPolyB, h]
  rw [Fintype.sum_prod_type, normSqA, normSqB, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The entry `k` of `B (u ⊗ v)` as a polynomial. -/
def rowPoly (B : Op₁ dA dB) (k : Fin dA × Fin dB) : BPoly dA dB :=
  ∑ p, C (B k p) * (polU p.1 * polV p.2)

/-- `⟨u ⊗ v| B†B |u ⊗ v⟩ = ∑_k |(B (u ⊗ v))_k|²`. -/
lemma formPolyB_conjTranspose_mul_self (B : Op₁ dA dB) :
    formPolyB (Bᴴ * B) = ∑ k, conjB (rowPoly B k) * rowPoly B k := by
  symm
  simp only [formPolyB, rowPoly, conjB_sum, conjB_mul, conjB_C, conjB_polU, conjB_polV,
    Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_apply, C_mul]
  ring

lemma wdegA_rowPoly (B : Op₁ dA dB) (k : Fin dA × Fin dB) :
    wdeg (wtA dA dB) (rowPoly B k) ≤ 1 :=
  wdeg_sum_le _ _ _ _ fun p _ => (wdeg_C_mul_le _ _ _).trans
    (wdeg_mul_le_of _ (wdegA_polU p.1) (wdegA_polV p.2))

lemma wdegB_rowPoly (B : Op₁ dA dB) (k : Fin dA × Fin dB) :
    wdeg (wtB dA dB) (rowPoly B k) ≤ 1 :=
  wdeg_sum_le _ _ _ _ fun p _ => (wdeg_C_mul_le _ _ _).trans
    (wdeg_mul_le_of _ (wdegB_polU p.1) (wdegB_polV p.2))

/-! ### Evaluation at complex vectors -/

/-- Evaluation of a polynomial at vectors `u`, `v`: the variables `ū_i`, `v̄_j` take the
conjugate values. -/
def evalB (u : Fin dA → ℂ) (v : Fin dB → ℂ) : BPoly dA dB →ₐ[ℂ] ℂ :=
  aeval (Sum.elim (Sum.elim u (fun i => star (u i))) (Sum.elim v (fun j => star (v j))))

section evalB

variable (u : Fin dA → ℂ) (v : Fin dB → ℂ)

@[simp] lemma evalB_C (z : ℂ) : evalB u v (C z) = z := by simp [evalB]

@[simp] lemma evalB_polU (i : Fin dA) : evalB u v (polU i) = u i := by simp [evalB, polU]

@[simp] lemma evalB_polUbar (i : Fin dA) : evalB u v (polUbar i) = star (u i) := by
  simp [evalB, polUbar]

@[simp] lemma evalB_polV (j : Fin dB) : evalB u v (polV j) = v j := by simp [evalB, polV]

@[simp] lemma evalB_polVbar (j : Fin dB) : evalB u v (polVbar j) = star (v j) := by
  simp [evalB, polVbar]

/-- The value of `formPolyB W` at `u`, `v` is `⟨u ⊗ v| W |u ⊗ v⟩`. -/
lemma evalB_formPolyB (W : Op₁ dA dB) :
    evalB u v (formPolyB W) = star (tprod u v) ⬝ᵥ (W *ᵥ tprod u v) := by
  simp only [formPolyB, map_sum, map_mul, evalB_C, evalB_polU, evalB_polUbar, evalB_polV,
    evalB_polVbar, dotProduct, mulVec, tprod_apply, Pi.star_apply, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

lemma re_evalB_formPolyB (W : Op₁ dA dB) : (evalB u v (formPolyB W)).re = pW W u v := by
  rw [evalB_formPolyB]
  rfl

lemma evalB_unshiftHom (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ) (f : BPoly dA dB) :
    evalB u v (unshiftHom lam c e f) =
      evalB (fun i => u i + (lam : ℂ) * c i) (fun j => v j + e j) f := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [unshiftHom_C, evalB_C, evalB_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p x hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rcases x with (i | i) | (j | j)
    · have h1 : (X (Sum.inl (Sum.inl i)) : BPoly dA dB) = polU i := rfl
      rw [h1, unshiftHom_polU, map_add, evalB_polU, evalB_C, evalB_polU]
    · have h1 : (X (Sum.inl (Sum.inr i)) : BPoly dA dB) = polUbar i := rfl
      rw [h1, unshiftHom_polUbar, map_add, evalB_polUbar, evalB_C, evalB_polUbar, star_add,
        star_mul', star_ofReal]
    · have h1 : (X (Sum.inr (Sum.inl j)) : BPoly dA dB) = polV j := rfl
      rw [h1, unshiftHom_polV, map_add, evalB_polV, evalB_C, evalB_polV]
    · have h1 : (X (Sum.inr (Sum.inr j)) : BPoly dA dB) = polVbar j := rfl
      rw [h1, unshiftHom_polVbar, map_add, evalB_polVbar, evalB_C, evalB_polVbar, star_add]

end evalB

/-- The vector `t₁ ∈ ℂ^{d_A}` with the given real and imaginary parts. -/
def cvecA (t : RVar dA dB → ℝ) : Fin dA → ℂ :=
  fun i => (t (Sum.inl (Sum.inl i)) : ℂ) + (t (Sum.inl (Sum.inr i)) : ℂ) * Complex.I

/-- The vector `t₂ ∈ ℂ^{d_B}` with the given real and imaginary parts. -/
def cvecB (t : RVar dA dB → ℝ) : Fin dB → ℂ :=
  fun j => (t (Sum.inr (Sum.inl j)) : ℂ) + (t (Sum.inr (Sum.inr j)) : ℂ) * Complex.I

lemma star_cvec (x y : ℝ) :
    star ((x : ℂ) + (y : ℂ) * Complex.I) = (x : ℂ) + -Complex.I * (y : ℂ) := by
  rw [star_add, star_mul', star_ofReal, star_ofReal, Complex.star_def, Complex.conj_I]
  ring

/-- At a real point, `toReal f` takes the value of `f` at the corresponding complex vectors. -/
lemma eval_toReal (t : RVar dA dB → ℝ) (f : BPoly dA dB) :
    eval (fun k => (t k : ℂ)) (toReal f) = evalB (cvecA t) (cvecB t) f := by
  induction f using MvPolynomial.induction_on with
  | C z => simp [toReal, MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p x hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rcases x with (i | i) | (j | j)
    · have h1 : (X (Sum.inl (Sum.inl i)) : BPoly dA dB) = polU i := rfl
      rw [h1, evalB_polU, ← h1]
      simp [toReal, linA, cvecA, mul_comm]
    · have h1 : (X (Sum.inl (Sum.inr i)) : BPoly dA dB) = polUbar i := rfl
      rw [h1, evalB_polUbar, ← h1]
      simp only [toReal, aeval_X, Sum.elim_inl, Sum.elim_inr, linA, map_add, map_mul, eval_X,
        eval_C, cvecA, star_cvec]
    · have h1 : (X (Sum.inr (Sum.inl j)) : BPoly dA dB) = polV j := rfl
      rw [h1, evalB_polV, ← h1]
      simp [toReal, linB, cvecB, mul_comm]
    · have h1 : (X (Sum.inr (Sum.inr j)) : BPoly dA dB) = polVbar j := rfl
      rw [h1, evalB_polVbar, ← h1]
      simp only [toReal, aeval_X, Sum.elim_inr, linB, map_add, map_mul, eval_X,
        eval_C, cvecB, star_cvec]

/-! ### The cubic part `J` -/

/-- The real polynomial `J(t) = p_W(λ c + t₁, e + t₂) - p_W(t₁, t₂)` in the real coordinates of
the displacement `t = (t₁, t₂)`. -/
def JPoly (W : Op₁ dA dB) (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ) : RPoly dA dB :=
  reP (toReal (unshiftHom lam c e (formPolyB W) - formPolyB W))

lemma eval_JPoly (W : Op₁ dA dB) (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ)
    (t : RVar dA dB → ℝ) :
    eval t (JPoly W lam c e) =
      pW W (fun i => cvecA t i + (lam : ℂ) * c i) (fun j => cvecB t j + e j) -
        pW W (cvecA t) (cvecB t) := by
  rw [JPoly, eval_reP, eval_toReal, map_sub, evalB_unshiftHom, Complex.sub_re,
    re_evalB_formPolyB, re_evalB_formPolyB]

/-- In terms of `u` and `v`, the polynomial `J` is `p_W(u + λ c, v + e) - p_W(u, v)`. -/
lemma embR_JPoly {W : Op₁ dA dB} (hW : W.IsHermitian) (lam : ℝ) (c : Fin dA → ℂ)
    (e : Fin dB → ℂ) :
    embR (JPoly W lam c e) = unshiftHom lam c e (formPolyB W) - formPolyB W := by
  refine embR_reP_toReal _ ?_
  rw [conjB_sub, conjB_unshiftHom, conjB_formPolyB, hW.eq]

/-- After the substitution `u ↦ λ (u - c)`, `v ↦ v - e`, the polynomial `J` becomes
`λ² p_W(u, v) - p_W(t₁, t₂)`. -/
lemma shift_embR_JPoly {W : Op₁ dA dB} (hW : W.IsHermitian) (lam : ℝ) (c : Fin dA → ℂ)
    (e : Fin dB → ℂ) :
    shiftHom lam c e (embR (JPoly W lam c e)) =
      C ((lam : ℂ) ^ 2) * formPolyB W - shiftHom lam c e (formPolyB W) := by
  rw [embR_JPoly hW, map_sub, shift_unshift, scaleHom_formPolyB]

/-! ### The degree of `J` -/

@[simp] lemma toReal_C (z : ℂ) : toReal (C z : BPoly dA dB) = C z := by
  simp [toReal, MvPolynomial.algebraMap_eq]

@[simp] lemma toReal_polU (i : Fin dA) :
    toReal (polU i : BPoly dA dB) = linA Complex.I i := by simp [toReal, polU]

@[simp] lemma toReal_polUbar (i : Fin dA) :
    toReal (polUbar i : BPoly dA dB) = linA (-Complex.I) i := by simp [toReal, polUbar]

@[simp] lemma toReal_polV (j : Fin dB) :
    toReal (polV j : BPoly dA dB) = linB Complex.I j := by simp [toReal, polV]

@[simp] lemma toReal_polVbar (j : Fin dB) :
    toReal (polVbar j : BPoly dA dB) = linB (-Complex.I) j := by simp [toReal, polVbar]

lemma wdeg_linA (ε : ℂ) (i : Fin dA) : wdeg (fun _ => 1) (linA (n₂ := dB) ε i) ≤ 1 :=
  wdeg_add_le_of _ (wdeg_X_le _ _) ((wdeg_C_mul_le _ _ _).trans (wdeg_X_le _ _))

lemma wdeg_linB (ε : ℂ) (j : Fin dB) : wdeg (fun _ => 1) (linB (n₁ := dA) ε j) ≤ 1 :=
  wdeg_add_le_of _ (wdeg_X_le _ _) ((wdeg_C_mul_le _ _ _).trans (wdeg_X_le _ _))

/-- A product of four affine functions minus the product of their linear parts has degree at
most `3`. -/
lemma wdeg_affine4 {σ : Type*} (w : σ → ℕ) (x₁ x₂ x₃ x₄ : MvPolynomial σ ℂ) (k₁ k₂ k₃ k₄ : ℂ)
    (h₁ : wdeg w x₁ ≤ 1) (h₂ : wdeg w x₂ ≤ 1) (h₃ : wdeg w x₃ ≤ 1) (h₄ : wdeg w x₄ ≤ 1) :
    wdeg w ((x₁ + C k₁) * (x₂ + C k₂) * ((x₃ + C k₃) * (x₄ + C k₄)) - x₁ * x₂ * (x₃ * x₄)) ≤
      3 := by
  have e : (x₁ + C k₁) * (x₂ + C k₂) * ((x₃ + C k₃) * (x₄ + C k₄)) - x₁ * x₂ * (x₃ * x₄) =
      C k₁ * ((x₂ + C k₂) * ((x₃ + C k₃) * (x₄ + C k₄))) +
        (x₁ * (C k₂ * ((x₃ + C k₃) * (x₄ + C k₄))) +
          (x₁ * x₂ * (C k₃ * (x₄ + C k₄)) + x₁ * x₂ * x₃ * C k₄)) := by ring
  rw [e]
  have a₂ : wdeg w (x₂ + C k₂) ≤ 1 := wdeg_add_le_of w h₂ (by simp)
  have a₃ : wdeg w (x₃ + C k₃) ≤ 1 := wdeg_add_le_of w h₃ (by simp)
  have a₄ : wdeg w (x₄ + C k₄) ≤ 1 := wdeg_add_le_of w h₄ (by simp)
  have c : ∀ k : ℂ, wdeg w (C k : MvPolynomial σ ℂ) ≤ 0 := fun k => by simp
  refine wdeg_add_le_of w ?_ (wdeg_add_le_of w ?_ (wdeg_add_le_of w ?_ ?_))
  · exact (wdeg_mul_le_of w (c k₁) (wdeg_mul_le_of w a₂ (wdeg_mul_le_of w a₃ a₄))).trans
      (by norm_num)
  · exact (wdeg_mul_le_of w h₁ (wdeg_mul_le_of w (c k₂) (wdeg_mul_le_of w a₃ a₄))).trans
      (by norm_num)
  · exact (wdeg_mul_le_of w (wdeg_mul_le_of w h₁ h₂) (wdeg_mul_le_of w (c k₃) a₄)).trans
      (by norm_num)
  · exact (wdeg_mul_le_of w (wdeg_mul_le_of w (wdeg_mul_le_of w h₁ h₂) h₃) (c k₄)).trans
      (by norm_num)

/-- `J` has total degree at most `3`. -/
lemma totalDegree_JPoly (W : Op₁ dA dB) (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ) :
    (JPoly W lam c e).totalDegree ≤ 3 := by
  refine (totalDegree_reP_le _).trans ?_
  rw [totalDegree_eq_wdeg]
  have h : toReal (unshiftHom lam c e (formPolyB W) - formPolyB W) =
      ∑ p, ∑ q, C (W p q) *
        ((linA (-Complex.I) p.1 + C ((lam : ℂ) * star (c p.1))) *
            (linB (-Complex.I) p.2 + C (star (e p.2))) *
            ((linA Complex.I q.1 + C ((lam : ℂ) * c q.1)) * (linB Complex.I q.2 + C (e q.2))) -
          linA (-Complex.I) p.1 * linB (-Complex.I) p.2 *
            (linA Complex.I q.1 * linB Complex.I q.2)) := by
    simp only [formPolyB, map_sub, map_sum, map_mul, map_add, unshiftHom_C, unshiftHom_polU,
      unshiftHom_polUbar, unshiftHom_polV, unshiftHom_polVbar, toReal_C, toReal_polU,
      toReal_polUbar, toReal_polV, toReal_polVbar]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [h]
  refine wdeg_sum_le _ _ _ _ fun p _ => wdeg_sum_le _ _ _ _ fun q _ => ?_
  exact (wdeg_C_mul_le _ _ _).trans
    (wdeg_affine4 _ _ _ _ _ _ _ _ _ (wdeg_linA _ _) (wdeg_linB _ _) (wdeg_linA _ _)
      (wdeg_linB _ _))

/-! ### The lower bound for `J` -/

lemma normSq_cvecA (t : RVar dA dB → ℝ) (i : Fin dA) :
    ‖cvecA t i‖ ^ 2 = t (Sum.inl (Sum.inl i)) ^ 2 + t (Sum.inl (Sum.inr i)) ^ 2 := by
  rw [Complex.sq_norm, cvecA, Complex.normSq_add_mul_I]

lemma normSq_cvecB (t : RVar dA dB → ℝ) (j : Fin dB) :
    ‖cvecB t j‖ ^ 2 = t (Sum.inr (Sum.inl j)) ^ 2 + t (Sum.inr (Sum.inr j)) ^ 2 := by
  rw [Complex.sq_norm, cvecB, Complex.normSq_add_mul_I]

lemma sum_sq_eq (t : RVar dA dB → ℝ) :
    ∑ x, t x ^ 2 = ∑ i, ‖cvecA t i‖ ^ 2 + ∑ j, ‖cvecB t j‖ ^ 2 := by
  simp only [normSq_cvecA, normSq_cvecB, Finset.sum_add_distrib]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]

/-- `⟨u ⊗ v|u ⊗ v⟩ = ‖u‖² ‖v‖²`. -/
lemma star_dotProduct_tprod (u : Fin dA → ℂ) (v : Fin dB → ℂ) :
    star (tprod u v) ⬝ᵥ tprod u v = (((∑ i, ‖u i‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
  rw [star_dotProduct_self, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp only [tprod_apply, norm_mul, mul_pow]

/-- For `W ≤ 1`: `p_W(u, v) ≤ ‖u‖² ‖v‖²`. -/
lemma pW_le_of_one_sub_posSemidef {W : Op₁ dA dB} (h1 : (1 - W).PosSemidef) (u : Fin dA → ℂ)
    (v : Fin dB → ℂ) : pW W u v ≤ (∑ i, ‖u i‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
  have h := (Complex.nonneg_iff.mp (h1.dotProduct_mulVec_nonneg (tprod u v))).1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, star_dotProduct_tprod,
    Complex.sub_re, Complex.ofReal_re] at h
  unfold pW
  linarith

/-- For `W ≥ -1`: `p_W(u, v) ≥ -‖u‖² ‖v‖²`. -/
lemma neg_le_pW_of_one_add_posSemidef {W : Op₁ dA dB} (h2 : (1 + W).PosSemidef)
    (u : Fin dA → ℂ) (v : Fin dB → ℂ) : -((∑ i, ‖u i‖ ^ 2) * ∑ j, ‖v j‖ ^ 2) ≤ pW W u v := by
  have h := (Complex.nonneg_iff.mp (h2.dotProduct_mulVec_nonneg (tprod u v))).1
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, star_dotProduct_tprod,
    Complex.add_re, Complex.ofReal_re] at h
  unfold pW
  linarith

/-- If `W` is block-positive and `W ≤ 1`, then `J(t) ≥ -‖t‖⁴/4` for all `t`. -/
lemma JPoly_lower {W : Op₁ dA dB} (h1 : (1 - W).PosSemidef)
    (hbp : ∀ (u : Fin dA → ℂ) (v : Fin dB → ℂ), 0 ≤ pW W u v) (lam : ℝ) (c : Fin dA → ℂ)
    (e : Fin dB → ℂ) (t : RVar dA dB → ℝ) :
    -(1 / 4 : ℝ) * (∑ x, t x ^ 2) ^ 2 ≤ eval t (JPoly W lam c e) := by
  rw [eval_JPoly, sum_sq_eq]
  have ha := hbp (fun i => cvecA t i + (lam : ℂ) * c i) (fun j => cvecB t j + e j)
  have hb := pW_le_of_one_sub_posSemidef h1 (cvecA t) (cvecB t)
  nlinarith [sq_nonneg ((∑ i, ‖cvecA t i‖ ^ 2) - ∑ j, ‖cvecB t j‖ ^ 2)]

/-! ### Degrees after the substitution -/

lemma wdegA_shiftHom_le (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ) (f : BPoly dA dB) :
    wdeg (wtA dA dB) (shiftHom lam c e f) ≤ wdeg (wtA dA dB) f := by
  refine wdeg_aeval_le _ _ _ (fun x => ?_) f
  rcases x with (i | i) | (j | j)
  · exact (wdeg_C_mul_le _ _ _).trans (wdeg_sub_le_of _ (wdegA_polU i) (by simp))
  · exact (wdeg_C_mul_le _ _ _).trans (wdeg_sub_le_of _ (wdegA_polUbar i) (by simp))
  · exact wdeg_sub_le_of _ (wdegA_polV j) (by simp)
  · exact wdeg_sub_le_of _ (wdegA_polVbar j) (by simp)

lemma wdegB_shiftHom_le (lam : ℝ) (c : Fin dA → ℂ) (e : Fin dB → ℂ) (f : BPoly dA dB) :
    wdeg (wtB dA dB) (shiftHom lam c e f) ≤ wdeg (wtB dA dB) f := by
  refine wdeg_aeval_le _ _ _ (fun x => ?_) f
  rcases x with (i | i) | (j | j)
  · exact (wdeg_C_mul_le _ _ _).trans (wdeg_sub_le_of _ (wdegB_polU i) (by simp))
  · exact (wdeg_C_mul_le _ _ _).trans (wdeg_sub_le_of _ (wdegB_polUbar i) (by simp))
  · exact wdeg_sub_le_of _ (wdegB_polV j) (by simp)
  · exact wdeg_sub_le_of _ (wdegB_polVbar j) (by simp)

end PPTBose
