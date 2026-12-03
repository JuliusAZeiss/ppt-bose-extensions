import PPTBose.UpperPolyMulti
import PPTBose.UpperShift

/-!
# Displaced coordinates for `m` parties

In the proof of Proposition 12 the vectors `u_i` are replaced by the displacements
`t_i = λ_i (u_i - c_i)`. This file provides, for `m` parties:

* the substitutions `shiftM` (`u_i ↦ λ_i (u_i - c_i)`), `unshiftM` (`u_i ↦ u_i + λ_i c_i`) and
  `scaleM` (`u_i ↦ λ_i u_i`), with `shiftM ∘ unshiftM = scaleM`;
* the expansion of `p_W(λc + t) = unshiftM (formPoly W)` into the terms `gM W λ c τ`, one for
  each pair of basis vectors `p`, `q` and each pair of sets `S'`, `S` of parties at which the
  bra, respectively the ket, carries `t_i` instead of `λ_i c_i` (`unshiftM_formPoly`); the term
  has degree `|S'| + |S|` in `t`;
* the cubic part `Jt` (terms of degree at most `3`) and the remainder `Tt` (degree at least
  `4`), and the real polynomial `JR` with `embRM JR = Jt`;
* the lower bound `JR(t) ≥ -M ‖t‖⁴` (`JR_lower`), with `M` the number of terms, for `W`
  nonnegative on product vectors with `-1 ≤ W ≤ 1`, `λ_i ∈ [0,1]` and unit vectors `c_i`.
-/

open scoped ComplexOrder
open Matrix MvPolynomial

noncomputable section

namespace PPTBose

variable {m : ℕ} {d : Fin m → ℕ}

/-! ### The substitutions -/

/-- The images of the variables under `shiftM`. -/
def shiftGenM (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) (v : UVar d) : UPoly d :=
  Sum.elim (fun x => C (lam v.1 : ℂ) * (uX v.1 x - C (c v.1 x)))
    (fun x => C (lam v.1 : ℂ) * (ubarX v.1 x - C (star (c v.1 x)))) v.2

/-- The substitution `u_i ↦ λ_i (u_i - c_i)`. -/
def shiftM (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) : UPoly d →ₐ[ℂ] UPoly d :=
  aeval (shiftGenM lam c)

/-- The images of the variables under `unshiftM`. -/
def unshiftGenM (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) (v : UVar d) : UPoly d :=
  Sum.elim (fun x => uX v.1 x + C ((lam v.1 : ℂ) * c v.1 x))
    (fun x => ubarX v.1 x + C ((lam v.1 : ℂ) * star (c v.1 x))) v.2

/-- The substitution `u_i ↦ u_i + λ_i c_i`. -/
def unshiftM (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) : UPoly d →ₐ[ℂ] UPoly d :=
  aeval (unshiftGenM lam c)

/-- The images of the variables under `scaleM`. -/
def scaleGenM (lam : Fin m → ℝ) (v : UVar d) : UPoly d :=
  Sum.elim (fun x => C (lam v.1 : ℂ) * uX v.1 x) (fun x => C (lam v.1 : ℂ) * ubarX v.1 x) v.2

/-- The substitution `u_i ↦ λ_i u_i`. -/
def scaleM (lam : Fin m → ℝ) : UPoly d →ₐ[ℂ] UPoly d := aeval (scaleGenM lam)

section simpLemmas

variable (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ)

@[simp] lemma shiftM_C (z : ℂ) : shiftM lam c (C z : UPoly d) = C z := by
  simp [shiftM, MvPolynomial.algebraMap_eq]

@[simp] lemma shiftM_uX (i : Fin m) (x : Fin (d i)) :
    shiftM lam c (uX i x) = C (lam i : ℂ) * (uX i x - C (c i x)) := by
  simp [shiftM, shiftGenM, uX]

@[simp] lemma shiftM_ubarX (i : Fin m) (x : Fin (d i)) :
    shiftM lam c (ubarX i x) = C (lam i : ℂ) * (ubarX i x - C (star (c i x))) := by
  simp [shiftM, shiftGenM, ubarX]

@[simp] lemma unshiftM_C (z : ℂ) : unshiftM lam c (C z : UPoly d) = C z := by
  simp [unshiftM, MvPolynomial.algebraMap_eq]

@[simp] lemma unshiftM_uX (i : Fin m) (x : Fin (d i)) :
    unshiftM lam c (uX i x) = uX i x + C ((lam i : ℂ) * c i x) := by
  simp [unshiftM, unshiftGenM, uX]

@[simp] lemma unshiftM_ubarX (i : Fin m) (x : Fin (d i)) :
    unshiftM lam c (ubarX i x) = ubarX i x + C ((lam i : ℂ) * star (c i x)) := by
  simp [unshiftM, unshiftGenM, ubarX]

@[simp] lemma scaleM_C (z : ℂ) : scaleM lam (C z : UPoly d) = C z := by
  simp [scaleM, MvPolynomial.algebraMap_eq]

@[simp] lemma scaleM_uX (i : Fin m) (x : Fin (d i)) :
    scaleM (d := d) lam (uX i x) = C (lam i : ℂ) * uX i x := by
  simp [scaleM, scaleGenM, uX]

@[simp] lemma scaleM_ubarX (i : Fin m) (x : Fin (d i)) :
    scaleM (d := d) lam (ubarX i x) = C (lam i : ℂ) * ubarX i x := by
  simp [scaleM, scaleGenM, ubarX]

end simpLemmas

/-- Shifting after unshifting is the scaling `u_i ↦ λ_i u_i`. -/
lemma shiftM_unshiftM (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) (f : UPoly d) :
    shiftM lam c (unshiftM lam c f) = scaleM lam f := by
  have h : (shiftM lam c).comp (unshiftM lam c) = scaleM lam := by
    refine MvPolynomial.algHom_ext fun v => ?_
    obtain ⟨i, x | x⟩ := v
    · have e1 : (X ⟨i, Sum.inl x⟩ : UPoly d) = uX i x := rfl
      rw [AlgHom.comp_apply, e1, unshiftM_uX, map_add, shiftM_uX, shiftM_C, scaleM_uX, C_mul]
      ring
    · have e1 : (X ⟨i, Sum.inr x⟩ : UPoly d) = ubarX i x := rfl
      rw [AlgHom.comp_apply, e1, unshiftM_ubarX, map_add, shiftM_ubarX, shiftM_C, scaleM_ubarX,
        C_mul]
      ring
  exact DFunLike.congr_fun h f

lemma scaleM_formPoly (lam : Fin m → ℝ) (W : MOp₁ d) :
    scaleM lam (formPoly W) = C (∏ i, (lam i : ℂ) ^ 2) * formPoly W := by
  simp only [formPoly, map_sum, map_mul, map_prod, scaleM_C, scaleM_uX, scaleM_ubarX,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have h : ∀ i, C (lam i : ℂ) * ubarX i (p i) * (C (lam i : ℂ) * uX i (q i)) =
      C ((lam i : ℂ) ^ 2) * (ubarX i (p i) * uX i (q i) : UPoly d) := fun i => by
    rw [C_pow]; ring
  simp only [h, Finset.prod_mul_distrib]
  ring

/-! ### Conjugation and evaluation -/

lemma conjPoly_shiftM (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) (f : UPoly d) :
    conjPoly (shiftM lam c f) = shiftM lam c (conjPoly f) := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [shiftM_C, conjPoly_C, shiftM_C]
  | add p q hp hq => rw [map_add, conjPoly_add, conjPoly_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, conjPoly_mul, conjPoly_mul, map_mul, hp]
    congr 1
    obtain ⟨i, x | x⟩ := v
    · have e1 : (X ⟨i, Sum.inl x⟩ : UPoly d) = uX i x := rfl
      rw [e1, shiftM_uX, conjPoly_uX, shiftM_ubarX, conjPoly_mul, conjPoly_C, conjPoly_sub,
        conjPoly_uX, conjPoly_C, star_ofReal]
    · have e1 : (X ⟨i, Sum.inr x⟩ : UPoly d) = ubarX i x := rfl
      rw [e1, shiftM_ubarX, conjPoly_ubarX, shiftM_uX, conjPoly_mul, conjPoly_C, conjPoly_sub,
        conjPoly_ubarX, conjPoly_C, star_ofReal, star_star]

lemma conjPoly_unshiftM (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) (f : UPoly d) :
    conjPoly (unshiftM lam c f) = unshiftM lam c (conjPoly f) := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [unshiftM_C, conjPoly_C, unshiftM_C]
  | add p q hp hq => rw [map_add, conjPoly_add, conjPoly_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, conjPoly_mul, conjPoly_mul, map_mul, hp]
    congr 1
    obtain ⟨i, x | x⟩ := v
    · have e1 : (X ⟨i, Sum.inl x⟩ : UPoly d) = uX i x := rfl
      rw [e1, unshiftM_uX, conjPoly_uX, unshiftM_ubarX, conjPoly_add, conjPoly_uX, conjPoly_C,
        star_mul', star_ofReal]
    · have e1 : (X ⟨i, Sum.inr x⟩ : UPoly d) = ubarX i x := rfl
      rw [e1, unshiftM_ubarX, conjPoly_ubarX, unshiftM_uX, conjPoly_add, conjPoly_ubarX,
        conjPoly_C, star_mul', star_ofReal, star_star]

lemma evalU_unshiftM (u : ∀ i, Fin (d i) → ℂ) (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ)
    (f : UPoly d) :
    evalU u (unshiftM lam c f) = evalU (fun i x => u i x + (lam i : ℂ) * c i x) f := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [unshiftM_C, evalU_C, evalU_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    obtain ⟨i, x | x⟩ := v
    · have e1 : (X ⟨i, Sum.inl x⟩ : UPoly d) = uX i x := rfl
      rw [e1, unshiftM_uX, map_add, evalU_uX, evalU_C, evalU_uX]
    · have e1 : (X ⟨i, Sum.inr x⟩ : UPoly d) = ubarX i x := rfl
      rw [e1, unshiftM_ubarX, map_add, evalU_ubarX, evalU_C, evalU_ubarX, star_add, star_mul',
        star_ofReal]

/-! ### Degrees -/

lemma wdeg_shiftM_le (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) (w : UVar d → ℕ)
    (f : UPoly d) : wdeg w (shiftM lam c f) ≤ wdeg w f := by
  refine wdeg_aeval_le _ _ _ (fun v => ?_) f
  obtain ⟨i, x | x⟩ := v
  · exact (wdeg_C_mul_le _ _ _).trans (wdeg_sub_le_of _ (wdeg_X_le _ _) (by simp))
  · exact (wdeg_C_mul_le _ _ _).trans (wdeg_sub_le_of _ (wdeg_X_le _ _) (by simp))

lemma partyDegree_shiftM_le (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) (i : Fin m)
    (f : UPoly d) : partyDegree i (shiftM lam c f) ≤ f.totalDegree := by
  rw [partyDegree_eq_wdeg]
  exact (wdeg_shiftM_le lam c _ f).trans (wdeg_wtP_le_totalDegree i f)

/-! ### The expansion of `p_W(λc + t)` -/

/-- The index of a term of the expansion: basis vectors `p`, `q` and the sets `S'`, `S` of
parties at which the bra, respectively the ket, carries the displacement. -/
abbrev TermIdx (d : Fin m → ℕ) :=
  (∀ i, Fin (d i)) × (∀ i, Fin (d i)) × Finset (Fin m) × Finset (Fin m)

/-- The degree `|S'| + |S|` of a term. -/
def nDeg (τ : TermIdx d) : ℕ := τ.2.2.1.card + τ.2.2.2.card

/-- The term `W_{pq} ∏_{i ∈ S'} t̄_{i,p_i} ∏_{i ∉ S'} λ_i c̄_{i,p_i} ∏_{i ∈ S} t_{i,q_i}
∏_{i ∉ S} λ_i c_{i,q_i}`, with the displacement `t` written in the variables of `UPoly d`. -/
def gM (W : MOp₁ d) (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) (τ : TermIdx d) : UPoly d :=
  C (W τ.1 τ.2.1) *
    ((∏ i ∈ τ.2.2.1, ubarX i (τ.1 i)) * ∏ i ∈ τ.2.2.1ᶜ, C ((lam i : ℂ) * star (c i (τ.1 i)))) *
    ((∏ i ∈ τ.2.2.2, uX i (τ.2.1 i)) * ∏ i ∈ τ.2.2.2ᶜ, C ((lam i : ℂ) * c i (τ.2.1 i)))

lemma prod_add_eq_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (f g : ι → R) :
    ∏ i, (f i + g i) = ∑ S : Finset ι, (∏ i ∈ S, f i) * ∏ i ∈ Sᶜ, g i := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.compl_eq_univ_sdiff]

/-- The expansion `p_W(λc + t) = ∑_τ g_τ`. -/
theorem unshiftM_formPoly (W : MOp₁ d) (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) :
    unshiftM lam c (formPoly W) = ∑ τ, gM W lam c τ := by
  simp only [formPoly, map_sum, map_mul, map_prod, unshiftM_C, unshiftM_uX, unshiftM_ubarX]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.prod_mul_distrib, prod_add_eq_sum, prod_add_eq_sum, Finset.sum_mul_sum,
    Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [gM, C_mul]
  ring

lemma totalDegree_gM (W : MOp₁ d) (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) (τ : TermIdx d) :
    (gM W lam c τ).totalDegree ≤ nDeg τ := by
  rw [totalDegree_eq_wdeg]
  have hC : ∀ (s : Finset (Fin m)) (z : Fin m → ℂ),
      wdeg (fun _ => 1) (∏ i ∈ s, C (z i) : UPoly d) ≤ 0 := fun s z =>
    (wdeg_prod_le _ _ _).trans (by simp)
  have hU : ∀ (s : Finset (Fin m)) (x : ∀ i, Fin (d i)),
      wdeg (fun _ => 1) (∏ i ∈ s, uX i (x i) : UPoly d) ≤ s.card := fun s x =>
    (wdeg_prod_le _ _ _).trans ((Finset.sum_le_sum fun i _ => wdeg_X_le _ _).trans (by simp))
  have hUb : ∀ (s : Finset (Fin m)) (x : ∀ i, Fin (d i)),
      wdeg (fun _ => 1) (∏ i ∈ s, ubarX i (x i) : UPoly d) ≤ s.card := fun s x =>
    (wdeg_prod_le _ _ _).trans ((Finset.sum_le_sum fun i _ => wdeg_X_le _ _).trans (by simp))
  unfold gM nDeg
  have h1 : wdeg (fun _ => 1) ((∏ i ∈ τ.2.2.1, ubarX i (τ.1 i)) *
      ∏ i ∈ τ.2.2.1ᶜ, C ((lam i : ℂ) * star (c i (τ.1 i))) : UPoly d) ≤ τ.2.2.1.card + 0 :=
    wdeg_mul_le_of _ (hUb _ _) (hC _ _)
  have h2 : wdeg (fun _ => 1) ((∏ i ∈ τ.2.2.2, uX i (τ.2.1 i)) *
      ∏ i ∈ τ.2.2.2ᶜ, C ((lam i : ℂ) * c i (τ.2.1 i)) : UPoly d) ≤ τ.2.2.2.card + 0 :=
    wdeg_mul_le_of _ (hU _ _) (hC _ _)
  have h3 := wdeg_C_mul_le (fun _ => 1) (W τ.1 τ.2.1) ((∏ i ∈ τ.2.2.1, ubarX i (τ.1 i)) *
      ∏ i ∈ τ.2.2.1ᶜ, C ((lam i : ℂ) * star (c i (τ.1 i))) : UPoly d)
  have h4 := wdeg_mul_le (fun _ => 1) (C (W τ.1 τ.2.1) * ((∏ i ∈ τ.2.2.1, ubarX i (τ.1 i)) *
      ∏ i ∈ τ.2.2.1ᶜ, C ((lam i : ℂ) * star (c i (τ.1 i))) : UPoly d))
    ((∏ i ∈ τ.2.2.2, uX i (τ.2.1 i)) * ∏ i ∈ τ.2.2.2ᶜ, C ((lam i : ℂ) * c i (τ.2.1 i)))
  omega

/-- The exchange of bra and ket. -/
def swapIdx (τ : TermIdx d) : TermIdx d := (τ.2.1, τ.1, τ.2.2.2, τ.2.2.1)

/-- The exchange of bra and ket as an equivalence. -/
def swapIdxEquiv : TermIdx d ≃ TermIdx d where
  toFun := swapIdx
  invFun := swapIdx
  left_inv _ := rfl
  right_inv _ := rfl

lemma nDeg_swapIdx (τ : TermIdx d) : nDeg (swapIdx τ) = nDeg τ := by
  simp only [nDeg, swapIdx]; ring

lemma conjPoly_gM {W : MOp₁ d} (hW : W.IsHermitian) (lam : Fin m → ℝ)
    (c : ∀ i, Fin (d i) → ℂ) (τ : TermIdx d) :
    conjPoly (gM W lam c τ) = gM W lam c (swapIdx τ) := by
  simp only [gM, swapIdx, conjPoly_mul, conjPoly_C, conjPoly_prod, conjPoly_uX, conjPoly_ubarX,
    star_ofReal, star_star, C_mul]
  rw [hW.apply]
  ring

/-- The cubic part `J`: the terms of degree at most `3`. -/
def Jt (W : MOp₁ d) (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) : UPoly d :=
  ∑ τ ∈ Finset.univ.filter (fun τ : TermIdx d => nDeg τ ≤ 3), gM W lam c τ

/-- The remainder `T`: the terms of degree at least `4`. -/
def Tt (W : MOp₁ d) (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) : UPoly d :=
  ∑ τ ∈ Finset.univ.filter (fun τ : TermIdx d => ¬ nDeg τ ≤ 3), gM W lam c τ

lemma Jt_add_Tt (W : MOp₁ d) (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) :
    Jt W lam c + Tt W lam c = unshiftM lam c (formPoly W) := by
  rw [unshiftM_formPoly, Jt, Tt, Finset.sum_filter_add_sum_filter_not]

lemma totalDegree_Jt (W : MOp₁ d) (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) :
    (Jt W lam c).totalDegree ≤ 3 := by
  rw [totalDegree_eq_wdeg]
  refine wdeg_sum_le _ _ _ _ fun τ hτ => ?_
  rw [← totalDegree_eq_wdeg]
  exact (totalDegree_gM W lam c τ).trans (Finset.mem_filter.mp hτ).2

lemma conjPoly_sum_filter_gM {W : MOp₁ d} (hW : W.IsHermitian) (lam : Fin m → ℝ)
    (c : ∀ i, Fin (d i) → ℂ) (P : ℕ → Prop) [DecidablePred P] :
    conjPoly (∑ τ ∈ Finset.univ.filter (fun τ : TermIdx d => P (nDeg τ)), gM W lam c τ) =
      ∑ τ ∈ Finset.univ.filter (fun τ : TermIdx d => P (nDeg τ)), gM W lam c τ := by
  rw [conjPoly_sum]
  simp only [conjPoly_gM hW]
  refine Finset.sum_equiv swapIdxEquiv (fun τ => ?_) (fun τ _ => rfl)
  simp [swapIdxEquiv, nDeg_swapIdx]

lemma conjPoly_Jt {W : MOp₁ d} (hW : W.IsHermitian) (lam : Fin m → ℝ)
    (c : ∀ i, Fin (d i) → ℂ) : conjPoly (Jt W lam c) = Jt W lam c :=
  conjPoly_sum_filter_gM hW lam c (fun n => n ≤ 3)

lemma conjPoly_Tt {W : MOp₁ d} (hW : W.IsHermitian) (lam : Fin m → ℝ)
    (c : ∀ i, Fin (d i) → ℂ) : conjPoly (Tt W lam c) = Tt W lam c :=
  conjPoly_sum_filter_gM hW lam c (fun n => ¬ n ≤ 3)

/-- The cubic part as a real polynomial in the real coordinates of `t`. -/
def JR (W : MOp₁ d) (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) : MvPolynomial (UVar d) ℝ :=
  reP (toRealM (Jt W lam c))

lemma embRM_JR {W : MOp₁ d} (hW : W.IsHermitian) (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) :
    embRM (JR W lam c) = Jt W lam c :=
  embRM_reP_toRealM _ (conjPoly_Jt hW lam c)

lemma totalDegree_JR (W : MOp₁ d) (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) :
    (JR W lam c).totalDegree ≤ 3 :=
  (totalDegree_reP_le _).trans ((totalDegree_toRealM_le _).trans (totalDegree_Jt W lam c))

/-! ### The lower bound for `J` -/

lemma star_single_dotProduct_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i j : n) (a b : ℂ) :
    star (Pi.single i a : n → ℂ) ⬝ᵥ (A *ᵥ Pi.single j b) = star a * A i j * b := by
  rw [← Pi.single_star, single_dotProduct]
  simp only [mulVec, dotProduct_single]
  ring

lemma star_add_dotProduct_mulVec {n : Type*} [Fintype n] (A : Matrix n n ℂ) (x y : n → ℂ) :
    star (x + y) ⬝ᵥ (A *ᵥ (x + y)) = star x ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (A *ᵥ y) +
      star y ⬝ᵥ (A *ᵥ x) + star y ⬝ᵥ (A *ᵥ y) := by
  rw [star_add, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
  ring

lemma star_sub_dotProduct_mulVec {n : Type*} [Fintype n] (A : Matrix n n ℂ) (x y : n → ℂ) :
    star (x - y) ⬝ᵥ (A *ᵥ (x - y)) = star x ⬝ᵥ (A *ᵥ x) - star x ⬝ᵥ (A *ᵥ y) -
      star y ⬝ᵥ (A *ᵥ x) + star y ⬝ᵥ (A *ᵥ y) := by
  rw [star_sub, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
  ring

/-- The entries of a Hermitian contraction have absolute value at most `1`. -/
lemma norm_apply_le_one_of_contraction {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (h1 : (1 - W).PosSemidef) (h2 : (1 + W).PosSemidef) (p q : n) :
    ‖W p q‖ ≤ 1 := by
  have hW : W.IsHermitian := by
    have h : W = 1 - (1 - W) := by abel
    rw [h]; exact isHermitian_one.sub h1.isHermitian
  set w : ℂ := star (W p q) with hw
  set x : n → ℂ := Pi.single p 1 with hx
  set y : n → ℂ := Pi.single q w with hy
  have hqp : W q p = w := (hW.apply q p).symm
  have hsw : star w = W p q := by rw [hw, star_star]
  have hn : W p q * w = (‖W p q‖ : ℂ) ^ 2 := by
    rw [hw, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hsum : star (x + y) ⬝ᵥ ((1 - W) *ᵥ (x + y)) + star (x - y) ⬝ᵥ ((1 + W) *ᵥ (x - y)) =
      2 - 2 * (‖W p q‖ : ℂ) ^ 2 := by
    rw [star_add_dotProduct_mulVec, star_sub_dotProduct_mulVec]
    simp only [hx, hy, star_single_dotProduct_mulVec_single, sub_apply, add_apply, one_apply_eq,
      star_one, one_mul, mul_one, hqp, hsw]
    linear_combination (-2 : ℂ) * hn
  have a := (Complex.nonneg_iff.mp (h1.dotProduct_mulVec_nonneg (x + y))).1
  have b := (Complex.nonneg_iff.mp (h2.dotProduct_mulVec_nonneg (x - y))).1
  have hre := congrArg Complex.re hsum
  rw [Complex.add_re] at hre
  have e : (2 - 2 * (‖W p q‖ : ℂ) ^ 2).re = 2 - 2 * ‖W p q‖ ^ 2 := by
    rw [show (2 - 2 * (‖W p q‖ : ℂ) ^ 2) = ((2 - 2 * ‖W p q‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [e] at hre
  nlinarith [norm_nonneg (W p q)]

/-- A pointwise bound for the terms: if `|W_{pq}| ≤ 1`, `|λ_i| ≤ 1`, `|c_{i,x}| ≤ 1` and all
entries of `u` have absolute value at most `r`, then `|g_τ(u)| ≤ r^{|S'| + |S|}`. -/
lemma norm_evalU_gM_le {W : MOp₁ d} (hWle : ∀ p q, ‖W p q‖ ≤ 1) {lam : Fin m → ℝ}
    (hlam : ∀ i, |lam i| ≤ 1) {c : ∀ i, Fin (d i) → ℂ} (hc : ∀ i x, ‖c i x‖ ≤ 1)
    {u : ∀ i, Fin (d i) → ℂ} {r : ℝ} (hr : 0 ≤ r) (hu : ∀ i x, ‖u i x‖ ≤ r) (τ : TermIdx d) :
    ‖evalU u (gM W lam c τ)‖ ≤ r ^ nDeg τ := by
  have hlc : ∀ i (z : ℂ), ‖z‖ ≤ 1 → ‖(lam i : ℂ) * z‖ ≤ 1 := fun i z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_one₀ (hlam i) (norm_nonneg _) hz
  have hev : evalU u (gM W lam c τ) = W τ.1 τ.2.1 *
      ((∏ i ∈ τ.2.2.1, star (u i (τ.1 i))) * ∏ i ∈ τ.2.2.1ᶜ, ((lam i : ℂ) * star (c i (τ.1 i)))) *
      ((∏ i ∈ τ.2.2.2, u i (τ.2.1 i)) * ∏ i ∈ τ.2.2.2ᶜ, ((lam i : ℂ) * c i (τ.2.1 i))) := by
    simp only [gM, map_mul, map_prod, evalU_C, evalU_uX, evalU_ubarX]
  have p1 : ∏ i ∈ τ.2.2.1, ‖star (u i (τ.1 i))‖ ≤ r ^ τ.2.2.1.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => by
      rw [norm_star]; exact hu i _)
  have p2 : ∏ i ∈ τ.2.2.2, ‖u i (τ.2.1 i)‖ ≤ r ^ τ.2.2.2.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hu i _)
  have p3 : ∏ i ∈ τ.2.2.1ᶜ, ‖(lam i : ℂ) * star (c i (τ.1 i))‖ ≤ 1 :=
    Finset.prod_le_one (fun i _ => norm_nonneg _)
      (fun i _ => hlc i _ (by rw [norm_star]; exact hc i _))
  have p4 : ∏ i ∈ τ.2.2.2ᶜ, ‖(lam i : ℂ) * c i (τ.2.1 i)‖ ≤ 1 :=
    Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hlc i _ (hc i _))
  have hW1 := hWle τ.1 τ.2.1
  rw [hev, norm_mul, norm_mul, norm_mul, norm_mul, norm_prod, norm_prod, norm_prod, norm_prod,
    nDeg, pow_add]
  calc _ ≤ 1 * (r ^ τ.2.2.1.card * 1) * (r ^ τ.2.2.2.card * 1) := by gcongr
    _ = r ^ τ.2.2.1.card * r ^ τ.2.2.2.card := by ring

lemma norm_cvecM_le (t : UVar d → ℝ) (i : Fin m) (x : Fin (d i)) :
    ‖cvecM t i x‖ ≤ Real.sqrt (∑ v, t v ^ 2) := by
  rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun v _ => sq_nonneg _),
    sum_sq_eq_sum_norm_sq]
  have h1 : ‖cvecM t i x‖ ^ 2 ≤ ∑ c, ‖cvecM t i c‖ ^ 2 :=
    Finset.single_le_sum (f := fun c => ‖cvecM t i c‖ ^ 2) (fun c _ => sq_nonneg _)
      (Finset.mem_univ x)
  have h2 : ∑ c, ‖cvecM t i c‖ ^ 2 ≤ ∑ j, ∑ c, ‖cvecM t j c‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ∑ c, ‖cvecM t j c‖ ^ 2)
      (fun j _ => Finset.sum_nonneg fun c _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

/-- **The lower bound for the cubic part.** If `W` is nonnegative on product vectors and
`-1 ≤ W ≤ 1`, `|λ_i| ≤ 1` and `|c_{i,x}| ≤ 1`, then `J(t) ≥ -M ‖t‖⁴` for all real `t`, where
`M` is the number of terms of the expansion. -/
theorem JR_lower {W : MOp₁ d} (h1 : (1 - W).PosSemidef) (h2 : (1 + W).PosSemidef)
    (hbp : ∀ u : ∀ i, Fin (d i) → ℂ, 0 ≤ (star (mtprod u) ⬝ᵥ (W *ᵥ mtprod u)).re)
    {lam : Fin m → ℝ} (hlam : ∀ i, |lam i| ≤ 1) {c : ∀ i, Fin (d i) → ℂ}
    (hc : ∀ i x, ‖c i x‖ ≤ 1) (t : UVar d → ℝ) :
    -(Fintype.card (TermIdx d) : ℝ) * (∑ v, t v ^ 2) ^ 2 ≤ MvPolynomial.eval t (JR W lam c) := by
  have hWle := norm_apply_le_one_of_contraction h1 h2
  set r := Real.sqrt (∑ v, t v ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = ∑ v, t v ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun v _ => sq_nonneg _)
  have hu := norm_cvecM_le t
  rw [JR, eval_reP_toRealM]
  set u := cvecM t with hu_def
  have hcard : ∀ s : Finset (TermIdx d), (s.card : ℝ) ≤ Fintype.card (TermIdx d) := fun s => by
    exact_mod_cast s.card_le_univ
  have hr4 : (∑ v, t v ^ 2) ^ 2 = r ^ 4 := by rw [← hr2]; ring
  rw [hr4]
  have hM : 0 ≤ (Fintype.card (TermIdx d) : ℝ) := Nat.cast_nonneg _
  rcases le_total r 1 with hr1 | hr1
  · -- for `‖t‖ ≤ 1`: `J = P - T` with `P ≥ 0` and `|T| ≤ M ‖t‖⁴`
    have hP : 0 ≤ (evalU u (unshiftM lam c (formPoly W))).re := by
      rw [evalU_unshiftM, evalU_formPoly]; exact hbp _
    have hT : ‖evalU u (Tt W lam c)‖ ≤ (Fintype.card (TermIdx d) : ℝ) * r ^ 4 := by
      rw [Tt, map_sum]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ τ ∈ Finset.univ.filter (fun τ : TermIdx d => ¬ nDeg τ ≤ 3),
            ‖evalU u (gM W lam c τ)‖
          ≤ ∑ τ ∈ Finset.univ.filter (fun τ : TermIdx d => ¬ nDeg τ ≤ 3), r ^ 4 := by
            refine Finset.sum_le_sum fun τ hτ => ?_
            have hτ' : 4 ≤ nDeg τ := by have := (Finset.mem_filter.mp hτ).2; omega
            exact (norm_evalU_gM_le hWle hlam hc hr0 (fun i x => hu i x) τ).trans
              (pow_le_pow_of_le_one hr0 hr1 hτ')
        _ = (Finset.univ.filter (fun τ : TermIdx d => ¬ nDeg τ ≤ 3)).card * r ^ 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (TermIdx d) : ℝ) * r ^ 4 :=
            mul_le_mul_of_nonneg_right (hcard _) (by positivity)
    have hJT : Jt W lam c = unshiftM lam c (formPoly W) - Tt W lam c := by
      rw [← Jt_add_Tt]; ring
    rw [hJT, map_sub, Complex.sub_re]
    have := Complex.re_le_norm (evalU u (Tt W lam c))
    linarith
  · -- for `‖t‖ ≥ 1`: `|J| ≤ M ‖t‖⁴`
    have hJ : ‖evalU u (Jt W lam c)‖ ≤ (Fintype.card (TermIdx d) : ℝ) * r ^ 4 := by
      rw [Jt, map_sum]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ τ ∈ Finset.univ.filter (fun τ : TermIdx d => nDeg τ ≤ 3),
            ‖evalU u (gM W lam c τ)‖
          ≤ ∑ τ ∈ Finset.univ.filter (fun τ : TermIdx d => nDeg τ ≤ 3), r ^ 4 := by
            refine Finset.sum_le_sum fun τ hτ => ?_
            have hτ' : nDeg τ ≤ 4 := by have := (Finset.mem_filter.mp hτ).2; omega
            exact (norm_evalU_gM_le hWle hlam hc hr0 (fun i x => hu i x) τ).trans
              (pow_le_pow_right₀ hr1 hτ')
        _ = (Finset.univ.filter (fun τ : TermIdx d => nDeg τ ≤ 3)).card * r ^ 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (TermIdx d) : ℝ) * r ^ 4 :=
            mul_le_mul_of_nonneg_right (hcard _) (by positivity)
    have := Complex.abs_re_le_norm (evalU u (Jt W lam c))
    have := neg_abs_le (evalU u (Jt W lam c)).re
    linarith

end PPTBose
