import Mathlib.Algebra.MvPolynomial.Funext
import PPTBose.BiaffineClosed
import PPTBose.DualityPoly
import PPTBose.Literature
import PPTBose.LowerWitnesses

/-!
# Lemma 14, Eq. (positive-dist): positive distance from the cone `𝒞`

The second claim of Lemma 14 is `d₀ = inf_{g ∈ 𝒞} ‖f - g‖_{∞,K} > 0` for the affine restriction
`f` of the normalised Choi witness and of the normalised Ha–Kye witness. The paper derives it
from the closedness of `𝒞` and from Fawzi's result that the two affine restrictions are not
sums of squares of real polynomials. Fawzi's two results are the hypotheses `Fawzi_ChoiNotSOS`
and `Fawzi_HaKyeNotSOS` (`PPTBose.Literature`); everything else is proved here:

* `exists_dist_of_not_mem_biaffineCone`: a function outside the closed cone `𝒞` has positive
  uniform distance from it on `K` (from `biaffine_cone_closed`);
* `eval_chartPoly`: the affine restriction `f(ξ,ζ) = p_W((1,ξ),(1,ζ))` is a polynomial in the
  real coordinates;
* `eq_zero_of_eval_eq_zero_on_ballK`: a polynomial that vanishes on `K` is zero, so that
  `f|_K ∈ 𝒞` makes `f` a sum of squares of polynomials everywhere
  (`chartForm_sos_of_mem_biaffineCone`);
* `biaffine_dist_of_not_sos`: the passage from `W` to `W/‖W‖_∞`;
* `pW_choiW_snoc`: the Choi form in the chart of the paper (third coordinates equal to `1`)
  equals the form in the chart used in this development (first coordinates equal to `1`),
  because `W₃` is invariant under the simultaneous cyclic shift of both bases.
-/

open scoped ComplexOrder
open Matrix MvPolynomial

noncomputable section

namespace PPTBose

variable {n₁ n₂ : ℕ}

/-! ### Positive distance from a closed cone -/

/-- A function outside the cone `𝒞` has positive uniform distance from it on `K`, because `𝒞`
is closed under uniform convergence on `K`. -/
lemma exists_dist_of_not_mem_biaffineCone {f : (Fin n₁ → ℂ) × (Fin n₂ → ℂ) → ℝ}
    (hf : f ∉ biaffineCone n₁ n₂) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ g ∈ biaffineCone n₁ n₂, ∃ x ∈ ballK n₁ n₂, d₀ ≤ |f x - g x| := by
  by_contra hcon
  push_neg at hcon
  choose g hg hgK using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  refine hf (biaffine_cone_closed n₁ n₂ g f hg ?_)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε
  filter_upwards [Filter.eventually_ge_atTop n₀] with n hn x hx
  rw [Real.dist_eq]
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) := by
    have h : (n₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ((hgK n x hx).trans_le hle).trans hn₀

/-! ### The affine restriction is a polynomial -/

lemma eval_linA_I (u : Fin n₁ → ℂ) (v : Fin n₂ → ℂ) (k : Fin n₁) :
    eval (fun i => ((realCoords u v i : ℝ) : ℂ)) (linA Complex.I k) = u k := by
  simp only [linA, map_add, map_mul, eval_X, eval_C, realCoords, Sum.elim_inl, Sum.elim_inr]
  apply Complex.ext <;> simp

lemma eval_linA_neg_I (u : Fin n₁ → ℂ) (v : Fin n₂ → ℂ) (k : Fin n₁) :
    eval (fun i => ((realCoords u v i : ℝ) : ℂ)) (linA (-Complex.I) k) = star (u k) := by
  simp only [linA, map_add, map_mul, eval_X, eval_C, realCoords, Sum.elim_inl, Sum.elim_inr]
  apply Complex.ext <;> simp

lemma eval_linB_I (u : Fin n₁ → ℂ) (v : Fin n₂ → ℂ) (k : Fin n₂) :
    eval (fun i => ((realCoords u v i : ℝ) : ℂ)) (linB Complex.I k) = v k := by
  simp only [linB, map_add, map_mul, eval_X, eval_C, realCoords, Sum.elim_inl, Sum.elim_inr]
  apply Complex.ext <;> simp

lemma eval_linB_neg_I (u : Fin n₁ → ℂ) (v : Fin n₂ → ℂ) (k : Fin n₂) :
    eval (fun i => ((realCoords u v i : ℝ) : ℂ)) (linB (-Complex.I) k) = star (v k) := by
  simp only [linB, map_add, map_mul, eval_X, eval_C, realCoords, Sum.elim_inl, Sum.elim_inr]
  apply Complex.ext <;> simp

/-- The entry `i` of the vector `(1, ξ)` for `ε = i`, and of its complex conjugate for
`ε = -i`, as a polynomial in the real coordinates. -/
def consPolyA (ε : ℂ) (i : Fin (n₁ + 1)) : MvPolynomial (RVar n₁ n₂) ℂ :=
  Fin.cases 1 (fun k => linA ε k) i

/-- The entry `j` of the vector `(1, ζ)` for `ε = i`, and of its complex conjugate for
`ε = -i`, as a polynomial in the real coordinates. -/
def consPolyB (ε : ℂ) (j : Fin (n₂ + 1)) : MvPolynomial (RVar n₁ n₂) ℂ :=
  Fin.cases 1 (fun k => linB ε k) j

lemma eval_consPolyA_I (u : Fin n₁ → ℂ) (v : Fin n₂ → ℂ) (i : Fin (n₁ + 1)) :
    eval (fun k => ((realCoords u v k : ℝ) : ℂ)) (consPolyA Complex.I i) =
      (Fin.cons 1 u : Fin (n₁ + 1) → ℂ) i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [consPolyA]
  · simp [consPolyA, eval_linA_I]

lemma eval_consPolyA_neg_I (u : Fin n₁ → ℂ) (v : Fin n₂ → ℂ) (i : Fin (n₁ + 1)) :
    eval (fun k => ((realCoords u v k : ℝ) : ℂ)) (consPolyA (-Complex.I) i) =
      star ((Fin.cons 1 u : Fin (n₁ + 1) → ℂ) i) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [consPolyA]
  · simp [consPolyA, eval_linA_neg_I]

lemma eval_consPolyB_I (u : Fin n₁ → ℂ) (v : Fin n₂ → ℂ) (j : Fin (n₂ + 1)) :
    eval (fun k => ((realCoords u v k : ℝ) : ℂ)) (consPolyB Complex.I j) =
      (Fin.cons 1 v : Fin (n₂ + 1) → ℂ) j := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [consPolyB]
  · simp [consPolyB, eval_linB_I]

lemma eval_consPolyB_neg_I (u : Fin n₁ → ℂ) (v : Fin n₂ → ℂ) (j : Fin (n₂ + 1)) :
    eval (fun k => ((realCoords u v k : ℝ) : ℂ)) (consPolyB (-Complex.I) j) =
      star ((Fin.cons 1 v : Fin (n₂ + 1) → ℂ) j) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [consPolyB]
  · simp [consPolyB, eval_linB_neg_I]

/-- The polynomial with complex coefficients whose value at the real coordinates of `(ξ, ζ)`
is `⟨t| W |t⟩` for `t = (1, ξ) ⊗ (1, ζ)`. -/
def chartPolyC (W : Op₁ (n₁ + 1) (n₂ + 1)) : MvPolynomial (RVar n₁ n₂) ℂ :=
  ∑ p : Fin (n₁ + 1) × Fin (n₂ + 1), ∑ q : Fin (n₁ + 1) × Fin (n₂ + 1),
    C (W p q) * ((consPolyA (-Complex.I) p.1 * consPolyB (-Complex.I) p.2) *
      (consPolyA Complex.I q.1 * consPolyB Complex.I q.2))

/-- The affine restriction `f(ξ,ζ) = p_W((1,ξ),(1,ζ))` as a real polynomial. -/
def chartPoly (W : Op₁ (n₁ + 1) (n₂ + 1)) : RPoly n₁ n₂ := reP (chartPolyC W)

lemma eval_chartPoly (W : Op₁ (n₁ + 1) (n₂ + 1)) (x : (Fin n₁ → ℂ) × (Fin n₂ → ℂ)) :
    eval (realCoords x.1 x.2) (chartPoly W) = chartForm W x := by
  rw [chartPoly, eval_reP]
  unfold chartForm pW
  congr 1
  simp only [chartPolyC, map_sum, map_mul, eval_C, eval_consPolyA_I, eval_consPolyA_neg_I,
    eval_consPolyB_I, eval_consPolyB_neg_I, dotProduct, mulVec, Pi.star_apply, tprod_apply,
    Finset.mul_sum, star_mul']
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-! ### From a sum of squares on `K` to a sum of squares everywhere -/

/-- A real polynomial that vanishes on `K` is zero. -/
lemma eq_zero_of_eval_eq_zero_on_ballK (Z : RPoly n₁ n₂)
    (h : ∀ x ∈ ballK n₁ n₂, eval (realCoords x.1 x.2) Z = 0) : Z = 0 := by
  have hn₁ : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg n₁
  have hn₂ : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg n₂
  obtain ⟨c, hcpos, hc1⟩ : ∃ c : ℝ, 0 < c ∧ c * (2 * (n₁ : ℝ) + 2 * (n₂ : ℝ) + 1) = 1 :=
    ⟨1 / (2 * (n₁ : ℝ) + 2 * (n₂ : ℝ) + 1), by positivity, by field_simp⟩
  have hcle : c ≤ 1 := by nlinarith [mul_nonneg hcpos.le hn₁, mul_nonneg hcpos.le hn₂]
  have hA : 2 * (n₁ : ℝ) * c ≤ 1 := by nlinarith [mul_nonneg hcpos.le hn₂]
  have hB : 2 * (n₂ : ℝ) * c ≤ 1 := by nlinarith [mul_nonneg hcpos.le hn₁]
  refine funext_set (fun _ => Set.Icc (-c) c) (fun _ => Set.Icc_infinite (by linarith)) ?_
  intro y hy
  rw [Set.mem_univ_pi] at hy
  have hy2 : ∀ k, y k ^ 2 ≤ c ^ 2 := fun k => by
    have hk := hy k
    rw [Set.mem_Icc] at hk
    nlinarith [hk.1, hk.2]
  have e : Sum.elim (fun a => y (Sum.inl a)) (fun b => y (Sum.inr b)) = y := by
    funext v
    cases v <;> rfl
  have key := h (vecOfRealCoords (fun a => y (Sum.inl a)),
    vecOfRealCoords (fun b => y (Sum.inr b))) ⟨?_, ?_⟩
  · rw [realCoords_vecOfRealCoords, e] at key
    rw [key, map_zero]
  · show ∑ i, Complex.normSq (vecOfRealCoords (fun a => y (Sum.inl a)) i) ≤ 1
    rw [sum_normSq_vecOfRealCoords]
    calc ∑ a : Fin n₁ ⊕ Fin n₁, y (Sum.inl a) ^ 2
        ≤ ∑ _a : Fin n₁ ⊕ Fin n₁, c ^ 2 := Finset.sum_le_sum fun a _ => hy2 _
      _ = 2 * (n₁ : ℝ) * c * c := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hA hcpos.le]
  · show ∑ j, Complex.normSq (vecOfRealCoords (fun b => y (Sum.inr b)) j) ≤ 1
    rw [sum_normSq_vecOfRealCoords]
    calc ∑ b : Fin n₂ ⊕ Fin n₂, y (Sum.inr b) ^ 2
        ≤ ∑ _b : Fin n₂ ⊕ Fin n₂, c ^ 2 := Finset.sum_le_sum fun b _ => hy2 _
      _ = 2 * (n₂ : ℝ) * c * c := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hB hcpos.le]

/-- If the affine restriction of `W` lies in the cone `𝒞`, it is a sum of squares of real
polynomials on all of `ℂ^{n₁} × ℂ^{n₂}`. -/
lemma chartForm_sos_of_mem_biaffineCone {W : Op₁ (n₁ + 1) (n₂ + 1)}
    (h : chartForm W ∈ biaffineCone n₁ n₂) :
    ∃ (N : ℕ) (Pv : Fin N → RPoly n₁ n₂), ∀ x : (Fin n₁ → ℂ) × (Fin n₂ → ℂ),
      chartForm W x = ∑ j, eval (realCoords x.1 x.2) (Pv j) ^ 2 := by
  obtain ⟨N, Pv, -, hK⟩ := h
  refine ⟨N, Pv, fun x => ?_⟩
  have hZ : chartPoly W - ∑ j, Pv j ^ 2 = 0 := by
    refine eq_zero_of_eval_eq_zero_on_ballK _ fun y hy => ?_
    rw [map_sub, eval_chartPoly, hK y hy]
    simp only [map_sum, map_pow, sub_self]
  have h1 := congrArg (eval (realCoords x.1 x.2)) hZ
  rw [map_sub, eval_chartPoly, map_zero, sub_eq_zero] at h1
  rw [h1]
  simp only [map_sum, map_pow]

/-! ### Normalisation and the two witnesses -/

section normalize

open scoped Matrix.Norms.L2Operator

/-- If the affine restriction of `W ≠ 0` is not a sum of squares of real polynomials, the
affine restriction of `W/‖W‖_∞` has positive uniform distance on `K` from the cone `𝒞`. -/
theorem biaffine_dist_of_not_sos {W : Op₁ (n₁ + 1) (n₂ + 1)} (hW0 : W ≠ 0)
    (hns : ¬ ∃ (N : ℕ) (Pv : Fin N → RPoly n₁ n₂), ∀ x : (Fin n₁ → ℂ) × (Fin n₂ → ℂ),
      chartForm W x = ∑ j, eval (realCoords x.1 x.2) (Pv j) ^ 2) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ g ∈ biaffineCone n₁ n₂, ∃ x ∈ ballK n₁ n₂,
      d₀ ≤ |chartForm (opNormalize W) x - g x| := by
  refine exists_dist_of_not_mem_biaffineCone fun hmem => hns ?_
  obtain ⟨N, Pv, hP⟩ := chartForm_sos_of_mem_biaffineCone hmem
  have hpos : 0 < ‖W‖ := norm_pos_iff.mpr hW0
  refine ⟨N, fun j => C (Real.sqrt ‖W‖) * Pv j, fun x => ?_⟩
  have h := hP x
  have hn : chartForm (opNormalize W) x = ‖W‖⁻¹ * chartForm W x := pW_opNormalize W _ _
  rw [hn] at h
  simp only [map_mul, eval_C, mul_pow, Real.sq_sqrt hpos.le, ← Finset.mul_sum]
  rw [← h, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

end normalize

/-- The Choi form in the chart of the paper, `((ξ₁, ξ₂, 1), (ζ₁, ζ₂, 1))`, equals the form in the
chart `((1, ξ₁, ξ₂), (1, ζ₁, ζ₂))`: the witness `W₃` is invariant under the simultaneous cyclic
shift of both bases. -/
lemma pW_choiW_snoc (ξ ζ : Fin 2 → ℂ) :
    pW choiW (Fin.snoc ξ 1 : Fin 3 → ℂ) (Fin.snoc ζ 1 : Fin 3 → ℂ) =
      pW choiW (Fin.cons 1 ξ : Fin 3 → ℂ) (Fin.cons 1 ζ : Fin 3 → ℂ) := by
  have h20 : (2 : Fin 3) + 1 = 0 := by decide
  have h01 : (0 : Fin 3) + 1 = 1 := by decide
  have h12 : (1 : Fin 3) + 1 = 2 := by decide
  have s0 : ∀ w : Fin 2 → ℂ, (Fin.snoc w 1 : Fin 3 → ℂ) 0 = w 0 := fun w => rfl
  have s1 : ∀ w : Fin 2 → ℂ, (Fin.snoc w 1 : Fin 3 → ℂ) 1 = w 1 := fun w => rfl
  have s2 : ∀ w : Fin 2 → ℂ, (Fin.snoc w 1 : Fin 3 → ℂ) 2 = 1 := fun w => rfl
  have c0 : ∀ w : Fin 2 → ℂ, (Fin.cons 1 w : Fin 3 → ℂ) 0 = 1 := fun w => rfl
  have c1 : ∀ w : Fin 2 → ℂ, (Fin.cons 1 w : Fin 3 → ℂ) 1 = w 0 := fun w => rfl
  have c2 : ∀ w : Fin 2 → ℂ, (Fin.cons 1 w : Fin 3 → ℂ) 2 = w 1 := fun w => rfl
  rw [pW_choiW_eq, pW_choiW_eq]
  simp only [Fin.sum_univ_three, h20, h01, h12, s0, s1, s2, c0, c1, c2]
  have e : ξ 0 * ζ 0 + ξ 1 * ζ 1 + 1 * 1 = 1 * 1 + ξ 0 * ζ 0 + ξ 1 * ζ 1 := by ring
  rw [e]
  ring

/-- **Lemma 14**, Eq. (positive-dist) for the normalised Choi witness, from Fawzi's result. -/
theorem biaffine_dist_choi (hF : Fawzi_ChoiNotSOS) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ g ∈ biaffineCone 2 2, ∃ x ∈ ballK 2 2,
      d₀ ≤ |chartForm (opNormalize choiW) x - g x| := by
  refine biaffine_dist_of_not_sos choiW_ne_zero fun ⟨N, Pv, hP⟩ => hF ⟨N, Pv, fun x => ?_⟩
  rw [pW_choiW_snoc]
  exact hP x

/-- **Lemma 14**, Eq. (positive-dist) for the normalised Ha–Kye witness, from Fawzi's
result. -/
theorem biaffine_dist_haKye (hF : Fawzi_HaKyeNotSOS) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ g ∈ biaffineCone 3 1, ∃ x ∈ ballK 3 1,
      d₀ ≤ |chartForm (opNormalize haKyeW) x - g x| :=
  biaffine_dist_of_not_sos haKyeW_ne_zero fun ⟨N, Pv, hP⟩ => hF ⟨N, Pv, fun x => hP x⟩

end PPTBose
