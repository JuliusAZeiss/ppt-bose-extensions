import PPTBose.UpperSOSMulti
import PPTBose.UpperBound

/-!
# The main upper-bound estimate for `m` parties (Proposition 12)

The estimate of Appendix A for `m ≥ 2` parties: if `L` is a linear functional on `UPoly d`
with the properties (i) to (iii) of Lemma 9 for copy counts `m ≤ k_1 ≤ k_2 ≤ ⋯ ≤ k_m`, then
`Re L(⟨u_1 ⊗ ⋯ ⊗ u_m| W |u_1 ⊗ ⋯ ⊗ u_m⟩) ≥ -C/(k_1² k_2²)` for every `W` with `-1 ≤ W ≤ 1`
that is nonnegative on product vectors (`upper_core_multi`). Lemma 10 enters as
`KernelsStatement` and Lemma 11 as `ZhaoGan_Lemma10_6`.

The proof is the one of the paper: the kernel `K = ∏_i K_{k_i - m}(u_i, c_i)`, the
displacements `t_i = λ_i (u_i - c_i)` with `λ_1 = k_1/k_2` and `λ_i = 1` otherwise, the cubic
part `J` handled by Lemma 11 (`JR_lower`), the remainder `T` of degree at least `4` handled by
splitting its terms (`Lc_Tt_ge`) and `L_c(‖t‖^{2n}) ≤ (4m)^{n-2} L_c(‖t‖⁴)` (`Lc_pow_le`), and
the average over the centres. As for two parties, the integrals over the centres are replaced
by cubature formulas (`exists_cubature`), and the kernels of one party are the two-party kernels
of `PPTBose.UpperKernel`, transported to `UPoly d` by renaming the variables (`psiP`).
-/

open scoped ComplexOrder
open Matrix MvPolynomial

noncomputable section

namespace PPTBose

variable {m : ℕ} {d : Fin m → ℕ}

/-- The properties (ii) and (iii) of Lemma 9 for `m` parties with copy counts `k`. -/
structure MMomentProps (k : Fin m → ℕ) (L : UPoly d →ₗ[ℂ] ℂ) : Prop where
  norm : ∀ (i : Fin m) (g : UPoly d), partyDegree i g + 2 ≤ 2 * k i →
    (∀ j, j ≠ i → partyDegree j g ≤ 2 * k j) → L ((normSqPoly i - 1) * g) = 0
  pos : ∀ q : UPoly d, (∀ i, partyDegree i q ≤ k i) → 0 ≤ L (conjPoly q * q)

/-! ### Renaming -/

lemma wdeg_rename_le {σ τ R : Type*} [CommSemiring R] (w : τ → ℕ) (e : σ → τ)
    (f : MvPolynomial σ R) : wdeg w (rename e f) ≤ wdeg (w ∘ e) f :=
  wdeg_aeval_le w (w ∘ e) (X ∘ e) (fun k => wdeg_X_le w (e k)) f

/-- The variables of the first party of `BPoly (d i) 0` as variables of party `i`. -/
def embVarP (i : Fin m) : BVar (d i) 0 → UVar d :=
  Sum.elim (fun x => ⟨i, x⟩) (fun y => Sum.elim Fin.elim0 Fin.elim0 y)

/-- Polynomials in `u`, `ū` of a single party as polynomials of party `i` in `UPoly d`. -/
def psiP (i : Fin m) : BPoly (d i) 0 →ₐ[ℂ] UPoly d := rename (embVarP i)

@[simp] lemma psiP_C (i : Fin m) (z : ℂ) : psiP (d := d) i (C z) = C z := by simp [psiP]

@[simp] lemma psiP_polU (i : Fin m) (x : Fin (d i)) :
    psiP (d := d) i (polU x) = uX i x := by simp [psiP, polU, embVarP, uX]

@[simp] lemma psiP_polUbar (i : Fin m) (x : Fin (d i)) :
    psiP (d := d) i (polUbar x) = ubarX i x := by simp [psiP, polUbar, embVarP, ubarX]

lemma psiP_normSqA (i : Fin m) : psiP (d := d) i normSqA = normSqPoly i := by
  simp [normSqA, normSqPoly, map_sum]

lemma psiP_ndS (i : Fin m) (c : Fin (d i) → ℂ) :
    psiP (d := d) i (ndS polU polUbar c) = ndM i c := by
  simp [ndS, ndM, map_sum]

lemma conjPoly_psiP (i : Fin m) (f : BPoly (d i) 0) :
    conjPoly (psiP (d := d) i f) = psiP i (conjB f) := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [psiP_C, conjPoly_C, conjB_C, psiP_C]
  | add p q hp hq => rw [map_add, conjPoly_add, conjB_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, conjPoly_mul, conjB_mul, map_mul, hp]
    congr 1
    rcases v with (x | x) | y
    · have h : (X (Sum.inl (Sum.inl x)) : BPoly (d i) 0) = polU x := rfl
      rw [h, psiP_polU, conjPoly_uX, conjB_polU, psiP_polUbar]
    · have h : (X (Sum.inl (Sum.inr x)) : BPoly (d i) 0) = polUbar x := rfl
      rw [h, psiP_polUbar, conjPoly_ubarX, conjB_polUbar, psiP_polU]
    · rcases y with y | y <;> exact y.elim0

lemma partyDegree_psiP_self (i : Fin m) (f : BPoly (d i) 0) :
    partyDegree i (psiP (d := d) i f) ≤ wdeg (wtA (d i) 0) f := by
  rw [partyDegree_eq_wdeg]
  refine (wdeg_rename_le _ _ f).trans (le_of_eq ?_)
  congr 1
  funext v
  rcases v with x | y
  · simp [embVarP, wtP, wtA]
  · rcases y with y | y <;> exact y.elim0

lemma partyDegree_psiP_ne {i j : Fin m} (hij : j ≠ i) (f : BPoly (d i) 0) :
    partyDegree j (psiP (d := d) i f) = 0 := by
  rw [partyDegree_eq_wdeg]
  refine Nat.le_zero.mp ((wdeg_rename_le _ _ f).trans (le_of_eq ?_))
  have h : (wtP j ∘ embVarP (d := d) i) = fun _ => 0 := by
    funext v
    rcases v with x | y
    · simp [embVarP, wtP, Ne.symm hij]
    · rcases y with y | y <;> exact y.elim0
  rw [h, wdeg_zero_weight]

/-! ### Real coordinates of all parties -/

lemma realGenM_sq_add (i : Fin m) (x : Fin (d i)) :
    realGenM (d := d) ⟨i, Sum.inl x⟩ ^ 2 + realGenM ⟨i, Sum.inr x⟩ ^ 2 = uX i x * ubarX i x := by
  simp only [realGenM, Sum.elim_inl, Sum.elim_inr, mul_pow, ← C_pow, neg_I_div_two_sq]
  rw [show ((1 / 2 : ℂ)) ^ 2 = 1 / 4 by norm_num, C_neg]
  have h4 : (C (1 / 4 : ℂ) : UPoly d) * 4 = 1 := by
    have h : (C (1 / 4 : ℂ) : UPoly d) * C 4 = 1 := by rw [← C_mul]; norm_num
    simpa using h
  linear_combination (uX i x * ubarX i x) * h4

lemma embRM_sqNorm : embRM (∑ v : UVar d, (X v : MvPolynomial (UVar d) ℝ) ^ 2) = tNorm d := by
  simp only [map_sum, map_pow, embRM, aeval_X]
  rw [Fintype.sum_sigma, tNorm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type, normSqPoly, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => realGenM_sq_add i x

/-! ### The local estimate -/

/-- The constant of the local estimate for `m` parties. -/
def upperConstM (d : Fin m → ℕ) : ℝ :=
  (m : ℝ) * (6000 * (Fintype.card (UVar d) : ℝ) ^ 6 * (Fintype.card (TermIdx d) : ℝ) +
    (Fintype.card (TermIdx d) : ℝ) * (4 * (m : ℝ)) ^ (m - 2))

lemma upperConstM_nonneg : 0 ≤ upperConstM d := by unfold upperConstM; positivity

namespace LocData

variable {D : LocData m d}

lemma Lc_tNorm_sq_le (hD : D.Good) (hm : 2 ≤ m) :
    D.Lc (tNorm d ^ 2) ≤ m * ∑ i, D.Lc (normSqPoly i ^ 2) := by
  have hhalf : (C ((1 / 2 : ℝ) : ℂ) : UPoly d) * 2 = 1 := by
    rw [← C_two_eq (d := d), ← C_mul]; norm_num
  have hpair : ∀ i j : Fin m, D.Lc (normSqPoly i * normSqPoly j) ≤
      (1 / 2) * (D.Lc (normSqPoly i ^ 2) + D.Lc (normSqPoly j ^ 2)) := by
    intro i j
    have e : C ((1 / 2 : ℝ) : ℂ) * (normSqPoly i ^ 2 + normSqPoly j ^ 2) -
        normSqPoly i * normSqPoly j =
        C ((1 / 2 : ℝ) : ℂ) * (conjPoly (normSqPoly i - normSqPoly j : UPoly d) *
          (normSqPoly i - normSqPoly j)) := by
      rw [conjPoly_sub, conjPoly_normSqPoly, conjPoly_normSqPoly]
      linear_combination (normSqPoly i * normSqPoly j : UPoly d) * hhalf
    have hs : SOSd (TDle m) (C ((1 / 2 : ℝ) : ℂ) * (normSqPoly i ^ 2 + normSqPoly j ^ 2) -
        normSqPoly i * normSqPoly j : UPoly d) := by
      rw [e]
      refine SOSd_smul (fun q r hq => TDle_C_mul q r hq) (by norm_num) (SOSd_sq ?_)
      unfold TDle
      rw [totalDegree_eq_wdeg]
      refine (wdeg_sub_le_of _ ?_ ?_).trans (by omega : 2 ≤ m) <;>
      · exact wdeg_sum_le _ _ _ _ fun x _ => wdeg_mul_le_of _ (wdeg_X_le _ _) (wdeg_X_le _ _)
    have h := Lc_le hD hs
    rw [Lc_C_mul, Lc_add] at h
    exact h
  have hexp : tNorm d ^ 2 = ∑ i, ∑ j, (normSqPoly i * normSqPoly j : UPoly d) := by
    rw [sq, tNorm, Finset.sum_mul_sum]
  rw [hexp, Lc_sum]
  simp only [Lc_sum]
  calc ∑ i, ∑ j, D.Lc (normSqPoly i * normSqPoly j)
      ≤ ∑ i : Fin m, ∑ j : Fin m,
          (1 / 2) * (D.Lc (normSqPoly i ^ 2) + D.Lc (normSqPoly j ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = m * ∑ i, D.Lc (normSqPoly i ^ 2) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum]
        simp only [← Finset.mul_sum]
        ring

lemma Lc_normSqPoly_sq (i : Fin m) :
    D.Lc (normSqPoly i ^ 2) = D.lam i ^ 4 * (D.L (D.kr * D.kr * ndM i (D.c i) ^ 2)).re := by
  rw [Lc, map_pow, shiftM_normSqPoly]
  rw [show D.kr * D.kr * (C ((D.lam i : ℂ) ^ 2) * ndM i (D.c i)) ^ 2 =
      C (((D.lam i ^ 4 : ℝ)) : ℂ) * (D.kr * D.kr * ndM i (D.c i) ^ 2) by
    rw [show (((D.lam i ^ 4 : ℝ)) : ℂ) = ((D.lam i : ℂ) ^ 2) ^ 2 by push_cast; ring]
    simp only [C_pow]
    ring]
  rw [re_L_C_real_mul]

/-- **The local estimate for `m` parties.** -/
theorem local_bound_multi (hZG : ZhaoGan_Lemma10_6) (hm : 2 ≤ m) (hD : D.Good)
    {W : MOp₁ d} (h1 : (1 - W).PosSemidef) (h2 : (1 + W).PosSemidef)
    (hbp : ∀ u : ∀ i, Fin (d i) → ℂ, 0 ≤ (star (mtprod u) ⬝ᵥ (W *ᵥ mtprod u)).re)
    (hc : ∀ i x, ‖D.c i x‖ ≤ 1) :
    0 ≤ (∏ i, D.lam i ^ 2) * (D.L (D.kr * D.kr * formPoly W)).re +
      upperConstM d * ∑ i, D.lam i ^ 4 * (D.L (D.kr * D.kr * ndM i (D.c i) ^ 2)).re := by
  have hW : W.IsHermitian := by
    have h : W = 1 - (1 - W) := by abel
    rw [h]; exact isHermitian_one.sub h1.isHermitian
  have hWle := norm_apply_le_one_of_contraction h1 h2
  have hlam : ∀ i, |D.lam i| ≤ 1 := fun i => by
    rw [abs_le]; constructor <;> linarith [(hD.lam i).1, (hD.lam i).2]
  set M : ℝ := ((Fintype.card (TermIdx d) : ℕ) : ℝ) with hMdef
  set N : ℝ := ((Fintype.card (UVar d) : ℕ) : ℝ) with hNdef
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hL2 : 0 ≤ D.Lc (tNorm d ^ 2) :=
    Lc_nonneg hD (SOSd_mono (fun q hq => TDle_mono hm q hq) (SOSd_tNorm_pow 2))
  -- `(∏ λ_i²) p(u) = J(t) + T(t)` after the substitution
  have hmain : (∏ i, D.lam i ^ 2) * (D.L (D.kr * D.kr * formPoly W)).re =
      D.Lc (Jt W D.lam D.c) + D.Lc (Tt W D.lam D.c) := by
    rw [← Lc_add, Jt_add_Tt, Lc, shiftM_unshiftM, scaleM_formPoly,
      show (∏ i, (D.lam i : ℂ) ^ 2) = (((∏ i, D.lam i ^ 2 : ℝ)) : ℂ) by push_cast; rfl,
      show D.kr * D.kr * (C (((∏ i, D.lam i ^ 2 : ℝ)) : ℂ) * formPoly W) =
        C (((∏ i, D.lam i ^ 2 : ℝ)) : ℂ) * (D.kr * D.kr * formPoly W) by ring,
      re_L_C_real_mul]
  -- the cubic part, by Lemma 11
  have hJ : -(6000 * N ^ 6 * M) * D.Lc (tNorm d ^ 2) ≤ D.Lc (Jt W D.lam D.c) := by
    obtain ⟨n, q, hq, hsos⟩ := zhaoGan_gen hZG (JR W D.lam D.c) (totalDegree_JR W D.lam D.c) M
      hM0 (JR_lower h1 h2 hbp hlam hc)
    have h := congrArg embRM hsos
    rw [map_add, map_mul, embRM_C, map_pow, embRM_sqNorm, embRM_JR hW, map_sum] at h
    have h' := congrArg D.Lc h
    rw [Lc_add, Lc_C_mul, Lc_sum] at h'
    have hnn : 0 ≤ ∑ j, D.Lc (embRM (q j ^ 2)) := Finset.sum_nonneg fun j _ => by
      rw [map_pow, sq]
      nth_rewrite 1 [← conjPoly_embRM (q j)]
      refine Lc_nonneg hD (SOSd_sq ?_)
      exact (totalDegree_embRM_le _).trans ((hq j).trans hm)
    rw [hNdef]
    nlinarith
  -- the remainder
  have hT := Lc_Tt_ge hD hm hW hWle hc
  -- `‖t‖⁴ ≤ m ∑_i ‖t_i‖⁴`
  have h4 := Lc_tNorm_sq_le hD hm
  simp only [Lc_normSqPoly_sq] at h4
  have hK : 0 ≤ 6000 * N ^ 6 * M + M * (4 * (m : ℝ)) ^ (m - 2) := by positivity
  have hcomb : -(6000 * N ^ 6 * M + M * (4 * (m : ℝ)) ^ (m - 2)) * D.Lc (tNorm d ^ 2) ≤
      (∏ i, D.lam i ^ 2) * (D.L (D.kr * D.kr * formPoly W)).re := by
    rw [hmain]; nlinarith
  have hprod := mul_le_mul_of_nonneg_left h4 hK
  unfold upperConstM
  rw [← hMdef, ← hNdef]
  nlinarith

end LocData

/-! ### Averaging over the centres and the reduction by Lemma 9(ii) -/

/-- The average over centres chosen independently for each party. -/
lemma sum_pi_weight (L : UPoly d →ₗ[ℂ] ℂ) {K : Fin m → ℕ} (w : ∀ i, Fin (K i) → ℝ)
    (f : ∀ i, Fin (K i) → UPoly d) (F : UPoly d) :
    ∑ κ : (∀ i, Fin (K i)), (∏ i, w i (κ i)) * (L ((∏ i, f i (κ i)) * F)).re =
      (L ((∏ i, ∑ j, C ((w i j : ℝ) : ℂ) * f i j) * F)).re := by
  rw [Fintype.prod_sum, Finset.sum_mul, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, ← Complex.ofReal_prod, mul_assoc, ← smul_eq_C_mul,
    map_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Linearity of a weighted sum, in the form needed below. -/
lemma sum_lin {ι κ : Type*} [Fintype ι] [Fintype κ] (P X : κ → ℝ) (Y : ι → κ → ℝ) (l : ι → ℝ)
    (A c : ℝ) :
    ∑ x, P x * (A * X x + c * ∑ i, l i * Y i x) =
      A * ∑ x, P x * X x + c * ∑ i, l i * ∑ x, P x * Y i x := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

lemma prod_ite_erase {M : Type*} [CommMonoid M] (i₀ : Fin m) (A B : Fin m → M) :
    ∏ i, (if i = i₀ then B i else A i) = (∏ i ∈ Finset.univ.erase i₀, A i) * B i₀ := by
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀), if_pos rfl]
  congr 1
  exact Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)

lemma sum_norm_sq_cplxVec {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + n))) :
    ∑ x, ‖cplxVec y x‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [norm_sq_euclidean, sum_fin_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.sq_norm, cplxVec, Complex.normSq_add_mul_I]

lemma unit_cplxVec {n : ℕ} {y : EuclideanSpace ℝ (Fin (n + n))} (hy : ‖y‖ = 1) :
    ∑ x, cplxVec y x * star (cplxVec y x) = 1 := by
  have h := sum_norm_sq_cplxVec y
  rw [hy, one_pow] at h
  have e : ∀ x, cplxVec y x * star (cplxVec y x) = ((‖cplxVec y x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e]
  exact_mod_cast h

lemma norm_cplxVec_le {n : ℕ} {y : EuclideanSpace ℝ (Fin (n + n))} (hy : ‖y‖ = 1) (x : Fin n) :
    ‖cplxVec y x‖ ≤ 1 := by
  have h := sum_norm_sq_cplxVec y
  rw [hy, one_pow] at h
  have h1 : ‖cplxVec y x‖ ^ 2 ≤ 1 := h ▸
    Finset.single_le_sum (f := fun x => ‖cplxVec y x‖ ^ 2) (fun x _ => sq_nonneg _)
      (Finset.mem_univ x)
  nlinarith [norm_nonneg (cplxVec y x)]

/-! ### Degrees -/

lemma wdeg_normSqPoly_self (i : Fin m) : wdeg (wtP i) (normSqPoly i : UPoly d) ≤ 2 :=
  wdeg_sum_le _ _ _ _ fun x _ => wdeg_mul_le_of (m := 1) (n := 1) _
    ((wdeg_wtP_uX i i x).trans (by simp)) ((wdeg_wtP_ubarX i i x).trans (by simp))

lemma wdeg_normSqPoly_ne {i j : Fin m} (hij : j ≠ i) :
    wdeg (wtP j) (normSqPoly i : UPoly d) ≤ 0 :=
  wdeg_sum_le _ _ _ _ fun x _ => wdeg_mul_le_of (m := 0) (n := 0) _
    ((wdeg_wtP_uX j i x).trans (by simp [Ne.symm hij]))
    ((wdeg_wtP_ubarX j i x).trans (by simp [Ne.symm hij]))

lemma wdeg_normSq_sub_one_self (i : Fin m) :
    wdeg (wtP i) (normSqPoly i - 1 : UPoly d) ≤ 2 :=
  wdeg_sub_le_of _ (wdeg_normSqPoly_self i) (by simp)

lemma wdeg_normSq_sub_one_ne {i j : Fin m} (hij : j ≠ i) :
    wdeg (wtP j) (normSqPoly i - 1 : UPoly d) ≤ 0 :=
  wdeg_sub_le_of _ (wdeg_normSqPoly_ne hij) (by simp)

lemma wdeg_wtP_pair (j i : Fin m) (x y : Fin (d i)) :
    wdeg (wtP j) (ubarX i x * uX i y : UPoly d) ≤ if i = j then 2 else 0 := by
  have h1 := wdeg_wtP_ubarX j i x
  have h2 := wdeg_wtP_uX j i y
  have h3 := wdeg_mul_le (wtP j) (ubarX i x : UPoly d) (uX i y)
  split_ifs at h1 h2 ⊢ <;> omega

lemma wdeg_formPoly_le (W : MOp₁ d) (j : Fin m) : wdeg (wtP j) (formPoly W) ≤ 2 := by
  unfold formPoly
  refine wdeg_sum_le _ _ _ _ fun p _ => wdeg_sum_le _ _ _ _ fun q _ =>
    (wdeg_C_mul_le _ _ _).trans ((wdeg_prod_le _ _ _).trans ?_)
  calc ∑ i, wdeg (wtP j) (ubarX i (p i) * uX i (q i) : UPoly d)
      ≤ ∑ i : Fin m, if i = j then 2 else 0 :=
        Finset.sum_le_sum fun i _ => wdeg_wtP_pair j i (p i) (q i)
    _ = 2 := by simp

/-- The degrees of the factor `1 + (‖u_i‖² - 1) H_i`. -/
lemma wdeg_factor_le (k : Fin m → ℕ) (H : Fin m → UPoly d)
    (hH : ∀ i, wdeg (wtP i) (H i) + 4 ≤ 2 * k i) (hH' : ∀ i j, j ≠ i → wdeg (wtP j) (H i) = 0)
    (i j : Fin m) :
    wdeg (wtP j) (1 + (normSqPoly i - 1) * H i : UPoly d) ≤ if j = i then 2 * k i - 2 else 0 := by
  refine (wdeg_one_add_mul_le _ _ _).trans ?_
  by_cases hj : j = i
  · subst hj
    have h1 := wdeg_normSq_sub_one_self (d := d) j
    have h2 := hH j
    rw [if_pos rfl]
    omega
  · have h1 := wdeg_normSq_sub_one_ne (d := d) hj
    have h2 := hH' i j hj
    rw [if_neg hj]
    omega

lemma wdeg_prod_factor_le (k : Fin m → ℕ) (H : Fin m → UPoly d)
    (hH : ∀ i, wdeg (wtP i) (H i) + 4 ≤ 2 * k i) (hH' : ∀ i j, j ≠ i → wdeg (wtP j) (H i) = 0)
    (s : Finset (Fin m)) (j : Fin m) :
    wdeg (wtP j) (∏ i ∈ s, (1 + (normSqPoly i - 1) * H i) : UPoly d) ≤
      if j ∈ s then 2 * k j - 2 else 0 := by
  classical
  refine (wdeg_prod_le _ _ _).trans ?_
  by_cases hj : j ∈ s
  · rw [Finset.sum_eq_single j (fun i _ hij => by
      have h := wdeg_factor_le k H hH hH' i j
      rw [if_neg (Ne.symm hij)] at h
      omega) (fun h => absurd hj h), if_pos hj]
    have h := wdeg_factor_le k H hH hH' j j
    rwa [if_pos rfl] at h
  · rw [Finset.sum_eq_zero (fun i hi => by
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      have h := wdeg_factor_le k H hH hH' i j
      rw [if_neg hji] at h
      omega), if_neg hj]

section reduction

variable {k : Fin m → ℕ} {L : UPoly d →ₗ[ℂ] ℂ}

/-- **Reduction.** If `A_i = 1 + (‖u_i‖² - 1) H_i` with `deg_i H_i ≤ 2k_i - 4` and `H_i` free of
the other parties, then `L((∏_{i ∈ s} A_i) F) = L(F)` for `F` of degree at most `2` in every
party. -/
lemma reduce_prod (hL : MMomentProps k L) (H : Fin m → UPoly d)
    (hH : ∀ i, wdeg (wtP i) (H i) + 4 ≤ 2 * k i) (hH' : ∀ i j, j ≠ i → wdeg (wtP j) (H i) = 0)
    (F : UPoly d) (hF : ∀ j, wdeg (wtP j) F ≤ 2) (s : Finset (Fin m)) :
    L ((∏ i ∈ s, (1 + (normSqPoly i - 1) * H i)) * F) = L F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    rw [Finset.prod_insert hi₀]
    set P : UPoly d := ∏ i ∈ s, (1 + (normSqPoly i - 1) * H i) with hP
    have hPd : ∀ j, wdeg (wtP j) P ≤ if j ∈ s then 2 * k j - 2 else 0 :=
      fun j => wdeg_prod_factor_le k H hH hH' s j
    have e : (1 + (normSqPoly i₀ - 1) * H i₀) * P * F =
        P * F + (normSqPoly i₀ - 1) * (H i₀ * (P * F)) := by ring
    rw [e, map_add, ih]
    have hz : L ((normSqPoly i₀ - 1) * (H i₀ * (P * F))) = 0 := by
      refine hL.norm i₀ _ ?_ ?_
      · rw [partyDegree_eq_wdeg]
        have h1 : wdeg (wtP i₀) (H i₀ * (P * F)) ≤ wdeg (wtP i₀) (H i₀) + wdeg (wtP i₀) (P * F) :=
          wdeg_mul_le _ _ _
        have h2 : wdeg (wtP i₀) (P * F) ≤ wdeg (wtP i₀) P + wdeg (wtP i₀) F := wdeg_mul_le _ _ _
        have h3 := hPd i₀
        rw [if_neg hi₀] at h3
        have h4 := hH i₀
        have h5 := hF i₀
        omega
      · intro j hj
        rw [partyDegree_eq_wdeg]
        have h1 : wdeg (wtP j) (H i₀ * (P * F)) ≤ wdeg (wtP j) (H i₀) + wdeg (wtP j) (P * F) :=
          wdeg_mul_le _ _ _
        have h2 : wdeg (wtP j) (P * F) ≤ wdeg (wtP j) P + wdeg (wtP j) F := wdeg_mul_le _ _ _
        have h3 : wdeg (wtP j) P ≤ 2 * k j - 2 := by
          have h := hPd j
          split_ifs at h <;> omega
        have h4 := hH' i₀ j hj
        have h5 := hF j
        have h6 := hH j
        omega
    rw [hz, add_zero]

/-- The fourth-moment version: `L((∏_{i ≠ i₀} A_i)(β + (‖u_{i₀}‖² - 1) H')) = β`. -/
lemma reduce_prod_fourth (hL : MMomentProps k L) (hL1 : L 1 = 1) (H : Fin m → UPoly d)
    (hH : ∀ i, wdeg (wtP i) (H i) + 4 ≤ 2 * k i) (hH' : ∀ i j, j ≠ i → wdeg (wtP j) (H i) = 0)
    (i₀ : Fin m) (β : ℝ) (H4 : UPoly d) (h4 : wdeg (wtP i₀) H4 + 2 ≤ 2 * k i₀)
    (h4' : ∀ j, j ≠ i₀ → wdeg (wtP j) H4 = 0) :
    L ((∏ i ∈ Finset.univ.erase i₀, (1 + (normSqPoly i - 1) * H i)) *
      (C (β : ℂ) + (normSqPoly i₀ - 1) * H4)) = β := by
  classical
  have hone : L ((∏ i ∈ Finset.univ.erase i₀, (1 + (normSqPoly i - 1) * H i)) * 1) = 1 := by
    rw [reduce_prod hL H hH hH' 1 (fun j => by simp), hL1]
  set P : UPoly d := ∏ i ∈ Finset.univ.erase i₀, (1 + (normSqPoly i - 1) * H i) with hP
  have hPd : ∀ j, wdeg (wtP j) P ≤ if j ∈ Finset.univ.erase i₀ then 2 * k j - 2 else 0 :=
    fun j => wdeg_prod_factor_le k H hH hH' _ j
  have e : P * (C (β : ℂ) + (normSqPoly i₀ - 1) * H4) =
      C (β : ℂ) * (P * 1) + (normSqPoly i₀ - 1) * (P * H4) := by ring
  have hz : L ((normSqPoly i₀ - 1) * (P * H4)) = 0 := by
    refine hL.norm i₀ _ ?_ ?_
    · rw [partyDegree_eq_wdeg]
      have h1 : wdeg (wtP i₀) (P * H4) ≤ wdeg (wtP i₀) P + wdeg (wtP i₀) H4 := wdeg_mul_le _ _ _
      have h2 := hPd i₀
      rw [if_neg (by simp)] at h2
      omega
    · intro j hj
      rw [partyDegree_eq_wdeg]
      have h1 : wdeg (wtP j) (P * H4) ≤ wdeg (wtP j) P + wdeg (wtP j) H4 := wdeg_mul_le _ _ _
      have h2 := hPd j
      rw [if_pos (by simp [hj])] at h2
      have h3 := h4' j hj
      have h5 := hH j
      omega
  rw [e, map_add, hz, add_zero, ← smul_eq_C_mul, map_smul, hone, smul_eq_mul, mul_one]

end reduction

/-! ### The kernels of one party in `UPoly d` -/

/-- The kernel `g(⟨u_i, c⟩ + ⟨c, u_i⟩)` of party `i` (the kernel `kerS` of `PPTBose.UpperKernel`
for the vector `u_i`). -/
def kerP (i : Fin m) (g : Polynomial ℝ) (c : Fin (d i) → ℂ) : UPoly d :=
  psiP i (kerS (polU (dA := d i) (dB := 0)) polUbar g c)

/-- A polynomial in the real coordinates of `u_i`, as an element of `UPoly d`. -/
def embP (i : Fin m) (h : MvPolynomial (Fin (d i + d i)) ℝ) : UPoly d :=
  psiP i (embS (polU (dA := d i) (dB := 0)) polUbar h)

lemma conjPoly_kerP (i : Fin m) (g : Polynomial ℝ) (c : Fin (d i) → ℂ) :
    conjPoly (kerP (d := d) i g c) = kerP i g c := by
  rw [kerP, conjPoly_psiP, conjB_kerS (conjB_polU (dB := 0)) (conjB_polUbar (dB := 0))]

lemma wdeg_kerP_self (i : Fin m) (g : Polynomial ℝ) (c : Fin (d i) → ℂ) :
    wdeg (wtP i) (kerP (d := d) i g c) ≤ g.natDegree := by
  rw [← partyDegree_eq_wdeg]
  refine (partyDegree_psiP_self i _).trans ?_
  have := wdeg_kerS (wdegA_polU (dA := d i) (dB := 0)) (wdegA_polUbar (dA := d i) (dB := 0)) g c
  simpa using this

lemma wdeg_kerP_ne {i j : Fin m} (hij : j ≠ i) (g : Polynomial ℝ) (c : Fin (d i) → ℂ) :
    wdeg (wtP j) (kerP (d := d) i g c) = 0 := by
  rw [← partyDegree_eq_wdeg]
  exact partyDegree_psiP_ne hij _

lemma wdeg_embP_self (i : Fin m) (h : MvPolynomial (Fin (d i + d i)) ℝ) :
    wdeg (wtP i) (embP (d := d) i h) ≤ h.totalDegree := by
  rw [← partyDegree_eq_wdeg]
  refine (partyDegree_psiP_self i _).trans ?_
  have := wdeg_embS (wdegA_polU (dA := d i) (dB := 0)) (wdegA_polUbar (dA := d i) (dB := 0)) h
  simpa using this

lemma wdeg_embP_ne {i j : Fin m} (hij : j ≠ i) (h : MvPolynomial (Fin (d i + d i)) ℝ) :
    wdeg (wtP j) (embP (d := d) i h) = 0 := by
  rw [← partyDegree_eq_wdeg]
  exact partyDegree_psiP_ne hij _

lemma wdeg_prod_kerP_le (g : Fin m → Polynomial ℝ) (c : ∀ i, Fin (d i) → ℂ) (j : Fin m) :
    wdeg (wtP j) (∏ i, kerP (d := d) i (g i) (c i)) ≤ (g j).natDegree := by
  classical
  refine (wdeg_prod_le _ _ _).trans ?_
  rw [Finset.sum_eq_single j (fun i _ hij => wdeg_kerP_ne (Ne.symm hij) _ _)
    (fun h => absurd (Finset.mem_univ j) h)]
  exact wdeg_kerP_self j (g j) (c j)

lemma psiP_nsS (i : Fin m) :
    psiP (d := d) i (nsS (polU (dA := d i) (dB := 0)) polUbar) = normSqPoly i :=
  psiP_normSqA i

/-- The averaged kernel mass of party `i`, as an identity in `UPoly d`. -/
lemma avg_mass_P (i : Fin m) (g : Polynomial ℝ) (h₀ : MvPolynomial (Fin (d i + d i)) ℝ)
    (hmass : ∀ z : EuclideanSpace ℝ (Fin (d i + d i)),
      kernelMass (d i + d i) g z - 1 = (‖z‖ ^ 2 - 1) * MvPolynomial.eval (fun j => z j) h₀)
    {K : ℕ} (w : Fin K → ℝ) (y : Fin K → EuclideanSpace ℝ (Fin (d i + d i)))
    (hcub : ∀ P : MvPolynomial (Fin (d i + d i)) ℝ, P.totalDegree ≤ 2 * g.natDegree + 4 →
      ∫ c, MvPolynomial.eval (coords (c : EuclideanSpace ℝ (Fin (d i + d i)))) P
          ∂sphereProb (d i + d i) = ∑ k, w k * MvPolynomial.eval (coords (y k)) P) :
    ∑ k, C ((w k : ℂ)) * kerP (d := d) i g (cplxVec (y k)) ^ 2 =
      1 + (normSqPoly i - 1) * embP i h₀ := by
  have h := avg_kernel_mass (U := polU (dA := d i) (dB := 0)) (Ub := polUbar)
    (fun u v => ⟨u, evalB_polU u v, evalB_polUbar u v⟩) g h₀ hmass w y hcub
  have h' := congrArg (psiP (d := d) i) h
  simp only [map_sum, map_mul, map_pow, psiP_C, map_add, map_one, map_sub, psiP_nsS] at h'
  exact h'

/-- The averaged fourth moment of party `i`, as an identity in `UPoly d`. -/
lemma avg_fourth_P (i : Fin m) (g : Polynomial ℝ) (β : ℝ) (h₄ : MvPolynomial (Fin (d i + d i)) ℝ)
    (hfourth : ∀ z : EuclideanSpace ℝ (Fin (d i + d i)),
      kernelFourthMoment (d i + d i) g z - β =
        (‖z‖ ^ 2 - 1) * MvPolynomial.eval (fun j => z j) h₄)
    {K : ℕ} (w : Fin K → ℝ) (y : Fin K → EuclideanSpace ℝ (Fin (d i + d i)))
    (hcub : ∀ P : MvPolynomial (Fin (d i + d i)) ℝ, P.totalDegree ≤ 2 * g.natDegree + 4 →
      ∫ c, MvPolynomial.eval (coords (c : EuclideanSpace ℝ (Fin (d i + d i)))) P
          ∂sphereProb (d i + d i) = ∑ k, w k * MvPolynomial.eval (coords (y k)) P) :
    ∑ k, C ((w k : ℂ)) * (kerP (d := d) i g (cplxVec (y k)) ^ 2 * ndM i (cplxVec (y k)) ^ 2) =
      C (β : ℂ) + (normSqPoly i - 1) * embP i h₄ := by
  have h := avg_kernel_fourth (U := polU (dA := d i) (dB := 0)) (Ub := polUbar)
    (fun u v => ⟨u, evalB_polU u v, evalB_polUbar u v⟩) g β h₄ hfourth w y hcub
  have h' := congrArg (psiP (d := d) i) h
  simp only [map_sum, map_mul, map_pow, psiP_C, map_add, map_one, map_sub, psiP_nsS,
    psiP_ndS] at h'
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h'
  exact (mul_assoc _ _ _).symm

/-! ### The final arithmetic -/

lemma key_beta {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) {β Ck : ℝ}
    (hβ : β ≤ Ck * (((k - m : ℕ) : ℝ) + 1) ^ (-4 : ℤ)) :
    (k : ℝ) ^ 4 * β ≤ (m : ℝ) ^ 4 * max Ck 0 := by
  have hk' : (m : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcast : (((k - m : ℕ) : ℝ) + 1) = (k : ℝ) - m + 1 := by rw [Nat.cast_sub hk]
  rw [hcast, _root_.zpow_neg, zpow_ofNat] at hβ
  set s : ℝ := (k : ℝ) - m + 1 with hs
  have hspos : 0 < s := by linarith
  have hks : (k : ℝ) ≤ m * s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hk')]
  have h1 : β ≤ max Ck 0 * (s ^ 4)⁻¹ :=
    le_trans hβ (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (by positivity)))
  have h2 : (k : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 * s ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hks 4
  calc (k : ℝ) ^ 4 * β ≤ (k : ℝ) ^ 4 * (max Ck 0 * (s ^ 4)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = max Ck 0 * ((k : ℝ) ^ 4 * (s ^ 4)⁻¹) := by ring
    _ ≤ max Ck 0 * (m : ℝ) ^ 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        exact h2
    _ = (m : ℝ) ^ 4 * max Ck 0 := by ring

lemma final_arith_multi {a b t κ E S : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 0 ≤ κ)
    (hE : b ^ 4 * E ≤ S) (hkey : 0 ≤ (a / b) ^ 2 * t + κ * E) :
    -(κ * S / (a ^ 2 * b ^ 2)) ≤ t := by
  have h1 : 0 ≤ a ^ 2 * b ^ 2 * t + κ * (b ^ 4 * E) := by
    have h := mul_nonneg (by positivity : (0 : ℝ) ≤ b ^ 4) hkey
    have e : b ^ 4 * ((a / b) ^ 2 * t + κ * E) = a ^ 2 * b ^ 2 * t + κ * (b ^ 4 * E) := by
      field_simp
    rwa [e] at h
  have h2 : κ * (b ^ 4 * E) ≤ κ * S := mul_le_mul_of_nonneg_left hE hκ
  rw [← neg_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma prod_sel {M : Type*} [CommMonoid M] (i₀ : Fin m) (A N : Fin m → M) :
    ∏ i, (if i = i₀ then A i * N i else A i) = (∏ i, A i) * N i₀ := by
  rw [prod_ite_erase i₀ A (fun i => A i * N i),
    ← Finset.prod_erase_mul Finset.univ A (Finset.mem_univ i₀), mul_assoc]

/-! ### The main estimate for `m` parties -/

/-- **The main estimate of Appendix A for `m` parties.** Assume Lemma 10 (`KernelsStatement`) and
Lemma 11 (`ZhaoGan_Lemma10_6`). For `m ≥ 2` parties of local dimensions `d_i ≥ 1` there is a
constant `C` such that, whenever `m ≤ k_1 ≤ k_2 ≤ ⋯ ≤ k_m` and `L` is a linear functional with
`L(1) = 1`, `L(⟨u_1 ⊗ ⋯ ⊗ u_m| M |u_1 ⊗ ⋯ ⊗ u_m⟩) = Tr(Mρ)` and the properties (ii) and (iii)
of Lemma 9, every `W` with `-1 ≤ W ≤ 1` that is nonnegative on product vectors satisfies
`Re Tr(Wρ) ≥ -C/(k_1² k_2²)`. -/
theorem upper_core_multi (hZG : ZhaoGan_Lemma10_6) (hK : KernelsStatement) (hm : 2 ≤ m)
    (hd : ∀ i, 1 ≤ d i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin m → ℕ, Monotone k → (∀ i, m ≤ k i) →
      ∀ (ρ : MOp₁ d) (L : UPoly d →ₗ[ℂ] ℂ),
        L 1 = 1 → (∀ M : MOp₁ d, L (formPoly M) = (M * ρ).trace) → MMomentProps k L →
        ∀ W : MOp₁ d, (1 - W).PosSemidef → (1 + W).PosSemidef →
          (∀ u : ∀ i, Fin (d i) → ℂ, 0 ≤ (star (mtprod u) ⬝ᵥ (W *ᵥ mtprod u)).re) →
            -(C / ((k ⟨0, by omega⟩ : ℝ) ^ 2 * (k ⟨1, hm⟩ : ℝ) ^ 2)) ≤ ((W * ρ).trace).re := by
  classical
  have hK' := fun i : Fin m => hK (d i + d i) (by have := hd i; omega)
  choose Cc hCc using hK'
  have hκ := upperConstM_nonneg (d := d)
  refine ⟨upperConstM d * ((m : ℝ) ^ 4 * ∑ i, max (Cc i) 0),
    mul_nonneg hκ (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => le_max_right _ _)),
    ?_⟩
  intro k hk hkm ρ L hL1 hLM hL W h1 h2 hbp
  -- the kernels of Lemma 10, of degree `l_i = k_i - m`
  have hdat := fun i : Fin m => hCc i (k i - m)
  choose g β h₀ h₄ hg _ _ hβ hd0 _ hd4 hmass hfourth using hdat
  -- the cubature formulas
  have hcub := fun i : Fin m => exists_cubature (d i + d i) (by have := hd i; omega)
    (2 * (g i).natDegree + 4)
  choose K w y hw _ hy hcub using hcub
  set i0 : Fin m := ⟨0, by omega⟩ with hi0
  set i1 : Fin m := ⟨1, hm⟩ with hi1
  have hab : k i0 ≤ k i1 := hk (Fin.le_iff_val_le_val.mpr (Nat.zero_le 1))
  have hapos : (0 : ℝ) < (k i0 : ℝ) := by
    have := hkm i0
    exact_mod_cast (show 0 < k i0 by omega)
  have hbpos : (0 : ℝ) < (k i1 : ℝ) := by
    have := hkm i1
    exact_mod_cast (show 0 < k i1 by omega)
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin m → ℝ,
      ∀ i, lam i = if i = i0 then (k i0 : ℝ) / (k i1 : ℝ) else 1 :=
    ⟨fun i => if i = i0 then (k i0 : ℝ) / (k i1 : ℝ) else 1, fun _ => rfl⟩
  obtain ⟨kp, hkp⟩ : ∃ kp : ∀ i, Fin (K i) → UPoly d,
      ∀ i j, kp i j = kerP i (g i) (cplxVec (y i j)) :=
    ⟨fun i j => kerP i (g i) (cplxVec (y i j)), fun _ _ => rfl⟩
  obtain ⟨fsel, hfsel⟩ : ∃ fsel : Fin m → ∀ i, Fin (K i) → UPoly d,
      ∀ i₀ i j, fsel i₀ i j =
        if i = i₀ then kp i j ^ 2 * ndM i (cplxVec (y i j)) ^ 2 else kp i j ^ 2 :=
    ⟨fun i₀ i j => if i = i₀ then kp i j ^ 2 * ndM i (cplxVec (y i j)) ^ 2 else kp i j ^ 2,
      fun _ _ _ => rfl⟩
  -- degrees of the averaged kernels
  have hH0 : ∀ i, wdeg (wtP i) (embP (d := d) i (h₀ i)) + 4 ≤ 2 * k i := fun i => by
    have h1 := wdeg_embP_self (d := d) i (h₀ i)
    have h2 := hd0 i
    have h3 := hkm i
    omega
  have hH0' : ∀ i j, j ≠ i → wdeg (wtP j) (embP (d := d) i (h₀ i)) = 0 :=
    fun i j hj => wdeg_embP_ne hj _
  have hH4 : ∀ i, wdeg (wtP i) (embP (d := d) i (h₄ i)) + 2 ≤ 2 * k i := fun i => by
    have h1 := wdeg_embP_self (d := d) i (h₄ i)
    have h2 := hd4 i
    have h3 := hkm i
    omega
  have hH4' : ∀ i j, j ≠ i → wdeg (wtP j) (embP (d := d) i (h₄ i)) = 0 :=
    fun i j hj => wdeg_embP_ne hj _
  -- the local estimate at every tuple of centres
  have hloc : ∀ κ : (∀ i, Fin (K i)),
      0 ≤ (∏ i, lam i ^ 2) * (L ((∏ i, kp i (κ i) ^ 2) * formPoly W)).re +
        upperConstM d * ∑ i₀, lam i₀ ^ 4 * (L ((∏ i, fsel i₀ i (κ i)) * 1)).re := by
    intro κ
    have hkr : conjPoly (∏ i, kp i (κ i)) = ∏ i, kp i (κ i) := by
      rw [conjPoly_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [hkp, conjPoly_kerP]
    have hdeg : ∀ j, wdeg (wtP j) (∏ i, kp i (κ i)) ≤ k j - m := fun j => by
      have e : ∏ i, kp i (κ i) = ∏ i, kerP (d := d) i (g i) (cplxVec (y i (κ i))) :=
        Finset.prod_congr rfl fun i _ => hkp i (κ i)
      rw [e]
      exact (wdeg_prod_kerP_le g (fun i => cplxVec (y i (κ i))) j).trans (hg j)
    have hD : LocData.Good (⟨L, ∏ i, kp i (κ i), lam, fun i => cplxVec (y i (κ i))⟩ :
        LocData m d) := by
      refine ⟨fun Q hQ => ?_, fun p g' hg' => ?_, fun p => ?_,
        fun p => unit_cplxVec (hy p (κ p))⟩
      · show 0 ≤ (L ((∏ i, kp i (κ i)) * (∏ i, kp i (κ i)) * (conjPoly Q * Q))).re
        have e : (∏ i, kp i (κ i)) * (∏ i, kp i (κ i)) * (conjPoly Q * Q) =
            conjPoly ((∏ i, kp i (κ i)) * Q) * ((∏ i, kp i (κ i)) * Q) := by
          rw [conjPoly_mul, hkr]; ring
        rw [e]
        refine (Complex.nonneg_iff.mp (hL.pos _ fun j => ?_)).1
        rw [partyDegree_eq_wdeg]
        have h1 : wdeg (wtP j) ((∏ i, kp i (κ i)) * Q) ≤
            wdeg (wtP j) (∏ i, kp i (κ i)) + wdeg (wtP j) Q := wdeg_mul_le _ _ _
        have h2 := hdeg j
        have h3 : wdeg (wtP j) Q ≤ m := by rw [← partyDegree_eq_wdeg]; exact hQ j
        have h4 := hkm j
        omega
      · show L ((∏ i, kp i (κ i)) * (∏ i, kp i (κ i)) * ((normSqPoly p - 1) * g')) = 0
        rw [show (∏ i, kp i (κ i)) * (∏ i, kp i (κ i)) * ((normSqPoly p - 1) * g') =
          (normSqPoly p - 1) * ((∏ i, kp i (κ i)) * (∏ i, kp i (κ i)) * g') by ring]
        have hb3 : ∀ j, wdeg (wtP j) ((∏ i, kp i (κ i)) * (∏ i, kp i (κ i)) * g') ≤
            2 * (k j - m) + (2 * m - 2) := fun j => by
          have h1 : wdeg (wtP j) ((∏ i, kp i (κ i)) * (∏ i, kp i (κ i)) * g') ≤
              wdeg (wtP j) ((∏ i, kp i (κ i)) * (∏ i, kp i (κ i))) + wdeg (wtP j) g' :=
            wdeg_mul_le _ _ _
          have h2 : wdeg (wtP j) ((∏ i, kp i (κ i)) * (∏ i, kp i (κ i))) ≤
              wdeg (wtP j) (∏ i, kp i (κ i)) + wdeg (wtP j) (∏ i, kp i (κ i)) :=
            wdeg_mul_le _ _ _
          have h3 := hdeg j
          have h4 : wdeg (wtP j) g' ≤ 2 * m - 2 := by rw [← partyDegree_eq_wdeg]; exact hg' j
          omega
        refine hL.norm p _ ?_ fun j _ => ?_
        · rw [partyDegree_eq_wdeg]
          have := hb3 p
          have := hkm p
          omega
        · rw [partyDegree_eq_wdeg]
          have := hb3 j
          have := hkm j
          omega
      · show 0 ≤ lam p ∧ lam p ≤ 1
        rw [hlam]
        split_ifs
        · exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            (div_le_one hbpos).mpr (by exact_mod_cast hab)⟩
        · exact ⟨zero_le_one, le_rfl⟩
    have h := LocData.local_bound_multi hZG hm hD h1 h2 hbp
      (fun i x => norm_cplxVec_le (hy i (κ i)) x)
    change 0 ≤ (∏ i, lam i ^ 2) * (L ((∏ i, kp i (κ i)) * (∏ i, kp i (κ i)) * formPoly W)).re +
      upperConstM d * ∑ i₀, lam i₀ ^ 4 * (L ((∏ i, kp i (κ i)) * (∏ i, kp i (κ i)) *
        ndM i₀ (cplxVec (y i₀ (κ i₀))) ^ 2)).re at h
    have e1 : (∏ i, kp i (κ i)) * (∏ i, kp i (κ i)) = ∏ i, kp i (κ i) ^ 2 := by
      rw [← Finset.prod_mul_distrib]; simp only [sq]
    rw [e1] at h
    refine h.trans_eq ?_
    congr 2
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    have e3 : ∏ i, fsel i₀ i (κ i) =
        (∏ i, kp i (κ i) ^ 2) * ndM i₀ (cplxVec (y i₀ (κ i₀))) ^ 2 := by
      rw [Finset.prod_congr rfl fun i _ => hfsel i₀ i (κ i)]
      exact prod_sel i₀ (fun i => kp i (κ i) ^ 2) (fun i => ndM i (cplxVec (y i (κ i))) ^ 2)
    rw [e3, mul_one]
  -- the average of the kernels of mass
  have r1 : L ((∏ i, (1 + (normSqPoly i - 1) * embP i (h₀ i))) * formPoly W) = L (formPoly W) :=
    reduce_prod hL (fun i => embP i (h₀ i)) hH0 hH0' (formPoly W) (wdeg_formPoly_le W)
      Finset.univ
  have hA : ∀ i, ∑ j, C ((w i j : ℝ) : ℂ) * kp i j ^ 2 =
      1 + (normSqPoly i - 1) * embP i (h₀ i) := by
    intro i
    simp only [hkp]
    exact avg_mass_P i (g i) (h₀ i) (hmass i) (w i) (y i) (hcub i)
  have s1 : ∑ κ : (∀ i, Fin (K i)), (∏ i, w i (κ i)) *
      (L ((∏ i, kp i (κ i) ^ 2) * formPoly W)).re = ((W * ρ).trace).re := by
    rw [show ∑ κ : (∀ i, Fin (K i)), (∏ i, w i (κ i)) *
        (L ((∏ i, kp i (κ i) ^ 2) * formPoly W)).re =
        (L ((∏ i, ∑ j, C ((w i j : ℝ) : ℂ) * kp i j ^ 2) * formPoly W)).re from
      sum_pi_weight L w (fun i j => kp i j ^ 2) (formPoly W)]
    rw [Finset.prod_congr rfl fun i _ => hA i, r1, hLM W]
  -- the averages of the fourth moments
  have s2 : ∀ i₀, ∑ κ : (∀ i, Fin (K i)), (∏ i, w i (κ i)) *
      (L ((∏ i, fsel i₀ i (κ i)) * 1)).re = β i₀ := by
    intro i₀
    rw [sum_pi_weight L w (fsel i₀) 1]
    have e : ∀ i, ∑ j, C ((w i j : ℝ) : ℂ) * fsel i₀ i j =
        if i = i₀ then C ((β i : ℝ) : ℂ) + (normSqPoly i - 1) * embP i (h₄ i)
        else 1 + (normSqPoly i - 1) * embP i (h₀ i) := by
      intro i
      by_cases h : i = i₀
      · rw [if_pos h]
        simp only [hfsel, if_pos h, hkp]
        exact avg_fourth_P i (g i) (β i) (h₄ i) (hfourth i) (w i) (y i) (hcub i)
      · rw [if_neg h]
        simp only [hfsel, if_neg h, hkp]
        exact avg_mass_P i (g i) (h₀ i) (hmass i) (w i) (y i) (hcub i)
    rw [Finset.prod_congr rfl fun i _ => e i, prod_ite_erase, mul_one,
      reduce_prod_fourth hL hL1 (fun i => embP i (h₀ i)) hH0 hH0' i₀ (β i₀) (embP i₀ (h₄ i₀))
        (hH4 i₀) (hH4' i₀ )]
    simp
  -- the weighted sum of the local estimates
  have hsum : 0 ≤ ∑ κ : (∀ i, Fin (K i)), (∏ i, w i (κ i)) *
      ((∏ i, lam i ^ 2) * (L ((∏ i, kp i (κ i) ^ 2) * formPoly W)).re +
        upperConstM d * ∑ i₀, lam i₀ ^ 4 * (L ((∏ i, fsel i₀ i (κ i)) * 1)).re) :=
    Finset.sum_nonneg fun κ _ => mul_nonneg (Finset.prod_nonneg fun i _ => hw i (κ i)) (hloc κ)
  rw [sum_lin, s1] at hsum
  simp only [s2] at hsum
  have hlam2 : ∏ i, lam i ^ 2 = ((k i0 : ℝ) / (k i1 : ℝ)) ^ 2 := by
    have h1 : ∏ i ∈ Finset.univ.erase i0, lam i ^ 2 = 1 :=
      Finset.prod_eq_one fun i hi => by rw [hlam, if_neg (Finset.ne_of_mem_erase hi), one_pow]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i0), h1, one_mul, hlam, if_pos rfl]
  have hlam4 : ∑ i, lam i ^ 4 * β i =
      ((k i0 : ℝ) / (k i1 : ℝ)) ^ 4 * β i0 + ∑ i ∈ Finset.univ.erase i0, β i := by
    have h1 : ∑ i ∈ Finset.univ.erase i0, lam i ^ 4 * β i = ∑ i ∈ Finset.univ.erase i0, β i :=
      Finset.sum_congr rfl fun i hi => by
        rw [hlam, if_neg (Finset.ne_of_mem_erase hi), one_pow, one_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), h1, hlam, if_pos rfl]
  rw [hlam2, hlam4] at hsum
  -- the final arithmetic
  have hE : (k i1 : ℝ) ^ 4 * (((k i0 : ℝ) / (k i1 : ℝ)) ^ 4 * β i0 +
      ∑ i ∈ Finset.univ.erase i0, β i) ≤ (m : ℝ) ^ 4 * ∑ i, max (Cc i) 0 := by
    rw [← Finset.add_sum_erase _ (fun i => max (Cc i) 0) (Finset.mem_univ i0), mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    have e0 : (k i1 : ℝ) ^ 4 * (((k i0 : ℝ) / (k i1 : ℝ)) ^ 4 * β i0) = (k i0 : ℝ) ^ 4 * β i0 := by
      field_simp
    rw [e0]
    refine add_le_add (key_beta (by omega) (hkm i0) (hβ i0)) (Finset.sum_le_sum fun i hi => ?_)
    have hi' := Finset.ne_of_mem_erase hi
    have hle : k i1 ≤ k i := hk (Fin.le_iff_val_le_val.mpr (by
      have : i.val ≠ 0 := fun h => hi' (Fin.ext h)
      show 1 ≤ i.val
      omega))
    have hki := key_beta (by omega) (hkm i) (hβ i)
    have hbk : (k i1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hle
    have hb0 : (0 : ℝ) ≤ (k i1 : ℝ) := Nat.cast_nonneg _
    have hC : 0 ≤ (m : ℝ) ^ 4 * max (Cc i) 0 := mul_nonneg (by positivity) (le_max_right _ _)
    rcases le_or_gt 0 (β i) with hpos | hneg
    · have h4 : (k i1 : ℝ) ^ 4 ≤ (k i : ℝ) ^ 4 := pow_le_pow_left₀ hb0 hbk 4
      nlinarith
    · nlinarith [pow_nonneg hb0 4]
  exact final_arith_multi hapos hbpos hκ hE hsum

end PPTBose
