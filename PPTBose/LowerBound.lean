import PPTBose.AppendixLower
import PPTBose.Exchange
import PPTBose.LocalEmbedding
import PPTBose.LowerWitnesses

/-!
# Proof of Theorem 1(ii) from Lemmas 13, 14 and 16 (Appendix B 4)

`lower_witness_core`: let `W` be a block-positive operator on `ℂ^{n₁+1} ⊗ ℂ^{n₂+1}` with
`-1 ≤ W ≤ 1` whose affine restriction `f(ξ,ζ) = p_W((1,ξ),(1,ζ))` has positive uniform distance
`d₀` on `K` from the cone `𝒞` of sums of squares of biaffine polynomials. Then there is `c > 0`
such that for all `a, b ≥ 1` some state in `D^all_{a,b}` has `-Tr(Vρ) ≥ c/(a²b²)` for a
block-positive `V` with `-1 ≤ V ≤ 1`, namely the filtered witness
`V = (F_r ⊗ F_s) W (F_r ⊗ F_s)` with `r = η/a`, `s = η/b`.

The proof follows Appendix B 4 of the paper, arranged as a proof by contradiction so that no
minimiser is needed. If `Tr(Vρ) > -κ r²s²` on `D^all_{a,b}`, Lemma 13 with `μ = -κ r²s²` and
`δ = κ r²s²` gives a certificate `Q` with `‖Q(u,v)‖² = p_W(F_r u, F_s v) + 2κ r²s²`. It
satisfies the hypothesis of Lemma 16, which gives a biaffine `Π` with `‖Φ - Π‖ ≤ C η` for
`Φ = Q(u_ξ, v_ζ)/(rs)`, and `‖Φ‖² = p_W((c_ξ, ξ), (c_ζ, ζ)) + 2κ` with
`c_ξ = √(1 - r²‖ξ‖²)`. Hence `|f - ‖Π‖²| ≤ (12 + 2(|C|+1)²) η + 2κ` on `K`, which contradicts
`d₀` for `κ = min(1, d₀/8)` and `η = min(1/2, d₀/(4(12 + 2(|C|+1)²)))`.

`main_lower_core` applies this to the normalised Choi witness (`3 × 3`) and Ha–Kye witness
(`4 × 2`), given the two positive-distance claims of Lemma 14, and extends the bound to all
`d_A, d_B ≥ 2` with `d_A d_B > 6` by local embeddings and the exchange of the parties.
-/

open scoped ComplexOrder
open Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace PPTBose

/-! ### Quadratic forms of Hermitian contractions -/

section contraction

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The squared Euclidean norm of a vector. -/
def nsq (x : m → ℂ) : ℝ := ∑ p, Complex.normSq (x p)

/-- The quadratic form `Re ⟨x| M |x⟩`. -/
def qf (M : Matrix m m ℂ) (x : m → ℂ) : ℝ := (star x ⬝ᵥ (M *ᵥ x)).re

lemma nsq_nonneg (x : m → ℂ) : 0 ≤ nsq x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma qf_one (x : m → ℂ) : qf 1 x = nsq x := by
  unfold qf nsq
  rw [one_mulVec, star_dot_self, Complex.ofReal_re]

lemma nsq_add_le (x y : m → ℂ) : nsq (x + y) ≤ 2 * nsq x + 2 * nsq y := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h := Complex.normSq_nonneg (x p - y p)
  rw [Complex.normSq_sub] at h
  rw [Pi.add_apply, Complex.normSq_add]
  linarith

lemma nsq_tprod {α β : Type*} [Fintype α] [Fintype β] (u : α → ℂ) (v : β → ℂ) :
    nsq (tprod u v) = nsq u * nsq v := by
  unfold nsq
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [tprod_apply, Complex.normSq_mul]

/-- The form of a Hermitian operator on `x + βy` for real `β`. -/
lemma qf_add_smul {M : Matrix m m ℂ} (hM : M.IsHermitian) (x y : m → ℂ) (β : ℝ) :
    qf M (x + (β : ℂ) • y) =
      qf M x + β ^ 2 * qf M y + 2 * β * (star x ⬝ᵥ (M *ᵥ y)).re := by
  have hsym : star y ⬝ᵥ (M *ᵥ x) = star (star x ⬝ᵥ (M *ᵥ y)) := by
    rw [← star_dotProduct, star_mulVec, hM.eq, ← dotProduct_mulVec]
  unfold qf
  simp only [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym, Complex.star_def, Complex.conj_ofReal,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    zero_mul, sub_zero]
  ring

/-- `|⟨x| M |x⟩| ≤ ‖x‖²` for `-1 ≤ M ≤ 1`. -/
lemma abs_qf_le {M : Matrix m m ℂ} (h1 : (1 - M).PosSemidef) (h2 : (1 + M).PosSemidef)
    (x : m → ℂ) : |qf M x| ≤ nsq x := by
  have e1 := (Complex.nonneg_iff.mp (h1.dotProduct_mulVec_nonneg x)).1
  have e2 := (Complex.nonneg_iff.mp (h2.dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, star_dot_self,
    Complex.ofReal_re] at e1
  rw [add_mulVec, one_mulVec, dotProduct_add, Complex.add_re, star_dot_self,
    Complex.ofReal_re] at e2
  unfold qf nsq
  rw [abs_le]
  constructor <;> linarith

/-- A Lipschitz estimate for the form of a Hermitian operator `M` with `-1 ≤ M ≤ 1`:
`|⟨x|M|x⟩ - ⟨y|M|y⟩| ≤ (‖x - y‖²/τ + τ ‖x + y‖²)/2` for every `τ > 0`. -/
lemma abs_qf_sub_le {M : Matrix m m ℂ} (hM : M.IsHermitian) (h1 : (1 - M).PosSemidef)
    (h2 : (1 + M).PosSemidef) (x y : m → ℂ) {τ : ℝ} (hτ : 0 < τ) :
    |qf M x - qf M y| ≤ (nsq (x - y) / τ + τ * nsq (x + y)) / 2 := by
  have hR : (star (x - y) ⬝ᵥ (M *ᵥ (x + y))).re = qf M x - qf M y := by
    have hsym : (star y ⬝ᵥ (M *ᵥ x)).re = (star x ⬝ᵥ (M *ᵥ y)).re := by
      have h : star y ⬝ᵥ (M *ᵥ x) = star (star x ⬝ᵥ (M *ᵥ y)) := by
        rw [← star_dotProduct, star_mulVec, hM.eq, ← dotProduct_mulVec]
      rw [h, Complex.star_def, Complex.conj_re]
    unfold qf
    simp only [star_sub, mulVec_add, sub_dotProduct, dotProduct_add, Complex.sub_re,
      Complex.add_re, hsym]
    ring
  have hA := qf_add_smul hM (x - y) (x + y) τ
  have hB := qf_add_smul hM (x - y) (x + y) (-τ)
  have hA1 := qf_add_smul (isHermitian_one (n := m) (α := ℂ)) (x - y) (x + y) τ
  have hB1 := qf_add_smul (isHermitian_one (n := m) (α := ℂ)) (x - y) (x + y) (-τ)
  have bA := abs_qf_le h1 h2 (x - y + (τ : ℂ) • (x + y))
  have bB := abs_qf_le h1 h2 (x - y + ((-τ : ℝ) : ℂ) • (x + y))
  rw [← qf_one, hA1, hA, hR, qf_one, qf_one] at bA
  rw [← qf_one, hB1, hB, hR, qf_one, qf_one] at bB
  have bA' := abs_le.mp bA
  have bB' := abs_le.mp bB
  have hN : (nsq (x - y) / τ + τ * nsq (x + y)) / 2 =
      (nsq (x - y) + τ ^ 2 * nsq (x + y)) / (2 * τ) := by
    field_simp
  have h2τ : 0 < 2 * τ := by positivity
  rw [hN, abs_le, le_div_iff₀ h2τ, ← neg_div, div_le_iff₀ h2τ]
  constructor <;> nlinarith [bA'.1, bA'.2, bB'.1, bB'.2]

/-- The Lipschitz estimate for the form `p_W` on product vectors. -/
lemma abs_pW_sub_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {W : Matrix (α × β) (α × β) ℂ} (hW : W.IsHermitian) (h1 : (1 - W).PosSemidef)
    (h2 : (1 + W).PosSemidef) (u u' : α → ℂ) (v v' : β → ℂ) {τ : ℝ} (hτ : 0 < τ) :
    |pW W u v - pW W u' v'| ≤
      ((2 * (nsq (u - u') * nsq v) + 2 * (nsq u' * nsq (v - v'))) / τ +
        τ * (2 * (nsq u * nsq v) + 2 * (nsq u' * nsq v'))) / 2 := by
  have h := abs_qf_sub_le hW h1 h2 (tprod u v) (tprod u' v') hτ
  have hsub : tprod u v - tprod u' v' = tprod (u - u') v + tprod u' (v - v') := by
    funext p
    simp only [Pi.sub_apply, Pi.add_apply, tprod_apply]
    ring
  have e1 : nsq (tprod u v - tprod u' v') ≤
      2 * (nsq (u - u') * nsq v) + 2 * (nsq u' * nsq (v - v')) := by
    rw [hsub, ← nsq_tprod, ← nsq_tprod]
    exact nsq_add_le _ _
  have e2 : nsq (tprod u v + tprod u' v') ≤ 2 * (nsq u * nsq v) + 2 * (nsq u' * nsq v') := by
    rw [← nsq_tprod, ← nsq_tprod]
    exact nsq_add_le _ _
  refine h.trans ?_
  gcongr

end contraction

/-! ### The filtered witness -/

section filter

variable {n₁ n₂ : ℕ}

/-- The diagonal entries of the filter `F_r = diag(r, 1, …, 1)`. -/
def fw (r : ℝ) {n : ℕ} (i : Fin (n + 1)) : ℝ := if i = 0 then r else 1

lemma fw_nonneg {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (i : Fin (n + 1)) : 0 ≤ fw r i := by
  unfold fw
  split_ifs
  · exact hr
  · exact zero_le_one

lemma fw_le_one {r : ℝ} (hr : r ≤ 1) {n : ℕ} (i : Fin (n + 1)) : fw r i ≤ 1 := by
  unfold fw
  split_ifs
  · exact hr
  · exact le_rfl

lemma filterVec_apply (r : ℝ) {n : ℕ} (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    filterVec r u i = (fw r i : ℂ) * u i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [filterVec, fw]
  · simp [filterVec, fw, Fin.succ_ne_zero]

/-- The diagonal of `F_r ⊗ F_s`. -/
def filterDiag (r s : ℝ) : Fin (n₁ + 1) × Fin (n₂ + 1) → ℂ :=
  fun p => ((fw r p.1 * fw s p.2 : ℝ) : ℂ)

/-- The filtered operator `V = (F_r ⊗ F_s) W (F_r ⊗ F_s)`. -/
def filterOp (r s : ℝ) (W : Op₁ (n₁ + 1) (n₂ + 1)) : Op₁ (n₁ + 1) (n₂ + 1) :=
  diagonal (filterDiag r s) * W * diagonal (filterDiag r s)

lemma conjTranspose_filterDiag (r s : ℝ) :
    (diagonal (filterDiag (n₁ := n₁) (n₂ := n₂) r s))ᴴ = diagonal (filterDiag r s) := by
  rw [diagonal_conjTranspose]
  congr 1
  funext p
  simp [filterDiag]

lemma filterDiag_mulVec_tprod (r s : ℝ) (u : Fin (n₁ + 1) → ℂ) (v : Fin (n₂ + 1) → ℂ) :
    diagonal (filterDiag r s) *ᵥ tprod u v = tprod (filterVec r u) (filterVec s v) := by
  funext p
  rw [mulVec_diagonal, tprod_apply, tprod_apply, filterVec_apply, filterVec_apply, filterDiag]
  push_cast
  ring

/-- `p_V(u,v) = p_W(F_r u, F_s v)`. -/
lemma pW_filterOp (r s : ℝ) (W : Op₁ (n₁ + 1) (n₂ + 1)) (u : Fin (n₁ + 1) → ℂ)
    (v : Fin (n₂ + 1) → ℂ) :
    pW (filterOp r s W) u v = pW W (filterVec r u) (filterVec s v) := by
  have h := star_dot_conj_mulVec (diagonal (filterDiag (n₁ := n₁) (n₂ := n₂) r s)) W (tprod u v)
  rw [conjTranspose_filterDiag, filterDiag_mulVec_tprod] at h
  unfold pW filterOp
  rw [h]

lemma filterOp_isHermitian (r s : ℝ) {W : Op₁ (n₁ + 1) (n₂ + 1)} (hW : W.IsHermitian) :
    (filterOp r s W).IsHermitian := by
  have h := isHermitian_conjTranspose_mul_mul
    (diagonal (filterDiag (n₁ := n₁) (n₂ := n₂) r s)) hW
  rwa [conjTranspose_filterDiag] at h

lemma one_sub_sq_filterDiag_posSemidef {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    ((1 : Op₁ (n₁ + 1) (n₂ + 1)) -
      diagonal (filterDiag r s) * diagonal (filterDiag r s)).PosSemidef := by
  have e : (1 : Op₁ (n₁ + 1) (n₂ + 1)) - diagonal (filterDiag r s) * diagonal (filterDiag r s) =
      diagonal (fun p => ((1 - (fw r p.1 * fw s p.2) ^ 2 : ℝ) : ℂ)) := by
    ext p q
    by_cases h : p = q
    · subst h
      simp only [sub_apply, one_apply_eq, diagonal_mul_diagonal, diagonal_apply_eq, filterDiag]
      push_cast
      ring
    · simp [sub_apply, one_apply_ne h, diagonal_mul_diagonal, diagonal_apply_ne _ h]
  rw [e]
  refine PosSemidef.diagonal fun p => ?_
  have h1 : 0 ≤ fw r p.1 * fw s p.2 := mul_nonneg (fw_nonneg hr0 _) (fw_nonneg hs0 _)
  have h2 : fw r p.1 * fw s p.2 ≤ 1 := by
    nlinarith [fw_nonneg hr0 p.1, fw_le_one hr1 p.1, fw_nonneg hs0 p.2, fw_le_one hs1 p.2]
  show (0 : ℂ) ≤ ((1 - (fw r p.1 * fw s p.2) ^ 2 : ℝ) : ℂ)
  exact Complex.zero_le_real.mpr (by nlinarith)

lemma one_sub_filterOp_posSemidef {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {W : Op₁ (n₁ + 1) (n₂ + 1)} (h : (1 - W).PosSemidef) :
    (1 - filterOp r s W).PosSemidef := by
  have h2 := h.conjTranspose_mul_mul_same (diagonal (filterDiag (n₁ := n₁) (n₂ := n₂) r s))
  rw [conjTranspose_filterDiag] at h2
  have h3 := (one_sub_sq_filterDiag_posSemidef (n₁ := n₁) (n₂ := n₂) hr0 hr1 hs0 hs1).add h2
  have e : 1 - filterOp r s W =
      (1 - diagonal (filterDiag r s) * diagonal (filterDiag r s)) +
        diagonal (filterDiag r s) * (1 - W) * diagonal (filterDiag r s) := by
    unfold filterOp
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  rw [e]
  exact h3

lemma one_add_filterOp_posSemidef {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {W : Op₁ (n₁ + 1) (n₂ + 1)} (h : (1 + W).PosSemidef) :
    (1 + filterOp r s W).PosSemidef := by
  have h2 := h.conjTranspose_mul_mul_same (diagonal (filterDiag (n₁ := n₁) (n₂ := n₂) r s))
  rw [conjTranspose_filterDiag] at h2
  have h3 := (one_sub_sq_filterDiag_posSemidef (n₁ := n₁) (n₂ := n₂) hr0 hr1 hs0 hs1).add h2
  have e : 1 + filterOp r s W =
      (1 - diagonal (filterDiag r s) * diagonal (filterDiag r s)) +
        diagonal (filterDiag r s) * (1 + W) * diagonal (filterDiag r s) := by
    unfold filterOp
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    abel
  rw [e]
  exact h3

end filter

/-! ### The caps -/

section caps

variable {n n₁ n₂ : ℕ}

/-- The first coordinate `√(1 - r²‖ξ‖²)` of the unit vector `u_ξ`. -/
def capC (r : ℝ) (ξ : Fin n → ℂ) : ℝ := Real.sqrt (1 - r ^ 2 * ∑ i, Complex.normSq (ξ i))

lemma isUnitVec_capVec {r : ℝ} {ξ : Fin n → ℂ} (h : r ^ 2 * ∑ i, Complex.normSq (ξ i) ≤ 1) :
    IsUnitVec (capVec r ξ) :=
  (BiaffineApprox.isUnitVec_iff _).mpr (BiaffineApprox.sum_normSq_capVec h)

/-- `F_r u_ξ = r (c_ξ, ξ)`. -/
lemma filterVec_capVec (r : ℝ) (ξ : Fin n → ℂ) :
    filterVec r (capVec r ξ) = (r : ℂ) • (Fin.cons (capC r ξ : ℂ) ξ : Fin (n + 1) → ℂ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [filterVec, capVec, capC]
  · simp [filterVec, capVec]

lemma nsq_cons (z : ℂ) (f : Fin n → ℂ) :
    nsq (Fin.cons z f : Fin (n + 1) → ℂ) = Complex.normSq z + nsq f :=
  BiaffineApprox.sum_normSq_cons z f

lemma nsq_cons_sub_cons (c : ℝ) (f : Fin n → ℂ) :
    nsq ((Fin.cons (c : ℂ) f : Fin (n + 1) → ℂ) - Fin.cons 1 f) = (c - 1) ^ 2 := by
  have h : (Fin.cons (c : ℂ) f : Fin (n + 1) → ℂ) - Fin.cons 1 f =
      Fin.cons (((c - 1 : ℝ)) : ℂ) (fun _ => 0) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  rw [h, nsq_cons, Complex.normSq_ofReal]
  simp [nsq]
  ring

/-- Bounds on `c_ξ` for `‖ξ‖ ≤ 1` and `0 ≤ r ≤ η ≤ 1`. -/
lemma capC_bounds {r η : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ η) (hη1 : η ≤ 1) {ξ : Fin n → ℂ}
    (hξ : ∑ i, Complex.normSq (ξ i) ≤ 1) :
    0 ≤ capC r ξ ∧ capC r ξ ≤ 1 ∧ 1 - capC r ξ ≤ η ^ 2 ∧
      capC r ξ ^ 2 = 1 - r ^ 2 * ∑ i, Complex.normSq (ξ i) := by
  have hS : 0 ≤ ∑ i, Complex.normSq (ξ i) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hr2 : r ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ (hr0.trans hr) hη1
  have ht0 : 0 ≤ r ^ 2 * ∑ i, Complex.normSq (ξ i) := mul_nonneg (sq_nonneg r) hS
  have ht1 : r ^ 2 * ∑ i, Complex.normSq (ξ i) ≤ η ^ 2 := by
    nlinarith [mul_le_mul hr2 hξ hS (sq_nonneg η)]
  have hsq : capC r ξ ^ 2 = 1 - r ^ 2 * ∑ i, Complex.normSq (ξ i) :=
    Real.sq_sqrt (by linarith)
  have h0 : 0 ≤ capC r ξ := Real.sqrt_nonneg _
  have hle : capC r ξ ≤ 1 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hge : 1 - r ^ 2 * ∑ i, Complex.normSq (ξ i) ≤ capC r ξ := by
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hle)]
  exact ⟨h0, hle, by linarith, hsq⟩

/-- `p_V(u_ξ, v_ζ) = r²s² p_W((c_ξ, ξ), (c_ζ, ζ))`. -/
lemma pW_filterOp_capVec (r s : ℝ) (W : Op₁ (n₁ + 1) (n₂ + 1)) (ξ : Fin n₁ → ℂ)
    (ζ : Fin n₂ → ℂ) :
    pW (filterOp r s W) (capVec r ξ) (capVec s ζ) =
      (r * s) ^ 2 * pW W (Fin.cons (capC r ξ : ℂ) ξ) (Fin.cons (capC s ζ : ℂ) ζ) := by
  rw [pW_filterOp, filterVec_capVec, filterVec_capVec, pW_smul, ← Complex.ofReal_mul,
    Complex.normSq_ofReal]
  ring

/-- On `K`, replacing the first coordinates `c_ξ`, `c_ζ` by `1` changes the form by at most
`12 η²`. -/
lemma chart_perturbation {W : Op₁ (n₁ + 1) (n₂ + 1)} (hW : W.IsHermitian)
    (h1 : (1 - W).PosSemidef) (h2 : (1 + W).PosSemidef) {x : (Fin n₁ → ℂ) × (Fin n₂ → ℂ)}
    (hx : x ∈ ballK n₁ n₂) {η r s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ η)
    (hs0 : 0 ≤ s) (hs : s ≤ η) :
    |pW W (Fin.cons (capC r x.1 : ℂ) x.1) (Fin.cons (capC s x.2 : ℂ) x.2) - chartForm W x| ≤
      12 * η ^ 2 := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hc0, hc1, hcη, hcsq⟩ := capC_bounds hr0 hr hη1 hx1
  obtain ⟨hd0, hd1, hdη, hdsq⟩ := capC_bounds hs0 hs hη1 hx2
  have hS1 : 0 ≤ nsq x.1 := nsq_nonneg _
  have hS2 : 0 ≤ nsq x.2 := nsq_nonneg _
  have hη4 : (0 : ℝ) ≤ η ^ 4 := by positivity
  have h := abs_pW_sub_le hW h1 h2 (Fin.cons (capC r x.1 : ℂ) x.1) (Fin.cons 1 x.1)
    (Fin.cons (capC s x.2 : ℂ) x.2) (Fin.cons 1 x.2) (τ := η ^ 2) (by positivity)
  rw [nsq_cons_sub_cons, nsq_cons_sub_cons, nsq_cons, nsq_cons, nsq_cons, nsq_cons,
    Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_one] at h
  have hA : (capC r x.1 - 1) ^ 2 ≤ η ^ 4 := by nlinarith
  have hD : (capC s x.2 - 1) ^ 2 ≤ η ^ 4 := by nlinarith
  have hB : capC s x.2 * capC s x.2 + nsq x.2 ≤ 2 := by
    have : nsq x.2 ≤ 1 := hx2
    nlinarith
  have hC : 1 + nsq x.1 ≤ 2 := by
    have : nsq x.1 ≤ 1 := hx1
    linarith
  have hE : capC r x.1 * capC r x.1 + nsq x.1 ≤ 2 := by
    have : nsq x.1 ≤ 1 := hx1
    nlinarith
  have hF : 1 + nsq x.2 ≤ 2 := by
    have : nsq x.2 ≤ 1 := hx2
    linarith
  have hB0 : 0 ≤ capC s x.2 * capC s x.2 + nsq x.2 := by positivity
  have hE0 : 0 ≤ capC r x.1 * capC r x.1 + nsq x.1 := by positivity
  have hAB : (capC r x.1 - 1) ^ 2 * (capC s x.2 * capC s x.2 + nsq x.2) ≤ η ^ 4 * 2 :=
    mul_le_mul hA hB hB0 hη4
  have hCD : (1 + nsq x.1) * (capC s x.2 - 1) ^ 2 ≤ 2 * η ^ 4 :=
    mul_le_mul hC hD (sq_nonneg _) (by norm_num)
  have hEB : (capC r x.1 * capC r x.1 + nsq x.1) * (capC s x.2 * capC s x.2 + nsq x.2) ≤ 2 * 2 :=
    mul_le_mul hE hB hB0 (by norm_num)
  have hCF : (1 + nsq x.1) * (1 + nsq x.2) ≤ 2 * 2 :=
    mul_le_mul hC hF (by positivity) (by norm_num)
  refine h.trans ?_
  calc ((2 * ((capC r x.1 - 1) ^ 2 * (capC s x.2 * capC s x.2 + nsq x.2)) +
          2 * ((1 + nsq x.1) * (capC s x.2 - 1) ^ 2)) / η ^ 2 +
        η ^ 2 * (2 * ((capC r x.1 * capC r x.1 + nsq x.1) *
            (capC s x.2 * capC s x.2 + nsq x.2)) + 2 * ((1 + nsq x.1) * (1 + nsq x.2)))) / 2
      ≤ ((2 * (η ^ 4 * 2) + 2 * (2 * η ^ 4)) / η ^ 2 +
          η ^ 2 * (2 * (2 * 2) + 2 * (2 * 2))) / 2 := by gcongr
    _ = 12 * η ^ 2 := by
        field_simp
        ring

/-- `|p_W((c_ξ, ξ), (c_ζ, ζ))| ≤ 4` on `K`. -/
lemma abs_pW_cons_le {W : Op₁ (n₁ + 1) (n₂ + 1)} (h1 : (1 - W).PosSemidef)
    (h2 : (1 + W).PosSemidef) {x : (Fin n₁ → ℂ) × (Fin n₂ → ℂ)} (hx : x ∈ ballK n₁ n₂)
    {η r s : ℝ} (hη1 : η ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ η) (hs0 : 0 ≤ s) (hs : s ≤ η) :
    |pW W (Fin.cons (capC r x.1 : ℂ) x.1) (Fin.cons (capC s x.2 : ℂ) x.2)| ≤ 4 := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hc0, hc1, -, -⟩ := capC_bounds hr0 hr hη1 hx1
  obtain ⟨hd0, hd1, -, -⟩ := capC_bounds hs0 hs hη1 hx2
  have h := abs_qf_le h1 h2 (tprod (Fin.cons (capC r x.1 : ℂ) x.1 : Fin (n₁ + 1) → ℂ)
    (Fin.cons (capC s x.2 : ℂ) x.2 : Fin (n₂ + 1) → ℂ))
  rw [nsq_tprod, nsq_cons, nsq_cons, Complex.normSq_ofReal, Complex.normSq_ofReal] at h
  have hE : capC r x.1 * capC r x.1 + nsq x.1 ≤ 2 := by
    have : nsq x.1 ≤ 1 := hx1
    nlinarith
  have hB : capC s x.2 * capC s x.2 + nsq x.2 ≤ 2 := by
    have : nsq x.2 ≤ 1 := hx2
    nlinarith
  have hB0 : 0 ≤ capC s x.2 * capC s x.2 + nsq x.2 := by
    have := nsq_nonneg x.2
    positivity
  exact h.trans ((mul_le_mul hE hB hB0 (by norm_num)).trans (by norm_num))

end caps

/-! ### The main estimate -/

section main

variable {n₁ n₂ : ℕ}

/-- `|∑ Φ_j² - ∑ Ψ_j²| ≤ η ∑ Φ_j² + (1 + 1/η) ∑ (Φ_j - Ψ_j)²`. -/
lemma abs_sum_sq_sub_le {N : ℕ} (Φ Ψ : Fin N → ℝ) {η : ℝ} (hη : 0 < η) :
    |∑ j, Φ j ^ 2 - ∑ j, Ψ j ^ 2| ≤
      η * ∑ j, Φ j ^ 2 + (1 + 1 / η) * ∑ j, (Φ j - Ψ j) ^ 2 := by
  have hη' : η ≠ 0 := hη.ne'
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 : Φ j ^ 2 - Ψ j ^ 2 = 2 * Φ j * (Φ j - Ψ j) - (Φ j - Ψ j) ^ 2 := by ring
  have h2 : 0 ≤ (η * Φ j - (Φ j - Ψ j)) ^ 2 / η := by positivity
  have h3 : 0 ≤ (η * Φ j + (Φ j - Ψ j)) ^ 2 / η := by positivity
  have e2 : (η * Φ j - (Φ j - Ψ j)) ^ 2 / η =
      η * Φ j ^ 2 - 2 * Φ j * (Φ j - Ψ j) + (Φ j - Ψ j) ^ 2 / η := by
    field_simp
    ring
  have e3 : (η * Φ j + (Φ j - Ψ j)) ^ 2 / η =
      η * Φ j ^ 2 + 2 * Φ j * (Φ j - Ψ j) + (Φ j - Ψ j) ^ 2 / η := by
    field_simp
    ring
  have e4 : (1 + 1 / η) * (Φ j - Ψ j) ^ 2 = (Φ j - Ψ j) ^ 2 + (Φ j - Ψ j) ^ 2 / η := by
    field_simp
  rw [e2] at h2
  rw [e3] at h3
  rw [abs_le, e4, h1]
  constructor <;> linarith [sq_nonneg (Φ j - Ψ j)]

/-- The estimate at the end of Appendix B 4, for real numbers. -/
lemma final_estimate {N : ℕ} (Φ Ψ : Fin N → ℝ) {f ft η κ Cp : ℝ} (hη : 0 < η)
    (hη2 : η ≤ 1 / 2) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hΦ : ∑ j, Φ j ^ 2 = ft + 2 * κ)
    (hD : ∑ j, (Φ j - Ψ j) ^ 2 ≤ Cp ^ 2 * η ^ 2) (hft : |ft - f| ≤ 12 * η ^ 2)
    (hft4 : |ft| ≤ 4) :
    |f - ∑ j, Ψ j ^ 2| ≤ (12 + 2 * Cp ^ 2) * η + 2 * κ := by
  have hη' : η ≠ 0 := hη.ne'
  have h1 := abs_le.mp (abs_sum_sq_sub_le Φ Ψ hη)
  rw [hΦ] at h1
  have hft4' := abs_le.mp hft4
  have hft' := abs_le.mp hft
  have hinv : (1 + 1 / η) * ∑ j, (Φ j - Ψ j) ^ 2 ≤ (1 + 1 / η) * (Cp ^ 2 * η ^ 2) :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have he : (1 + 1 / η) * (Cp ^ 2 * η ^ 2) = Cp ^ 2 * η ^ 2 + Cp ^ 2 * η := by
    field_simp
  rw [he] at hinv
  have hη2' : η ^ 2 ≤ η / 2 := by nlinarith
  have hCp2 : 0 ≤ Cp ^ 2 := sq_nonneg _
  have hC2 : Cp ^ 2 * η ^ 2 ≤ Cp ^ 2 * (η / 2) := mul_le_mul_of_nonneg_left hη2' hCp2
  have hCη : 0 ≤ Cp ^ 2 * η := mul_nonneg hCp2 hη.le
  have hηft : η * ft ≤ η * 4 := mul_le_mul_of_nonneg_left hft4'.2 hη.le
  have hηκ : η * κ ≤ η * 1 := mul_le_mul_of_nonneg_left hκ1 hη.le
  have hηκ0 : 0 ≤ η * κ := mul_nonneg hη.le hκ0
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2, hft'.1, hft'.2]

/-- The certificate of Lemma 13 for the filtered witness satisfies the hypothesis of
Lemma 16. -/
lemma cert_bound {W : Op₁ (n₁ + 1) (n₂ + 1)} (h1 : (1 - W).PosSemidef)
    (h2 : (1 + W).PosSemidef) {r s κ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hκ1 : κ ≤ 1)
    {N : ℕ} (w : Fin N → ℝ) (u : Fin (n₁ + 1) → ℂ) (v : Fin (n₂ + 1) → ℂ)
    (hw : pW (filterOp r s W) u v + 2 * (κ * (r ^ 2 * s ^ 2)) = ∑ j, w j ^ 2) :
    euclNorm w ≤ vecNorm (filterVec r u) * vecNorm (filterVec s v) + Real.sqrt 2 * r * s := by
  have hA : 0 ≤ vecNorm (filterVec r u) := Real.sqrt_nonneg _
  have hB : 0 ≤ vecNorm (filterVec s v) := Real.sqrt_nonneg _
  have hA2 : vecNorm (filterVec r u) ^ 2 = nsq (filterVec r u) := Real.sq_sqrt (nsq_nonneg _)
  have hB2 : vecNorm (filterVec s v) ^ 2 = nsq (filterVec s v) := Real.sq_sqrt (nsq_nonneg _)
  have hq : pW (filterOp r s W) u v ≤ nsq (filterVec r u) * nsq (filterVec s v) := by
    rw [pW_filterOp, ← nsq_tprod]
    exact (le_abs_self _).trans (abs_qf_le h1 h2 _)
  have h2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrs : 0 ≤ r ^ 2 * s ^ 2 := by positivity
  have hκrs : κ * (r ^ 2 * s ^ 2) ≤ 1 * (r ^ 2 * s ^ 2) := mul_le_mul_of_nonneg_right hκ1 hrs
  have hcross : 0 ≤ 2 * (vecNorm (filterVec r u) * vecNorm (filterVec s v)) *
      (Real.sqrt 2 * r * s) := by positivity
  have e : (vecNorm (filterVec r u) * vecNorm (filterVec s v) + Real.sqrt 2 * r * s) ^ 2 =
      vecNorm (filterVec r u) ^ 2 * vecNorm (filterVec s v) ^ 2 +
        2 * (vecNorm (filterVec r u) * vecNorm (filterVec s v)) * (Real.sqrt 2 * r * s) +
        Real.sqrt 2 ^ 2 * (r ^ 2 * s ^ 2) := by ring
  unfold euclNorm
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [← hw, e, hA2, hB2, h2']
  linarith

/-- If the filtered witness had expectation above `-κ r²s²` on all of `D^all_{a,b}`, the affine
restriction of `W` would be closer than `d₀` to the cone `𝒞`. -/
lemma lower_contradiction {W : Op₁ (n₁ + 1) (n₂ + 1)} (hW : W.IsHermitian)
    (h1 : (1 - W).PosSemidef) (h2 : (1 + W).PosSemidef) {d₀ : ℝ}
    (hdist : ∀ g ∈ biaffineCone n₁ n₂, ∃ x ∈ ballK n₁ n₂, d₀ ≤ |chartForm W x - g x|)
    {C : ℝ} (hC : ApproxConst n₁ n₂ C) {η κ : ℝ} (hηpos : 0 < η) (hη2 : η ≤ 1 / 2)
    (hκpos : 0 < κ) (hκ1 : κ ≤ 1) (hsmall : (12 + 2 * (|C| + 1) ^ 2) * η + 2 * κ < d₀)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcon : ∀ ρ ∈ Dall (n₁ + 1) (n₂ + 1) a b,
      -((filterOp (η / a) (η / b) W * ρ).trace).re < κ * ((η / a) ^ 2 * (η / b) ^ 2)) :
    False := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have hane : (a : ℝ) ≠ 0 := ha0.ne'
  have hbne : (b : ℝ) ≠ 0 := hb0.ne'
  have hηne : η ≠ 0 := hηpos.ne'
  have hr0 : 0 < η / a := div_pos hηpos ha0
  have hs0 : 0 < η / b := div_pos hηpos hb0
  have hrη : η / a ≤ η := div_le_self hηpos.le ha1
  have hsη : η / b ≤ η := div_le_self hηpos.le hb1
  have hη1 : η ≤ 1 := by linarith
  -- Lemma 13
  obtain ⟨N, Q, hQhom, hQ⟩ := lem_duality ha hb (filterOp (η / a) (η / b) W)
    (filterOp_isHermitian _ _ hW) (-(κ * ((η / a) ^ 2 * (η / b) ^ 2)))
    (fun ρ hρ => by have := hcon ρ hρ; linarith) (κ * ((η / a) ^ 2 * (η / b) ^ 2))
    (by positivity)
  have hQ' : ∀ (u : Fin (n₁ + 1) → ℂ) (v : Fin (n₂ + 1) → ℂ), IsUnitVec u → IsUnitVec v →
      pW (filterOp (η / a) (η / b) W) u v + 2 * (κ * ((η / a) ^ 2 * (η / b) ^ 2)) =
        ∑ j, MvPolynomial.eval (realCoords u v) (Q j) ^ 2 := by
    intro u v hu hv
    rw [← hQ u v hu hv]
    ring
  -- Lemma 16
  obtain ⟨Paff, hPaff, happ⟩ := hC a b ha hb η hηpos hη2 N Q hQhom
    (fun u v hu hv => cert_bound h1 h2 hr0.le hs0.le hκ1 _ u v (hQ' u v hu hv))
  -- Lemma 14
  obtain ⟨x, hx, hdx⟩ := hdist
    (fun x => ∑ j, MvPolynomial.eval (realCoords x.1 x.2) (Paff j) ^ 2)
    ⟨N, Paff, hPaff, fun x _ => rfl⟩
  -- the certificate at the point `x`
  have hS1 : (η / a) ^ 2 * ∑ i, Complex.normSq (x.1 i) ≤ 1 := by
    have h1' : ∑ i, Complex.normSq (x.1 i) ≤ 1 := hx.1
    have h0' : 0 ≤ ∑ i, Complex.normSq (x.1 i) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hr2 : (η / a) ^ 2 ≤ 1 := pow_le_one₀ hr0.le (hrη.trans hη1)
    nlinarith
  have hS2 : (η / b) ^ 2 * ∑ j, Complex.normSq (x.2 j) ≤ 1 := by
    have h1' : ∑ j, Complex.normSq (x.2 j) ≤ 1 := hx.2
    have h0' : 0 ≤ ∑ j, Complex.normSq (x.2 j) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hs2 : (η / b) ^ 2 ≤ 1 := pow_le_one₀ hs0.le (hsη.trans hη1)
    nlinarith
  have hQx := hQ' _ _ (isUnitVec_capVec hS1) (isUnitVec_capVec hS2)
  rw [pW_filterOp_capVec] at hQx
  have hΦ : ∑ j, (MvPolynomial.eval (realCoords (capVec (η / a) x.1) (capVec (η / b) x.2))
      (Q j) / ((η / a) * (η / b))) ^ 2 =
      pW W (Fin.cons (capC (η / a) x.1 : ℂ) x.1) (Fin.cons (capC (η / b) x.2 : ℂ) x.2) +
        2 * κ := by
    simp only [div_pow]
    rw [← Finset.sum_div, ← hQx]
    field_simp
  have hD : ∑ j, (MvPolynomial.eval (realCoords (capVec (η / a) x.1) (capVec (η / b) x.2))
      (Q j) / ((η / a) * (η / b)) - MvPolynomial.eval (realCoords x.1 x.2) (Paff j)) ^ 2 ≤
      (|C| + 1) ^ 2 * η ^ 2 := by
    have h := happ x hx
    unfold euclNorm at h
    have hCη : C * η ≤ (|C| + 1) * η := by nlinarith [le_abs_self C]
    have h' := (Real.sqrt_le_iff.mp (h.trans hCη)).2
    rwa [mul_pow] at h'
  have hest := final_estimate
    (fun j => MvPolynomial.eval (realCoords (capVec (η / a) x.1) (capVec (η / b) x.2)) (Q j) /
      ((η / a) * (η / b)))
    (fun j => MvPolynomial.eval (realCoords x.1 x.2) (Paff j)) hηpos hη2 hκpos.le hκ1 hΦ hD
    (chart_perturbation hW h1 h2 hx hηpos hη1 hr0.le hrη hs0.le hsη)
    (abs_pW_cons_le h1 h2 hx hη1 hr0.le hrη hs0.le hsη)
  linarith

/-- **The lower bound for one witness.** Let `W` be block-positive with `-1 ≤ W ≤ 1`, and
suppose that its affine restriction has uniform distance at least `d₀ > 0` on `K` from the cone
`𝒞`. Then for all `a, b ≥ 1` the filtered witness detects a state of `D^all_{a,b}` with
`-Tr(Vρ) ≥ c/(a²b²)`, where `c > 0` does not depend on `a` and `b`. -/
theorem lower_witness_core (W : Op₁ (n₁ + 1) (n₂ + 1)) (hW : W.IsHermitian)
    (hbp : ∀ (u : Fin (n₁ + 1) → ℂ) (v : Fin (n₂ + 1) → ℂ), 0 ≤ pW W u v)
    (h1 : (1 - W).PosSemidef) (h2 : (1 + W).PosSemidef)
    (hd : ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ g ∈ biaffineCone n₁ n₂, ∃ x ∈ ballK n₁ n₂,
      d₀ ≤ |chartForm W x - g x|) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      WitnessGE (Dall (n₁ + 1) (n₂ + 1) a b) (c / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) := by
  obtain ⟨d₀, hd₀, hdist⟩ := hd
  obtain ⟨C, hC⟩ := lem_biaffine_approx n₁ n₂
  -- the constants
  have hKpos : 0 < 12 + 2 * (|C| + 1) ^ 2 := by positivity
  have hηpos : 0 < min (1 / 2) (d₀ / (4 * (12 + 2 * (|C| + 1) ^ 2))) :=
    lt_min (by norm_num) (by positivity)
  have hη2 : min (1 / 2) (d₀ / (4 * (12 + 2 * (|C| + 1) ^ 2))) ≤ 1 / 2 := min_le_left _ _
  have hηK : (12 + 2 * (|C| + 1) ^ 2) * min (1 / 2) (d₀ / (4 * (12 + 2 * (|C| + 1) ^ 2))) ≤
      d₀ / 4 := by
    calc (12 + 2 * (|C| + 1) ^ 2) * min (1 / 2) (d₀ / (4 * (12 + 2 * (|C| + 1) ^ 2)))
        ≤ (12 + 2 * (|C| + 1) ^ 2) * (d₀ / (4 * (12 + 2 * (|C| + 1) ^ 2))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hKpos.le
      _ = d₀ / 4 := by
          field_simp
  have hκpos : 0 < min 1 (d₀ / 8) := lt_min one_pos (by positivity)
  have hκ1 : min 1 (d₀ / 8) ≤ 1 := min_le_left _ _
  have hκd : min 1 (d₀ / 8) ≤ d₀ / 8 := min_le_right _ _
  generalize min (1 / 2) (d₀ / (4 * (12 + 2 * (|C| + 1) ^ 2))) = η at hηpos hη2 hηK
  generalize min 1 (d₀ / 8) = κ at hκpos hκ1 hκd
  have hsmall : (12 + 2 * (|C| + 1) ^ 2) * η + 2 * κ < d₀ := by linarith
  refine ⟨κ * η ^ 4, by positivity, fun a b ha hb => ?_⟩
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have hr0 : 0 < η / a := div_pos hηpos ha0
  have hs0 : 0 < η / b := div_pos hηpos hb0
  have hη1 : η ≤ 1 := by linarith
  have hr1 : η / a ≤ 1 := (div_le_self hηpos.le ha1).trans hη1
  have hs1 : η / b ≤ 1 := (div_le_self hηpos.le hb1).trans hη1
  have hεeq : κ * η ^ 4 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) = κ * ((η / a) ^ 2 * (η / b) ^ 2) := by
    field_simp
  -- a state of `D^all` on which the filtered witness is at most `-κ r²s²`
  have hex : ∃ ρ ∈ Dall (n₁ + 1) (n₂ + 1) a b,
      κ * ((η / a) ^ 2 * (η / b) ^ 2) ≤ -((filterOp (η / a) (η / b) W * ρ).trace).re := by
    by_contra hcon
    push_neg at hcon
    exact lower_contradiction hW h1 h2 hdist hC hηpos hη2 hκpos hκ1 hsmall ha hb hcon
  obtain ⟨ρ, hρ, hle⟩ := hex
  have hρH : ρ.IsHermitian := by
    obtain ⟨X, hX, -⟩ := hρ
    rw [← hX.marginal_eq]
    exact (marginal_posSemidef _ _ hX.state.1).isHermitian
  refine ⟨ρ, hρ, hρH, filterOp (η / a) (η / b) W,
    one_sub_filterOp_posSemidef hr0.le hr1 hs0.le hs1 h1,
    one_add_filterOp_posSemidef hr0.le hr1 hs0.le hs1 h2, fun u v => ?_, ?_⟩
  · rw [pW_filterOp]
    exact hbp _ _
  · rw [hεeq]
    exact hle

end main

/-! ### Theorem 1(ii) from the two positive-distance claims of Lemma 14 -/

/-- **Theorem 1(ii)**, given the two positive-distance claims of Lemma 14: there is an absolute
constant `c > 0` with `Δ^all_{a,b} ≥ c/(a²b²)` whenever `d_A, d_B ≥ 2` and `d_A d_B > 6`. The
bound is proved in `3 × 3` and `4 × 2` with the normalised Choi and Ha–Kye witnesses and
extended by local embeddings and the exchange of the two parties. -/
theorem main_lower_core
    (hChoi : ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ g ∈ biaffineCone 2 2, ∃ x ∈ ballK 2 2,
      d₀ ≤ |chartForm (opNormalize choiW) x - g x|)
    (hHK : ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ g ∈ biaffineCone 3 1, ∃ x ∈ ballK 3 1,
      d₀ ≤ |chartForm (opNormalize haKyeW) x - g x|) :
    ∃ c : ℝ, 0 < c ∧ ∀ dA dB : ℕ, 2 ≤ dA → 2 ≤ dB → 6 < dA * dB → ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      DeltaGE (Dall dA dB a b) (c / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) := by
  obtain ⟨c₃, hc₃, h₃⟩ := lower_witness_core (n₁ := 2) (n₂ := 2) (opNormalize choiW)
    (opNormalize_isHermitian choiW_isHermitian) (opNormalize_blockPositive choiW_blockPositive)
    (opNormalize_contraction choiW_isHermitian).1 (opNormalize_contraction choiW_isHermitian).2
    hChoi
  obtain ⟨c₄, hc₄, h₄⟩ := lower_witness_core (n₁ := 3) (n₂ := 1) (opNormalize haKyeW)
    (opNormalize_isHermitian haKyeW_isHermitian)
    (opNormalize_blockPositive haKyeW_blockPositive)
    (opNormalize_contraction haKyeW_isHermitian).1
    (opNormalize_contraction haKyeW_isHermitian).2 hHK
  refine ⟨min c₃ c₄, lt_min hc₃ hc₄, fun dA dB hA hB h6 a b ha hb => ?_⟩
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hab : (0 : ℝ) ≤ (a : ℝ) ^ 2 * (b : ℝ) ^ 2 := by positivity
  have hle₃ : min c₃ c₄ / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) ≤ c₃ / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (min_le_left _ _) hab
  have hle₄ : min c₃ c₄ / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) ≤ c₄ / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (min_le_right _ _) hab
  by_cases h3 : 3 ≤ dA ∧ 3 ≤ dB
  · exact (((h₃ a b ha hb).emb (Fin.castLE_injective h3.1) (Fin.castLE_injective h3.2)
      (fun _ hρ => extZ_mem_Dall (Fin.castLE_injective h3.1) (Fin.castLE_injective h3.2)
        hρ)).mono subset_rfl hle₃).distGE
  · by_cases hB2 : dB = 2
    · subst hB2
      have hA4 : 4 ≤ dA := by omega
      exact (((h₄ a b ha hb).emb (Fin.castLE_injective hA4) (Fin.castLE_injective (le_refl 2))
        (fun _ hρ => extZ_mem_Dall (Fin.castLE_injective hA4)
          (Fin.castLE_injective (le_refl 2)) hρ)).mono subset_rfl hle₄).distGE
    · have hA2 : dA = 2 := by omega
      subst hA2
      have hB4 : 4 ≤ dB := by omega
      have hw : WitnessGE (Dall dB 2 b a) (c₄ / ((b : ℝ) ^ 2 * (a : ℝ) ^ 2)) :=
        (h₄ b a hb ha).emb (Fin.castLE_injective hB4) (Fin.castLE_injective (le_refl 2))
          (fun _ hρ => extZ_mem_Dall (Fin.castLE_injective hB4)
            (Fin.castLE_injective (le_refl 2)) hρ)
      have hd : DeltaGE (Dall dB 2 b a) (min c₃ c₄ / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) :=
        (hw.mono subset_rfl (by rw [mul_comm ((b : ℝ) ^ 2)]; exact hle₄)).distGE
      exact hd.exch (fun ρ hρ => exch_mem_Dall hρ)

end PPTBose
