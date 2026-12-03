import PPTBose.Marginal
import PPTBose.TraceNorm

/-!
# Flagged states: the lower bound of Proposition 6

Following the proof of Proposition 6, write `B = B₀ ⊕ ℂ|e⟩` with `B₀ = ℂ^d`, `B = ℂ^{d+1}` and
`|e⟩` the last basis vector, let `τ` be a state on `A ⊗ B₀` with positive partial transpose,
and put

`X = (1/n) ∑_j τ_{A B_j} ⊗ P_e^{⊗(n-1)}`   (`flagged (liftOp τ) n`).

This file proves that `X` is a permutation-invariant extension of its marginal that is PPT
across every cut, and that for every block-positive `W₀` on `A ⊗ B₀` with `-1 ≤ W₀ ≤ 1` the
marginal `ρ` of `X` on `A B_1` satisfies `‖ρ - σ‖₁ ≥ -Tr(W₀ τ)/n` for all separable `σ`
(`perm_lower_of_witness`).
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

variable {dA d : ℕ}

/-! ### Extension by zero from `B₀ = ℂ^d` to `B = ℂ^{d+1}` -/

/-- The basis label `(i, k)` of `A ⊗ B₀` as a basis label of `A ⊗ B`. -/
def liftIdx (p : Fin dA × Fin d) : Fin dA × Fin (d + 1) := (p.1, Fin.castSucc p.2)

/-- The operator `M` on `A ⊗ B₀`, extended by zero to `A ⊗ B`. -/
def liftOp (M : Op₁ dA d) : Op₁ dA (d + 1) :=
  Matrix.of fun p q =>
    Fin.lastCases (motive := fun _ => ℂ) 0
      (fun k => Fin.lastCases (motive := fun _ => ℂ) 0 (fun k' => M (p.1, k) (q.1, k')) q.2) p.2

@[simp] lemma liftOp_castSucc (M : Op₁ dA d) (i i' : Fin dA) (k k' : Fin d) :
    liftOp M (i, Fin.castSucc k) (i', Fin.castSucc k') = M (i, k) (i', k') := by
  simp [liftOp]

@[simp] lemma liftOp_last_left (M : Op₁ dA d) (i : Fin dA) (q : Fin dA × Fin (d + 1)) :
    liftOp M (i, Fin.last d) q = 0 := by
  simp [liftOp]

@[simp] lemma liftOp_last_right (M : Op₁ dA d) (p : Fin dA × Fin (d + 1)) (i' : Fin dA) :
    liftOp M p (i', Fin.last d) = 0 := by
  obtain ⟨i, k⟩ := p
  induction k using Fin.lastCases <;> simp [liftOp]

lemma sum_lift_split {M : Type*} [AddCommMonoid M] (F : Fin dA × Fin (d + 1) → M) :
    ∑ p, F p = ∑ p₀ : Fin dA × Fin d, F (liftIdx p₀) + ∑ i, F (i, Fin.last d) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_castSucc, Finset.sum_add_distrib, liftIdx]

lemma liftOp_dotProduct_mulVec (M : Op₁ dA d) (x : Fin dA × Fin (d + 1) → ℂ) :
    star x ⬝ᵥ (liftOp M *ᵥ x) = star (x ∘ liftIdx) ⬝ᵥ (M *ᵥ (x ∘ liftIdx)) := by
  simp only [dotProduct, mulVec, sum_lift_split (dA := dA) (d := d)]
  simp [liftIdx]

lemma trace_liftOp_mul (M : Op₁ dA d) (R : Op₁ dA (d + 1)) :
    (liftOp M * R).trace = (M * R.submatrix liftIdx liftIdx).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, sum_lift_split (dA := dA) (d := d)]
  simp [liftIdx]

lemma trace_liftOp (M : Op₁ dA d) : (liftOp M).trace = M.trace := by
  simp only [Matrix.trace, diag_apply, sum_lift_split (dA := dA) (d := d)]
  simp [liftIdx]

lemma liftOp_conjTranspose (M : Op₁ dA d) : (liftOp M)ᴴ = liftOp Mᴴ := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  induction k using Fin.lastCases <;> induction k' using Fin.lastCases <;>
    simp [conjTranspose_apply]

lemma liftOp_posSemidef {M : Op₁ dA d} (hM : M.PosSemidef) : (liftOp M).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · unfold IsHermitian
    rw [liftOp_conjTranspose, hM.isHermitian.eq]
  · rw [liftOp_dotProduct_mulVec]
    exact hM.dotProduct_mulVec_nonneg _

lemma transposeB_liftOp (M : Op₁ dA d) : transposeB (liftOp M) = liftOp (transposeB M) := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  induction k using Fin.lastCases <;> induction k' using Fin.lastCases <;> simp

lemma pW_liftOp (M : Op₁ dA d) (u : Fin dA → ℂ) (v : Fin (d + 1) → ℂ) :
    pW (liftOp M) u v = pW M u (v ∘ Fin.castSucc) := by
  unfold pW
  rw [liftOp_dotProduct_mulVec]
  rfl

/-- The projection onto `A ⊗ ℂ|e⟩`. -/
def flagProj (dA d : ℕ) : Op₁ dA (d + 1) :=
  diagonal fun p => if p.2 = Fin.last d then 1 else 0

lemma flagProj_posSemidef : (flagProj dA d).PosSemidef :=
  PosSemidef.diagonal fun p => by
    by_cases h : p.2 = Fin.last d <;> simp [h]

lemma one_sub_liftOp (M : Op₁ dA d) : 1 - liftOp M = liftOp (1 - M) + flagProj dA d := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  induction k using Fin.lastCases <;> induction k' using Fin.lastCases <;>
    simp [flagProj, Matrix.one_apply, diagonal_apply, Fin.castSucc_ne_last,
      (Fin.castSucc_ne_last _).symm]

lemma one_add_liftOp (M : Op₁ dA d) : 1 + liftOp M = liftOp (1 + M) + flagProj dA d := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  induction k using Fin.lastCases <;> induction k' using Fin.lastCases <;>
    simp [flagProj, Matrix.one_apply, diagonal_apply, Fin.castSucc_ne_last,
      (Fin.castSucc_ne_last _).symm]

/-! ### A positivity lemma -/

/-- If `S` is positive semidefinite, so is the matrix with entries
`c_p conj(c_q) S_{g(p) g(q)}`. -/
lemma posSemidef_mul_submatrix_mul {m k : Type*} [Fintype m] [Fintype k] {S : Matrix k k ℂ}
    (hS : S.PosSemidef) (c : m → ℂ) (g : m → k) :
    (Matrix.of fun p q => c p * star (c q) * S (g p) (g q)).PosSemidef := by
  classical
  have h := (hS.submatrix g).mul_mul_conjTranspose_same (diagonal c)
  have heq : (Matrix.of fun p q => c p * star (c q) * S (g p) (g q)) =
      diagonal c * S.submatrix g g * (diagonal c)ᴴ := by
    ext p q
    simp only [of_apply, diagonal_conjTranspose, mul_diagonal, diagonal_mul, submatrix_apply,
      Pi.star_apply]
    ring
  rw [heq]
  exact h

/-! ### The flagged operator -/

variable {n : ℕ}

/-- `1` if all copies of `B` other than `j` carry the flag `e`, and `0` otherwise. -/
def flagInd (j : Fin n) (y : Fin n → Fin (d + 1)) : ℂ :=
  if ∀ l, l ≠ j → y l = Fin.last d then 1 else 0

/-- The operator `T` placed on `A B_j`, with the flag projection `P_e` on all other copies of
`B`. -/
def flaggedTerm (T : Op₁ dA (d + 1)) (j : Fin n) : Op dA (d + 1) 1 n :=
  Matrix.of fun p q => flagInd j p.2 * flagInd j q.2 * T (p.1 0, p.2 j) (q.1 0, q.2 j)

/-- The flagged operator `(1/n) ∑_j T_{A B_j} ⊗ P_e^{⊗(n-1)}`. -/
def flagged (T : Op₁ dA (d + 1)) (n : ℕ) : Op dA (d + 1) 1 n :=
  ((n : ℂ)⁻¹) • ∑ j : Fin n, flaggedTerm T j

lemma flaggedTerm_apply (T : Op₁ dA (d + 1)) (j : Fin n)
    (p q : (Fin 1 → Fin dA) × (Fin n → Fin (d + 1))) :
    flaggedTerm T j p q = flagInd j p.2 * flagInd j q.2 * T (p.1 0, p.2 j) (q.1 0, q.2 j) := rfl

lemma flagged_apply (T : Op₁ dA (d + 1)) (n : ℕ)
    (p q : (Fin 1 → Fin dA) × (Fin n → Fin (d + 1))) :
    flagged T n p q = (n : ℂ)⁻¹ *
      ∑ j : Fin n, flagInd j p.2 * flagInd j q.2 * T (p.1 0, p.2 j) (q.1 0, q.2 j) := by
  simp [flagged, flaggedTerm_apply, Matrix.sum_apply]

@[simp] lemma star_flagInd (j : Fin n) (y : Fin n → Fin (d + 1)) :
    star (flagInd j y) = flagInd j y := by
  unfold flagInd
  split_ifs <;> simp

@[simp] lemma flagInd_mul_self (j : Fin n) (y : Fin n → Fin (d + 1)) :
    flagInd j y * flagInd j y = flagInd j y := by
  unfold flagInd
  split_ifs <;> simp

lemma flagInd_mul_flagInd (j : Fin n) (y y' : Fin n → Fin (d + 1)) :
    flagInd j y * flagInd j y' =
      if (∀ l, l ≠ j → y l = Fin.last d) ∧ (∀ l, l ≠ j → y' l = Fin.last d) then 1 else 0 := by
  unfold flagInd
  by_cases h1 : ∀ l, l ≠ j → y l = Fin.last d <;>
    by_cases h2 : ∀ l, l ≠ j → y' l = Fin.last d
  · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, mul_one]
  · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), mul_zero]
  · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1), zero_mul]
  · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1), zero_mul]

/-- Exchanging the two configurations on a set of copies does not change the product of the
flag indicators. -/
lemma flagInd_swapOn (S : Finset (Fin n)) (j : Fin n) (y y' : Fin n → Fin (d + 1)) :
    flagInd j (swapOn S y y') * flagInd j (swapOn S y' y) = flagInd j y * flagInd j y' := by
  rw [flagInd_mul_flagInd, flagInd_mul_flagInd]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun l hl => ?_, fun l hl => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨fun l hl => ?_, fun l hl => ?_⟩⟩ rfl rfl
  · have a := h1 l hl
    have b := h2 l hl
    by_cases hS : l ∈ S <;> simp_all [swapOn]
  · have a := h1 l hl
    have b := h2 l hl
    by_cases hS : l ∈ S <;> simp_all [swapOn]
  · have a := h1 l hl
    have b := h2 l hl
    by_cases hS : l ∈ S <;> simp_all [swapOn]
  · have a := h1 l hl
    have b := h2 l hl
    by_cases hS : l ∈ S <;> simp_all [swapOn]

lemma flagInd_comp_perm (σ : Equiv.Perm (Fin n)) (j : Fin n) (y : Fin n → Fin (d + 1)) :
    flagInd j (y ∘ σ) = flagInd (σ j) y := by
  unfold flagInd
  refine if_congr ⟨fun h l hl => ?_, fun h l hl => ?_⟩ rfl rfl
  · have := h (σ.symm l) (fun h' => hl (by rw [← h', Equiv.apply_symm_apply]))
    simpa using this
  · exact h (σ l) (fun h' => hl (σ.injective h'))

lemma flagInd_update (j : Fin n) (y : Fin n → Fin (d + 1)) (k : Fin (d + 1)) :
    flagInd j (Function.update y j k) = flagInd j y := by
  unfold flagInd
  refine if_congr (forall_congr' fun l => ?_) rfl rfl
  constructor <;> intro h hl
  · simpa [Function.update_of_ne hl] using h hl
  · simpa [Function.update_of_ne hl] using h hl

/-- Summing over the configurations in which all copies but `j` carry the flag. -/
lemma sum_flagInd (j : Fin n) (G : Fin (d + 1) → ℂ) :
    ∑ y : Fin n → Fin (d + 1), flagInd j y * G (y j) = ∑ k, G k := by
  classical
  have key : ∀ y : Fin n → Fin (d + 1), flagInd j y * G (y j) =
      ∑ k, if y = Function.update (fun _ => Fin.last d) j k then G k else 0 := by
    intro y
    unfold flagInd
    split_ifs with h
    · have hy : y = Function.update (fun _ => Fin.last d) j (y j) := by
        funext l
        by_cases hl : l = j
        · subst hl; simp
        · simp [Function.update_of_ne hl, h l hl]
      rw [Finset.sum_eq_single (y j)]
      · rw [if_pos hy, one_mul]
      · intro k _ hk
        rw [if_neg]
        intro heq
        apply hk
        have := congrFun heq j
        simpa using this.symm
      · simp
    · rw [zero_mul]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg]
      intro heq
      apply h
      intro l hl
      rw [heq, Function.update_of_ne hl]
  simp_rw [key]
  rw [Finset.sum_comm]
  simp

lemma flaggedTerm_posSemidef {T : Op₁ dA (d + 1)} (hT : T.PosSemidef) (j : Fin n) :
    (flaggedTerm T j).PosSemidef := by
  have h := posSemidef_mul_submatrix_mul hT
    (fun p : (Fin 1 → Fin dA) × (Fin n → Fin (d + 1)) => flagInd j p.2)
    (fun p => (p.1 0, p.2 j))
  simpa [flaggedTerm] using h

lemma flagged_posSemidef {T : Op₁ dA (d + 1)} (hT : T.PosSemidef) (n : ℕ) :
    (flagged T n).PosSemidef :=
  PosSemidef.smul (posSemidef_sum _ fun j _ => flaggedTerm_posSemidef hT j) (inv_natCast_nonneg n)

lemma trace_flaggedTerm (T : Op₁ dA (d + 1)) (j : Fin n) :
    (flaggedTerm T j).trace = T.trace := by
  simp only [Matrix.trace, diag_apply, flaggedTerm_apply, Fintype.sum_prod_type,
    flagInd_mul_self]
  rw [← (Equiv.funUnique (Fin 1) (Fin dA)).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_flagInd j fun k => T (i, k) (i, k)

lemma trace_flagged (T : Op₁ dA (d + 1)) (hn : 0 < n) : (flagged T n).trace = T.trace := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [flagged, trace_smul, trace_sum, trace_flaggedTerm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  field_simp

lemma flagged_isPermInvariant (T : Op₁ dA (d + 1)) (n : ℕ) : IsPermInvariant (flagged T n) := by
  intro σ₁ σ₂ p q
  have h0 : ∀ x : Fin 1 → Fin dA, (x ∘ σ₁) 0 = x 0 := fun x => by
    simp [Subsingleton.elim (σ₁ 0) 0]
  simp only [flagged_apply, flagInd_comp_perm, h0]
  congr 1
  exact Equiv.sum_comp σ₂ fun j => flagInd j p.2 * flagInd j q.2 * T (p.1 0, p.2 j) (q.1 0, q.2 j)

/-- A partial transpose of a flagged term is a flagged term of `T`, `T^{T_B}`, `(T^{T_B})^T`
or `T^T`, hence positive if `T` has positive partial transpose. -/
lemma pT_flaggedTerm_posSemidef {T : Op₁ dA (d + 1)} (hT : T.PosSemidef)
    (hTB : (transposeB T).PosSemidef) (j : Fin n) (SA : Finset (Fin 1)) (SB : Finset (Fin n)) :
    (pT SA SB (flaggedTerm T j)).PosSemidef := by
  have key : ∃ T' : Op₁ dA (d + 1), T'.PosSemidef ∧
      pT SA SB (flaggedTerm T j) = flaggedTerm T' j := by
    by_cases hA : (0 : Fin 1) ∈ SA <;> by_cases hB : j ∈ SB
    · refine ⟨Tᵀ, hT.transpose, ?_⟩
      ext p q
      simp only [pT_apply, flaggedTerm_apply, flagInd_swapOn, transpose_apply,
        swapOn_apply_of_mem _ _ _ hA, swapOn_apply_of_mem _ _ _ hB]
    · refine ⟨(transposeB T)ᵀ, hTB.transpose, ?_⟩
      ext p q
      simp only [pT_apply, flaggedTerm_apply, flagInd_swapOn, transpose_apply,
        transposeB_apply, swapOn_apply_of_mem _ _ _ hA, swapOn_apply_of_not_mem _ _ _ hB]
    · refine ⟨transposeB T, hTB, ?_⟩
      ext p q
      simp only [pT_apply, flaggedTerm_apply, flagInd_swapOn, transposeB_apply,
        swapOn_apply_of_not_mem _ _ _ hA, swapOn_apply_of_mem _ _ _ hB]
    · refine ⟨T, hT, ?_⟩
      ext p q
      simp only [pT_apply, flaggedTerm_apply, flagInd_swapOn,
        swapOn_apply_of_not_mem _ _ _ hA, swapOn_apply_of_not_mem _ _ _ hB]
  obtain ⟨T', hT', heq⟩ := key
  rw [heq]
  exact flaggedTerm_posSemidef hT' j

lemma pT_flagged_posSemidef {T : Op₁ dA (d + 1)} (hT : T.PosSemidef)
    (hTB : (transposeB T).PosSemidef) (n : ℕ) (SA : Finset (Fin 1)) (SB : Finset (Fin n)) :
    (pT SA SB (flagged T n)).PosSemidef := by
  unfold flagged
  rw [pT_smul, pT_sum]
  exact PosSemidef.smul (posSemidef_sum _ fun j _ => pT_flaggedTerm_posSemidef hT hTB j SA SB)
    (inv_natCast_nonneg n)

/-- The block of the marginal of the flagged operator on `A ⊗ B₀` is `τ/n`. -/
lemma marginal_flagged_lift (τ : Op₁ dA d) (hn : 0 < n) (p₀ q₀ : Fin dA × Fin d) :
    marginal (0 : Fin 1) (⟨0, hn⟩ : Fin n) (flagged (liftOp τ) n) (liftIdx p₀) (liftIdx q₀) =
      (n : ℂ)⁻¹ * τ p₀ q₀ := by
  rw [marginal_apply_eq_sum_update]
  have hterm : ∀ (x : Fin 1 → Fin dA) (y : Fin n → Fin (d + 1)),
      (if x 0 = (liftIdx p₀).1 ∧ y ⟨0, hn⟩ = (liftIdx p₀).2 then
        flagged (liftOp τ) n (x, y)
          (Function.update x 0 (liftIdx q₀).1, Function.update y ⟨0, hn⟩ (liftIdx q₀).2)
        else 0) =
      (if x 0 = p₀.1 then (1 : ℂ) else 0) *
        (flagInd ⟨0, hn⟩ y *
          (if y ⟨0, hn⟩ = Fin.castSucc p₀.2 then (n : ℂ)⁻¹ * τ p₀ q₀ else 0)) := by
    intro x y
    by_cases hx : x 0 = p₀.1
    · by_cases hy : y ⟨0, hn⟩ = Fin.castSucc p₀.2
      · simp only [liftIdx, hx, hy, and_self, if_true, one_mul, flagged_apply]
        rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
        · simp only [flagInd_update, flagInd_mul_self, Function.update_self, hy,
            liftOp_castSucc]
          ring
        · intro j _ hj
          have h0 : flagInd j y = 0 := by
            unfold flagInd
            rw [if_neg]
            intro h
            have := h ⟨0, hn⟩ (Ne.symm hj)
            rw [hy] at this
            exact Fin.castSucc_ne_last _ this
          simp [h0]
        · simp
      · simp [liftIdx, hx, hy]
    · simp [liftIdx, hx]
  simp only [hterm]
  rw [← Finset.sum_mul_sum, ← (Equiv.funUnique (Fin 1) (Fin dA)).symm.sum_comp]
  have h1 : ∑ i : Fin dA, (if ((Equiv.funUnique (Fin 1) (Fin dA)).symm i) 0 = p₀.1
      then (1 : ℂ) else 0) = 1 := by
    have : ∀ i : Fin dA, ((Equiv.funUnique (Fin 1) (Fin dA)).symm i) 0 = i := fun _ => rfl
    simp [this]
  have h2 := sum_flagInd (d := d) (⟨0, hn⟩ : Fin n)
    (fun k => if k = Fin.castSucc p₀.2 then (n : ℂ)⁻¹ * τ p₀ q₀ else 0)
  rw [h1, one_mul, h2]
  simp

/-! ### The lower bound from a witness -/

/-- **Proposition 6, lower bound, from a witness.** Let `τ` be a state on `A ⊗ B₀` with
positive partial transpose and let `W₀` be block-positive with `-1 ≤ W₀ ≤ 1`. Then for every
`n ≥ 1` the flagged state on `A ⊗ B^{⊗n}`, `B = B₀ ⊕ ℂ|e⟩`, is a permutation-invariant
extension, PPT across every cut, of a state at trace-norm distance at least `-Tr(W₀τ)/n` from
the separable states. -/
theorem perm_lower_of_witness (τ W₀ : Op₁ dA d) (hτ : IsState τ)
    (hppt : (transposeB τ).PosSemidef) (h₁ : (1 - W₀).PosSemidef) (h₂ : (1 + W₀).PosSemidef)
    (hbp : ∀ (u : Fin dA → ℂ) (v : Fin d → ℂ), 0 ≤ pW W₀ u v) (n : ℕ) (hn : 1 ≤ n) :
    DeltaGE (Dperm dA (d + 1) 1 n) (-((W₀ * τ).trace).re / (n : ℝ)) := by
  have hT : (liftOp τ).PosSemidef := liftOp_posSemidef hτ.1
  have hTB : (transposeB (liftOp τ)).PosSemidef := by
    rw [transposeB_liftOp]; exact liftOp_posSemidef hppt
  have hXpsd : (flagged (liftOp τ) n).PosSemidef := flagged_posSemidef hT n
  have hext : IsPermExtension
      (marginal (⟨0, Nat.one_pos⟩ : Fin 1) (⟨0, hn⟩ : Fin n) (flagged (liftOp τ) n))
      (flagged (liftOp τ) n) :=
    ⟨Nat.one_pos, hn, ⟨hXpsd, by rw [trace_flagged _ hn, trace_liftOp, hτ.2]⟩,
      flagged_isPermInvariant _ n, rfl⟩
  refine ⟨_, ⟨_, hext, fun SA SB => pT_flagged_posSemidef hT hTB n SA SB⟩, fun σ hσ => ?_⟩
  have hW1 : (1 - liftOp W₀).PosSemidef := by
    rw [one_sub_liftOp]; exact (liftOp_posSemidef h₁).add flagProj_posSemidef
  have hW2 : (1 + liftOp W₀).PosSemidef := by
    rw [one_add_liftOp]; exact (liftOp_posSemidef h₂).add flagProj_posSemidef
  have hbp' : ∀ (u : Fin dA → ℂ) (v : Fin (d + 1) → ℂ), 0 ≤ pW (liftOp W₀) u v := fun u v => by
    rw [pW_liftOp]; exact hbp _ _
  have hbound := le_traceNorm_sub_of_witness hW1 hW2 hbp'
    (marginal_posSemidef (⟨0, Nat.one_pos⟩ : Fin 1) (⟨0, hn⟩ : Fin n) hXpsd).isHermitian hσ
  have hsub : (marginal (⟨0, Nat.one_pos⟩ : Fin 1) (⟨0, hn⟩ : Fin n)
      (flagged (liftOp τ) n)).submatrix liftIdx liftIdx = ((n : ℂ)⁻¹) • τ := by
    ext p₀ q₀
    exact marginal_flagged_lift τ hn p₀ q₀
  have htr : (liftOp W₀ * marginal (⟨0, Nat.one_pos⟩ : Fin 1) (⟨0, hn⟩ : Fin n)
      (flagged (liftOp τ) n)).trace = (n : ℂ)⁻¹ * (W₀ * τ).trace := by
    rw [trace_liftOp_mul, hsub, Matrix.mul_smul, trace_smul, smul_eq_mul]
  rw [htr] at hbound
  have hre : ((n : ℂ)⁻¹ * (W₀ * τ).trace).re = ((W₀ * τ).trace).re / (n : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    field_simp
  rw [hre] at hbound
  rw [neg_div]
  exact hbound

end PPTBose
