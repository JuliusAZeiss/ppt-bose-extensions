import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.LocallyConvex.Separation
import PPTBose.Witness
import PPTBose.Marginal
import PPTBose.ChoiLam

/-!
# Semidefinite duality for the all-cuts PPT hierarchy (operator side of Lemma 13)

Let `P` be the projector onto `Sym^a(A) ⊗ Sym^b(B)` (`symP`) and let `Ṽ` act as `V` on
`A_1 B_1` and as the identity on the other copies (`liftV`). The proof of Lemma 13 in the
paper uses the dual semidefinite program: for `t` below the minimum `μ` of `Tr(Vρ)` over
`D^all_{a,b}` there are operators `Y_S ⪰ 0`, one for every cut `S`, with

`P (Ṽ - t) P = ∑_S P Y_S^{T_S} P`.

The paper obtains this from Slater's condition and strong duality. Here it is proved directly
with the Hahn–Banach theorem (`exists_dual_decomposition`): the operators `M` whose Hermitian
part satisfies `P M P = ∑_S P Y_S^{T_S} P` form a convex cone `dualCone` with the identity in
its interior; a functional separating `Ṽ - t` from this cone is given by a Hermitian operator
`X = P X P` whose partial transposes are all positive, that is, by a multiple of a feasible
point of the primal program, and this contradicts `t < μ`.
-/

open scoped ComplexOrder
open Matrix

-- Finiteness and decidability assumptions are stated once per section; a few lemmas do not
-- need all of them.
set_option linter.unusedSectionVars false

noncomputable section

namespace PPTBose

variable {dA dB a b : ℕ}

/-! ### The projector onto `Sym^a(A) ⊗ Sym^b(B)` -/

/-- Pairs of a permutation of the copies of `A` and a permutation of the copies of `B`. -/
abbrev PermPair (a b : ℕ) := Equiv.Perm (Fin a) × Equiv.Perm (Fin b)

/-- The action of a pair of permutations on a pair of configurations. -/
def permAct (σ : PermPair a b) (p : (Fin a → Fin dA) × (Fin b → Fin dB)) :
    (Fin a → Fin dA) × (Fin b → Fin dB) :=
  (p.1 ∘ σ.1, p.2 ∘ σ.2)

lemma permAct_mul (σ τ : PermPair a b) (p : (Fin a → Fin dA) × (Fin b → Fin dB)) :
    permAct (σ * τ) p = permAct τ (permAct σ p) := rfl

lemma permAct_inv_permAct (σ : PermPair a b) (p : (Fin a → Fin dA) × (Fin b → Fin dB)) :
    permAct σ⁻¹ (permAct σ p) = p := by
  rw [← permAct_mul, mul_inv_cancel]
  rfl

lemma permAct_permAct_inv (σ : PermPair a b) (p : (Fin a → Fin dA) × (Fin b → Fin dB)) :
    permAct σ (permAct σ⁻¹ p) = p := by
  rw [← permAct_mul, inv_mul_cancel]
  rfl

/-- The projector onto `Sym^a(A) ⊗ Sym^b(B)`: the average of all permutations of the copies. -/
def symP (dA dB a b : ℕ) : Op dA dB a b :=
  Matrix.of fun p q => ((Fintype.card (PermPair a b) : ℂ))⁻¹ *
    ∑ σ : PermPair a b, if q = permAct σ p then 1 else 0

lemma card_permPair_ne_zero (a b : ℕ) : ((Fintype.card (PermPair a b) : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

lemma symP_mulVec (w : (Fin a → Fin dA) × (Fin b → Fin dB) → ℂ)
    (p : (Fin a → Fin dA) × (Fin b → Fin dB)) :
    (symP dA dB a b *ᵥ w) p =
      ((Fintype.card (PermPair a b) : ℂ))⁻¹ * ∑ σ : PermPair a b, w (permAct σ p) := by
  simp only [mulVec, dotProduct, symP, of_apply, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp

lemma symP_permAct_left (τ : PermPair a b) (p q : (Fin a → Fin dA) × (Fin b → Fin dB)) :
    symP dA dB a b (permAct τ p) q = symP dA dB a b p q := by
  simp only [symP, of_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) fun σ => if q = permAct σ p then (1 : ℂ) else 0

lemma symP_symm (p q : (Fin a → Fin dA) × (Fin b → Fin dB)) :
    symP dA dB a b q p = symP dA dB a b p q := by
  simp only [symP, of_apply]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv (PermPair a b))]
  refine Finset.sum_congr rfl fun σ _ => if_congr ?_ rfl rfl
  constructor
  · intro h
    rw [h, Equiv.inv_apply, permAct_permAct_inv]
  · intro h
    rw [h, Equiv.inv_apply, permAct_inv_permAct]

lemma star_symP (p q : (Fin a → Fin dA) × (Fin b → Fin dB)) :
    star (symP dA dB a b p q) = symP dA dB a b p q := by
  simp only [symP, of_apply, star_mul', star_inv₀, star_natCast, star_sum]
  congr 2
  funext σ
  split_ifs <;> simp

lemma symP_isHermitian : (symP dA dB a b).IsHermitian := by
  ext p q
  rw [conjTranspose_apply, star_symP, symP_symm]

lemma symP_mul_symP : symP dA dB a b * symP dA dB a b = symP dA dB a b := by
  ext p q
  have h := symP_mulVec (fun r => symP dA dB a b r q) p
  have hmul : (symP dA dB a b * symP dA dB a b) p q =
      (symP dA dB a b *ᵥ fun r => symP dA dB a b r q) p := rfl
  rw [hmul, h]
  simp only [symP_permAct_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (card_permPair_ne_zero a b), one_mul]

/-- Symmetric vectors are fixed by the projector. -/
lemma symP_mulVec_of_isSymVec {w : (Fin a → Fin dA) × (Fin b → Fin dB) → ℂ} (hw : IsSymVec w) :
    symP dA dB a b *ᵥ w = w := by
  funext p
  rw [symP_mulVec]
  have h : ∀ σ : PermPair a b, w (permAct σ p) = w p := fun σ => hw σ.1 σ.2 p
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (card_permPair_ne_zero a b), one_mul]

/-- The range of `P Z` lies in `Sym^a(A) ⊗ Sym^b(B)`. -/
lemma isBose_symP_mul (Z : Op dA dB a b) : IsBose (symP dA dB a b * Z) := by
  rw [isBose_iff]
  intro σ₁ σ₂ p q
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show (p.1 ∘ σ₁, p.2 ∘ σ₂) = permAct (σ₁, σ₂) p from rfl, symP_permAct_left]

/-! ### Hermitian parts -/

section herm

variable {n : Type*} [Fintype n]

/-- The Hermitian part `(M + M†)/2`. -/
def hermPart (M : Matrix n n ℂ) : Matrix n n ℂ := (2⁻¹ : ℂ) • (M + Mᴴ)

lemma hermPart_isHermitian (M : Matrix n n ℂ) : (hermPart M).IsHermitian := by
  unfold hermPart IsHermitian
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  simp

lemma hermPart_of_isHermitian {M : Matrix n n ℂ} (h : M.IsHermitian) : hermPart M = M := by
  unfold hermPart
  rw [h.eq, ← two_smul ℂ M, smul_smul]
  norm_num

lemma hermPart_add (M N : Matrix n n ℂ) : hermPart (M + N) = hermPart M + hermPart N := by
  unfold hermPart
  rw [conjTranspose_add, ← smul_add]
  congr 1
  abel

lemma hermPart_neg (M : Matrix n n ℂ) : hermPart (-M) = -hermPart M := by
  unfold hermPart
  rw [conjTranspose_neg, ← neg_add, smul_neg]

lemma hermPart_smul_real (c : ℝ) (M : Matrix n n ℂ) :
    hermPart ((c : ℂ) • M) = (c : ℂ) • hermPart M := by
  unfold hermPart
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, smul_comm]

lemma hermPart_sub_self_anti (M : Matrix n n ℂ) : hermPart (M - hermPart M) = 0 := by
  have h : hermPart (hermPart M) = hermPart M := hermPart_of_isHermitian (hermPart_isHermitian M)
  rw [sub_eq_add_neg, hermPart_add, hermPart_neg, h, add_neg_cancel]

/-- For Hermitian `H`, `Re Tr(G H)` only depends on the Hermitian part of `G`. -/
lemma re_trace_hermPart_mul (G : Matrix n n ℂ) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ((hermPart G * H).trace).re = ((G * H).trace).re := by
  have h1 : (Gᴴ * H).trace = star ((G * H).trace) := by
    rw [← trace_conjTranspose, conjTranspose_mul, hH.eq, trace_mul_comm]
  unfold hermPart
  rw [Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, h1, smul_eq_mul]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.inv_re, Complex.inv_im]
  norm_num
  ring

end herm

/-- `(X^{T_S})† = (X†)^{T_S}`. -/
lemma pT_conjTranspose (S₁ : Finset (Fin a)) (S₂ : Finset (Fin b)) (X : Op dA dB a b) :
    (pT S₁ S₂ X)ᴴ = pT S₁ S₂ Xᴴ := by
  ext p q
  simp [conjTranspose_apply]

lemma pT_isHermitian (S₁ : Finset (Fin a)) (S₂ : Finset (Fin b)) {X : Op dA dB a b}
    (hX : X.IsHermitian) : (pT S₁ S₂ X).IsHermitian := by
  unfold IsHermitian
  rw [pT_conjTranspose, hX.eq]

lemma pT_zero (S₁ : Finset (Fin a)) (S₂ : Finset (Fin b)) :
    pT S₁ S₂ (0 : Op dA dB a b) = 0 := by
  ext p q
  simp

/-- The partial transpose is self-adjoint for the trace pairing:
`Tr(X Y^{T_S}) = Tr(X^{T_S} Y)`. -/
lemma trace_mul_pT (S₁ : Finset (Fin a)) (S₂ : Finset (Fin b)) (X Y : Op dA dB a b) :
    (X * pT S₁ S₂ Y).trace = (pT S₁ S₂ X * Y).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, pT_apply]
  -- reindex the double sum by the involution `(p, q) ↦ (swap p q, swap q p)`
  let e : ((Fin a → Fin dA) × (Fin b → Fin dB)) × ((Fin a → Fin dA) × (Fin b → Fin dB)) ≃
      ((Fin a → Fin dA) × (Fin b → Fin dB)) × ((Fin a → Fin dA) × (Fin b → Fin dB)) :=
    { toFun := fun pq => ((swapOn S₁ pq.1.1 pq.2.1, swapOn S₂ pq.1.2 pq.2.2),
        (swapOn S₁ pq.2.1 pq.1.1, swapOn S₂ pq.2.2 pq.1.2))
      invFun := fun pq => ((swapOn S₁ pq.1.1 pq.2.1, swapOn S₂ pq.1.2 pq.2.2),
        (swapOn S₁ pq.2.1 pq.1.1, swapOn S₂ pq.2.2 pq.1.2))
      left_inv := by
        rintro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩
        simp
      right_inv := by
        rintro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩
        simp }
  have hL : (∑ p, ∑ q, X p q *
      Y (swapOn S₁ q.1 p.1, swapOn S₂ q.2 p.2) (swapOn S₁ p.1 q.1, swapOn S₂ p.2 q.2)) =
      ∑ pq : ((Fin a → Fin dA) × (Fin b → Fin dB)) × ((Fin a → Fin dA) × (Fin b → Fin dB)),
        X pq.1 pq.2 * Y (swapOn S₁ pq.2.1 pq.1.1, swapOn S₂ pq.2.2 pq.1.2)
          (swapOn S₁ pq.1.1 pq.2.1, swapOn S₂ pq.1.2 pq.2.2) :=
    (Fintype.sum_prod_type' (fun p q : (Fin a → Fin dA) × (Fin b → Fin dB) => X p q *
      Y (swapOn S₁ q.1 p.1, swapOn S₂ q.2 p.2) (swapOn S₁ p.1 q.1, swapOn S₂ p.2 q.2))).symm
  have hR : (∑ p, ∑ q, X (swapOn S₁ p.1 q.1, swapOn S₂ p.2 q.2)
      (swapOn S₁ q.1 p.1, swapOn S₂ q.2 p.2) * Y q p) =
      ∑ pq : ((Fin a → Fin dA) × (Fin b → Fin dB)) × ((Fin a → Fin dA) × (Fin b → Fin dB)),
        X (swapOn S₁ pq.1.1 pq.2.1, swapOn S₂ pq.1.2 pq.2.2)
          (swapOn S₁ pq.2.1 pq.1.1, swapOn S₂ pq.2.2 pq.1.2) * Y pq.2 pq.1 :=
    (Fintype.sum_prod_type' (fun p q : (Fin a → Fin dA) × (Fin b → Fin dB) =>
      X (swapOn S₁ p.1 q.1, swapOn S₂ p.2 q.2) (swapOn S₁ q.1 p.1, swapOn S₂ q.2 p.2) *
        Y q p)).symm
  rw [hL, hR, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun pq => ?_
  intro _
  simp [e]

/-! ### Positivity near the identity -/

section near

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Hermitian matrix whose entries differ from those of the identity by at most `ε`, where
`ε` times the dimension is at most `1`, is positive semidefinite. -/
lemma posSemidef_of_near_one {H : Matrix n n ℂ} (hH : H.IsHermitian) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε * (Fintype.card n : ℝ) ≤ 1)
    (h : ∀ p q, ‖H p q - (1 : Matrix n n ℂ) p q‖ ≤ ε) : H.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (hH.im_star_dotProduct_mulVec_self x).symm⟩
  set E : Matrix n n ℂ := H - 1 with hE
  have hHE : H = 1 + E := by rw [hE]; abel
  have h1 : star x ⬝ᵥ (H *ᵥ x) = star x ⬝ᵥ x + star x ⬝ᵥ (E *ᵥ x) := by
    rw [hHE, add_mulVec, one_mulVec, dotProduct_add]
  have h2 : ‖star x ⬝ᵥ (E *ᵥ x)‖ ≤ ε * (∑ p, ‖x p‖) ^ 2 := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    calc ‖∑ p, ∑ q, star (x p) * (E p q * x q)‖
        ≤ ∑ p, ∑ q, ‖star (x p) * (E p q * x q)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
      _ ≤ ∑ p, ∑ q, ‖x p‖ * (ε * ‖x q‖) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
          rw [norm_mul, norm_mul, norm_star]
          have hpq : ‖E p q‖ ≤ ε := h p q
          gcongr
      _ = ε * (∑ p, ‖x p‖) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
  have h3 : (∑ p, ‖x p‖) ^ 2 ≤ (Fintype.card n : ℝ) * ∑ p, ‖x p‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset n)) (f := fun p => ‖x p‖)
    simpa using this
  have h4 : (star x ⬝ᵥ x).re = ∑ p, ‖x p‖ ^ 2 := by
    rw [star_dotProduct_self, Complex.ofReal_re]
  have hsum : 0 ≤ ∑ p, ‖x p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 := (Complex.abs_re_le_norm _).trans h2
  have h6 : ε * (∑ p, ‖x p‖) ^ 2 ≤ ∑ p, ‖x p‖ ^ 2 :=
    calc ε * (∑ p, ‖x p‖) ^ 2 ≤ ε * ((Fintype.card n : ℝ) * ∑ p, ‖x p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hε0
      _ = (ε * (Fintype.card n : ℝ)) * ∑ p, ‖x p‖ ^ 2 := by ring
      _ ≤ 1 * ∑ p, ‖x p‖ ^ 2 := mul_le_mul_of_nonneg_right hε hsum
      _ = ∑ p, ‖x p‖ ^ 2 := one_mul _
  have h7 := abs_le.mp h5
  rw [h1, Complex.add_re, h4]
  linarith [h7.1]

lemma real_smul_eq (c : ℝ) (M : Matrix n n ℂ) : c • M = (c : ℂ) • M := by
  ext i j
  simp

end near

/-! ### The cone of dual certificates -/

lemma symP_mul_mul_isHermitian {M : Op dA dB a b} (hM : M.IsHermitian) :
    (symP dA dB a b * M * symP dA dB a b).IsHermitian := by
  have h := isHermitian_conjTranspose_mul_mul (symP dA dB a b) hM
  rwa [symP_isHermitian.eq] at h

lemma symP_mul_symP_mul (M : Op dA dB a b) :
    symP dA dB a b * (symP dA dB a b * M * symP dA dB a b) * symP dA dB a b =
      symP dA dB a b * M * symP dA dB a b := by
  have h : symP dA dB a b * (symP dA dB a b * M * symP dA dB a b) * symP dA dB a b =
      (symP dA dB a b * symP dA dB a b) * M * (symP dA dB a b * symP dA dB a b) := by
    simp only [Matrix.mul_assoc]
  rw [h, symP_mul_symP]

/-- The operators `M` whose Hermitian part satisfies `P M P = ∑_S P Y_S^{T_S} P` for some
positive semidefinite operators `Y_S`, one for every cut `S`. -/
def dualCone (dA dB a b : ℕ) : Set (Op dA dB a b) :=
  {M | ∃ Y : Finset (Fin a) × Finset (Fin b) → Op dA dB a b, (∀ S, (Y S).PosSemidef) ∧
    symP dA dB a b * hermPart M * symP dA dB a b =
      ∑ S, symP dA dB a b * pT S.1 S.2 (Y S) * symP dA dB a b}

lemma dualCone_add {M N : Op dA dB a b} (hM : M ∈ dualCone dA dB a b)
    (hN : N ∈ dualCone dA dB a b) : M + N ∈ dualCone dA dB a b := by
  obtain ⟨Y, hY, hYe⟩ := hM
  obtain ⟨Z, hZ, hZe⟩ := hN
  refine ⟨fun S => Y S + Z S, fun S => (hY S).add (hZ S), ?_⟩
  rw [hermPart_add, Matrix.mul_add, Matrix.add_mul, hYe, hZe, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [pT_add, Matrix.mul_add, Matrix.add_mul]

lemma dualCone_smul {M : Op dA dB a b} (hM : M ∈ dualCone dA dB a b) {c : ℝ} (hc : 0 ≤ c) :
    c • M ∈ dualCone dA dB a b := by
  obtain ⟨Y, hY, hYe⟩ := hM
  have hc' : (0 : ℂ) ≤ (c : ℂ) := Complex.zero_le_real.mpr hc
  refine ⟨fun S => (c : ℂ) • Y S, fun S => (hY S).smul hc', ?_⟩
  rw [real_smul_eq, hermPart_smul_real, Matrix.mul_smul, Matrix.smul_mul, hYe, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [pT_smul, Matrix.mul_smul, Matrix.smul_mul]

lemma convex_dualCone : Convex ℝ (dualCone dA dB a b) := fun _ hM _ hN _ _ hs ht _ =>
  dualCone_add (dualCone_smul hM hs) (dualCone_smul hN ht)

/-- Operators whose Hermitian part is annihilated by `P · P` lie in the cone. -/
lemma mem_dualCone_of_eq_zero {M : Op dA dB a b}
    (h : symP dA dB a b * hermPart M * symP dA dB a b = 0) : M ∈ dualCone dA dB a b :=
  ⟨fun _ => 0, fun _ => PosSemidef.zero, by simp [h, pT_zero]⟩

/-- `Y^{T_S}` lies in the cone for `Y ⪰ 0`. -/
lemma pT_mem_dualCone (S₁ : Finset (Fin a)) (S₂ : Finset (Fin b)) {Y : Op dA dB a b}
    (hY : Y.PosSemidef) : pT S₁ S₂ Y ∈ dualCone dA dB a b := by
  classical
  refine ⟨fun S => if S = (S₁, S₂) then Y else 0, fun S => ?_, ?_⟩
  · show PosSemidef (if S = (S₁, S₂) then Y else 0)
    split_ifs
    · exact hY
    · exact PosSemidef.zero
  · rw [hermPart_of_isHermitian (pT_isHermitian S₁ S₂ hY.isHermitian),
      Finset.sum_eq_single (S₁, S₂)]
    · simp
    · intro S _ hS
      simp [hS, pT_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The identity is an interior point of the cone. -/
lemma one_mem_interior_dualCone : (1 : Op dA dB a b) ∈ interior (dualCone dA dB a b) := by
  classical
  set N : ℝ := (Fintype.card ((Fin a → Fin dA) × (Fin b → Fin dB)) : ℝ) with hN
  have hNnn : 0 ≤ N := Nat.cast_nonneg _
  set ε : ℝ := 1 / (N + 1) with hε
  have hεpos : 0 < ε := by positivity
  have hεN : ε * N ≤ 1 := by
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  set U : Set (Op dA dB a b) :=
    ⋂ p, ⋂ q, {M | ‖M p q - (1 : Op dA dB a b) p q‖ < ε} with hU
  have hUopen : IsOpen U := by
    refine isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun q => ?_
    have hc : Continuous fun M : Op dA dB a b => ‖M p q - (1 : Op dA dB a b) p q‖ :=
      ((continuous_id.matrix_elem p q).sub continuous_const).norm
    exact isOpen_lt hc continuous_const
  have h1U : (1 : Op dA dB a b) ∈ U := by
    simp only [hU, Set.mem_iInter, Set.mem_setOf_eq, sub_self, norm_zero]
    exact fun _ _ => hεpos
  refine interior_maximal ?_ hUopen h1U
  intro M hM
  simp only [hU, Set.mem_iInter, Set.mem_setOf_eq] at hM
  have hpsd : (hermPart M).PosSemidef := by
    refine posSemidef_of_near_one (hermPart_isHermitian M) hεpos.le hεN fun p q => ?_
    have h1' : star ((1 : Op dA dB a b) q p) = (1 : Op dA dB a b) p q := by
      rw [Matrix.one_apply, Matrix.one_apply]
      by_cases hpq : p = q
      · simp [hpq]
      · simp [hpq, Ne.symm hpq]
    have h1 : hermPart M p q - (1 : Op dA dB a b) p q =
        (2⁻¹ : ℂ) * ((M p q - (1 : Op dA dB a b) p q) +
          star (M q p - (1 : Op dA dB a b) q p)) := by
      simp only [hermPart, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, smul_eq_mul,
        star_sub, h1']
      ring
    rw [h1, norm_mul]
    have h2 : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by
      rw [norm_inv, Complex.norm_ofNat]
    have h3 : ‖(M p q - (1 : Op dA dB a b) p q) + star (M q p - (1 : Op dA dB a b) q p)‖ ≤
        ε + ε :=
      (norm_add_le _ _).trans (add_le_add (hM p q).le (by rw [norm_star]; exact (hM q p).le))
    rw [h2]
    linarith
  refine ⟨fun S => if S = (∅, ∅) then hermPart M else 0, fun S => ?_, ?_⟩
  · show PosSemidef (if S = (∅, ∅) then hermPart M else 0)
    split_ifs
    · exact hpsd
    · exact PosSemidef.zero
  · rw [Finset.sum_eq_single (∅, ∅)]
    · simp
    · intro S _ hS
      simp [hS, pT_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- A point outside the cone is separated from it by a functional `M ↦ Re Tr(G M)`. -/
lemma exists_separating_matrix {M₀ : Op dA dB a b} (hM₀ : M₀ ∉ dualCone dA dB a b) :
    ∃ G : Op dA dB a b, (∀ M ∈ dualCone dA dB a b, 0 ≤ ((G * M).trace).re) ∧
      ((G * M₀).trace).re ≤ 0 ∧ ((G * M₀).trace).re < ((G * 1).trace).re := by
  haveI : LocallyConvexSpace ℝ (Op dA dB a b) :=
    inferInstanceAs (LocallyConvexSpace ℝ
      ((Fin a → Fin dA) × (Fin b → Fin dB) → (Fin a → Fin dA) × (Fin b → Fin dB) → ℂ))
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point
    (convex_dualCone (dA := dA) (dB := dB) (a := a) (b := b)).interior isOpen_interior
    (fun h => hM₀ (interior_subset h))
  -- the interior is stable under adding elements of the cone and under positive scaling
  have hadd : ∀ M ∈ dualCone dA dB a b, M + 1 ∈ interior (dualCone dA dB a b) := by
    intro M hM
    have hopen : IsOpen ((fun X : Op dA dB a b => X - M) ⁻¹' interior (dualCone dA dB a b)) :=
      isOpen_interior.preimage (continuous_id.sub continuous_const)
    have hsub : (fun X : Op dA dB a b => X - M) ⁻¹' interior (dualCone dA dB a b) ⊆
        dualCone dA dB a b := by
      intro X hX
      have h1 := dualCone_add hM (interior_subset hX)
      simpa using h1
    exact interior_maximal hsub hopen (by simpa using one_mem_interior_dualCone)
  have hsmul : ∀ k : ℝ, 0 < k → k • (1 : Op dA dB a b) ∈ interior (dualCone dA dB a b) := by
    intro k hk
    have hopen : IsOpen ((fun X : Op dA dB a b => k⁻¹ • X) ⁻¹'
        interior (dualCone dA dB a b)) :=
      isOpen_interior.preimage (continuous_const_smul k⁻¹)
    have hsub : (fun X : Op dA dB a b => k⁻¹ • X) ⁻¹' interior (dualCone dA dB a b) ⊆
        dualCone dA dB a b := by
      intro X hX
      have h1 := dualCone_smul (interior_subset hX) hk.le
      rwa [smul_smul, mul_inv_cancel₀ hk.ne', one_smul] at h1
    refine interior_maximal hsub hopen ?_
    show k⁻¹ • k • (1 : Op dA dB a b) ∈ interior (dualCone dA dB a b)
    rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    exact one_mem_interior_dualCone
  have hle : ∀ M ∈ dualCone dA dB a b, f M ≤ 0 := by
    intro M hM
    by_contra hpos
    push_neg at hpos
    have hkpos : 0 < (|f M₀ - f 1| + 1) / f M := by positivity
    have h1 := hf _ (hadd _ (dualCone_smul hM hkpos.le))
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at h1
    have := le_abs_self (f M₀ - f 1)
    linarith
  have h1lt : f 1 < f M₀ := by
    have := hf _ (hsmul 1 one_pos)
    rwa [one_smul] at this
  have h0le : 0 ≤ f M₀ := by
    by_contra hneg
    push_neg at hneg
    have hf1 : f 1 ≤ 0 := hle 1 (interior_subset one_mem_interior_dualCone)
    have hden : 0 < -f 1 + 1 := by linarith
    have hkpos : 0 < -f M₀ / (-f 1 + 1) := div_pos (by linarith) hden
    have h1 := hf _ (hsmul _ hkpos)
    rw [map_smul, smul_eq_mul] at h1
    have h2 : -f M₀ / (-f 1 + 1) * (-f 1 + 1) = -f M₀ := div_mul_cancel₀ _ hden.ne'
    nlinarith
  obtain ⟨H, hH⟩ := exists_matrix_of_real_functional (f : Op dA dB a b →ₗ[ℝ] ℝ)
  have hH' : ∀ σ : Op dA dB a b, f σ = ((H * σ).trace).re := fun σ => hH σ
  refine ⟨-H, fun M hM => ?_, ?_, ?_⟩
  · have := hle M hM
    rw [hH'] at this
    rw [Matrix.neg_mul, trace_neg, Complex.neg_re]
    linarith
  · rw [hH'] at h0le
    rw [Matrix.neg_mul, trace_neg, Complex.neg_re]
    linarith
  · rw [hH', hH'] at h1lt
    rw [Matrix.neg_mul, trace_neg, Complex.neg_re, Matrix.neg_mul, trace_neg, Complex.neg_re]
    linarith

/-- A Hermitian operator outside the cone is nonpositive on some nonzero point of the primal
cone: a Hermitian operator `X = P X P` all of whose partial transposes are positive. -/
lemma exists_primal_of_not_mem_dualCone {M₀ : Op dA dB a b} (hH₀ : M₀.IsHermitian)
    (hM₀ : M₀ ∉ dualCone dA dB a b) :
    ∃ X : Op dA dB a b, X.IsHermitian ∧ IsBose X ∧
      (∀ (S₁ : Finset (Fin a)) (S₂ : Finset (Fin b)), (pT S₁ S₂ X).PosSemidef) ∧
      ((X * M₀).trace).re ≤ 0 ∧ ((X * M₀).trace).re < (X.trace).re := by
  obtain ⟨G, hG, hG0, hG1⟩ := exists_separating_matrix hM₀
  have hXH : (symP dA dB a b * hermPart G * symP dA dB a b).IsHermitian :=
    symP_mul_mul_isHermitian (hermPart_isHermitian G)
  -- the functional vanishes on Hermitian operators annihilated by `P · P`
  have hzero : ∀ N : Op dA dB a b, N.IsHermitian →
      symP dA dB a b * N * symP dA dB a b = 0 → ((G * N).trace).re = 0 := by
    intro N hN hPN
    have h1 := hG N (mem_dualCone_of_eq_zero (by rw [hermPart_of_isHermitian hN]; exact hPN))
    have h2 := hG (-N) (mem_dualCone_of_eq_zero (by
      rw [hermPart_neg, hermPart_of_isHermitian hN, Matrix.mul_neg, Matrix.neg_mul, hPN,
        neg_zero]))
    rw [Matrix.mul_neg, trace_neg, Complex.neg_re] at h2
    linarith
  -- the functional in terms of `X = P G P`
  have hval : ∀ N : Op dA dB a b, N.IsHermitian →
      (((symP dA dB a b * hermPart G * symP dA dB a b) * N).trace).re = ((G * N).trace).re := by
    intro N hN
    have hPNP : (symP dA dB a b * N * symP dA dB a b).IsHermitian := symP_mul_mul_isHermitian hN
    have e1 : symP dA dB a b * hermPart G * symP dA dB a b * N =
        symP dA dB a b * (hermPart G * symP dA dB a b * N) := by
      simp only [Matrix.mul_assoc]
    have e2 : hermPart G * (symP dA dB a b * N * symP dA dB a b) =
        hermPart G * symP dA dB a b * N * symP dA dB a b := by
      simp only [Matrix.mul_assoc]
    have h1 : ((symP dA dB a b * hermPart G * symP dA dB a b) * N).trace =
        (hermPart G * (symP dA dB a b * N * symP dA dB a b)).trace := by
      rw [e1, e2, trace_mul_comm]
    rw [h1, re_trace_hermPart_mul G hPNP]
    have h2 := hzero (N - symP dA dB a b * N * symP dA dB a b) (hN.sub hPNP) (by
      rw [Matrix.mul_sub, Matrix.sub_mul, symP_mul_symP_mul, sub_self])
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at h2
    linarith
  refine ⟨symP dA dB a b * hermPart G * symP dA dB a b, hXH, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc]
    exact isBose_symP_mul _
  · intro S₁ S₂
    refine PosSemidef.of_dotProduct_mulVec_nonneg (pT_isHermitian S₁ S₂ hXH) fun x => ?_
    rw [Complex.nonneg_iff]
    refine ⟨?_, ((pT_isHermitian S₁ S₂ hXH).im_star_dotProduct_mulVec_self x).symm⟩
    have hproj : (proj x).PosSemidef := posSemidef_vecMulVec_self_star x
    rw [← trace_mul_proj, ← trace_mul_pT,
      hval _ (pT_isHermitian S₁ S₂ hproj.isHermitian)]
    exact hG _ (pT_mem_dualCone S₁ S₂ hproj)
  · rw [hval M₀ hH₀]
    exact hG0
  · have h1 := hval 1 isHermitian_one
    rw [Matrix.mul_one] at h1
    rw [hval M₀ hH₀, h1]
    exact hG1

/-! ### The operator `V ⊗ 1` -/

/-- `V` acting on the copies `A_{i₀} B_{j₀}`, tensored with the identity on the other
copies. -/
def liftV (i₀ : Fin a) (j₀ : Fin b) (V : Op₁ dA dB) : Op dA dB a b :=
  Matrix.of fun p q =>
    if (∀ i, i ≠ i₀ → p.1 i = q.1 i) ∧ (∀ j, j ≠ j₀ → p.2 j = q.2 j) then
      V (p.1 i₀, p.2 j₀) (q.1 i₀, q.2 j₀) else 0

lemma liftV_isHermitian (i₀ : Fin a) (j₀ : Fin b) {V : Op₁ dA dB} (hV : V.IsHermitian) :
    (liftV i₀ j₀ V).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, liftV, of_apply]
  by_cases h : (∀ i, i ≠ i₀ → p.1 i = q.1 i) ∧ (∀ j, j ≠ j₀ → p.2 j = q.2 j)
  · have h' : (∀ i, i ≠ i₀ → q.1 i = p.1 i) ∧ (∀ j, j ≠ j₀ → q.2 j = p.2 j) :=
      ⟨fun i hi => (h.1 i hi).symm, fun j hj => (h.2 j hj).symm⟩
    rw [if_pos h, if_pos h']
    exact hV.apply _ _
  · have h' : ¬((∀ i, i ≠ i₀ → q.1 i = p.1 i) ∧ (∀ j, j ≠ j₀ → q.2 j = p.2 j)) := fun h' =>
      h ⟨fun i hi => (h'.1 i hi).symm, fun j hj => (h'.2 j hj).symm⟩
    rw [if_neg h, if_neg h', star_zero]

/-- A sum over the configurations that agree with `Q` outside the copies `i₀`, `j₀` is a sum
over the labels of these two copies. -/
lemma sum_agree (i₀ : Fin a) (j₀ : Fin b) (Q : (Fin a → Fin dA) × (Fin b → Fin dB))
    (F : (Fin a → Fin dA) × (Fin b → Fin dB) → ℂ) :
    ∑ P : (Fin a → Fin dA) × (Fin b → Fin dB),
      (if (∀ i, i ≠ i₀ → P.1 i = Q.1 i) ∧ (∀ j, j ≠ j₀ → P.2 j = Q.2 j) then F P else 0) =
      ∑ p : Fin dA × Fin dB, F (Function.update Q.1 i₀ p.1, Function.update Q.2 j₀ p.2) := by
  symm
  refine Fintype.sum_of_injective
    (fun p : Fin dA × Fin dB => (Function.update Q.1 i₀ p.1, Function.update Q.2 j₀ p.2))
    ?_ _ _ ?_ ?_
  · intro p p' h
    have h1 := congrFun (congrArg Prod.fst h) i₀
    have h2 := congrFun (congrArg Prod.snd h) j₀
    simp only [Function.update_self] at h1 h2
    exact Prod.ext h1 h2
  · intro P hP
    rw [if_neg]
    intro hagree
    refine hP ⟨(P.1 i₀, P.2 j₀), Prod.ext ?_ ?_⟩
    · funext i
      by_cases hi : i = i₀
      · subst hi
        simp
      · simp [Function.update_of_ne hi, hagree.1 i hi]
    · funext j
      by_cases hj : j = j₀
      · subst hj
        simp
      · simp [Function.update_of_ne hj, hagree.2 j hj]
  · intro p
    rw [if_pos]
    exact ⟨fun i hi => Function.update_of_ne hi _ _, fun j hj => Function.update_of_ne hj _ _⟩

/-- `Tr((V ⊗ 1) X) = Tr(V X_{A_{i₀} B_{j₀}})`. -/
lemma trace_liftV_mul (i₀ : Fin a) (j₀ : Fin b) (V : Op₁ dA dB) (X : Op dA dB a b) :
    (liftV i₀ j₀ V * X).trace = (V * marginal i₀ j₀ X).trace := by
  have hL : (liftV i₀ j₀ V * X).trace = ∑ Q : (Fin a → Fin dA) × (Fin b → Fin dB),
      ∑ p : Fin dA × Fin dB, V p (Q.1 i₀, Q.2 j₀) *
        X Q (Function.update Q.1 i₀ p.1, Function.update Q.2 j₀ p.2) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => ?_
    calc ∑ P, liftV i₀ j₀ V P Q * X Q P
        = ∑ P : (Fin a → Fin dA) × (Fin b → Fin dB),
            (if (∀ i, i ≠ i₀ → P.1 i = Q.1 i) ∧ (∀ j, j ≠ j₀ → P.2 j = Q.2 j) then
              V (P.1 i₀, P.2 j₀) (Q.1 i₀, Q.2 j₀) * X Q P else 0) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [liftV, of_apply, ite_mul, zero_mul]
      _ = ∑ p : Fin dA × Fin dB, V p (Q.1 i₀, Q.2 j₀) *
            X Q (Function.update Q.1 i₀ p.1, Function.update Q.2 j₀ p.2) :=
          (sum_agree i₀ j₀ Q fun P => V (P.1 i₀, P.2 j₀) (Q.1 i₀, Q.2 j₀) * X Q P).trans
            (Finset.sum_congr rfl fun p _ => by simp)
  have hR : (V * marginal i₀ j₀ X).trace = ∑ Q : (Fin a → Fin dA) × (Fin b → Fin dB),
      ∑ p : Fin dA × Fin dB, V p (Q.1 i₀, Q.2 j₀) *
        X Q (Function.update Q.1 i₀ p.1, Function.update Q.2 j₀ p.2) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [marginal_apply_eq_sum_update, Finset.mul_sum]
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (x i₀, y j₀)]
    · simp
    · intro q _ hq
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      exact hq (Prod.ext h1.symm h2.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hL, hR]

lemma IsBose.smul {X : Op dA dB a b} (hX : IsBose X) (c : ℂ) : IsBose (c • X) := by
  rw [isBose_iff] at hX ⊢
  intro σ₁ σ₂ p q
  rw [Matrix.smul_apply, Matrix.smul_apply, hX]

/-- **Dual certificates.** If `μ` is a lower bound on `Tr(Vρ)` over `D^all_{a,b}` and `t < μ`,
then `P (V ⊗ 1 - t) P = ∑_S P Y_S^{T_S} P` with `Y_S ⪰ 0`. -/
theorem liftV_sub_mem_dualCone (ha : 0 < a) (hb : 0 < b) {V : Op₁ dA dB} (hV : V.IsHermitian)
    {μ : ℝ} (hμ : ∀ ρ ∈ Dall dA dB a b, μ ≤ ((V * ρ).trace).re) {t : ℝ} (ht : t < μ) :
    liftV (⟨0, ha⟩ : Fin a) (⟨0, hb⟩ : Fin b) V - (t : ℂ) • (1 : Op dA dB a b) ∈
      dualCone dA dB a b := by
  by_contra hnot
  have hH₀ : (liftV (⟨0, ha⟩ : Fin a) (⟨0, hb⟩ : Fin b) V -
      (t : ℂ) • (1 : Op dA dB a b)).IsHermitian := by
    refine (liftV_isHermitian _ _ hV).sub ?_
    unfold IsHermitian
    rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  obtain ⟨X, -, hXB, hXT, hX0, hX1⟩ := exists_primal_of_not_mem_dualCone hH₀ hnot
  have hXpsd : X.PosSemidef := by simpa using hXT ∅ ∅
  obtain ⟨r, hr0, htr⟩ : ∃ r : ℝ, 0 ≤ r ∧ X.trace = (r : ℂ) := by
    have h := Complex.nonneg_iff.mp hXpsd.trace_nonneg
    refine ⟨(X.trace).re, h.1, Complex.ext rfl ?_⟩
    simpa using h.2.symm
  have hexp : ((X * (liftV (⟨0, ha⟩ : Fin a) (⟨0, hb⟩ : Fin b) V -
      (t : ℂ) • (1 : Op dA dB a b))).trace).re =
      ((liftV (⟨0, ha⟩ : Fin a) (⟨0, hb⟩ : Fin b) V * X).trace).re - t * r := by
    rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, Matrix.mul_one, trace_smul, htr,
      trace_mul_comm X, Complex.sub_re, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rcases hr0.eq_or_lt with hr | hr
  · have hXz : X = 0 := hXpsd.trace_eq_zero_iff.mp (by rw [htr, ← hr]; simp)
    rw [hXz] at hX1
    simp at hX1
  · have hrinv : (0 : ℂ) ≤ ((r⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr hr.le)
    have hmem : marginal (⟨0, ha⟩ : Fin a) (⟨0, hb⟩ : Fin b) (((r⁻¹ : ℝ) : ℂ) • X) ∈
        Dall dA dB a b := by
      refine ⟨((r⁻¹ : ℝ) : ℂ) • X, ⟨ha, hb, ⟨hXpsd.smul hrinv, ?_⟩, hXB.smul _, rfl⟩,
        fun SA SB => ?_⟩
      · rw [trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne',
          Complex.ofReal_one]
      · rw [pT_smul]
        exact (hXT SA SB).smul hrinv
    have h1 := hμ _ hmem
    rw [← trace_liftV_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      at h1
    have h2 : μ * r ≤ ((liftV (⟨0, ha⟩ : Fin a) (⟨0, hb⟩ : Fin b) V * X).trace).re := by
      have h3 := mul_le_mul_of_nonneg_right h1 hr.le
      rwa [mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one] at h3
    rw [hexp] at hX0
    nlinarith

/-! ### Product vectors -/

/-- The product vector `(⊗_i f_i) ⊗ (⊗_j g_j)`. -/
def prodVec (f : Fin a → Fin dA → ℂ) (g : Fin b → Fin dB → ℂ) :
    (Fin a → Fin dA) × (Fin b → Fin dB) → ℂ :=
  fun P => (∏ i, f i (P.1 i)) * ∏ j, g j (P.2 j)

/-- The family that equals `star u` on the copies in `S` and `u` on the other copies. -/
def conjOn {ι α : Type*} [DecidableEq ι] (S : Finset ι) (u : α → ℂ) : ι → α → ℂ :=
  fun i => if i ∈ S then star u else u

lemma isSymVec_prodVec (u : Fin dA → ℂ) (v : Fin dB → ℂ) :
    IsSymVec (prodVec (fun _ : Fin a => u) (fun _ : Fin b => v)) := by
  intro σ₁ σ₂ p
  simp only [prodVec, Function.comp_apply]
  rw [Equiv.prod_comp σ₁ (fun i => u (p.1 i)), Equiv.prod_comp σ₂ (fun j => v (p.2 j))]

/-- The partial transpose of the projector onto `u^{⊗a} ⊗ v^{⊗b}` is the projector onto the
product vector with `u`, `v` conjugated on the transposed copies. -/
lemma pT_proj_prodVec (S₁ : Finset (Fin a)) (S₂ : Finset (Fin b)) (u : Fin dA → ℂ)
    (v : Fin dB → ℂ) :
    pT S₁ S₂ (proj (prodVec (fun _ : Fin a => u) (fun _ : Fin b => v))) =
      proj (prodVec (conjOn S₁ u) (conjOn S₂ v)) := by
  ext p q
  have hA : ∀ i, u (swapOn S₁ p.1 q.1 i) * star (u (swapOn S₁ q.1 p.1 i)) =
      conjOn S₁ u i (p.1 i) * star (conjOn S₁ u i (q.1 i)) := by
    intro i
    by_cases hi : i ∈ S₁
    · simp [conjOn, hi, mul_comm]
    · simp [conjOn, hi]
  have hB : ∀ j, v (swapOn S₂ p.2 q.2 j) * star (v (swapOn S₂ q.2 p.2 j)) =
      conjOn S₂ v j (p.2 j) * star (conjOn S₂ v j (q.2 j)) := by
    intro j
    by_cases hj : j ∈ S₂
    · simp [conjOn, hj, mul_comm]
    · simp [conjOn, hj]
  simp only [pT_apply, proj, vecMulVec_apply, prodVec, Pi.star_apply, star_mul', star_prod]
  calc (∏ i, u (swapOn S₁ p.1 q.1 i)) * (∏ j, v (swapOn S₂ p.2 q.2 j)) *
        ((∏ i, star (u (swapOn S₁ q.1 p.1 i))) * ∏ j, star (v (swapOn S₂ q.2 p.2 j)))
      = (∏ i, u (swapOn S₁ p.1 q.1 i) * star (u (swapOn S₁ q.1 p.1 i))) *
          ∏ j, v (swapOn S₂ p.2 q.2 j) * star (v (swapOn S₂ q.2 p.2 j)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        ring
    _ = (∏ i, conjOn S₁ u i (p.1 i) * star (conjOn S₁ u i (q.1 i))) *
          ∏ j, conjOn S₂ v j (p.2 j) * star (conjOn S₂ v j (q.2 j)) := by
        simp only [hA, hB]
    _ = (∏ i, conjOn S₁ u i (p.1 i)) * (∏ j, conjOn S₂ v j (p.2 j)) *
          ((∏ i, star (conjOn S₁ u i (q.1 i))) * ∏ j, star (conjOn S₂ v j (q.2 j))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        ring

lemma prod_glue_pointEmb {ι α : Type*} [Fintype ι] (i : ι) (c : α)
    (z : Rest (pointEmb i) → α) (h : α → ℂ) :
    ∏ l, h (glue (complEquiv (pointEmb i)) (fun _ => c) z l) = h c * ∏ r, h (z r) := by
  rw [← (complEquiv (pointEmb i)).prod_comp, Fintype.prod_sum_type]
  simp only [glue_inl, glue_inr, Finset.univ_unique, Finset.prod_singleton]

lemma sum_prod_mul_star_eq_one {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α]
    {u : α → ℂ} (hu : IsUnitVec u) :
    ∑ z : κ → α, (∏ r, u (z r)) * star (∏ r, u (z r)) = 1 := by
  have h1 : ∀ z : κ → α, (∏ r, u (z r)) * star (∏ r, u (z r)) =
      ∏ r, (star (u (z r)) * u (z r)) := by
    intro z
    rw [star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => mul_comm _ _
  have h2 : ∑ c, star (u c) * u c = 1 := hu
  simp only [h1]
  rw [← Fintype.piFinset_univ,
    ← Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset α)) (fun _ c => star (u c) * u c)]
  simp only [h2, Finset.prod_const_one]

/-- The marginal of `u^{⊗a} ⊗ v^{⊗b}` on one copy of each system, for unit vectors. -/
lemma marginal_proj_prodVec (i₀ : Fin a) (j₀ : Fin b) {u : Fin dA → ℂ} {v : Fin dB → ℂ}
    (hu : IsUnitVec u) (hv : IsUnitVec v) :
    marginal i₀ j₀ (proj (prodVec (fun _ : Fin a => u) (fun _ : Fin b => v))) =
      proj (tprod u v) := by
  ext p q
  rw [marginal_apply]
  simp only [proj, vecMulVec_apply, prodVec, Pi.star_apply, prod_glue_pointEmb, tprod_apply]
  have h : ∀ (z : Rest (pointEmb i₀) → Fin dA) (w : Rest (pointEmb j₀) → Fin dB),
      (u p.1 * ∏ r, u (z r)) * (v p.2 * ∏ s, v (w s)) *
          star ((u q.1 * ∏ r, u (z r)) * (v q.2 * ∏ s, v (w s))) =
        (u p.1 * v p.2 * star (u q.1 * v q.2)) *
          (((∏ r, u (z r)) * star (∏ r, u (z r))) * ((∏ s, v (w s)) * star (∏ s, v (w s)))) := by
    intro z w
    simp only [star_mul']
    ring
  simp only [h, ← Finset.mul_sum, sum_prod_mul_star_eq_one hu, sum_prod_mul_star_eq_one hv,
    mul_one]

/-- `⟨Ψ| P M P |Ψ⟩ = ⟨Ψ| M |Ψ⟩` for symmetric `Ψ`. -/
lemma star_dot_symP_mul_mul {w : (Fin a → Fin dA) × (Fin b → Fin dB) → ℂ} (hw : IsSymVec w)
    (M : Op dA dB a b) :
    star w ⬝ᵥ ((symP dA dB a b * M * symP dA dB a b) *ᵥ w) = star w ⬝ᵥ (M *ᵥ w) := by
  have h := star_dot_conj_mulVec (symP dA dB a b) M w
  rw [symP_isHermitian.eq, symP_mulVec_of_isSymVec hw] at h
  exact h

/-- `⟨Ψ| (V ⊗ 1 - t) |Ψ⟩ = p_V(u,v) - t` for `Ψ = u^{⊗a} ⊗ v^{⊗b}` with unit vectors. -/
lemma re_star_dot_liftV_sub (i₀ : Fin a) (j₀ : Fin b) (V : Op₁ dA dB) (t : ℝ)
    {u : Fin dA → ℂ} {v : Fin dB → ℂ} (hu : IsUnitVec u) (hv : IsUnitVec v) :
    (star (prodVec (fun _ : Fin a => u) (fun _ : Fin b => v)) ⬝ᵥ
      ((liftV i₀ j₀ V - (t : ℂ) • (1 : Op dA dB a b)) *ᵥ
        prodVec (fun _ : Fin a => u) (fun _ : Fin b => v))).re = pW V u v - t := by
  have hmem : proj (tprod u v) ∈ Sep (Fin dA) (Fin dB) :=
    subset_convexHull ℝ _ ⟨u, v, hu, hv, rfl⟩
  have htr : (proj (prodVec (fun _ : Fin a => u) (fun _ : Fin b => v))).trace = 1 := by
    rw [← trace_marginal i₀ j₀, marginal_proj_prodVec i₀ j₀ hu hv]
    exact trace_eq_one_of_mem_Sep hmem
  rw [← trace_mul_proj, Matrix.sub_mul, trace_sub, trace_liftV_mul,
    marginal_proj_prodVec i₀ j₀ hu hv, trace_mul_proj, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, htr, Complex.sub_re, smul_eq_mul, mul_one, Complex.ofReal_re]
  rfl

/-- `⟨Ψ| (B†B)^{T_S} |Ψ⟩ = ‖B Ψ_S‖²`, where `Ψ_S` is conjugated on the copies in `S`. -/
lemma star_dot_pT_mulVec (S₁ : Finset (Fin a)) (S₂ : Finset (Fin b)) (B : Op dA dB a b)
    (u : Fin dA → ℂ) (v : Fin dB → ℂ) :
    star (prodVec (fun _ : Fin a => u) (fun _ : Fin b => v)) ⬝ᵥ
      (pT S₁ S₂ (Bᴴ * B) *ᵥ prodVec (fun _ : Fin a => u) (fun _ : Fin b => v)) =
      ((∑ x, Complex.normSq ((B *ᵥ prodVec (conjOn S₁ u) (conjOn S₂ v)) x) : ℝ) : ℂ) := by
  rw [← trace_mul_proj, trace_mul_comm, trace_mul_pT, pT_proj_prodVec, trace_mul_comm,
    trace_mul_proj, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, star_dot_self]

open scoped MatrixOrder in
/-- **Operator side of Lemma 13.** If `μ` is a lower bound on `Tr(Vρ)` over `D^all_{a,b}` and
`t < μ`, there are operators `B_S`, one for every cut `S`, such that for all unit vectors
`p_V(u,v) - t = ∑_S ‖B_S Ψ_S‖²`, where `Ψ_S` is `u^{⊗a} ⊗ v^{⊗b}` with the factors on the copies
in `S` conjugated. -/
theorem exists_dual_certificate (ha : 0 < a) (hb : 0 < b) {V : Op₁ dA dB} (hV : V.IsHermitian)
    {μ : ℝ} (hμ : ∀ ρ ∈ Dall dA dB a b, μ ≤ ((V * ρ).trace).re) {t : ℝ} (ht : t < μ) :
    ∃ B : Finset (Fin a) × Finset (Fin b) → Op dA dB a b,
      ∀ (u : Fin dA → ℂ) (v : Fin dB → ℂ), IsUnitVec u → IsUnitVec v →
        pW V u v - t =
          ∑ S, ∑ x, Complex.normSq ((B S *ᵥ prodVec (conjOn S.1 u) (conjOn S.2 v)) x) := by
  obtain ⟨Y, hY, hYe⟩ := liftV_sub_mem_dualCone ha hb hV hμ ht
  have hH₀ : (liftV (⟨0, ha⟩ : Fin a) (⟨0, hb⟩ : Fin b) V -
      (t : ℂ) • (1 : Op dA dB a b)).IsHermitian := by
    refine (liftV_isHermitian _ _ hV).sub ?_
    unfold IsHermitian
    rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  rw [hermPart_of_isHermitian hH₀] at hYe
  have hB : ∀ S, ∃ B : Op dA dB a b, Y S = Bᴴ * B := fun S =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hY S).nonneg
  choose B hB using hB
  refine ⟨B, fun u v hu hv => ?_⟩
  have hsym := isSymVec_prodVec (a := a) (b := b) u v
  have h1 := congrArg (fun M : Op dA dB a b =>
    (star (prodVec (fun _ : Fin a => u) (fun _ : Fin b => v)) ⬝ᵥ
      (M *ᵥ prodVec (fun _ : Fin a => u) (fun _ : Fin b => v))).re) hYe
  simp only [star_dot_symP_mul_mul hsym, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    at h1
  rw [re_star_dot_liftV_sub _ _ V t hu hv] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hB S, star_dot_pT_mulVec, Complex.ofReal_re]

end PPTBose
