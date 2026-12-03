import Mathlib.Analysis.Matrix.Order
import PPTBose.Config

/-!
# Operators on several copies of two systems

An operator on `A^{⊗a} ⊗ B^{⊗b}` is a complex matrix whose rows and columns are indexed by
pairs `(x, y)` of a configuration `x : ι₁ → α` of the copies of `A` and a configuration
`y : ι₂ → β` of the copies of `B` (the type `BiOp ι₁ α ι₂ β`; in the paper `ι₁ = Fin a`,
`α = Fin d_A`, `ι₂ = Fin b`, `β = Fin d_B`). This file defines, for such operators,

* `pT S₁ S₂ X`: the partial transpose `X^{T_S}` on the copies `S = S₁ ∪ S₂`;
* `ptraceE e₁ e₂ X`: the partial trace over the copies discarded by the splittings `e₁, e₂`,
  and `ptrace f g X`, the reduced operator on the copies in the ranges of two embeddings;
* `IsBose X`: `X` is supported on `Sym(A) ⊗ Sym(B)`;
* `IsPermInvariant X`: `X` commutes with all permutations of the copies of each system;

and proves the properties of these operations used in Proposition 4: partial traces preserve
positivity, the trace and both symmetries; they commute with partial transposes; they compose;
and for permutation-invariant operators they do not depend on which copies are retained.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

variable {ι₁ ι₂ ι₁' ι₂' ι₁'' ι₂'' κ₁ κ₂ κ₁' κ₂' : Type*} {α β : Type*}

/-- Operators on copies (indexed by `ι₁`) of a system with basis `α` and copies (indexed by
`ι₂`) of a system with basis `β`, as matrices in the product basis. -/
abbrev BiOp (ι₁ α ι₂ β : Type*) :=
  Matrix ((ι₁ → α) × (ι₂ → β)) ((ι₁ → α) × (ι₂ → β)) ℂ

/-! ### Partial transpose -/

section pT

variable [DecidableEq ι₁] [DecidableEq ι₂]

/-- The partial transpose `X^{T_S}` in the product basis, for the set `S = S₁ ∪ S₂` consisting
of the copies `S₁` of the first system and the copies `S₂` of the second: row and column
labels are exchanged on the copies in `S`. -/
def pT (S₁ : Finset ι₁) (S₂ : Finset ι₂) (X : BiOp ι₁ α ι₂ β) : BiOp ι₁ α ι₂ β :=
  Matrix.of fun p q =>
    X (swapOn S₁ p.1 q.1, swapOn S₂ p.2 q.2) (swapOn S₁ q.1 p.1, swapOn S₂ q.2 p.2)

@[simp] lemma pT_apply (S₁ : Finset ι₁) (S₂ : Finset ι₂) (X : BiOp ι₁ α ι₂ β)
    (p q : (ι₁ → α) × (ι₂ → β)) :
    pT S₁ S₂ X p q =
      X (swapOn S₁ p.1 q.1, swapOn S₂ p.2 q.2) (swapOn S₁ q.1 p.1, swapOn S₂ q.2 p.2) := rfl

@[simp] lemma pT_empty (X : BiOp ι₁ α ι₂ β) : pT ∅ ∅ X = X := by
  ext p q; simp

/-- Transposing all copies is the ordinary transpose. -/
@[simp] lemma pT_univ [Fintype ι₁] [Fintype ι₂] (X : BiOp ι₁ α ι₂ β) :
    pT Finset.univ Finset.univ X = Xᵀ := by
  ext p q; simp

/-- Transposing the complementary set of copies gives the transposed operator. -/
lemma pT_compl [Fintype ι₁] [Fintype ι₂] (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (X : BiOp ι₁ α ι₂ β) : pT S₁ᶜ S₂ᶜ X = (pT S₁ S₂ X)ᵀ := by
  ext p q; simp [swapOn_compl]

@[simp] lemma pT_pT (S₁ : Finset ι₁) (S₂ : Finset ι₂) (X : BiOp ι₁ α ι₂ β) :
    pT S₁ S₂ (pT S₁ S₂ X) = X := by
  ext p q; simp

lemma pT_add (S₁ : Finset ι₁) (S₂ : Finset ι₂) (X Y : BiOp ι₁ α ι₂ β) :
    pT S₁ S₂ (X + Y) = pT S₁ S₂ X + pT S₁ S₂ Y := by
  ext p q; simp

lemma pT_smul (S₁ : Finset ι₁) (S₂ : Finset ι₂) (c : ℂ) (X : BiOp ι₁ α ι₂ β) :
    pT S₁ S₂ (c • X) = c • pT S₁ S₂ X := by
  ext p q; simp

lemma pT_sum {γ : Type*} (s : Finset γ) (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (X : γ → BiOp ι₁ α ι₂ β) : pT S₁ S₂ (∑ c ∈ s, X c) = ∑ c ∈ s, pT S₁ S₂ (X c) := by
  ext p q; simp [Matrix.sum_apply]

/-- Positivity of `X^{T_S}` and of `X^{T_{S^c}}` are equivalent. -/
lemma pT_compl_posSemidef_iff [Fintype ι₁] [Fintype ι₂] (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (X : BiOp ι₁ α ι₂ β) : (pT S₁ᶜ S₂ᶜ X).PosSemidef ↔ (pT S₁ S₂ X).PosSemidef := by
  rw [pT_compl, posSemidef_transpose_iff]

end pT

/-! ### Symmetry under permutations of the copies -/

/-- `X` commutes with all permutations of the copies of the first system and of the copies of
the second system. -/
def IsPermInvariant (X : BiOp ι₁ α ι₂ β) : Prop :=
  ∀ (σ₁ : Equiv.Perm ι₁) (σ₂ : Equiv.Perm ι₂) (p q : (ι₁ → α) × (ι₂ → β)),
    X (p.1 ∘ σ₁, p.2 ∘ σ₂) (q.1 ∘ σ₁, q.2 ∘ σ₂) = X p q

/-- The vector `v` lies in `Sym(A) ⊗ Sym(B)`: it is invariant under all permutations of the
copies of each system. -/
def IsSymVec (v : (ι₁ → α) × (ι₂ → β) → ℂ) : Prop :=
  ∀ (σ₁ : Equiv.Perm ι₁) (σ₂ : Equiv.Perm ι₂) (p : (ι₁ → α) × (ι₂ → β)),
    v (p.1 ∘ σ₁, p.2 ∘ σ₂) = v p

section IsBose

variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype α] [Fintype β]

/-- The range of `X` is contained in `Sym(A) ⊗ Sym(B)`. For a Hermitian operator, and in
particular for a density operator, the range is the support, so this says that `X` is
supported on `Sym(A) ⊗ Sym(B)` (Bose symmetry). -/
def IsBose (X : BiOp ι₁ α ι₂ β) : Prop :=
  ∀ v : (ι₁ → α) × (ι₂ → β) → ℂ, IsSymVec (X *ᵥ v)

/-- Bose symmetry in terms of matrix entries: `P_σ X = X` for all permutations `σ`. -/
lemma isBose_iff [DecidableEq α] [DecidableEq β] {X : BiOp ι₁ α ι₂ β} :
    IsBose X ↔ ∀ (σ₁ : Equiv.Perm ι₁) (σ₂ : Equiv.Perm ι₂) (p q : (ι₁ → α) × (ι₂ → β)),
      X (p.1 ∘ σ₁, p.2 ∘ σ₂) q = X p q := by
  constructor
  · intro h σ₁ σ₂ p q
    have := h (Pi.single q 1) σ₁ σ₂ p
    simpa [mulVec_single_one] using this
  · intro h v σ₁ σ₂ p
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun q _ => by rw [h]

/-- A Hermitian Bose-symmetric operator commutes with all permutations of the copies. -/
lemma IsBose.isPermInvariant [DecidableEq α] [DecidableEq β] {X : BiOp ι₁ α ι₂ β}
    (hB : IsBose X) (hH : X.IsHermitian) : IsPermInvariant X := by
  rw [isBose_iff] at hB
  intro σ₁ σ₂ p q
  rw [hB σ₁ σ₂ p, ← hH.apply, hB σ₁ σ₂ q, hH.apply]

end IsBose

/-! ### Partial trace -/

section ptraceE

variable [Fintype α] [Fintype β]
variable [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- The partial trace of `X` over the copies discarded by the splittings `e₁` (first system)
and `e₂` (second system): the entry at `(x, y), (x', y')` is the sum, over all configurations
`z, w` of the discarded copies, of the entry of `X` at `(x ∪ z, y ∪ w), (x' ∪ z, y' ∪ w)`. -/
def ptraceE (e₁ : ι₁' ⊕ κ₁ ≃ ι₁) (e₂ : ι₂' ⊕ κ₂ ≃ ι₂) (X : BiOp ι₁ α ι₂ β) :
    BiOp ι₁' α ι₂' β :=
  Matrix.of fun p q => ∑ z : κ₁ → α, ∑ w : κ₂ → β,
    X (glue e₁ p.1 z, glue e₂ p.2 w) (glue e₁ q.1 z, glue e₂ q.2 w)

lemma ptraceE_apply (e₁ : ι₁' ⊕ κ₁ ≃ ι₁) (e₂ : ι₂' ⊕ κ₂ ≃ ι₂) (X : BiOp ι₁ α ι₂ β)
    (p q : (ι₁' → α) × (ι₂' → β)) :
    ptraceE e₁ e₂ X p q = ∑ z : κ₁ → α, ∑ w : κ₂ → β,
      X (glue e₁ p.1 z, glue e₂ p.2 w) (glue e₁ q.1 z, glue e₂ q.2 w) := rfl

/-- The partial trace is a sum of compressions of `X`. -/
lemma ptraceE_eq_sum_submatrix (e₁ : ι₁' ⊕ κ₁ ≃ ι₁) (e₂ : ι₂' ⊕ κ₂ ≃ ι₂)
    (X : BiOp ι₁ α ι₂ β) :
    ptraceE e₁ e₂ X = ∑ z : κ₁ → α, ∑ w : κ₂ → β,
      X.submatrix (fun p : (ι₁' → α) × (ι₂' → β) => (glue e₁ p.1 z, glue e₂ p.2 w))
        (fun p : (ι₁' → α) × (ι₂' → β) => (glue e₁ p.1 z, glue e₂ p.2 w)) := by
  ext p q
  simp [ptraceE_apply, Matrix.sum_apply]

/-- Partial traces preserve positivity. -/
lemma ptraceE_posSemidef (e₁ : ι₁' ⊕ κ₁ ≃ ι₁) (e₂ : ι₂' ⊕ κ₂ ≃ ι₂) {X : BiOp ι₁ α ι₂ β}
    (hX : X.PosSemidef) : (ptraceE e₁ e₂ X).PosSemidef := by
  rw [ptraceE_eq_sum_submatrix]
  exact posSemidef_sum _ fun z _ => posSemidef_sum _ fun w _ => hX.submatrix _

/-- Partial traces preserve the trace. -/
lemma trace_ptraceE [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₁'] [DecidableEq ι₁'] [Fintype ι₂'] [DecidableEq ι₂']
    (e₁ : ι₁' ⊕ κ₁ ≃ ι₁) (e₂ : ι₂' ⊕ κ₂ ≃ ι₂) (X : BiOp ι₁ α ι₂ β) :
    (ptraceE e₁ e₂ X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, ptraceE_apply, Fintype.sum_prod_type]
  rw [← (glueEquiv e₁).sum_comp]
  simp only [Fintype.sum_prod_type, glueEquiv_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← (glueEquiv e₂).sum_comp]
  simp only [Fintype.sum_prod_type, glueEquiv_apply]

/-- Partial traces commute with partial transposes: transposing the copies `S` and then
discarding copies is the same as discarding first and transposing the retained copies that
lie in `S`. -/
lemma ptraceE_pT [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₁'] [DecidableEq ι₂']
    (e₁ : ι₁' ⊕ κ₁ ≃ ι₁) (e₂ : ι₂' ⊕ κ₂ ≃ ι₂)
    (S₁ : Finset ι₁) (S₂ : Finset ι₂) (S₁' : Finset ι₁') (S₂' : Finset ι₂')
    (h₁ : ∀ j, e₁ (Sum.inl j) ∈ S₁ ↔ j ∈ S₁') (h₂ : ∀ j, e₂ (Sum.inl j) ∈ S₂ ↔ j ∈ S₂')
    (X : BiOp ι₁ α ι₂ β) :
    ptraceE e₁ e₂ (pT S₁ S₂ X) = pT S₁' S₂' (ptraceE e₁ e₂ X) := by
  ext p q
  simp only [ptraceE_apply, pT_apply, swapOn_glue e₁ _ _ _ S₁ S₁' h₁,
    swapOn_glue e₂ _ _ _ S₂ S₂' h₂]

/-- The partial trace of a Bose-symmetric operator is Bose symmetric. -/
lemma IsBose.ptraceE [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₁'] [DecidableEq ι₁'] [Fintype ι₂'] [DecidableEq ι₂']
    [DecidableEq α] [DecidableEq β]
    (e₁ : ι₁' ⊕ κ₁ ≃ ι₁) (e₂ : ι₂' ⊕ κ₂ ≃ ι₂) {X : BiOp ι₁ α ι₂ β} (hX : IsBose X) :
    IsBose (PPTBose.ptraceE e₁ e₂ X) := by
  rw [isBose_iff] at hX ⊢
  intro σ₁ σ₂ p q
  simp only [ptraceE_apply]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  rw [← glue_comp_extendPerm e₁ p.1 z σ₁, ← glue_comp_extendPerm e₂ p.2 w σ₂]
  exact hX (extendPerm e₁ σ₁) (extendPerm e₂ σ₂) (glue e₁ p.1 z, glue e₂ p.2 w) _

/-- The partial trace of a permutation-invariant operator is permutation invariant. -/
lemma IsPermInvariant.ptraceE (e₁ : ι₁' ⊕ κ₁ ≃ ι₁) (e₂ : ι₂' ⊕ κ₂ ≃ ι₂)
    {X : BiOp ι₁ α ι₂ β} (hX : IsPermInvariant X) :
    IsPermInvariant (PPTBose.ptraceE e₁ e₂ X) := by
  intro σ₁ σ₂ p q
  simp only [ptraceE_apply]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  rw [← glue_comp_extendPerm e₁ p.1 z σ₁, ← glue_comp_extendPerm e₂ p.2 w σ₂,
    ← glue_comp_extendPerm e₁ q.1 z σ₁, ← glue_comp_extendPerm e₂ q.2 w σ₂]
  exact hX (extendPerm e₁ σ₁) (extendPerm e₂ σ₂) (glue e₁ p.1 z, glue e₂ p.2 w)
    (glue e₁ q.1 z, glue e₂ q.2 w)

/-- For a permutation-invariant operator, the partial trace does not depend on which copies
are discarded, as long as the retained copies are labelled by the same types. -/
lemma ptraceE_eq_of_isPermInvariant [Fintype ι₁] [Fintype ι₂] [Fintype ι₁'] [Fintype ι₂']
    [Fintype κ₁'] [DecidableEq κ₁'] [Fintype κ₂'] [DecidableEq κ₂']
    {X : BiOp ι₁ α ι₂ β} (hX : IsPermInvariant X)
    (e₁ : ι₁' ⊕ κ₁ ≃ ι₁) (e₂ : ι₂' ⊕ κ₂ ≃ ι₂) (e₁' : ι₁' ⊕ κ₁' ≃ ι₁) (e₂' : ι₂' ⊕ κ₂' ≃ ι₂) :
    ptraceE e₁ e₂ X = ptraceE e₁' e₂' X := by
  let φ₁ : κ₁ ≃ κ₁' := Fintype.equivOfCardEq (card_discarded_eq e₁ e₁')
  let φ₂ : κ₂ ≃ κ₂' := Fintype.equivOfCardEq (card_discarded_eq e₂ e₂')
  ext p q
  simp only [ptraceE_apply]
  rw [← (φ₁.arrowCongr (Equiv.refl α)).symm.sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← (φ₂.arrowCongr (Equiv.refl β)).symm.sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hz : ((φ₁.arrowCongr (Equiv.refl α)).symm z) = z ∘ φ₁ := by
    funext k; simp [Equiv.arrowCongr]
  have hw : ((φ₂.arrowCongr (Equiv.refl β)).symm w) = w ∘ φ₂ := by
    funext k; simp [Equiv.arrowCongr]
  rw [hz, hw, ← glue_comp_transferPerm e₁ p.1 e₁' φ₁ z, ← glue_comp_transferPerm e₂ p.2 e₂' φ₂ w,
    ← glue_comp_transferPerm e₁ q.1 e₁' φ₁ z, ← glue_comp_transferPerm e₂ q.2 e₂' φ₂ w]
  exact hX (transferPerm e₁ e₁' φ₁) (transferPerm e₂ e₂' φ₂) (glue e₁' p.1 z, glue e₂' p.2 w)
    (glue e₁' q.1 z, glue e₂' q.2 w)

/-- Partial traces compose. -/
lemma ptraceE_ptraceE [Fintype κ₁'] [DecidableEq κ₁'] [Fintype κ₂'] [DecidableEq κ₂']
    (e₁ : ι₁' ⊕ κ₁ ≃ ι₁) (e₂ : ι₂' ⊕ κ₂ ≃ ι₂)
    (e₁' : ι₁'' ⊕ κ₁' ≃ ι₁') (e₂' : ι₂'' ⊕ κ₂' ≃ ι₂') (X : BiOp ι₁ α ι₂ β) :
    ptraceE e₁' e₂' (ptraceE e₁ e₂ X) = ptraceE (assocEquiv e₁ e₁') (assocEquiv e₂ e₂') X := by
  ext p q
  simp only [ptraceE_apply, glue_assocEquiv]
  rw [← (Equiv.sumArrowEquivProdArrow κ₁' κ₁ α).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← (Equiv.sumArrowEquivProdArrow κ₂' κ₂ β).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

end ptraceE

/-! ### Reduced operators on a chosen set of copies -/

section ptrace

variable [Fintype α] [Fintype β]

/-- The reduced operator of `X` on the copies in the range of `f` (first system) and in the
range of `g` (second system); all other copies are traced out. The retained copies are
relabelled by `ι₁'` and `ι₂'` through `f` and `g`. -/
def ptrace [Fintype ι₁] [Fintype ι₂] (f : ι₁' ↪ ι₁) (g : ι₂' ↪ ι₂)
    (X : BiOp ι₁ α ι₂ β) : BiOp ι₁' α ι₂' β :=
  ptraceE (complEquiv f) (complEquiv g) X

variable [Fintype ι₁] [Fintype ι₂]

lemma ptrace_posSemidef (f : ι₁' ↪ ι₁) (g : ι₂' ↪ ι₂) {X : BiOp ι₁ α ι₂ β}
    (hX : X.PosSemidef) : (ptrace f g X).PosSemidef :=
  ptraceE_posSemidef _ _ hX

lemma trace_ptrace [DecidableEq ι₁] [DecidableEq ι₂] [Fintype ι₁'] [DecidableEq ι₁']
    [Fintype ι₂'] [DecidableEq ι₂'] (f : ι₁' ↪ ι₁) (g : ι₂' ↪ ι₂) (X : BiOp ι₁ α ι₂ β) :
    (ptrace f g X).trace = X.trace :=
  trace_ptraceE _ _ X

lemma ptrace_pT [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₁'] [DecidableEq ι₂']
    (f : ι₁' ↪ ι₁) (g : ι₂' ↪ ι₂)
    (S₁ : Finset ι₁) (S₂ : Finset ι₂) (S₁' : Finset ι₁') (S₂' : Finset ι₂')
    (h₁ : ∀ j, f j ∈ S₁ ↔ j ∈ S₁') (h₂ : ∀ j, g j ∈ S₂ ↔ j ∈ S₂') (X : BiOp ι₁ α ι₂ β) :
    ptrace f g (pT S₁ S₂ X) = pT S₁' S₂' (ptrace f g X) :=
  ptraceE_pT _ _ S₁ S₂ S₁' S₂' (by simpa using h₁) (by simpa using h₂) X

lemma IsBose.ptrace [DecidableEq ι₁] [DecidableEq ι₂] [Fintype ι₁'] [DecidableEq ι₁']
    [Fintype ι₂'] [DecidableEq ι₂'] [DecidableEq α] [DecidableEq β]
    (f : ι₁' ↪ ι₁) (g : ι₂' ↪ ι₂) {X : BiOp ι₁ α ι₂ β} (hX : IsBose X) :
    IsBose (PPTBose.ptrace f g X) :=
  IsBose.ptraceE _ _ hX

lemma IsPermInvariant.ptrace (f : ι₁' ↪ ι₁) (g : ι₂' ↪ ι₂) {X : BiOp ι₁ α ι₂ β}
    (hX : IsPermInvariant X) : IsPermInvariant (PPTBose.ptrace f g X) :=
  IsPermInvariant.ptraceE _ _ hX

/-- For a permutation-invariant operator, the reduced operator on a set of copies depends only
on the number of copies retained, not on the choice of copies. -/
lemma ptrace_eq_of_isPermInvariant [Fintype ι₁'] [Fintype ι₂'] {X : BiOp ι₁ α ι₂ β}
    (hX : IsPermInvariant X) (f f' : ι₁' ↪ ι₁) (g g' : ι₂' ↪ ι₂) :
    ptrace f g X = ptrace f' g' X :=
  ptraceE_eq_of_isPermInvariant hX _ _ _ _

/-- For a permutation-invariant operator, reducing in two steps gives the same operator as
reducing in one step, whatever copies are retained in each step. -/
lemma ptrace_ptrace_of_isPermInvariant [Fintype ι₁'] [Fintype ι₂'] [Fintype ι₁''] [Fintype ι₂'']
    {X : BiOp ι₁ α ι₂ β} (hX : IsPermInvariant X) (f : ι₁' ↪ ι₁) (g : ι₂' ↪ ι₂)
    (f' : ι₁'' ↪ ι₁') (g' : ι₂'' ↪ ι₂') (f'' : ι₁'' ↪ ι₁) (g'' : ι₂'' ↪ ι₂) :
    ptrace f' g' (ptrace f g X) = ptrace f'' g'' X := by
  unfold ptrace
  rw [ptraceE_ptraceE]
  exact ptraceE_eq_of_isPermInvariant hX _ _ _ _

end ptrace

end PPTBose
