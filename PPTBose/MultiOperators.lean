import PPTBose.Multipartite

/-!
# Operators on several copies of `m` systems

The `m`-party versions of the results of `PPTBose.Operators`, for the operators of
`PPTBose.Multipartite`. The parties are indexed by a finite type `P`; party `i` has copies
indexed by `ι i` and local basis `α i`, and an operator is a matrix indexed by configurations
`p : ∀ i, ι i → α i`.

* `mpT_compl`, `mpT_compl_posSemidef_iff`: transposing the complementary copies;
* `IsMPermInvariant X`: `X` commutes with all permutations of the copies of each party;
  `mIsBose_iff` is Bose symmetry in terms of matrix entries, and a Hermitian Bose-symmetric
  operator is permutation invariant (`MIsBose.isMPermInvariant`);
* partial traces preserve positivity (`mptraceE_posSemidef`), the trace (`trace_mptraceE`) and
  both symmetries (`MIsBose.mptraceE`, `IsMPermInvariant.mptraceE`); they commute with partial
  transposes (`mptraceE_mpT`); they compose (`mptraceE_mptraceE`); and for
  permutation-invariant operators they do not depend on which copies are retained
  (`mptraceE_eq_of_isMPermInvariant`). The same statements for the reduced operators `mptrace`
  on the ranges of embeddings;
* `IsMBoseExtension.mptrace`: tracing out copies of a Bose-symmetric extension of `ρ` gives a
  Bose-symmetric extension of `ρ`.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

variable {P : Type*} {ι ι' ι'' κ κ' α : P → Type*}

/-! ### Partial transpose -/

section mpT

variable [∀ i, DecidableEq (ι i)]

@[simp] lemma mpT_apply (S : ∀ i, Finset (ι i)) (X : MOp ι α) (p q : ∀ i, ι i → α i) :
    mpT S X p q =
      X (fun i => swapOn (S i) (p i) (q i)) (fun i => swapOn (S i) (q i) (p i)) := rfl

/-- Transposing the complementary sets of copies gives the transposed operator. -/
lemma mpT_compl [∀ i, Fintype (ι i)] (S : ∀ i, Finset (ι i)) (X : MOp ι α) :
    mpT (fun i => (S i)ᶜ) X = (mpT S X)ᵀ := by
  ext p q
  simp [swapOn_compl]

/-- Positivity of `X^{T_S}` and of `X^{T_{S^c}}` are equivalent. -/
lemma mpT_compl_posSemidef_iff [∀ i, Fintype (ι i)] (S : ∀ i, Finset (ι i)) (X : MOp ι α) :
    (mpT (fun i => (S i)ᶜ) X).PosSemidef ↔ (mpT S X).PosSemidef := by
  rw [mpT_compl, posSemidef_transpose_iff]

end mpT

/-! ### Symmetry under permutations of the copies -/

/-- `X` commutes with all permutations of the copies of each party. -/
def IsMPermInvariant (X : MOp ι α) : Prop :=
  ∀ (σ : ∀ i, Equiv.Perm (ι i)) (p q : ∀ i, ι i → α i),
    X (fun i => p i ∘ σ i) (fun i => q i ∘ σ i) = X p q

section MIsBose

variable [Fintype P] [DecidableEq P] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  [∀ i, Fintype (α i)]

/-- Bose symmetry in terms of matrix entries: `P_σ X = X` for all permutations `σ` of the
copies of each party. -/
lemma mIsBose_iff {X : MOp ι α} :
    MIsBose X ↔ ∀ (σ : ∀ i, Equiv.Perm (ι i)) (p q : ∀ i, ι i → α i),
      X (fun i => p i ∘ σ i) q = X p q := by
  classical
  constructor
  · intro h σ p q
    have := h (Pi.single q 1) σ p
    simpa [mulVec_single_one] using this
  · intro h v σ p
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun q _ => by rw [h]

/-- A Hermitian Bose-symmetric operator commutes with all permutations of the copies. -/
lemma MIsBose.isMPermInvariant {X : MOp ι α} (hB : MIsBose X) (hH : X.IsHermitian) :
    IsMPermInvariant X := by
  rw [mIsBose_iff] at hB
  intro σ p q
  rw [hB σ p, ← hH.apply, hB σ q, hH.apply]

end MIsBose

/-! ### Gluing configurations party by party -/

/-- Gluing the configurations of the retained and of the discarded copies party by party is a
bijection onto the configurations of all copies. -/
def mglueEquiv (e : ∀ i, ι' i ⊕ κ i ≃ ι i) :
    (∀ i, ι' i → α i) × (∀ i, κ i → α i) ≃ (∀ i, ι i → α i) where
  toFun xz i := glue (e i) (xz.1 i) (xz.2 i)
  invFun p := (fun i j => p i (e i (Sum.inl j)), fun i k => p i (e i (Sum.inr k)))
  left_inv := by
    rintro ⟨x, z⟩
    simp
  right_inv := by
    intro p
    funext i l
    obtain ⟨s, rfl⟩ := (e i).surjective l
    cases s <;> simp

/-- Configurations of two sets of copies of each party, as configurations of their sum. -/
def msumElimEquiv : (∀ i, κ' i → α i) × (∀ i, κ i → α i) ≃ (∀ i, κ' i ⊕ κ i → α i) where
  toFun zz i := Sum.elim (zz.1 i) (zz.2 i)
  invFun u := (fun i => u i ∘ Sum.inl, fun i => u i ∘ Sum.inr)
  left_inv := by
    rintro ⟨z', z⟩
    rfl
  right_inv := by
    intro u
    funext i s
    cases s <;> rfl

/-- Relabelling the copies of each party along equivalences. -/
def mcompEquiv (φ : ∀ i, κ i ≃ κ' i) : (∀ i, κ' i → α i) ≃ (∀ i, κ i → α i) where
  toFun w i := w i ∘ φ i
  invFun z i := z i ∘ (φ i).symm
  left_inv := by
    intro w
    funext i k
    simp
  right_inv := by
    intro z
    funext i k
    simp

/-! ### Partial trace -/

section mptraceE

variable [Fintype P] [DecidableEq P] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  [∀ i, Fintype (α i)]

lemma mptraceE_apply (e : ∀ i, ι' i ⊕ κ i ≃ ι i) (X : MOp ι α) (p q : ∀ i, ι' i → α i) :
    mptraceE e X p q = ∑ z : (∀ i, κ i → α i),
      X (fun i => glue (e i) (p i) (z i)) (fun i => glue (e i) (q i) (z i)) := rfl

/-- The partial trace is a sum of compressions of `X`. -/
lemma mptraceE_eq_sum_submatrix (e : ∀ i, ι' i ⊕ κ i ≃ ι i) (X : MOp ι α) :
    mptraceE e X = ∑ z : (∀ i, κ i → α i),
      X.submatrix (fun (p : ∀ i, ι' i → α i) i => glue (e i) (p i) (z i))
        (fun (p : ∀ i, ι' i → α i) i => glue (e i) (p i) (z i)) := by
  ext p q
  simp [mptraceE_apply, Matrix.sum_apply]

/-- Partial traces preserve positivity. -/
lemma mptraceE_posSemidef (e : ∀ i, ι' i ⊕ κ i ≃ ι i) {X : MOp ι α} (hX : X.PosSemidef) :
    (mptraceE e X).PosSemidef := by
  rw [mptraceE_eq_sum_submatrix]
  exact posSemidef_sum _ fun z _ => hX.submatrix _

/-- Partial traces preserve the trace. -/
lemma trace_mptraceE [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Fintype (ι' i)]
    [∀ i, DecidableEq (ι' i)] (e : ∀ i, ι' i ⊕ κ i ≃ ι i) (X : MOp ι α) :
    (mptraceE e X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, mptraceE_apply]
  rw [← (mglueEquiv (α := α) e).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Partial traces commute with partial transposes: transposing the copies `S` and then
discarding copies is the same as discarding first and transposing the retained copies that
lie in `S`. -/
lemma mptraceE_mpT [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (ι' i)]
    (e : ∀ i, ι' i ⊕ κ i ≃ ι i) (S : ∀ i, Finset (ι i)) (S' : ∀ i, Finset (ι' i))
    (h : ∀ i j, e i (Sum.inl j) ∈ S i ↔ j ∈ S' i) (X : MOp ι α) :
    mptraceE e (mpT S X) = mpT S' (mptraceE e X) := by
  have key : ∀ i (x x' : ι' i → α i) (z : κ i → α i),
      swapOn (S i) (glue (e i) x z) (glue (e i) x' z) = glue (e i) (swapOn (S' i) x x') z :=
    fun i x x' z => swapOn_glue (e i) x x' z (S i) (S' i) (h i)
  ext p q
  simp only [mptraceE_apply, mpT_apply, key]

/-- The partial trace of a Bose-symmetric operator is Bose symmetric. -/
lemma MIsBose.mptraceE [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Fintype (ι' i)]
    [∀ i, DecidableEq (ι' i)] (e : ∀ i, ι' i ⊕ κ i ≃ ι i) {X : MOp ι α} (hX : MIsBose X) :
    MIsBose (PPTBose.mptraceE e X) := by
  rw [mIsBose_iff] at hX ⊢
  intro σ p q
  simp only [mptraceE_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  have key : (fun i => glue (e i) (p i ∘ σ i) (z i)) =
      fun i => glue (e i) (p i) (z i) ∘ extendPerm (e i) (σ i) :=
    funext fun i => (glue_comp_extendPerm (e i) (p i) (z i) (σ i)).symm
  rw [key]
  exact hX (fun i => extendPerm (e i) (σ i)) (fun i => glue (e i) (p i) (z i)) _

/-- The partial trace of a permutation-invariant operator is permutation invariant. -/
lemma IsMPermInvariant.mptraceE (e : ∀ i, ι' i ⊕ κ i ≃ ι i) {X : MOp ι α}
    (hX : IsMPermInvariant X) : IsMPermInvariant (PPTBose.mptraceE e X) := by
  intro σ p q
  simp only [mptraceE_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  have key : ∀ x : ∀ i, ι' i → α i, (fun i => glue (e i) (x i ∘ σ i) (z i)) =
      fun i => glue (e i) (x i) (z i) ∘ extendPerm (e i) (σ i) :=
    fun x => funext fun i => (glue_comp_extendPerm (e i) (x i) (z i) (σ i)).symm
  rw [key p, key q]
  exact hX (fun i => extendPerm (e i) (σ i)) (fun i => glue (e i) (p i) (z i))
    (fun i => glue (e i) (q i) (z i))

/-- For a permutation-invariant operator, the partial trace does not depend on which copies
are discarded, as long as the retained copies are labelled by the same types. -/
lemma mptraceE_eq_of_isMPermInvariant [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)]
    [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)] {X : MOp ι α} (hX : IsMPermInvariant X)
    (e : ∀ i, ι' i ⊕ κ i ≃ ι i) (e' : ∀ i, ι' i ⊕ κ' i ≃ ι i) :
    mptraceE e X = mptraceE e' X := by
  let φ : ∀ i, κ i ≃ κ' i := fun i => Fintype.equivOfCardEq (card_discarded_eq (e i) (e' i))
  ext p q
  simp only [mptraceE_apply]
  rw [← (mcompEquiv (α := α) φ).sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  have key : ∀ x : ∀ i, ι' i → α i, (fun i => glue (e i) (x i) (mcompEquiv φ w i)) =
      fun i => glue (e' i) (x i) (w i) ∘ transferPerm (e i) (e' i) (φ i) :=
    fun x => funext fun i => (glue_comp_transferPerm (e i) (x i) (e' i) (φ i) (w i)).symm
  rw [key p, key q]
  exact hX (fun i => transferPerm (e i) (e' i) (φ i)) (fun i => glue (e' i) (p i) (w i))
    (fun i => glue (e' i) (q i) (w i))

/-- Partial traces compose. -/
lemma mptraceE_mptraceE [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)]
    (e : ∀ i, ι' i ⊕ κ i ≃ ι i) (e' : ∀ i, ι'' i ⊕ κ' i ≃ ι' i) (X : MOp ι α) :
    mptraceE e' (mptraceE e X) = mptraceE (fun i => assocEquiv (e i) (e' i)) X := by
  ext p q
  simp only [mptraceE_apply, glue_assocEquiv]
  rw [← (msumElimEquiv (α := α) (κ' := κ') (κ := κ)).sum_comp, Fintype.sum_prod_type]
  rfl

end mptraceE

/-! ### Reduced operators on a chosen set of copies -/

section mptrace

variable [Fintype P] [DecidableEq P] [∀ i, Fintype (α i)]

/-- Reduced operators of positive operators are positive. -/
lemma mptrace_posSemidef [∀ i, Finite (ι i)] (f : ∀ i, ι' i ↪ ι i) {X : MOp ι α}
    (hX : X.PosSemidef) : (mptrace f X).PosSemidef :=
  mptraceE_posSemidef _ hX

variable [∀ i, Fintype (ι i)]

/-- Reduced operators have the same trace. -/
lemma trace_mptrace [∀ i, DecidableEq (ι i)] [∀ i, Fintype (ι' i)] [∀ i, DecidableEq (ι' i)]
    (f : ∀ i, ι' i ↪ ι i) (X : MOp ι α) : (mptrace f X).trace = X.trace :=
  trace_mptraceE _ X

/-- Reducing commutes with partial transposes: the retained copies `j` of party `i` that are
transposed are those with `f i j ∈ S i`. -/
lemma mptrace_mpT [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (ι' i)] (f : ∀ i, ι' i ↪ ι i)
    (S : ∀ i, Finset (ι i)) (S' : ∀ i, Finset (ι' i)) (h : ∀ i j, f i j ∈ S i ↔ j ∈ S' i)
    (X : MOp ι α) : mptrace f (mpT S X) = mpT S' (mptrace f X) :=
  mptraceE_mpT _ S S' (fun i j => by simpa using h i j) X

/-- Reduced operators of Bose-symmetric operators are Bose symmetric. -/
lemma MIsBose.mptrace [∀ i, DecidableEq (ι i)] [∀ i, Fintype (ι' i)] [∀ i, DecidableEq (ι' i)]
    (f : ∀ i, ι' i ↪ ι i) {X : MOp ι α} (hX : MIsBose X) : MIsBose (PPTBose.mptrace f X) :=
  MIsBose.mptraceE _ hX

/-- Reduced operators of permutation-invariant operators are permutation invariant. -/
lemma IsMPermInvariant.mptrace (f : ∀ i, ι' i ↪ ι i) {X : MOp ι α} (hX : IsMPermInvariant X) :
    IsMPermInvariant (PPTBose.mptrace f X) :=
  IsMPermInvariant.mptraceE _ hX

/-- For a permutation-invariant operator, the reduced operator on a set of copies depends only
on the types labelling the retained copies, not on the choice of copies. -/
lemma mptrace_eq_of_isMPermInvariant [∀ i, Fintype (ι' i)] {X : MOp ι α}
    (hX : IsMPermInvariant X) (f f' : ∀ i, ι' i ↪ ι i) : mptrace f X = mptrace f' X :=
  mptraceE_eq_of_isMPermInvariant hX _ _

/-- For a permutation-invariant operator, reducing in two steps gives the same operator as
reducing in one step, whatever copies are retained in each step. -/
lemma mptrace_mptrace_of_isMPermInvariant [∀ i, Fintype (ι' i)] [∀ i, Fintype (ι'' i)]
    {X : MOp ι α} (hX : IsMPermInvariant X) (f : ∀ i, ι' i ↪ ι i) (f' : ∀ i, ι'' i ↪ ι' i)
    (f'' : ∀ i, ι'' i ↪ ι i) : mptrace f' (mptrace f X) = mptrace f'' X := by
  unfold mptrace
  rw [mptraceE_mptraceE]
  exact mptraceE_eq_of_isMPermInvariant hX _ _

end mptrace

/-! ### Extensions -/

/-- Tracing out copies of a Bose-symmetric extension of `ρ` gives a Bose-symmetric extension
of `ρ`, whichever copies are retained. -/
theorem IsMBoseExtension.mptrace {m : ℕ} {d k k' : Fin m → ℕ} {ρ : MOp₁ d} {X : MOpN d k}
    (hX : IsMBoseExtension ρ X) (hk' : ∀ i, 0 < k' i) (f : ∀ i, Fin (k' i) ↪ Fin (k i)) :
    IsMBoseExtension ρ (PPTBose.mptrace f X : MOpN d k') where
  pos := hk'
  state := ⟨mptrace_posSemidef f hX.state.1, by rw [trace_mptrace, hX.state.2]⟩
  bose := hX.bose.mptrace f
  marginal_eq := by
    unfold mmarginal
    rw [mptrace_mptrace_of_isMPermInvariant
      (hX.bose.isMPermInvariant hX.state.1.isHermitian) f _
      (fun i => pointEmb (⟨0, hX.pos i⟩ : Fin (k i)))]
    exact hX.marginal_eq

end PPTBose
