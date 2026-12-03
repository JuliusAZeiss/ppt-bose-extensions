import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Set

/-!
# Configurations of copies

A basis vector of `A^{⊗a}` is a *configuration* `x : ι → α`: a choice of a basis label
`x i : α` of `A` for every copy `i : ι` (in the paper `ι = Fin a` and `α = Fin d_A`).
This file contains the combinatorics of configurations that does not involve matrices:

* `swapOn S p q`: the configuration equal to `q` on the copies in `S` and to `p` elsewhere
  (this is what a partial transpose on `S` does to a pair of row and column indices);
* `glue e x z`: the configuration on all copies obtained from a configuration `x` of the
  retained copies and a configuration `z` of the remaining copies, where the equivalence
  `e : ι' ⊕ κ ≃ ι` says which copies are retained (`ι'`) and which are not (`κ`);
* `complEquiv f`: the splitting of the copies into the range of an embedding `f` and its
  complement;
* `exists_embedding_mem_iff`: an embedding with a prescribed preimage of a set of copies.
-/

namespace PPTBose

variable {ι ι' ι'' κ κ' : Type*} {α : Type*}

/-! ### Exchanging two configurations on a set of copies -/

/-- `swapOn S p q` agrees with `q` on the copies in `S` and with `p` on all other copies. -/
def swapOn [DecidableEq ι] (S : Finset ι) (p q : ι → α) : ι → α :=
  fun i => if i ∈ S then q i else p i

section swapOn

variable [DecidableEq ι] (S : Finset ι) (p q : ι → α)

@[simp] lemma swapOn_apply_of_mem {i : ι} (h : i ∈ S) : swapOn S p q i = q i := by
  simp [swapOn, h]

@[simp] lemma swapOn_apply_of_not_mem {i : ι} (h : i ∉ S) : swapOn S p q i = p i := by
  simp [swapOn, h]

@[simp] lemma swapOn_empty : swapOn (∅ : Finset ι) p q = p := by
  funext i; simp [swapOn]

@[simp] lemma swapOn_univ [Fintype ι] : swapOn (Finset.univ : Finset ι) p q = q := by
  funext i; simp [swapOn]

@[simp] lemma swapOn_self : swapOn S p p = p := by
  funext i; simp [swapOn]

lemma swapOn_compl [Fintype ι] : swapOn Sᶜ p q = swapOn S q p := by
  funext i; by_cases h : i ∈ S <;> simp [swapOn, h]

/-- Exchanging twice on the same set of copies gives back the original pair. -/
@[simp] lemma swapOn_swapOn : swapOn S (swapOn S p q) (swapOn S q p) = p := by
  funext i; by_cases h : i ∈ S <;> simp [swapOn, h]

lemma swapOn_comp (σ : Equiv.Perm ι) :
    swapOn S p q ∘ σ = swapOn (S.map σ.symm.toEmbedding) (p ∘ σ) (q ∘ σ) := by
  funext i
  simp only [Function.comp_apply, swapOn, Finset.mem_map_equiv, Equiv.symm_symm]

end swapOn

/-! ### Gluing configurations of retained and discarded copies -/

/-- The configuration on all copies `ι` which restricts to `x` on the retained copies and to
`z` on the remaining ones; `e : ι' ⊕ κ ≃ ι` identifies the retained copies with `ι'` and the
remaining ones with `κ`. -/
def glue (e : ι' ⊕ κ ≃ ι) (x : ι' → α) (z : κ → α) : ι → α :=
  fun i => Sum.elim x z (e.symm i)

section glue

variable (e : ι' ⊕ κ ≃ ι) (x x' : ι' → α) (z : κ → α)

@[simp] lemma glue_inl (j : ι') : glue e x z (e (Sum.inl j)) = x j := by
  simp [glue]

@[simp] lemma glue_inr (k : κ) : glue e x z (e (Sum.inr k)) = z k := by
  simp [glue]

/-- Gluing is a bijection between pairs of configurations and configurations of all copies. -/
def glueEquiv (e : ι' ⊕ κ ≃ ι) : (ι' → α) × (κ → α) ≃ (ι → α) where
  toFun xz := glue e xz.1 xz.2
  invFun p := (fun j => p (e (Sum.inl j)), fun k => p (e (Sum.inr k)))
  left_inv := by
    rintro ⟨x, z⟩
    simp
  right_inv := by
    intro p
    funext i
    obtain ⟨s, rfl⟩ := e.surjective i
    cases s <;> simp

@[simp] lemma glueEquiv_apply (xz : (ι' → α) × (κ → α)) :
    glueEquiv e xz = glue e xz.1 xz.2 := rfl

/-- Exchanging two glued configurations on a set `S` of copies only affects the retained
parts, on the set `S'` of retained copies lying in `S`. -/
lemma swapOn_glue [DecidableEq ι] [DecidableEq ι'] (S : Finset ι) (S' : Finset ι')
    (hS : ∀ j, e (Sum.inl j) ∈ S ↔ j ∈ S') :
    swapOn S (glue e x z) (glue e x' z) = glue e (swapOn S' x x') z := by
  funext i
  obtain ⟨s, rfl⟩ := e.surjective i
  cases s with
  | inl j =>
    by_cases h : j ∈ S'
    · simp [swapOn, h, (hS j).mpr h]
    · simp [swapOn, h, (hS j).not.mpr h]
  | inr k => simp [swapOn]

/-- A permutation `σ` of the retained copies, extended by the identity to all copies. -/
def extendPerm (e : ι' ⊕ κ ≃ ι) (σ : Equiv.Perm ι') : Equiv.Perm ι :=
  e.symm.trans ((Equiv.sumCongr σ (Equiv.refl κ)).trans e)

lemma glue_comp_extendPerm (σ : Equiv.Perm ι') :
    glue e x z ∘ extendPerm e σ = glue e (x ∘ σ) z := by
  funext i
  obtain ⟨s, rfl⟩ := e.surjective i
  cases s <;> simp [extendPerm, glue]

/-- The permutation of all copies relating two ways of splitting them into retained and
discarded copies, given a bijection `φ` between the two sets of discarded copies. -/
def transferPerm (e : ι' ⊕ κ ≃ ι) (e' : ι' ⊕ κ' ≃ ι) (φ : κ ≃ κ') : Equiv.Perm ι :=
  e.symm.trans ((Equiv.sumCongr (Equiv.refl ι') φ).trans e')

lemma glue_comp_transferPerm (e' : ι' ⊕ κ' ≃ ι) (φ : κ ≃ κ') (w : κ' → α) :
    glue e' x w ∘ transferPerm e e' φ = glue e x (w ∘ φ) := by
  funext i
  obtain ⟨s, rfl⟩ := e.surjective i
  cases s <;> simp [transferPerm, glue]

/-- Two splittings with the same retained copies have equally many discarded copies. -/
lemma card_discarded_eq [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (e : ι' ⊕ κ ≃ ι) (e' : ι' ⊕ κ' ≃ ι) : Fintype.card κ = Fintype.card κ' := by
  have h := Fintype.card_congr (e.trans e'.symm)
  simp only [Fintype.card_sum] at h
  omega

/-- Retaining `ι''` out of the copies `ι'`, which were themselves retained out of `ι`. -/
def assocEquiv (e : ι' ⊕ κ ≃ ι) (e' : ι'' ⊕ κ' ≃ ι') : ι'' ⊕ (κ' ⊕ κ) ≃ ι :=
  (Equiv.sumAssoc ι'' κ' κ).symm.trans ((Equiv.sumCongr e' (Equiv.refl κ)).trans e)

lemma glue_assocEquiv (e' : ι'' ⊕ κ' ≃ ι') (y : ι'' → α) (u : κ' ⊕ κ → α) :
    glue (assocEquiv e e') y u = glue e (glue e' y (u ∘ Sum.inl)) (u ∘ Sum.inr) := by
  funext i
  obtain ⟨s, rfl⟩ := e.surjective i
  cases s with
  | inl j =>
    obtain ⟨t, rfl⟩ := e'.surjective j
    cases t <;> simp [assocEquiv, glue]
  | inr k => simp [assocEquiv, glue]

end glue

/-! ### The splitting defined by an embedding -/

/-- The copies of `ι` that are not in the range of the embedding `f`. -/
def Rest (f : ι' ↪ ι) : Type _ := ↥(Set.range f)ᶜ

noncomputable instance (f : ι' ↪ ι) : DecidableEq (Rest f) := Classical.decEq _

noncomputable instance [Finite ι] (f : ι' ↪ ι) : Fintype (Rest f) :=
  haveI : Finite (Rest f) := inferInstanceAs (Finite ↥(Set.range f)ᶜ)
  Fintype.ofFinite _

open Classical in
/-- The copies `ι` split into the range of the embedding `f : ι' ↪ ι` (identified with `ι'`)
and its complement `Rest f`. -/
noncomputable def complEquiv (f : ι' ↪ ι) : ι' ⊕ Rest f ≃ ι :=
  show ι' ⊕ ↥(Set.range f)ᶜ ≃ ι from
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range f))

@[simp] lemma complEquiv_inl (f : ι' ↪ ι) (j : ι') : complEquiv f (Sum.inl j) = f j := rfl

/-- The embedding of a one-element set of copies onto the copy `i`. -/
def pointEmb (i : ι) : Unit ↪ ι := ⟨fun _ => i, fun _ _ _ => rfl⟩

@[simp] lemma pointEmb_apply (i : ι) (u : Unit) : pointEmb i u = i := rfl

/-! ### Embeddings with a prescribed preimage -/

/-- If `R` has at most as many elements as `S`, and the complement of `R` at most as many as
the complement of `S`, then some embedding maps `R` into `S` and the complement of `R` into
the complement of `S`. -/
theorem exists_embedding_mem_iff [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (R : Finset ι') (S : Finset ι) (h₁ : R.card ≤ S.card) (h₂ : Rᶜ.card ≤ Sᶜ.card) :
    ∃ f : ι' ↪ ι, ∀ j, f j ∈ S ↔ j ∈ R := by
  obtain ⟨f₁⟩ : Nonempty ({j // j ∈ R} ↪ {i // i ∈ S}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using h₁)
  obtain ⟨f₂⟩ : Nonempty ({j // j ∈ Rᶜ} ↪ {i // i ∈ Sᶜ}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using h₂)
  let g : ι' → ι := fun j =>
    if h : j ∈ R then (f₁ ⟨j, h⟩ : ι) else (f₂ ⟨j, Finset.mem_compl.mpr h⟩ : ι)
  have hg : ∀ j, g j ∈ S ↔ j ∈ R := by
    intro j
    by_cases h : j ∈ R
    · simp only [g, h, dif_pos, iff_true]
      exact (f₁ ⟨j, h⟩).2
    · simp only [g, h, dif_neg, not_false_eq_true, iff_false]
      exact Finset.mem_compl.mp (f₂ ⟨j, Finset.mem_compl.mpr h⟩).2
  refine ⟨⟨g, ?_⟩, hg⟩
  intro j j' hjj'
  by_cases h : j ∈ R
  · have h' : j' ∈ R := (hg j').mp (hjj' ▸ (hg j).mpr h)
    simp only [g, h, h', dif_pos] at hjj'
    simpa using f₁.injective (Subtype.ext hjj')
  · have h' : j' ∉ R := fun h' => h ((hg j).mp (hjj' ▸ (hg j').mpr h'))
    simp only [g, h, h', dif_neg, not_false_eq_true] at hjj'
    simpa using f₂.injective (Subtype.ext hjj')

end PPTBose
