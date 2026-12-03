import PPTBose.Marginal
import PPTBose.TraceNorm

/-!
# Local embeddings

The paper proves its lower bounds in the smallest dimensions (`2 × 2`, `3 × 3`, `4 × 2`) and
extends them to larger local dimensions "by local isometric embedding". This file provides that
step for embeddings of basis labels.

* `extZ e M` is the operator `M` extended by zero along an injective map `e` of index sets:
  `(extZ e M) (e i) (e j) = M i j`, and all other entries vanish.
* For injective maps `φ`, `ψ` of the basis labels of `A` and `B`, `confMap φ ψ` is the induced
  map of configurations of copies. Extension by zero along `confMap φ ψ` preserves positivity,
  the trace, Bose symmetry and permutation invariance, and it commutes with partial transposes
  and with marginals (`pT_extZ`, `marginal_extZ`).
* Consequently the sets `D^sym`, `D^bal`, `D^all`, `D^perm` and the set of Proposition 5 are
  mapped into the corresponding sets for larger local dimensions, and a lower bound certified
  by a witness is transported (`WitnessGE.emb`).
-/

open scoped ComplexOrder
open Matrix

-- Finiteness and decidability assumptions are stated once per section; a few lemmas do not
-- need all of them.
set_option linter.unusedSectionVars false

noncomputable section

namespace PPTBose

/-! ### Extension by zero along an injective map of index sets -/

section extZ

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The matrix of the isometry `|i⟩ ↦ |e i⟩`. -/
def isoMat (e : m → n) : Matrix n m ℂ := Matrix.of fun p i => if p = e i then 1 else 0

/-- The operator `M`, extended by zero along `e`: `V M V†` for the isometry `V = isoMat e`. -/
def extZ (e : m → n) (M : Matrix m m ℂ) : Matrix n n ℂ := isoMat e * M * (isoMat e)ᴴ

lemma extZ_apply' (e : m → n) (M : Matrix m m ℂ) (p q : n) :
    extZ e M p q =
      ∑ j, ∑ i, (if p = e i then 1 else 0) * M i j * (if q = e j then 1 else 0) := by
  simp only [extZ, Matrix.mul_apply, isoMat, of_apply, conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

variable {e : m → n}

lemma extZ_apply (he : Function.Injective e) (M : Matrix m m ℂ) (i j : m) :
    extZ e M (e i) (e j) = M i j := by
  rw [extZ_apply']
  have h1 : ∀ j', (∑ i', (if e i = e i' then 1 else 0) * M i' j' *
      (if e j = e j' then 1 else 0)) = M i j' * (if e j = e j' then 1 else 0) := by
    intro j'
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      simp [he.ne hi'.symm]
    · simp
  simp_rw [h1]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [he.ne hj'.symm]
  · simp

lemma extZ_apply_eq_zero (e : m → n) (M : Matrix m m ℂ) {p q : n}
    (h : ¬(p ∈ Set.range e ∧ q ∈ Set.range e)) : extZ e M p q = 0 := by
  rw [extZ_apply']
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
  rcases not_and_or.mp h with hp | hq
  · have : ¬p = e i := fun h' => hp ⟨i, h'.symm⟩
    rw [if_neg this]
    simp
  · have : ¬q = e j := fun h' => hq ⟨j, h'.symm⟩
    rw [if_neg this]
    simp

lemma extZ_neg (e : m → n) (M : Matrix m m ℂ) : extZ e (-M) = -extZ e M := by
  simp [extZ]

lemma extZ_posSemidef (e : m → n) {M : Matrix m m ℂ} (hM : M.PosSemidef) :
    (extZ e M).PosSemidef :=
  hM.mul_mul_conjTranspose_same (isoMat e)

lemma extZ_isHermitian (e : m → n) {M : Matrix m m ℂ} (hM : M.IsHermitian) :
    (extZ e M).IsHermitian :=
  isHermitian_mul_mul_conjTranspose (isoMat e) hM

lemma extZ_submatrix (he : Function.Injective e) (M : Matrix m m ℂ) :
    (extZ e M).submatrix e e = M := by
  ext i j
  exact extZ_apply he M i j

lemma trace_extZ (he : Function.Injective e) (M : Matrix m m ℂ) :
    (extZ e M).trace = M.trace := by
  simp only [Matrix.trace, diag_apply]
  refine (Fintype.sum_of_injective e he _ _ (fun p hp => ?_) (fun i => ?_)).symm
  · exact extZ_apply_eq_zero e M (fun h => hp h.1)
  · exact (extZ_apply he M i i).symm

lemma trace_extZ_mul (he : Function.Injective e) (W : Matrix m m ℂ) (R : Matrix n n ℂ) :
    (extZ e W * R).trace = (W * R.submatrix e e).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, submatrix_apply]
  refine (Fintype.sum_of_injective e he _ _ (fun p hp => ?_) (fun i => ?_)).symm
  · exact Finset.sum_eq_zero fun q _ => by
      rw [extZ_apply_eq_zero e W (fun h => hp h.1), zero_mul]
  · refine Fintype.sum_of_injective e he _ _ (fun q hq => ?_) (fun j => ?_)
    · rw [extZ_apply_eq_zero e W (fun h => hq h.2), zero_mul]
    · rw [extZ_apply he]

lemma star_dotProduct_extZ_mulVec (he : Function.Injective e) (M : Matrix m m ℂ)
    (w : n → ℂ) : star w ⬝ᵥ (extZ e M *ᵥ w) = star (w ∘ e) ⬝ᵥ (M *ᵥ (w ∘ e)) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Function.comp_apply]
  refine (Fintype.sum_of_injective e he _ _ (fun p hp => ?_) (fun i => ?_)).symm
  · rw [Finset.sum_eq_zero fun q _ => by
      rw [extZ_apply_eq_zero e M (fun h => hp h.1), zero_mul], mul_zero]
  · congr 1
    refine Fintype.sum_of_injective e he _ _ (fun q hq => ?_) (fun j => ?_)
    · rw [extZ_apply_eq_zero e M (fun h => hq h.2), zero_mul]
    · rw [extZ_apply he]

variable [DecidableEq m]

/-- If `W ≤ 1` then the extension of `W` by zero is `≤ 1`. -/
lemma one_sub_extZ_posSemidef (he : Function.Injective e) {W : Matrix m m ℂ}
    (h : (1 - W).PosSemidef) : (1 - extZ e W).PosSemidef := by
  classical
  have key : 1 - extZ e W =
      extZ e (1 - W) + diagonal (fun p => if p ∈ Set.range e then (0 : ℂ) else 1) := by
    ext p q
    by_cases hp : p ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hp
      by_cases hq : q ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hq
        simp [extZ_apply he, Matrix.one_apply, he.eq_iff, diagonal_apply]
      · have hne : e i ≠ q := fun h => hq ⟨i, h⟩
        simp [extZ_apply_eq_zero e _ (fun h => hq h.2), hne]
    · have h0 : ∀ M : Matrix m m ℂ, extZ e M p q = 0 := fun M =>
        extZ_apply_eq_zero e M (fun h => hp h.1)
      by_cases hpq : p = q
      · subst hpq
        rw [Matrix.sub_apply, Matrix.add_apply, h0, h0, diagonal_apply_eq, if_neg hp]
        simp
      · simp [h0, hpq]
  rw [key]
  exact (extZ_posSemidef e h).add (PosSemidef.diagonal fun p => by
    by_cases hp : p ∈ Set.range e <;> simp [hp])

/-- If `-1 ≤ W` then the extension of `W` by zero is `≥ -1`. -/
lemma one_add_extZ_posSemidef (he : Function.Injective e) {W : Matrix m m ℂ}
    (h : (1 + W).PosSemidef) : (1 + extZ e W).PosSemidef := by
  have h' := one_sub_extZ_posSemidef he (W := -W) (by simpa [sub_neg_eq_add] using h)
  simpa [extZ_neg, sub_neg_eq_add] using h'

end extZ

/-! ### Embeddings of the basis labels of the two systems -/

section product

variable {α α' β β' : Type*} [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
  [DecidableEq α] [DecidableEq β]

lemma pW_extZ {φ : α' → α} {ψ : β' → β} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) (W : Matrix (α' × β') (α' × β') ℂ) (u : α → ℂ) (v : β → ℂ) :
    pW (extZ (Prod.map φ ψ) W) u v = pW W (u ∘ φ) (v ∘ ψ) := by
  unfold pW
  rw [star_dotProduct_extZ_mulVec (hφ.prodMap hψ)]
  rfl

end product

/-! ### Configurations of copies -/

section copies

variable {ι₁ ι₂ : Type*} {α α' β β' : Type*}

/-- The map of configurations induced by maps `φ`, `ψ` of the basis labels of the two
systems. -/
def confMap (φ : α' → α) (ψ : β' → β) :
    (ι₁ → α') × (ι₂ → β') → (ι₁ → α) × (ι₂ → β) :=
  fun p => (φ ∘ p.1, ψ ∘ p.2)

lemma confMap_injective {φ : α' → α} {ψ : β' → β} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) :
    Function.Injective (confMap φ ψ : (ι₁ → α') × (ι₂ → β') → (ι₁ → α) × (ι₂ → β)) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [confMap, Prod.mk.injEq] at h
  exact Prod.ext (hφ.comp_left h.1) (hψ.comp_left h.2)

lemma mem_range_confMap {φ : α' → α} {ψ : β' → β} (p : (ι₁ → α) × (ι₂ → β)) :
    p ∈ Set.range (confMap φ ψ : (ι₁ → α') × (ι₂ → β') → (ι₁ → α) × (ι₂ → β)) ↔
      (∀ i, p.1 i ∈ Set.range φ) ∧ (∀ j, p.2 j ∈ Set.range ψ) := by
  constructor
  · rintro ⟨p', rfl⟩
    exact ⟨fun i => ⟨p'.1 i, rfl⟩, fun j => ⟨p'.2 j, rfl⟩⟩
  · rintro ⟨h₁, h₂⟩
    choose x hx using h₁
    choose y hy using h₂
    exact ⟨(x, y), Prod.ext (funext hx) (funext hy)⟩

lemma swapOn_comp_left [DecidableEq ι₁] (S : Finset ι₁) (φ : α' → α) (x x' : ι₁ → α') :
    swapOn S (φ ∘ x) (φ ∘ x') = φ ∘ swapOn S x x' := by
  funext i
  by_cases h : i ∈ S <;> simp [swapOn, h]

lemma comp_perm_mem_range_confMap {φ : α' → α} {ψ : β' → β} (σ₁ : Equiv.Perm ι₁) (σ₂ : Equiv.Perm ι₂)
    (p : (ι₁ → α) × (ι₂ → β)) :
    (p.1 ∘ σ₁, p.2 ∘ σ₂) ∈ Set.range (confMap φ ψ : (ι₁ → α') × (ι₂ → β') → _) ↔
      p ∈ Set.range (confMap φ ψ : (ι₁ → α') × (ι₂ → β') → _) := by
  rw [mem_range_confMap, mem_range_confMap]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i => by simpa using h₁ (σ₁.symm i), fun j => by simpa using h₂ (σ₂.symm j)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i => h₁ (σ₁ i), fun j => h₂ (σ₂ j)⟩

variable [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [DecidableEq α] [DecidableEq β]

variable {φ : α' → α} {ψ : β' → β}

/-- Extension by zero along an embedding of the basis labels commutes with partial
transposes. -/
lemma pT_extZ (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (S₁ : Finset ι₁)
    (S₂ : Finset ι₂) (X : BiOp ι₁ α' ι₂ β') :
    pT S₁ S₂ (extZ (confMap φ ψ) X) = extZ (confMap φ ψ) (pT S₁ S₂ X) := by
  have hE := confMap_injective (ι₁ := ι₁) (ι₂ := ι₂) hφ hψ
  ext p q
  rw [pT_apply]
  by_cases h : p ∈ Set.range (confMap φ ψ : (ι₁ → α') × (ι₂ → β') → _) ∧
      q ∈ Set.range (confMap φ ψ : (ι₁ → α') × (ι₂ → β') → _)
  · obtain ⟨⟨p', rfl⟩, ⟨q', rfl⟩⟩ := h
    have e1 : (swapOn S₁ (confMap φ ψ p').1 (confMap φ ψ q').1,
        swapOn S₂ (confMap φ ψ p').2 (confMap φ ψ q').2) =
        confMap φ ψ (swapOn S₁ p'.1 q'.1, swapOn S₂ p'.2 q'.2) := by
      simp only [confMap, swapOn_comp_left]
    have e2 : (swapOn S₁ (confMap φ ψ q').1 (confMap φ ψ p').1,
        swapOn S₂ (confMap φ ψ q').2 (confMap φ ψ p').2) =
        confMap φ ψ (swapOn S₁ q'.1 p'.1, swapOn S₂ q'.2 p'.2) := by
      simp only [confMap, swapOn_comp_left]
    rw [e1, e2, extZ_apply hE, extZ_apply hE, pT_apply]
  · rw [extZ_apply_eq_zero _ _ h, extZ_apply_eq_zero]
    intro h'
    apply h
    rw [mem_range_confMap, mem_range_confMap] at h' ⊢
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := h'
    refine ⟨⟨fun i => ?_, fun j => ?_⟩, ⟨fun i => ?_, fun j => ?_⟩⟩
    · by_cases hi : i ∈ S₁
      · simpa [swapOn, hi] using b1 i
      · simpa [swapOn, hi] using a1 i
    · by_cases hj : j ∈ S₂
      · simpa [swapOn, hj] using b2 j
      · simpa [swapOn, hj] using a2 j
    · by_cases hi : i ∈ S₁
      · simpa [swapOn, hi] using a1 i
      · simpa [swapOn, hi] using b1 i
    · by_cases hj : j ∈ S₂
      · simpa [swapOn, hj] using a2 j
      · simpa [swapOn, hj] using b2 j

variable [DecidableEq α'] [DecidableEq β']

/-- Extension by zero along an embedding of the basis labels preserves Bose symmetry. -/
lemma IsBose.extZ (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    {X : BiOp ι₁ α' ι₂ β'} (hX : IsBose X) : IsBose (PPTBose.extZ (confMap φ ψ) X) := by
  have hE := confMap_injective (ι₁ := ι₁) (ι₂ := ι₂) hφ hψ
  rw [isBose_iff] at hX ⊢
  intro σ₁ σ₂ p q
  by_cases h : p ∈ Set.range (confMap φ ψ : (ι₁ → α') × (ι₂ → β') → _) ∧
      q ∈ Set.range (confMap φ ψ : (ι₁ → α') × (ι₂ → β') → _)
  · obtain ⟨⟨p', rfl⟩, ⟨q', rfl⟩⟩ := h
    have e1 : ((confMap φ ψ p').1 ∘ σ₁, (confMap φ ψ p').2 ∘ σ₂) =
        confMap φ ψ (p'.1 ∘ σ₁, p'.2 ∘ σ₂) := rfl
    rw [e1, extZ_apply hE, extZ_apply hE]
    exact hX σ₁ σ₂ p' q'
  · rw [extZ_apply_eq_zero _ _ h, extZ_apply_eq_zero]
    exact fun h' => h ⟨(comp_perm_mem_range_confMap σ₁ σ₂ p).mp h'.1, h'.2⟩

omit [DecidableEq α'] [DecidableEq β'] in
/-- Extension by zero along an embedding of the basis labels preserves permutation
invariance. -/
lemma IsPermInvariant.extZ (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    {X : BiOp ι₁ α' ι₂ β'} (hX : IsPermInvariant X) :
    IsPermInvariant (PPTBose.extZ (confMap φ ψ) X) := by
  have hE := confMap_injective (ι₁ := ι₁) (ι₂ := ι₂) hφ hψ
  intro σ₁ σ₂ p q
  by_cases h : p ∈ Set.range (confMap φ ψ : (ι₁ → α') × (ι₂ → β') → _) ∧
      q ∈ Set.range (confMap φ ψ : (ι₁ → α') × (ι₂ → β') → _)
  · obtain ⟨⟨p', rfl⟩, ⟨q', rfl⟩⟩ := h
    have e1 : ((confMap φ ψ p').1 ∘ σ₁, (confMap φ ψ p').2 ∘ σ₂) =
        confMap φ ψ (p'.1 ∘ σ₁, p'.2 ∘ σ₂) := rfl
    have e2 : ((confMap φ ψ q').1 ∘ σ₁, (confMap φ ψ q').2 ∘ σ₂) =
        confMap φ ψ (q'.1 ∘ σ₁, q'.2 ∘ σ₂) := rfl
    rw [e1, e2, extZ_apply hE, extZ_apply hE]
    exact hX σ₁ σ₂ p' q'
  · rw [extZ_apply_eq_zero _ _ h, extZ_apply_eq_zero]
    exact fun h' => h ⟨(comp_perm_mem_range_confMap σ₁ σ₂ p).mp h'.1,
      (comp_perm_mem_range_confMap σ₁ σ₂ q).mp h'.2⟩

/-- Extension by zero along an embedding of the basis labels commutes with marginals. -/
theorem marginal_extZ (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (i : ι₁)
    (j : ι₂) (X : BiOp ι₁ α' ι₂ β') :
    marginal i j (extZ (confMap φ ψ) X) = extZ (Prod.map φ ψ) (marginal i j X) := by
  have hE := confMap_injective (ι₁ := ι₁) (ι₂ := ι₂) hφ hψ
  have hE₁ : Function.Injective (Prod.map φ ψ) := hφ.prodMap hψ
  ext p q
  rw [marginal_apply_eq_sum_update]
  by_cases h : p ∈ Set.range (Prod.map φ ψ) ∧ q ∈ Set.range (Prod.map φ ψ)
  · obtain ⟨⟨p', rfl⟩, ⟨q', rfl⟩⟩ := h
    rw [extZ_apply hE₁, marginal_apply_eq_sum_update]
    have hL : ∀ F : (ι₁ → α) × (ι₂ → β) → ℂ,
        (∑ x : ι₁ → α, ∑ y : ι₂ → β, F (x, y)) = ∑ P, F P := fun F =>
      (Fintype.sum_prod_type F).symm
    have hR : ∀ F : (ι₁ → α') × (ι₂ → β') → ℂ,
        (∑ x : ι₁ → α', ∑ y : ι₂ → β', F (x, y)) = ∑ P, F P := fun F =>
      (Fintype.sum_prod_type F).symm
    rw [hL fun P => if P.1 i = (Prod.map φ ψ p').1 ∧ P.2 j = (Prod.map φ ψ p').2 then
        extZ (confMap φ ψ) X P
          (Function.update P.1 i (Prod.map φ ψ q').1, Function.update P.2 j (Prod.map φ ψ q').2)
        else 0,
      hR fun P => if P.1 i = p'.1 ∧ P.2 j = p'.2 then
        X P (Function.update P.1 i q'.1, Function.update P.2 j q'.2) else 0]
    refine (Fintype.sum_of_injective (confMap φ ψ) hE _ _ (fun P hP => ?_) (fun P' => ?_)).symm
    · split_ifs
      · exact extZ_apply_eq_zero _ _ (fun h => hP h.1)
      · rfl
    · have hupd : (Function.update (confMap φ ψ P').1 i (Prod.map φ ψ q').1,
          Function.update (confMap φ ψ P').2 j (Prod.map φ ψ q').2) =
          confMap φ ψ (Function.update P'.1 i q'.1, Function.update P'.2 j q'.2) := by
        simp only [confMap, Prod.map_fst, Prod.map_snd, Function.comp_update]
      have hc : ((confMap φ ψ P').1 i = (Prod.map φ ψ p').1 ∧
          (confMap φ ψ P').2 j = (Prod.map φ ψ p').2) ↔ (P'.1 i = p'.1 ∧ P'.2 j = p'.2) := by
        simp only [confMap, Prod.map_fst, Prod.map_snd, Function.comp_apply, hφ.eq_iff,
          hψ.eq_iff]
      rw [hupd, extZ_apply hE]
      exact if_congr hc.symm rfl rfl
  · rw [extZ_apply_eq_zero _ _ h]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hc
    · apply extZ_apply_eq_zero
      intro h'
      apply h
      rw [mem_range_confMap, mem_range_confMap] at h'
      constructor
      · obtain ⟨a, ha⟩ := h'.1.1 i
        obtain ⟨b, hb⟩ := h'.1.2 j
        exact ⟨(a, b), Prod.ext (ha.trans hc.1) (hb.trans hc.2)⟩
      · obtain ⟨a, ha⟩ := h'.2.1 i
        obtain ⟨b, hb⟩ := h'.2.2 j
        simp only [Function.update_self] at ha hb
        exact ⟨(a, b), Prod.ext ha hb⟩
    · rfl

end copies

/-! ### The sets of extendible states -/

variable {dA dB dA' dB' a b : ℕ} {φ : Fin dA' → Fin dA} {ψ : Fin dB' → Fin dB}

lemma IsBoseExtension.extZ (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    {ρ : Op₁ dA' dB'} {X : Op dA' dB' a b} (hX : IsBoseExtension ρ X) :
    IsBoseExtension (PPTBose.extZ (Prod.map φ ψ) ρ)
      (PPTBose.extZ (confMap φ ψ) X : Op dA dB a b) where
  pos_a := hX.pos_a
  pos_b := hX.pos_b
  state := ⟨extZ_posSemidef _ hX.state.1, by
    rw [trace_extZ (confMap_injective hφ hψ), hX.state.2]⟩
  bose := hX.bose.extZ hφ hψ
  marginal_eq := by rw [marginal_extZ hφ hψ, hX.marginal_eq]

lemma IsPermExtension.extZ (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    {ρ : Op₁ dA' dB'} {X : Op dA' dB' a b} (hX : IsPermExtension ρ X) :
    IsPermExtension (PPTBose.extZ (Prod.map φ ψ) ρ)
      (PPTBose.extZ (confMap φ ψ) X : Op dA dB a b) where
  pos_a := hX.pos_a
  pos_b := hX.pos_b
  state := ⟨extZ_posSemidef _ hX.state.1, by
    rw [trace_extZ (confMap_injective hφ hψ), hX.state.2]⟩
  perm := hX.perm.extZ hφ hψ
  marginal_eq := by rw [marginal_extZ hφ hψ, hX.marginal_eq]

lemma extZ_mem_Dsym (hφ : Function.Injective φ) (hψ : Function.Injective ψ) {ρ : Op₁ dA' dB'}
    (h : ρ ∈ Dsym dA' dB' a b) : extZ (Prod.map φ ψ) ρ ∈ Dsym dA dB a b := by
  obtain ⟨X, hX⟩ := h
  exact ⟨_, hX.extZ hφ hψ⟩

lemma extZ_mem_Dbal (hφ : Function.Injective φ) (hψ : Function.Injective ψ) {ρ : Op₁ dA' dB'}
    (h : ρ ∈ Dbal dA' dB' a b) : extZ (Prod.map φ ψ) ρ ∈ Dbal dA dB a b := by
  obtain ⟨X, hX, SA, SB, hSA, hSB, hS⟩ := h
  exact ⟨_, hX.extZ hφ hψ, SA, SB, hSA, hSB, by
    rw [pT_extZ hφ hψ]; exact extZ_posSemidef _ hS⟩

lemma extZ_mem_Dall (hφ : Function.Injective φ) (hψ : Function.Injective ψ) {ρ : Op₁ dA' dB'}
    (h : ρ ∈ Dall dA' dB' a b) : extZ (Prod.map φ ψ) ρ ∈ Dall dA dB a b := by
  obtain ⟨X, hX, hall⟩ := h
  exact ⟨_, hX.extZ hφ hψ, fun SA SB => by
    rw [pT_extZ hφ hψ]; exact extZ_posSemidef _ (hall SA SB)⟩

lemma extZ_mem_Dperm (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    {ρ : Op₁ dA' dB'} (h : ρ ∈ Dperm dA' dB' a b) :
    extZ (Prod.map φ ψ) ρ ∈ Dperm dA dB a b := by
  obtain ⟨X, hX, hall⟩ := h
  exact ⟨_, hX.extZ hφ hψ, fun SA SB => by
    rw [pT_extZ hφ hψ]; exact extZ_posSemidef _ (hall SA SB)⟩

lemma extZ_mem_DbipB (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    {ρ : Op₁ dA' dB'} (h : ρ ∈ DbipB dA' dB' a b) :
    extZ (Prod.map φ ψ) ρ ∈ DbipB dA dB a b := by
  obtain ⟨X, hX, hS⟩ := h
  exact ⟨_, hX.extZ hφ hψ, by rw [pT_extZ hφ hψ]; exact extZ_posSemidef _ hS⟩

/-- A lower bound certified by a witness is transported by an embedding of the basis labels:
the state and the witness are extended by zero. -/
theorem WitnessGE.emb (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    {D : Set (Op₁ dA' dB')} {D' : Set (Op₁ dA dB)} {ε : ℝ} (h : WitnessGE D ε)
    (hD : ∀ ρ ∈ D, extZ (Prod.map φ ψ) ρ ∈ D') : WitnessGE D' ε := by
  obtain ⟨ρ, hρ, hH, W, h₁, h₂, hbp, hε⟩ := h
  have hE : Function.Injective (Prod.map φ ψ) := hφ.prodMap hψ
  refine ⟨extZ (Prod.map φ ψ) ρ, hD ρ hρ, extZ_isHermitian _ hH, extZ (Prod.map φ ψ) W,
    one_sub_extZ_posSemidef hE h₁, one_add_extZ_posSemidef hE h₂, fun u v => ?_, ?_⟩
  · rw [pW_extZ hφ hψ]
    exact hbp _ _
  · rwa [trace_extZ_mul hE, extZ_submatrix hE]

end PPTBose
