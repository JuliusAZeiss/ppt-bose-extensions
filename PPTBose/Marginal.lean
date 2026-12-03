import PPTBose.States

/-!
# A formula for marginals

`marginal_apply_eq_sum_update`: the entry of the marginal of `X` on the copies `A_i B_j` at
`(a, b), (a', b')` is the sum of the entries `X (x, y) (x[i ↦ a'], y[j ↦ b'])` over all
configurations `x`, `y` with `x i = a` and `y j = b`. This form is convenient for computing
marginals of explicitly given operators.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

variable {ι ι' ι₁ ι₂ : Type*} {α β : Type*}

lemma glue_complEquiv_apply (f : ι' ↪ ι) (x : ι' → α) (z : Rest f → α) (j : ι') :
    glue (complEquiv f) x z (f j) = x j := by
  rw [← complEquiv_inl f j, glue_inl]

/-- Changing the retained copy of a glued configuration. -/
lemma update_glue_pointEmb [DecidableEq ι] (i : ι) (a a' : α) (z : Rest (pointEmb i) → α) :
    Function.update (glue (complEquiv (pointEmb i)) (fun _ => a) z) i a' =
      glue (complEquiv (pointEmb i)) (fun _ => a') z := by
  funext l
  obtain ⟨s, rfl⟩ := (complEquiv (pointEmb i)).surjective l
  cases s with
  | inl u =>
    have h : complEquiv (pointEmb i) (Sum.inl u) = i := complEquiv_inl (pointEmb i) u
    rw [glue_inl, h, Function.update_self]
  | inr r =>
    have hne : complEquiv (pointEmb i) (Sum.inr r) ≠ i := by
      intro h
      have h' := (complEquiv (pointEmb i)).injective
        (h.trans (complEquiv_inl (pointEmb i) ()).symm)
      cases h'
    rw [Function.update_of_ne hne, glue_inr, glue_inr]

/-- Summing over the configurations with a prescribed label on the copy `i` is the same as
summing over the configurations of the other copies. -/
lemma sum_ite_apply_eq [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {M : Type*}
    [AddCommMonoid M] (i : ι) (a : α) (G : (ι → α) → M) :
    ∑ x : ι → α, (if x i = a then G x else 0) =
      ∑ z : Rest (pointEmb i) → α, G (glue (complEquiv (pointEmb i)) (fun _ => a) z) := by
  have hi : ∀ (a' : α) (z : Rest (pointEmb i) → α),
      glue (complEquiv (pointEmb i)) (fun _ => a') z i = a' := fun a' z =>
    glue_complEquiv_apply (pointEmb i) (fun _ => a') z ()
  rw [← (glueEquiv (complEquiv (pointEmb i))).sum_comp, Fintype.sum_prod_type,
    ← (Equiv.funUnique Unit α).symm.sum_comp]
  have hsymm : ∀ a' : α, (Equiv.funUnique Unit α).symm a' = fun _ => a' := fun _ => rfl
  simp only [glueEquiv_apply, hsymm, hi]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    simp [ha']
  · simp

section

variable [Fintype α] [Fintype β] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  [DecidableEq α] [DecidableEq β]

/-- The marginal on `A_i B_j` in terms of entries of `X`. -/
theorem marginal_apply_eq_sum_update (i : ι₁) (j : ι₂) (X : BiOp ι₁ α ι₂ β) (p q : α × β) :
    marginal i j X p q = ∑ x : ι₁ → α, ∑ y : ι₂ → β,
      if x i = p.1 ∧ y j = p.2 then
        X (x, y) (Function.update x i q.1, Function.update y j q.2) else 0 := by
  have h1 : ∀ x : ι₁ → α, (∑ y : ι₂ → β,
      if x i = p.1 ∧ y j = p.2 then
        X (x, y) (Function.update x i q.1, Function.update y j q.2) else 0) =
      if x i = p.1 then (∑ y : ι₂ → β, if y j = p.2 then
        X (x, y) (Function.update x i q.1, Function.update y j q.2) else 0) else 0 := by
    intro x
    by_cases hx : x i = p.1 <;> simp [hx]
  simp only [h1]
  rw [sum_ite_apply_eq i p.1]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [sum_ite_apply_eq j p.2]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [update_glue_pointEmb, update_glue_pointEmb]

end

/-! ### Further properties of marginals -/

lemma inv_natCast_nonneg (n : ℕ) : (0 : ℂ) ≤ (n : ℂ)⁻¹ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  exact Complex.zero_le_real.mpr (by positivity)

section

variable [Fintype α] [Fintype β] [Fintype ι₁] [Fintype ι₂]

/-- The marginal on `A_i B_j` as a sum over the configurations of the other copies. -/
lemma marginal_apply (i : ι₁) (j : ι₂) (X : BiOp ι₁ α ι₂ β) (p q : α × β) :
    marginal i j X p q = ∑ z : Rest (pointEmb i) → α, ∑ w : Rest (pointEmb j) → β,
      X (glue (complEquiv (pointEmb i)) (fun _ => p.1) z,
          glue (complEquiv (pointEmb j)) (fun _ => p.2) w)
        (glue (complEquiv (pointEmb i)) (fun _ => q.1) z,
          glue (complEquiv (pointEmb j)) (fun _ => q.2) w) := rfl

lemma marginal_posSemidef (i : ι₁) (j : ι₂) {X : BiOp ι₁ α ι₂ β} (hX : X.PosSemidef) :
    (marginal i j X).PosSemidef :=
  (ptrace_posSemidef _ _ hX).submatrix _

/-- Marginals preserve the trace. -/
lemma trace_marginal [DecidableEq ι₁] [DecidableEq ι₂] (i : ι₁) (j : ι₂)
    (X : BiOp ι₁ α ι₂ β) : (marginal i j X).trace = X.trace := by
  rw [← trace_ptrace (pointEmb i) (pointEmb j) X]
  exact Equiv.sum_comp ((Equiv.funUnique Unit α).symm.prodCongr (Equiv.funUnique Unit β).symm)
    fun P => ptrace (pointEmb i) (pointEmb j) X P P

end

/-- The number of copies other than a given one. -/
lemma card_rest_pointEmb {ι : Type*} [Fintype ι] (i : ι) :
    Fintype.card (Rest (pointEmb i)) + 1 = Fintype.card ι := by
  have h := Fintype.card_congr (complEquiv (pointEmb i))
  rw [Fintype.card_sum, Fintype.card_unit] at h
  omega

end PPTBose
