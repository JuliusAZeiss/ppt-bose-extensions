import PPTBose.ChoiLam
import PPTBose.LocalEmbedding

/-!
# Proposition 5: PPT across the bipartition alone

This file formalises Appendix C. The index basis of `ℂ³` is used as the Fourier basis
`|f_0⟩, |f_1⟩, |f_2⟩` of the paper; the partial transpose `pT` then refers to this basis. This
is legitimate because positivity of a partial transpose does not depend on the local basis
(Sec. II of the paper); the positivity of the partial transpose is verified here directly in
the basis that is used.

* `jt x k` are the entries of the embedding `J̃ : ℂ³ → Sym^a(ℂ³)` with `J̃|f_0⟩ = |f_0…f_0⟩`
  and `J̃|f_k⟩ = ∑_r |f_0 … f_k … f_0⟩` (`f_k` on the copy `r`) for `k = 1, 2`. In the notation
  of the paper `J̃_a = J_a G_{√a}`.
* `bipOp a b τ = (J̃_a ⊗ J̃_b) τ (J̃_a ⊗ J̃_b)†` is Bose symmetric, and its partial transpose on
  all copies of `B` is `bipOp a b (τ^{T_B})`.
* `marginal_bipOp` computes its marginal on `A_1 B_1`: the channel `𝓔_a ⊗ 𝓔_b` of the paper,
  up to the factors `G`.
* `tauT θ α β` is the operator `τ̃(θ)` of the paper; it and its partial transpose are positive
  semidefinite.
* `bipartition_witness`: for all `a, b ≥ 1` the state constructed in the paper certifies
  `Δ ≥ c_bip/(a + b)` in dimension `3 × 3`, with the witness `W/2` (`choiLamF`), and
  `prop_bipartition_witness` extends this to all `d_A, d_B ≥ 3`.
-/

open scoped ComplexOrder
open Matrix

-- Finiteness and decidability assumptions are stated once per section; a few lemmas do not
-- need all of them.
set_option linter.unusedSectionVars false

noncomputable section

namespace PPTBose

/-! ### Indicators -/

/-- The indicator of a proposition, as a complex number. -/
def ind (P : Prop) [Decidable P] : ℂ := if P then 1 else 0

lemma ind_and (P Q : Prop) [Decidable P] [Decidable Q] : ind (P ∧ Q) = ind P * ind Q := by
  unfold ind
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

lemma ind_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : ind P = ind Q := by
  unfold ind
  exact if_congr h rfl rfl

lemma star_ind (P : Prop) [Decidable P] : star (ind P) = ind P := by
  unfold ind
  split_ifs <;> simp

lemma sum_ind_eq {γ : Type*} [Fintype γ] [DecidableEq γ] (a : γ) (F : γ → ℂ) :
    ∑ x, ind (x = a) * F x = F a := by
  simp [ind]

lemma sum_ind_eq' {γ : Type*} [Fintype γ] [DecidableEq γ] (a : γ) (F : γ → ℂ) :
    ∑ x, ind (a = x) * F x = F a := by
  simp [ind]

/-! ### Gluing and single excitations -/

section glue

variable {ι ι' κ : Type*} {α : Type*}

lemma glue_eq_glue_iff (e : ι' ⊕ κ ≃ ι) (x x' : ι' → α) (z z' : κ → α) :
    glue e x z = glue e x' z' ↔ x = x' ∧ z = z' := by
  constructor
  · intro h
    have := (glueEquiv e).injective (a₁ := (x, z)) (a₂ := (x', z')) h
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma glue_zero_zero (e : ι' ⊕ κ ≃ ι) : glue e (0 : ι' → Fin 3) (0 : κ → Fin 3) = 0 := by
  funext i
  simp only [glue, Pi.zero_apply]
  cases e.symm i <;> rfl

variable [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ]

lemma single_eq_glue_inl (e : ι' ⊕ κ ≃ ι) (j : ι') (k : Fin 3) :
    Pi.single (e (Sum.inl j)) k = glue e (Pi.single j k) (0 : κ → Fin 3) := by
  funext i
  obtain ⟨s, rfl⟩ := e.surjective i
  cases s with
  | inl j' => simp [Pi.single_apply]
  | inr r => simp

lemma single_eq_glue_inr (e : ι' ⊕ κ ≃ ι) (r : κ) (k : Fin 3) :
    Pi.single (e (Sum.inr r)) k = glue e (0 : ι' → Fin 3) (Pi.single r k) := by
  funext i
  obtain ⟨s, rfl⟩ := e.surjective i
  cases s with
  | inl j' => simp
  | inr r' => simp [Pi.single_apply]

lemma const_unit_eq_single (s k : Fin 3) : (fun _ : Unit => s) = Pi.single () k ↔ s = k := by
  constructor
  · intro h
    simpa using congrFun h ()
  · rintro rfl
    funext u
    simp

lemma const_unit_eq_zero (s : Fin 3) : (fun _ : Unit => s) = 0 ↔ s = 0 :=
  ⟨fun h => congrFun h (), fun h => by rw [h]; rfl⟩

lemma glue_const_eq_zero_iff (e : Unit ⊕ κ ≃ ι) (s : Fin 3) (z : κ → Fin 3) :
    glue e (fun _ => s) z = 0 ↔ s = 0 ∧ z = 0 := by
  rw [← glue_zero_zero e, glue_eq_glue_iff, const_unit_eq_zero]

end glue

/-! ### The embedding into single-excitation symmetric vectors -/

section embedding

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The number of copies `r` such that the configuration `x` carries the label `k` on the copy
`r` and the label `0` on all other copies. For `k ≠ 0` this is `1` if `x` is a single
excitation with label `k`, and `0` otherwise. -/
def exc (k : Fin 3) (x : ι → Fin 3) : ℂ := ∑ r : ι, ind (x = Pi.single r k)

/-- The entries of the embedding `J̃`: `J̃|f_0⟩ = |f_0 … f_0⟩`, and `J̃|f_k⟩` is the sum of all
configurations with a single excitation `f_k`, for `k = 1, 2`. -/
def jt (x : ι → Fin 3) (k : Fin 3) : ℂ := ind (k = 0) * ind (x = 0) + ind (k ≠ 0) * exc k x

lemma star_exc (k : Fin 3) (x : ι → Fin 3) : star (exc k x) = exc k x := by
  simp [exc, star_ind]

lemma star_jt (x : ι → Fin 3) (k : Fin 3) : star (jt x k) = jt x k := by
  simp [jt, star_ind, star_exc]

lemma comp_perm_eq_single (σ : Equiv.Perm ι) (x : ι → Fin 3) (r : ι) (k : Fin 3) :
    x ∘ σ = Pi.single r k ↔ x = Pi.single (σ r) k := by
  constructor
  · intro h
    funext j
    have := congrFun h (σ.symm j)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [this, Pi.single_apply, Pi.single_apply]
    simp [Equiv.symm_apply_eq]
  · intro h
    funext i
    simp [h, Pi.single_apply]

lemma comp_perm_eq_zero (σ : Equiv.Perm ι) (x : ι → Fin 3) : x ∘ σ = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext j
    simpa using congrFun h (σ.symm j)
  · intro h
    rw [h]
    rfl

/-- The vectors `J̃|f_k⟩` are symmetric. -/
lemma jt_comp_perm (σ : Equiv.Perm ι) (x : ι → Fin 3) (k : Fin 3) : jt (x ∘ σ) k = jt x k := by
  unfold jt exc
  simp only [comp_perm_eq_single, comp_perm_eq_zero]
  rw [Equiv.sum_comp σ fun r => ind (x = Pi.single r k)]

lemma exc_glue (e : Unit ⊕ κ ≃ ι) (s k : Fin 3) (z : κ → Fin 3) :
    exc k (glue e (fun _ => s) z) = ind (s = k) * ind (z = 0) + ind (s = 0) * exc k z := by
  unfold exc
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [single_eq_glue_inl, single_eq_glue_inr, glue_eq_glue_iff, const_unit_eq_single,
    const_unit_eq_zero, ind_and, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum,
    PUnit.default_eq_unit]

/-- The entries of `J̃` in terms of the label on one copy and the configuration of the others. -/
lemma jt_glue (e : Unit ⊕ κ ≃ ι) (s k : Fin 3) (z : κ → Fin 3) :
    jt (glue e (fun _ => s) z) k =
      ind (s = k) * ind (z = 0) + ind (s = 0) * (ind (k ≠ 0) * exc k z) := by
  unfold jt
  rw [exc_glue, ind_congr (glue_const_eq_zero_iff e s z), ind_and]
  by_cases hk : k = 0
  · subst hk
    simp [ind]
  · simp only [ind, hk, if_false, zero_mul, zero_add, ne_eq, not_false_eq_true, if_true, one_mul]

lemma exc_zero (k : Fin 3) (hk : k ≠ 0) : exc k (0 : κ → Fin 3) = 0 := by
  unfold exc
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [ind, if_neg]
  intro h
  have := congrFun h r
  simp only [Pi.zero_apply, Pi.single_eq_same] at this
  exact hk this.symm

lemma single_eq_single_iff' (r r' : κ) (k k' : Fin 3) (hk : k ≠ 0) :
    (Pi.single r k : κ → Fin 3) = Pi.single r' k' ↔ r = r' ∧ k = k' := by
  constructor
  · intro h
    have h1 := congrFun h r
    rw [Pi.single_eq_same, Pi.single_apply] at h1
    by_cases hr : r = r'
    · rw [if_pos hr] at h1
      exact ⟨hr, h1⟩
    · rw [if_neg hr] at h1
      exact absurd h1 hk
  · rintro ⟨rfl, rfl⟩
    rfl

lemma sum_exc_mul_exc (k k' : Fin 3) (hk : k ≠ 0) :
    ∑ z : κ → Fin 3, exc k z * exc k' z = ind (k = k') * (Fintype.card κ : ℂ) := by
  have h : ∀ r : κ, ∑ z : κ → Fin 3, ∑ r' : κ,
      ind (z = Pi.single r k) * ind (z = Pi.single r' k') = ind (k = k') := by
    intro r
    rw [Finset.sum_comm]
    simp only [sum_ind_eq, single_eq_single_iff' _ _ _ _ hk, ind_and]
    exact sum_ind_eq' r (fun _ => ind (k = k'))
  unfold exc
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma sum_ind_zero_mul (F : (κ → Fin 3) → ℂ) : ∑ z : κ → Fin 3, ind (z = 0) * F z = F 0 :=
  sum_ind_eq 0 F

/-- The kernel of the partial trace over all copies but one, for the embedding `J̃`: this is
the channel `𝓔_a` of the paper, up to the factors `G`. -/
theorem kernel_jt (e : Unit ⊕ κ ≃ ι) (s s' k k' : Fin 3) :
    ∑ z : κ → Fin 3, jt (glue e (fun _ => s) z) k * jt (glue e (fun _ => s') z) k' =
      ind (s = k) * ind (s' = k') +
        (Fintype.card κ : ℂ) * (ind (s = 0) * ind (s' = 0) * (ind (k ≠ 0) * ind (k = k'))) := by
  have hE0 : ∀ m : Fin 3, ind (m ≠ 0) * exc m (0 : κ → Fin 3) = 0 := by
    intro m
    by_cases hm : m = 0
    · simp [ind, hm]
    · rw [exc_zero m hm, mul_zero]
  have hEE : ind (k ≠ 0) * ind (k' ≠ 0) * ∑ z : κ → Fin 3, exc k z * exc k' z =
      (Fintype.card κ : ℂ) * (ind (k ≠ 0) * ind (k = k')) := by
    by_cases hk : k = 0
    · simp [ind, hk]
    · rw [sum_exc_mul_exc k k' hk]
      by_cases hkk : k = k'
      · subst hkk
        simp [ind, hk]
      · simp [ind, hkk]
  calc ∑ z : κ → Fin 3, jt (glue e (fun _ => s) z) k * jt (glue e (fun _ => s') z) k'
      = ∑ z : κ → Fin 3, (ind (z = 0) *
            (ind (s = k) * ind (s' = k') * ind (z = 0) +
              ind (s = k) * ind (s' = 0) * (ind (k' ≠ 0) * exc k' z) +
              ind (s = 0) * ind (s' = k') * (ind (k ≠ 0) * exc k z)) +
          ind (s = 0) * ind (s' = 0) * (ind (k ≠ 0) * ind (k' ≠ 0) * (exc k z * exc k' z))) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [jt_glue, jt_glue]
        ring
    _ = (ind (s = k) * ind (s' = k') * ind ((0 : κ → Fin 3) = 0) +
            ind (s = k) * ind (s' = 0) * (ind (k' ≠ 0) * exc k' (0 : κ → Fin 3)) +
            ind (s = 0) * ind (s' = k') * (ind (k ≠ 0) * exc k (0 : κ → Fin 3))) +
          ind (s = 0) * ind (s' = 0) *
            (ind (k ≠ 0) * ind (k' ≠ 0) * ∑ z : κ → Fin 3, exc k z * exc k' z) := by
        rw [Finset.sum_add_distrib, sum_ind_zero_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by
        rw [hE0, hE0, hEE]
        simp [ind]

end embedding

/-! ### The embedded operator -/

/-- The operator `(J̃_a ⊗ J̃_b) τ (J̃_a ⊗ J̃_b)†` on `(ℂ³)^{⊗a} ⊗ (ℂ³)^{⊗b}`. -/
def embV (a b : ℕ) : Matrix ((Fin a → Fin 3) × (Fin b → Fin 3)) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun P K => jt P.1 K.1 * jt P.2 K.2

/-- The operator `(J̃_a ⊗ J̃_b) τ (J̃_a ⊗ J̃_b)†` on `(ℂ³)^{⊗a} ⊗ (ℂ³)^{⊗b}`. -/
def bipOp (a b : ℕ) (τ : Op₁ 3 3) : Op 3 3 a b := embV a b * τ * (embV a b)ᴴ

variable {a b : ℕ}

lemma bipOp_apply (τ : Op₁ 3 3) (P Q : (Fin a → Fin 3) × (Fin b → Fin 3)) :
    bipOp a b τ P Q = ∑ k₂ : Fin 3, ∑ l₂ : Fin 3,
      (∑ k₁ : Fin 3, ∑ l₁ : Fin 3, τ (k₁, k₂) (l₁, l₂) * (jt P.1 k₁ * jt Q.1 l₁)) *
        (jt P.2 k₂ * jt Q.2 l₂) := by
  simp only [bipOp, embV, Matrix.mul_apply, conjTranspose_apply, of_apply, star_mul', star_jt,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

lemma bipOp_posSemidef {τ : Op₁ 3 3} (hτ : τ.PosSemidef) : (bipOp a b τ).PosSemidef :=
  hτ.mul_mul_conjTranspose_same _

lemma bipOp_smul (c : ℂ) (τ : Op₁ 3 3) : bipOp a b (c • τ) = c • bipOp a b τ := by
  simp [bipOp, Matrix.mul_smul, Matrix.smul_mul]

/-- The embedded operator is supported on `Sym^a(ℂ³) ⊗ Sym^b(ℂ³)`. -/
lemma bipOp_isBose (τ : Op₁ 3 3) : IsBose (bipOp a b τ) := by
  rw [isBose_iff]
  intro σ₁ σ₂ p q
  simp only [bipOp_apply, jt_comp_perm]

/-- The partial transpose on all copies of `B` of the embedded operator is the embedded
partial transpose: `((J̃_a ⊗ J̃_b) τ (J̃_a ⊗ J̃_b)†)^{T_{B^{⊗b}}} = (J̃_a ⊗ J̃_b) τ^{T_B} (J̃_a ⊗ J̃_b)†`.
(The entries of `J̃` are real.) -/
lemma pT_bipOp (τ : Op₁ 3 3) :
    pT ∅ Finset.univ (bipOp a b τ) = bipOp a b (transposeB τ) := by
  ext P Q
  simp only [pT_apply, swapOn_empty, swapOn_univ, bipOp_apply, transposeB_apply,
    Fin.sum_univ_three]
  ring

/-! ### The marginal of the embedded operator -/

lemma sum_interchange {Z W I : Type*} [Fintype Z] [Fintype W] [Fintype I]
    (T : I → I → I → I → ℂ) (A : Z → I → I → ℂ) (B : W → I → I → ℂ) :
    ∑ z, ∑ w, ∑ k₂, ∑ l₂, (∑ k₁, ∑ l₁, T k₁ k₂ l₁ l₂ * A z k₁ l₁) * B w k₂ l₂ =
      ∑ k₂, ∑ l₂, (∑ k₁, ∑ l₁, T k₁ k₂ l₁ l₂ * ∑ z, A z k₁ l₁) * ∑ w, B w k₂ l₂ := by
  calc ∑ z, ∑ w, ∑ k₂, ∑ l₂, (∑ k₁, ∑ l₁, T k₁ k₂ l₁ l₂ * A z k₁ l₁) * B w k₂ l₂
      = ∑ z, ∑ k₂, ∑ l₂, ∑ w, (∑ k₁, ∑ l₁, T k₁ k₂ l₁ l₂ * A z k₁ l₁) * B w k₂ l₂ := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k₂ _ => Finset.sum_comm
    _ = ∑ k₂, ∑ l₂, ∑ z, ∑ w, (∑ k₁, ∑ l₁, T k₁ k₂ l₁ l₂ * A z k₁ l₁) * B w k₂ l₂ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k₂ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun l₂ _ => ?_
        rw [← Finset.sum_mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l₁ _ => (Finset.mul_sum _ _ _).symm

/-- Summing a function of two labels against the kernel of `kernel_jt`. -/
lemma kernel_sum (F : Fin 3 → Fin 3 → ℂ) (c : ℂ) (s s' : Fin 3) :
    ∑ k : Fin 3, ∑ l : Fin 3, F k l *
        (ind (s = k) * ind (s' = l) + c * (ind (s = 0) * ind (s' = 0) * (ind (k ≠ 0) * ind (k = l)))) =
      F s s' + c * (ind (s = 0) * ind (s' = 0) * (F 1 1 + F 2 2)) := by
  fin_cases s <;> fin_cases s'
  all_goals simp [Fin.sum_univ_three, ind]
  all_goals ring

/-- The reduction of one party in the marginal of `bipOp`. -/
def redA (c : ℂ) (τ : Op₁ 3 3) (m m' s s' : Fin 3) : ℂ :=
  τ (s, m) (s', m') + c * (ind (s = 0) * ind (s' = 0) * (τ (1, m) (1, m') + τ (2, m) (2, m')))

/-- The marginal of `bipOp a b τ` on `A_1 B_1`, with `c_A = a - 1` and `c_B = b - 1`. In the
notation of the paper this is `(𝓔_a ⊗ 𝓔_b)` applied to `(G_{√a} ⊗ G_{√b})^{-1} τ (G_{√a} ⊗ G_{√b})^{-1}`:
`τ + (a - 1) |f_0⟩⟨f_0| ⊗ Tr_A[(Q_+ ⊗ 1) τ] + (b - 1) Tr_B[(1 ⊗ Q_+) τ] ⊗ |f_0⟩⟨f_0|
  + (a - 1)(b - 1) Tr[(Q_+ ⊗ Q_+) τ] |f_0 f_0⟩⟨f_0 f_0|`. -/
def bipMarg (cA cB : ℂ) (τ : Op₁ 3 3) : Op₁ 3 3 :=
  Matrix.of fun p q =>
    redA cA τ p.2 q.2 p.1 q.1 +
      cB * (ind (p.2 = 0) * ind (q.2 = 0) * (redA cA τ 1 1 p.1 q.1 + redA cA τ 2 2 p.1 q.1))

lemma bipMarg_smul (cA cB c : ℂ) (τ : Op₁ 3 3) :
    bipMarg cA cB (c • τ) = c • bipMarg cA cB τ := by
  ext p q
  simp only [bipMarg, redA, of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **The marginal of the embedded operator** on `A_1 B_1`. -/
theorem marginal_bipOp (ha : 0 < a) (hb : 0 < b) (τ : Op₁ 3 3) :
    marginal (⟨0, ha⟩ : Fin a) (⟨0, hb⟩ : Fin b) (bipOp a b τ) =
      bipMarg ((a : ℂ) - 1) ((b : ℂ) - 1) τ := by
  have hca : (Fintype.card (Rest (pointEmb (⟨0, ha⟩ : Fin a))) : ℂ) = (a : ℂ) - 1 := by
    have h := card_rest_pointEmb (⟨0, ha⟩ : Fin a)
    rw [Fintype.card_fin] at h
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  have hcb : (Fintype.card (Rest (pointEmb (⟨0, hb⟩ : Fin b))) : ℂ) = (b : ℂ) - 1 := by
    have h := card_rest_pointEmb (⟨0, hb⟩ : Fin b)
    rw [Fintype.card_fin] at h
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  ext p q
  rw [marginal_apply]
  simp only [bipOp_apply]
  rw [sum_interchange (fun k₁ k₂ l₁ l₂ => τ (k₁, k₂) (l₁, l₂))
    (fun z k₁ l₁ => jt (glue (complEquiv (pointEmb (⟨0, ha⟩ : Fin a))) (fun _ => p.1) z) k₁ *
      jt (glue (complEquiv (pointEmb (⟨0, ha⟩ : Fin a))) (fun _ => q.1) z) l₁)
    (fun w k₂ l₂ => jt (glue (complEquiv (pointEmb (⟨0, hb⟩ : Fin b))) (fun _ => p.2) w) k₂ *
      jt (glue (complEquiv (pointEmb (⟨0, hb⟩ : Fin b))) (fun _ => q.2) w) l₂)]
  simp only [kernel_jt, hca, hcb, kernel_sum]
  simp only [bipMarg, redA, of_apply]

/-! ### Diagonal operators and matrix units -/

section units

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma star_dot_diagonal_mulVec (D x : n → ℂ) :
    star x ⬝ᵥ (diagonal D *ᵥ x) = ∑ p, star (x p) * (D p * x p) := by
  simp [dotProduct, mulVec_diagonal]

lemma star_dot_single_mulVec (P Q : n) (c : ℂ) (x : n → ℂ) :
    star x ⬝ᵥ (Matrix.single P Q c *ᵥ x) = star (x P) * (c * x Q) := by
  rw [Matrix.single_mulVec]
  have h : Function.update (0 : n → ℂ) P (c * x Q) = Pi.single P (c * x Q) := rfl
  rw [h, dotProduct_single]
  rfl

lemma trace_mul_single' (M : Matrix n n ℂ) (P Q : n) (c : ℂ) :
    (M * Matrix.single P Q c).trace = M Q P * c := by
  rw [Matrix.trace_mul_single]
  simp

lemma trace_mul_diagonal' (M : Matrix n n ℂ) (D : n → ℂ) :
    (M * diagonal D).trace = ∑ p, M p p * D p := by
  simp [Matrix.trace, mul_diagonal]

end units

lemma sum_fin3x3 (G : Fin 3 × Fin 3 → ℂ) :
    ∑ p, G p = G (0, 0) + G (0, 1) + G (0, 2) + G (1, 0) + G (1, 1) + G (1, 2) + G (2, 0) +
      G (2, 1) + G (2, 2) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

/-! ### The operator `τ̃(θ)` -/

/-- The diagonal of `τ̃(θ)` in the Fourier basis: weight `1` on `|f_0 f_0⟩`, weight `θ` on the
single-excitation states and weight `2θ²` on the two-excitation states. -/
def tauDiag (θ : ℝ) : Fin 3 × Fin 3 → ℂ := fun p =>
  if p.1 = 0 ∧ p.2 = 0 then 1 else if p.1 = 0 ∨ p.2 = 0 then (θ : ℂ) else 2 * (θ : ℂ) ^ 2

/-- The operator `τ̃(θ)` of Appendix C in the Fourier basis, with off-diagonal entries
`τ̃_{00,12} = conj(τ̃_{00,21}) = α` and `τ̃_{01,10} = conj(τ̃_{02,20}) = β` (and their
Hermitian conjugates). -/
def tauT (θ : ℝ) (α β : ℂ) : Op₁ 3 3 :=
  diagonal (tauDiag θ) + Matrix.single (0, 0) (1, 2) α + Matrix.single (1, 2) (0, 0) (star α) +
    Matrix.single (0, 0) (2, 1) (star α) + Matrix.single (2, 1) (0, 0) α +
    Matrix.single (0, 1) (1, 0) β + Matrix.single (1, 0) (0, 1) (star β) +
    Matrix.single (0, 2) (2, 0) (star β) + Matrix.single (2, 0) (0, 2) β

lemma tauDiag_vals (θ : ℝ) :
    tauDiag θ (0, 0) = 1 ∧ tauDiag θ (0, 1) = θ ∧ tauDiag θ (0, 2) = θ ∧
    tauDiag θ (1, 0) = θ ∧ tauDiag θ (2, 0) = θ ∧ tauDiag θ (1, 1) = 2 * (θ : ℂ) ^ 2 ∧
    tauDiag θ (1, 2) = 2 * (θ : ℂ) ^ 2 ∧ tauDiag θ (2, 1) = 2 * (θ : ℂ) ^ 2 ∧
    tauDiag θ (2, 2) = 2 * (θ : ℂ) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [tauDiag]

lemma sum_mul_tauDiag (θ : ℝ) (G : Fin 3 × Fin 3 → ℂ) :
    ∑ p, G p * tauDiag θ p = G (0, 0) + θ * (G (0, 1) + G (0, 2) + G (1, 0) + G (2, 0)) +
      2 * (θ : ℂ) ^ 2 * (G (1, 1) + G (1, 2) + G (2, 1) + G (2, 2)) := by
  obtain ⟨h00, h01, h02, h10, h20, h11, h12, h21, h22⟩ := tauDiag_vals θ
  rw [sum_fin3x3, h00, h01, h02, h10, h20, h11, h12, h21, h22]
  ring

lemma star_tauDiag (θ : ℝ) : star (tauDiag θ) = tauDiag θ := by
  funext p
  simp only [Pi.star_apply, tauDiag]
  split_ifs <;> simp

lemma tauT_isHermitian (θ : ℝ) (α β : ℂ) : (tauT θ α β).IsHermitian := by
  simp only [IsHermitian, tauT, conjTranspose_add, diagonal_conjTranspose, star_tauDiag,
    conjTranspose_single, star_star]
  abel

/-- The quadratic form of `τ̃(θ)`. -/
lemma tauT_quad (θ : ℝ) (α β : ℂ) (x : Fin 3 × Fin 3 → ℂ) :
    star x ⬝ᵥ (tauT θ α β *ᵥ x) =
      (∑ p, star (x p) * x p * tauDiag θ p) + star (x (0, 0)) * (α * x (1, 2)) +
        star (x (1, 2)) * (star α * x (0, 0)) + star (x (0, 0)) * (star α * x (2, 1)) +
        star (x (2, 1)) * (α * x (0, 0)) + star (x (0, 1)) * (β * x (1, 0)) +
        star (x (1, 0)) * (star β * x (0, 1)) + star (x (0, 2)) * (star β * x (2, 0)) +
        star (x (2, 0)) * (β * x (0, 2)) := by
  simp only [tauT, add_mulVec, dotProduct_add, star_dot_diagonal_mulVec, star_dot_single_mulVec]
  congr 8
  exact Finset.sum_congr rfl fun p _ => by ring

/-- `τ̃(θ) ⪰ 0` when `|α| = |β| = θ > 0`: `θ` times its quadratic form is a sum of squares. -/
theorem tauT_posSemidef (θ : ℝ) (hθ : 0 < θ) (α β : ℂ) (hα : α * star α = (θ : ℂ) ^ 2)
    (hβ : β * star β = (θ : ℂ) ^ 2) : (tauT θ α β).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (tauT_isHermitian θ α β) fun x => ?_
  have hθc : star (θ : ℂ) = θ := Complex.conj_ofReal θ
  have hθ' : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.ne'
  have key : (θ : ℂ) * (star x ⬝ᵥ (tauT θ α β *ᵥ x)) =
      θ * ((x (0, 0) + α * x (1, 2) + star α * x (2, 1)) *
          star (x (0, 0) + α * x (1, 2) + star α * x (2, 1))) +
        θ * ((α * x (1, 2) - star α * x (2, 1)) * star (α * x (1, 2) - star α * x (2, 1))) +
        ((θ : ℂ) * x (0, 1) + β * x (1, 0)) * star ((θ : ℂ) * x (0, 1) + β * x (1, 0)) +
        ((θ : ℂ) * x (0, 2) + star β * x (2, 0)) *
          star ((θ : ℂ) * x (0, 2) + star β * x (2, 0)) +
        2 * (θ : ℂ) ^ 3 * (x (1, 1) * star (x (1, 1))) +
        2 * (θ : ℂ) ^ 3 * (x (2, 2) * star (x (2, 2))) := by
    rw [tauT_quad, sum_mul_tauDiag]
    simp only [star_add, star_sub, star_mul', star_star, hθc]
    linear_combination
      (-(2 * (θ : ℂ) * (x (1, 2) * star (x (1, 2)) + x (2, 1) * star (x (2, 1))))) * hα -
        (x (1, 0) * star (x (1, 0)) + x (2, 0) * star (x (2, 0))) * hβ
  have hreal : (θ : ℂ) * (star x ⬝ᵥ (tauT θ α β *ᵥ x)) =
      ((θ * Complex.normSq (x (0, 0) + α * x (1, 2) + star α * x (2, 1)) +
        θ * Complex.normSq (α * x (1, 2) - star α * x (2, 1)) +
        Complex.normSq ((θ : ℂ) * x (0, 1) + β * x (1, 0)) +
        Complex.normSq ((θ : ℂ) * x (0, 2) + star β * x (2, 0)) +
        2 * θ ^ 3 * Complex.normSq (x (1, 1)) + 2 * θ ^ 3 * Complex.normSq (x (2, 2)) : ℝ) : ℂ) := by
    rw [key]
    simp only [Complex.star_def, Complex.mul_conj]
    push_cast
    ring
  have hR : 0 ≤ θ * Complex.normSq (x (0, 0) + α * x (1, 2) + star α * x (2, 1)) +
        θ * Complex.normSq (α * x (1, 2) - star α * x (2, 1)) +
        Complex.normSq ((θ : ℂ) * x (0, 1) + β * x (1, 0)) +
        Complex.normSq ((θ : ℂ) * x (0, 2) + star β * x (2, 0)) +
        2 * θ ^ 3 * Complex.normSq (x (1, 1)) + 2 * θ ^ 3 * Complex.normSq (x (2, 2)) := by
    have h1 := mul_nonneg hθ.le
      (Complex.normSq_nonneg (x (0, 0) + α * x (1, 2) + star α * x (2, 1)))
    have h2 := mul_nonneg hθ.le (Complex.normSq_nonneg (α * x (1, 2) - star α * x (2, 1)))
    have h3 := Complex.normSq_nonneg ((θ : ℂ) * x (0, 1) + β * x (1, 0))
    have h4 := Complex.normSq_nonneg ((θ : ℂ) * x (0, 2) + star β * x (2, 0))
    have hθ3 : 0 ≤ 2 * θ ^ 3 := by positivity
    have h5 := mul_nonneg hθ3 (Complex.normSq_nonneg (x (1, 1)))
    have h6 := mul_nonneg hθ3 (Complex.normSq_nonneg (x (2, 2)))
    linarith
  have hQ : star x ⬝ᵥ (tauT θ α β *ᵥ x) = (θ : ℂ)⁻¹ * ((θ : ℂ) * (star x ⬝ᵥ (tauT θ α β *ᵥ x))) := by
    rw [← mul_assoc, inv_mul_cancel₀ hθ', one_mul]
  rw [hQ, hreal, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact Complex.zero_le_real.mpr (mul_nonneg (inv_nonneg.mpr hθ.le) hR)

/-- The relabelling `(k, l) ↦ (k, -l)` of the Fourier basis of `B`. -/
def flipB (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 := (p.1, -p.2)

/-- The partial transpose of `τ̃(θ)` is `τ̃(θ)` with `α` and `β` exchanged, up to a relabelling
of the basis of `B` (compare "partial transposition `T_B` preserves the diagonal weights and
swaps `α_θ ↔ β_θ`" in the paper, where the transposition refers to the computational basis). -/
lemma transposeB_tauT (θ : ℝ) (α β : ℂ) :
    transposeB (tauT θ α β) = (tauT θ β α).submatrix flipB flipB := by
  have n1 : (-1 : Fin 3) = 2 := by decide
  have n2 : (-2 : Fin 3) = 1 := by decide
  ext ⟨i, k⟩ ⟨i', k'⟩
  fin_cases i <;> fin_cases k <;> fin_cases i' <;> fin_cases k' <;>
    simp [tauT, tauDiag, flipB, n1, n2]

lemma transposeB_tauT_posSemidef (θ : ℝ) (hθ : 0 < θ) (α β : ℂ)
    (hα : α * star α = (θ : ℂ) ^ 2) (hβ : β * star β = (θ : ℂ) ^ 2) :
    (transposeB (tauT θ α β)).PosSemidef := by
  rw [transposeB_tauT]
  exact (tauT_posSemidef θ hθ β α hβ hα).submatrix _

lemma trace_mul_tauT (M : Op₁ 3 3) (θ : ℝ) (α β : ℂ) :
    (M * tauT θ α β).trace =
      (∑ p, M p p * tauDiag θ p) + M (1, 2) (0, 0) * α + M (0, 0) (1, 2) * star α +
        M (2, 1) (0, 0) * star α + M (0, 0) (2, 1) * α + M (1, 0) (0, 1) * β +
        M (0, 1) (1, 0) * star β + M (2, 0) (0, 2) * star β + M (0, 2) (2, 0) * β := by
  simp only [tauT, Matrix.mul_add, Matrix.trace_add, trace_mul_single', trace_mul_diagonal']

/-- The diagonal correction in the marginal of the embedded `τ̃(θ)`. -/
def corrDiag (θ : ℝ) (cA cB : ℂ) : Fin 3 × Fin 3 → ℂ := fun p =>
  if p.1 = 0 ∧ p.2 = 0 then 2 * θ * cA + 2 * θ * cB + 8 * (θ : ℂ) ^ 2 * (cA * cB)
  else if p.1 = 0 then 4 * (θ : ℂ) ^ 2 * cA
  else if p.2 = 0 then 4 * (θ : ℂ) ^ 2 * cB else 0

lemma corrDiag_vals (θ : ℝ) (cA cB : ℂ) :
    corrDiag θ cA cB (0, 0) = 2 * θ * cA + 2 * θ * cB + 8 * (θ : ℂ) ^ 2 * (cA * cB) ∧
    corrDiag θ cA cB (0, 1) = 4 * (θ : ℂ) ^ 2 * cA ∧
    corrDiag θ cA cB (0, 2) = 4 * (θ : ℂ) ^ 2 * cA ∧
    corrDiag θ cA cB (1, 0) = 4 * (θ : ℂ) ^ 2 * cB ∧
    corrDiag θ cA cB (2, 0) = 4 * (θ : ℂ) ^ 2 * cB ∧ corrDiag θ cA cB (1, 1) = 0 ∧
    corrDiag θ cA cB (1, 2) = 0 ∧ corrDiag θ cA cB (2, 1) = 0 ∧ corrDiag θ cA cB (2, 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [corrDiag]

lemma bipMarg_add (cA cB : ℂ) (τ₁ τ₂ : Op₁ 3 3) :
    bipMarg cA cB (τ₁ + τ₂) = bipMarg cA cB τ₁ + bipMarg cA cB τ₂ := by
  ext p q
  simp only [bipMarg, redA, of_apply, Matrix.add_apply]
  ring

/-- A matrix unit `|P⟩⟨Q|` whose two labels differ on both systems is not changed. -/
lemma bipMarg_single (cA cB c : ℂ) (P Q : Fin 3 × Fin 3) (h1 : P.1 ≠ Q.1) (h2 : P.2 ≠ Q.2) :
    bipMarg cA cB (Matrix.single P Q c) = Matrix.single P Q c := by
  have hf : ∀ k m m' : Fin 3, Matrix.single P Q c (k, m) (k, m') = 0 := by
    intro k m m'
    rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact h1 rfl
  have hs : ∀ s s' m : Fin 3, Matrix.single P Q c (s, m) (s', m) = 0 := by
    intro s s' m
    rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact h2 rfl
  ext p q
  simp only [bipMarg, redA, of_apply, hf, hs, add_zero, mul_zero]

/-- The marginal of an embedded diagonal operator. -/
lemma bipMarg_diagonal (cA cB : ℂ) (D : Fin 3 × Fin 3 → ℂ) :
    bipMarg cA cB (diagonal D) = diagonal (fun p =>
      D p + cA * (ind (p.1 = 0) * (D (1, p.2) + D (2, p.2))) +
        cB * (ind (p.2 = 0) * (D (p.1, 1) + D (p.1, 2) +
          cA * (ind (p.1 = 0) * (D (1, 1) + D (2, 1) + D (1, 2) + D (2, 2)))))) := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  fin_cases i <;> fin_cases k <;> fin_cases i' <;> fin_cases k'
  all_goals simp [bipMarg, redA, ind, diagonal_apply, -mul_eq_mul_left_iff,
    -mul_eq_mul_right_iff, -mul_eq_zero]
  all_goals ring

/-- The marginal of the embedded `τ̃(θ)`: `τ̃(θ)` plus a diagonal operator. -/
lemma bipMarg_tauT (θ : ℝ) (α β cA cB : ℂ) :
    bipMarg cA cB (tauT θ α β) = tauT θ α β + diagonal (corrDiag θ cA cB) := by
  have hdiag : bipMarg cA cB (diagonal (tauDiag θ)) =
      diagonal (tauDiag θ) + diagonal (corrDiag θ cA cB) := by
    rw [bipMarg_diagonal, diagonal_add]
    congr 1
    funext ⟨i, k⟩
    fin_cases i <;> fin_cases k
    all_goals simp [tauDiag, corrDiag, ind]
    all_goals ring
  unfold tauT
  simp only [bipMarg_add]
  rw [hdiag, bipMarg_single cA cB α (0, 0) (1, 2) (by decide) (by decide),
    bipMarg_single cA cB (star α) (1, 2) (0, 0) (by decide) (by decide),
    bipMarg_single cA cB (star α) (0, 0) (2, 1) (by decide) (by decide),
    bipMarg_single cA cB α (2, 1) (0, 0) (by decide) (by decide),
    bipMarg_single cA cB β (0, 1) (1, 0) (by decide) (by decide),
    bipMarg_single cA cB (star β) (1, 0) (0, 1) (by decide) (by decide),
    bipMarg_single cA cB (star β) (0, 2) (2, 0) (by decide) (by decide),
    bipMarg_single cA cB β (2, 0) (0, 2) (by decide) (by decide)]
  abel

/-! ### The entries of the witness that pair with `τ̃(θ)` -/

/-- `⟨f_0 f_0| W |f_1 f_2⟩ = (ω² - 1)/3`. -/
def wA : ℂ := (omega ^ 2 - 1) / 3

/-- `⟨f_0 f_1| W |f_1 f_0⟩ = (2 + ω²)/3`. -/
def wB : ℂ := (2 + omega ^ 2) / 3

lemma star_wA : star wA = (omega - 1) / 3 := by
  simp only [wA, star_div₀, star_sub, star_pow, star_omega, star_one, star_ofNat]
  linear_combination (omega / 3) * omega_cube

lemma star_wB : star wB = (2 + omega) / 3 := by
  simp only [wB, star_div₀, star_add, star_pow, star_omega, star_ofNat]
  linear_combination (omega / 3) * omega_cube

/-- `|⟨f_0 f_0| W |f_1 f_2⟩|² = 1/3`. -/
lemma wA_mul_star : wA * star wA = 1 / 3 := by
  rw [star_wA, wA]
  linear_combination (1 / 9 : ℂ) * omega_cube - (1 / 9 : ℂ) * omega_sq_add

/-- `|⟨f_0 f_1| W |f_1 f_0⟩|² = 1/3`. -/
lemma wB_mul_star : wB * star wB = 1 / 3 := by
  rw [star_wB, wB]
  linear_combination (1 / 9 : ℂ) * omega_cube + (2 / 9 : ℂ) * omega_sq_add

/-- The diagonal entries of the witness in the Fourier basis: `0` on `(0,0)`, `(1,2)`, `(2,1)`
and `1` on the other six pairs. -/
lemma choiLamF_diag (p : Fin 3 × Fin 3) : choiLamF p p = if p.1 + p.2 = 0 then 0 else 1 := by
  rw [choiLamF_apply]
  simp only [if_true, sub_self, e3_zero, and_self]
  split_ifs <;> norm_num

/-- The off-diagonal entries of the witness that are used in Appendix C. -/
lemma choiLamF_entries :
    choiLamF (1, 2) (0, 0) = star wA ∧ choiLamF (0, 0) (1, 2) = wA ∧
    choiLamF (2, 1) (0, 0) = wA ∧ choiLamF (0, 0) (2, 1) = star wA ∧
    choiLamF (1, 0) (0, 1) = star wB ∧ choiLamF (0, 1) (1, 0) = wB ∧
    choiLamF (2, 0) (0, 2) = wB ∧ choiLamF (0, 2) (2, 0) = star wB := by
  have d1 : (0 : Fin 3) - 2 = 1 := by decide
  have d2 : (0 : Fin 3) - 1 = 2 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [choiLamF_apply]
  all_goals simp +decide only [d1, d2, sub_zero, e3_one, e3_two, star_wA, star_wB, if_true,
    if_false]
  all_goals (try simp only [wA, wB])
  all_goals ring

/-! ### Proposition 5 -/

/-- The constant `c₀ = 8/√3 - 4` of Proposition 5. -/
def c₀ : ℝ := 8 / Real.sqrt 3 - 4

/-- The constant `c_bip = c₀² / [64 (1 + c₀/8 + c₀²/128)]` of Proposition 5. -/
def cBip : ℝ := c₀ ^ 2 / (64 * (1 + c₀ / 8 + c₀ ^ 2 / 128))

lemma c₀_pos : 0 < c₀ := by
  have h3 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  unfold c₀
  rw [sub_pos, lt_div_iff₀ hpos]
  linarith

/-- The off-diagonal entries of `τ̃(θ)`: `α = -√3 θ W_{00,12}` and `β = -√3 θ W_{01,10}`
(`r = √3 θ`). They have modulus `θ`, and each of the eight off-diagonal terms of `Tr(W τ̃)`
equals `-r/3`. -/
lemma exists_offdiag (θ r : ℝ) (hr2 : r ^ 2 = 3 * θ ^ 2) :
    ∃ α β : ℂ, α * star α = (θ : ℂ) ^ 2 ∧ β * star β = (θ : ℂ) ^ 2 ∧
      star wA * α = -(r : ℂ) / 3 ∧ wA * star α = -(r : ℂ) / 3 ∧
      star wB * β = -(r : ℂ) / 3 ∧ wB * star β = -(r : ℂ) / 3 := by
  have hrc : star (r : ℂ) = r := Complex.conj_ofReal r
  have hr2c : (r : ℂ) ^ 2 = 3 * (θ : ℂ) ^ 2 := by exact_mod_cast hr2
  have hsα : star (-(r : ℂ) * wA) = -(r : ℂ) * star wA := by rw [star_mul', star_neg, hrc]
  have hsβ : star (-(r : ℂ) * wB) = -(r : ℂ) * star wB := by rw [star_mul', star_neg, hrc]
  refine ⟨-(r : ℂ) * wA, -(r : ℂ) * wB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsα]
    linear_combination (wA * star wA) * hr2c + (3 * (θ : ℂ) ^ 2) * wA_mul_star
  · rw [hsβ]
    linear_combination (wB * star wB) * hr2c + (3 * (θ : ℂ) ^ 2) * wB_mul_star
  · linear_combination (-(r : ℂ)) * wA_mul_star
  · rw [hsα]
    linear_combination (-(r : ℂ)) * wA_mul_star
  · linear_combination (-(r : ℂ)) * wB_mul_star
  · rw [hsβ]
    linear_combination (-(r : ℂ)) * wB_mul_star

/-- The trace of the marginal of the embedded `τ̃(θ)`: the normalisation `Z` of the paper. -/
lemma trace_tauT_add_corr (θ : ℝ) (α β cA cB : ℂ) :
    (tauT θ α β + diagonal (corrDiag θ cA cB)).trace =
      1 + 2 * (θ : ℂ) * (2 + cA + cB) + 8 * (θ : ℂ) ^ 2 * ((1 + cA) * (1 + cB)) := by
  obtain ⟨c00, c01, c02, c10, c20, c11, c12, c21, c22⟩ := corrDiag_vals θ cA cB
  have h1 : (tauT θ α β).trace = 1 + 4 * (θ : ℂ) + 8 * (θ : ℂ) ^ 2 := by
    have h := trace_mul_tauT 1 θ α β
    rw [Matrix.one_mul] at h
    rw [h, sum_mul_tauDiag]
    simp
    try ring
  rw [Matrix.trace_add, Matrix.trace_diagonal, h1, sum_fin3x3, c00, c01, c02, c10, c20, c11,
    c12, c21, c22]
  ring

/-- `Tr(W ρ̃)` for the marginal `ρ̃` of the embedded `τ̃(θ)`: Eq. (tauB-evals) and the
evaluation of `(𝓔_a† ⊗ 𝓔_b†)(W)` on `τ` in the paper. -/
lemma trace_choiLamF_mul (θ : ℝ) (α β cA cB ρc : ℂ) (hA1 : star wA * α = ρc)
    (hA2 : wA * star α = ρc) (hB1 : star wB * β = ρc) (hB2 : wB * star β = ρc) :
    (choiLamF * (tauT θ α β + diagonal (corrDiag θ cA cB))).trace =
      4 * (θ : ℂ) + 4 * (θ : ℂ) ^ 2 + 8 * ρc + 8 * (θ : ℂ) ^ 2 * (cA + cB) := by
  obtain ⟨e1, e2, e3', e4, e5, e6, e7, e8⟩ := choiLamF_entries
  obtain ⟨c00, c01, c02, c10, c20, c11, c12, c21, c22⟩ := corrDiag_vals θ cA cB
  rw [Matrix.mul_add, Matrix.trace_add, trace_mul_tauT, trace_mul_diagonal', sum_mul_tauDiag,
    sum_fin3x3]
  rw [e1, e2, e3', e4, e5, e6, e7, e8, hA1, hA2, hB1, hB2]
  simp +decide only [choiLamF_diag, c00, c01, c02, c10, c20, c11, c12, c21, c22, if_true,
    if_false]
  ring

/-- The estimate at the end of Appendix C: with `θ = c₀/[16(a + b)]`,
`(c₀ θ - (8a + 8b - 12) θ²)/(2Z) ≥ c_bip/(a + b)`. -/
lemma bip_estimate (a b θ Z : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hθs : (a + b) * θ = c₀ / 16)
    (hZdef : Z = 1 + 2 * (a + b) * θ + 8 * (a * b) * θ ^ 2) (hZpos : 0 < Z) :
    cBip / (a + b) ≤ -((-(c₀ * θ) + (8 * a + 8 * b - 12) * θ ^ 2) / (2 * Z)) := by
  have hs : 0 < a + b := by linarith
  have hc₀ := c₀_pos
  have hD₀ : 0 < 64 * (1 + c₀ / 8 + c₀ ^ 2 / 128) := by nlinarith [sq_nonneg c₀]
  have hsθ2 : ((a + b) * θ) ^ 2 = (c₀ / 16) ^ 2 := by rw [hθs]
  have hc₀sθ : c₀ * ((a + b) * θ) = c₀ * (c₀ / 16) := by rw [hθs]
  have hZle : Z ≤ 1 + c₀ / 8 + c₀ ^ 2 / 128 := by
    rw [hZdef]
    nlinarith [mul_nonneg (sq_nonneg θ) (sq_nonneg (a - b)), hθs, hsθ2]
  have hNge : c₀ ^ 2 / 32 ≤ (c₀ * θ - (8 * a + 8 * b - 12) * θ ^ 2) * (a + b) := by
    nlinarith [hc₀sθ, hsθ2, mul_nonneg (sq_nonneg θ) hs.le]
  have hcb : cBip * (2 * Z) ≤ c₀ ^ 2 / 32 := by
    unfold cBip
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hD₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hZle (sq_nonneg c₀)]
  rw [← neg_div, div_le_div_iff₀ hs (by positivity)]
  nlinarith [hcb, hNge]

/-- **Proposition 5 in dimension `3 × 3`** (Appendix C). For all `a, b ≥ 1` the state
`X = (J̃_a ⊗ J̃_b) τ̃(θ) (J̃_a ⊗ J̃_b)† / Z` with `θ = c₀/[16(a + b)]` is an `(a,b)` Bose-symmetric
extension with `X^{T_{B^{⊗b}}} ⪰ 0` of a state `ρ` with `-Tr[(W/2) ρ] ≥ c_bip/(a + b)`, where
`W` is the Choi–Lam witness. -/
theorem bipartition_witness (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    WitnessGE (DbipB 3 3 a b) (cBip / ((a : ℝ) + (b : ℝ))) := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hs : (0 : ℝ) < (a : ℝ) + b := by linarith
  have hs' : (a : ℝ) + b ≠ 0 := hs.ne'
  have hc₀ := c₀_pos
  have hsqrt : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  -- the parameter `θ = c₀/[16(a + b)]`
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = c₀ / (16 * ((a : ℝ) + b)) := ⟨_, rfl⟩
  have hθ : 0 < θ := by
    rw [hθdef]
    exact div_pos hc₀ (mul_pos (by norm_num) hs)
  have hθs : ((a : ℝ) + b) * θ = c₀ / 16 := by
    rw [hθdef]
    field_simp
  -- `r = √3 θ`, so that `c₀ θ = 8r/3 - 4θ`
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt 3 * θ := ⟨_, rfl⟩
  have hr2 : r ^ 2 = 3 * θ ^ 2 := by
    rw [hr, mul_pow, Real.sq_sqrt (by norm_num)]
  have hc₀θ : c₀ * θ = 8 * r / 3 - 4 * θ := by
    have h8 : 8 / Real.sqrt 3 = 8 * Real.sqrt 3 / 3 := by
      rw [div_eq_div_iff hsqrt.ne' (by norm_num)]
      nlinarith
    rw [c₀, h8, hr]
    ring
  obtain ⟨α, β, hα, hβ, hA1, hA2, hB1, hB2⟩ := exists_offdiag θ r hr2
  -- the normalisation `Z = 1 + 2(a + b)θ + 8abθ²`
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = 1 + 2 * ((a : ℝ) + b) * θ + 8 * ((a : ℝ) * b) * θ ^ 2 :=
    ⟨_, rfl⟩
  have hZpos : 0 < Z := by
    rw [hZdef]
    have h1 : 0 ≤ ((a : ℝ) + b) * θ := mul_nonneg hs.le hθ.le
    have h2 : 0 ≤ ((a : ℝ) * b) * θ ^ 2 := by positivity
    nlinarith
  have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
  have hZinv : (0 : ℂ) ≤ ((Z : ℂ))⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hZpos.le)
  -- the state `τ = τ̃(θ)/Z` and the extension `X`
  have hτpsd : (((Z : ℂ))⁻¹ • tauT θ α β).PosSemidef :=
    PosSemidef.smul (tauT_posSemidef θ hθ α β hα hβ) hZinv
  have hτppt : (transposeB (((Z : ℂ))⁻¹ • tauT θ α β)).PosSemidef := by
    have h : transposeB (((Z : ℂ))⁻¹ • tauT θ α β) =
        ((Z : ℂ))⁻¹ • transposeB (tauT θ α β) := by
      ext p q
      simp [transposeB]
    rw [h]
    exact PosSemidef.smul (transposeB_tauT_posSemidef θ hθ α β hα hβ) hZinv
  have hXpsd : (bipOp a b (((Z : ℂ))⁻¹ • tauT θ α β)).PosSemidef := bipOp_posSemidef hτpsd
  have hmarg : marginal (⟨0, ha⟩ : Fin a) (⟨0, hb⟩ : Fin b)
      (bipOp a b (((Z : ℂ))⁻¹ • tauT θ α β)) =
      ((Z : ℂ))⁻¹ • (tauT θ α β + diagonal (corrDiag θ ((a : ℂ) - 1) ((b : ℂ) - 1))) := by
    rw [marginal_bipOp, bipMarg_smul, bipMarg_tauT]
  have htr : (tauT θ α β + diagonal (corrDiag θ ((a : ℂ) - 1) ((b : ℂ) - 1))).trace =
      (Z : ℂ) := by
    rw [trace_tauT_add_corr, hZdef]
    push_cast
    ring
  have htrX : (bipOp a b (((Z : ℂ))⁻¹ • tauT θ α β)).trace = 1 := by
    rw [← trace_marginal (⟨0, ha⟩ : Fin a) (⟨0, hb⟩ : Fin b), hmarg, Matrix.trace_smul, htr,
      smul_eq_mul, inv_mul_cancel₀ hZc]
  have hext : IsBoseExtension
      (marginal (⟨0, ha⟩ : Fin a) (⟨0, hb⟩ : Fin b) (bipOp a b (((Z : ℂ))⁻¹ • tauT θ α β)))
      (bipOp a b (((Z : ℂ))⁻¹ • tauT θ α β)) :=
    ⟨ha, hb, ⟨hXpsd, htrX⟩, bipOp_isBose _, rfl⟩
  have hppt : (pT ∅ Finset.univ (bipOp a b (((Z : ℂ))⁻¹ • tauT θ α β))).PosSemidef := by
    rw [pT_bipOp]
    exact bipOp_posSemidef hτppt
  -- the witness `W/2`
  have hpw : ∀ u v : Fin 3 → ℂ, 0 ≤ pW ((2⁻¹ : ℂ) • choiLamF) u v := by
    intro u v
    have h := choiLamF_blockPositive u v
    unfold pW at h ⊢
    have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, h2, Complex.re_ofReal_mul]
    exact mul_nonneg (by norm_num) h
  refine ⟨_, ⟨_, hext, hppt⟩, (marginal_posSemidef _ _ hXpsd).isHermitian,
    (2⁻¹ : ℂ) • choiLamF, one_sub_half_choiLamF_posSemidef, one_add_half_choiLamF_posSemidef,
    hpw, ?_⟩
  rw [hmarg]
  -- `Tr[(W/2) ρ] = (-c₀ θ + (8a + 8b - 12) θ²)/(2Z)`
  have htrW : (((2⁻¹ : ℂ) • choiLamF) * (((Z : ℂ))⁻¹ •
      (tauT θ α β + diagonal (corrDiag θ ((a : ℂ) - 1) ((b : ℂ) - 1))))).trace =
      (((-(c₀ * θ) + (8 * a + 8 * b - 12) * θ ^ 2) / (2 * Z) : ℝ) : ℂ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, trace_choiLamF_mul θ α β _ _ _ hA1 hA2 hB1 hB2, hc₀θ]
    push_cast
    field_simp
    ring
  rw [htrW, Complex.ofReal_re]
  exact bip_estimate a b θ Z haR hbR hθs hZdef hZpos

/-- **Proposition 5** (`prop:bipartition`), Eq. (bipartition-lower), in the form of a witness:
for `d_A, d_B ≥ 3` and all `a, b ≥ 1`, some state with an `(a,b)` Bose-symmetric extension `X`
with `X^{T_{B^{⊗b}}} ⪰ 0` satisfies `-Tr(Wρ) ≥ c_bip/(a + b)` for a block-positive `W` with
`-1 ≤ W ≤ 1`. The `3 × 3` construction is embedded into the larger local dimensions. -/
theorem prop_bipartition_witness (dA dB : ℕ) (hA : 3 ≤ dA) (hB : 3 ≤ dB) (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    WitnessGE (DbipB dA dB a b) (cBip / ((a : ℝ) + (b : ℝ))) :=
  (bipartition_witness a b ha hb).emb (Fin.castLE_injective hA) (Fin.castLE_injective hB)
    (fun _ hρ => extZ_mem_DbipB (Fin.castLE_injective hA) (Fin.castLE_injective hB) hρ)

end PPTBose
