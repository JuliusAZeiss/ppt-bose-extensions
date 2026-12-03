import PPTBose.Multipartite
import PPTBose.TraceDuality
import PPTBose.Marginal

/-!
# Lower bounds for `m` parties from lower bounds for two parties

Let `i ≠ j` be two of the `m` parties and let `0` be the first basis vector of each local
space. A two-party state `ρ` on `A_i ⊗ A_j` is embedded as `ρ ⊗ |0⟩⟨0|`, with `|0⟩⟨0|` on all
other parties, and an extension `X` of `ρ` as `X ⊗ |0⟩⟨0|`, with `|0⟩⟨0|` on all copies of the
other parties.

* `isMBoseExtension_tensorProj`: if `X` is a Bose-symmetric extension of `ρ`, then
  `X ⊗ |0⟩⟨0|` is an `m`-party Bose-symmetric extension of `ρ ⊗ |0⟩⟨0|`. The partial transposes
  of `X ⊗ |0⟩⟨0|` are those of `X`, tensored with `|0⟩⟨0|` (`mpT_tensorProj`).
* `le_traceNorm_tensorProj_sub`: if every separable state of `A_i ⊗ A_j` is at trace-norm
  distance at least `δ` from `ρ`, then every fully separable `σ` is at distance at least `δ`
  from `ρ ⊗ |0⟩⟨0|`. The partial trace `σ'` of `σ` over the parties other than `i, j` is
  separable across `i : j` (`traceRest_mem_Sep`). If `-1 ≤ H ≤ 1` attains the trace norm of
  `ρ - σ'`, then `-1 ≤ H ⊗ 1 ≤ 1` and `Tr((H ⊗ 1)(ρ ⊗ |0⟩⟨0| - σ)) = Tr(H(ρ - σ'))`, hence
  `‖ρ - σ'‖₁ ≤ ‖ρ ⊗ |0⟩⟨0| - σ‖₁`.

Together they give `mdeltaGE_sym_of_deltaGE` and `mdeltaGE_all_of_deltaGE`: a lower bound on
the worst-case distance to the separable states for the parties `i, j` is a lower bound for
`m` parties.

Operators on the parties `i, j` are matrices indexed by `β i × β j`, and operators on all
parties are matrices indexed by `∀ ℓ, β ℓ`. In this notation `tensorProj i j c Y` is
`Y ⊗ |c⟩⟨c|`, `tensorId i j H` is `H ⊗ 1`, and `traceRest i j Z` is the partial trace over the
parties other than `i, j`. For several copies of each party, `β ℓ = ι ℓ → α ℓ`.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose.MultiLower

variable {m : ℕ} {β : Fin m → Type*} {i j : Fin m}

/-! ### Configurations that agree off a pair of parties -/

section config

variable (i j) in
/-- The configuration `c` with the labels of the parties `i` and `j` replaced by `x.1` and
`x.2`. -/
def updPair (c : ∀ ℓ, β ℓ) (x : β i × β j) : ∀ ℓ, β ℓ :=
  Function.update (Function.update c i x.1) j x.2

variable (i j) in
/-- `p` agrees with `c` on all parties other than `i` and `j`. -/
def AgreeOff (c p : ∀ ℓ, β ℓ) : Prop :=
  ∀ ℓ, ℓ ≠ i → ℓ ≠ j → p ℓ = c ℓ

instance decidablePredAgreeOff [∀ ℓ, DecidableEq (β ℓ)] (c : ∀ ℓ, β ℓ) :
    DecidablePred (AgreeOff i j c) :=
  fun p => by unfold AgreeOff; infer_instance

lemma updPair_left (hij : i ≠ j) (c : ∀ ℓ, β ℓ) (x : β i × β j) : updPair i j c x i = x.1 := by
  rw [updPair, Function.update_of_ne hij, Function.update_self]

lemma updPair_right (c : ∀ ℓ, β ℓ) (x : β i × β j) : updPair i j c x j = x.2 := by
  rw [updPair, Function.update_self]

lemma updPair_of_ne (c : ∀ ℓ, β ℓ) (x : β i × β j) {ℓ : Fin m} (hi : ℓ ≠ i) (hj : ℓ ≠ j) :
    updPair i j c x ℓ = c ℓ := by
  rw [updPair, Function.update_of_ne hj, Function.update_of_ne hi]

/-- The labels of `updPair i j c x` on the parties `i, j` are `x`. -/
lemma pair_updPair (hij : i ≠ j) (c : ∀ ℓ, β ℓ) (x : β i × β j) :
    (updPair i j c x i, updPair i j c x j) = x := by
  rw [updPair_left hij, updPair_right]

/-- A configuration that agrees with `c` off `i, j` is `c` with its own labels on `i, j`. -/
lemma updPair_pair {c p : ∀ ℓ, β ℓ} (hp : AgreeOff i j c p) : updPair i j c (p i, p j) = p := by
  funext ℓ
  by_cases hj : ℓ = j
  · subst hj
    exact updPair_right c _
  by_cases hi : ℓ = i
  · subst hi
    rw [updPair, Function.update_of_ne hj, Function.update_self]
  · rw [updPair_of_ne c _ hi hj, hp ℓ hi hj]

lemma updPair_self (y : ∀ ℓ, β ℓ) : updPair i j y (y i, y j) = y :=
  updPair_pair fun _ _ _ => rfl

lemma agreeOff_updPair (c : ∀ ℓ, β ℓ) (x : β i × β j) : AgreeOff i j c (updPair i j c x) :=
  fun _ hi hj => updPair_of_ne c x hi hj

/-- Changing the labels on `i, j` does not change agreement off `i, j`. -/
lemma agreeOff_updPair_iff (c y : ∀ ℓ, β ℓ) (x : β i × β j) :
    AgreeOff i j c (updPair i j y x) ↔ AgreeOff i j c y :=
  forall_congr' fun ℓ => imp_congr_right fun hi => imp_congr_right fun hj => by
    rw [updPair_of_ne y x hi hj]

lemma updPair_agreeOff_iff (y q : ∀ ℓ, β ℓ) (x : β i × β j) :
    AgreeOff i j (updPair i j y x) q ↔ AgreeOff i j y q :=
  forall_congr' fun ℓ => imp_congr_right fun hi => imp_congr_right fun hj => by
    rw [updPair_of_ne y x hi hj]

lemma agreeOff_comm (c p : ∀ ℓ, β ℓ) : AgreeOff i j c p ↔ AgreeOff i j p c :=
  forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ => eq_comm

variable [∀ ℓ, Fintype (β ℓ)] [∀ ℓ, DecidableEq (β ℓ)]

/-- Summing over the configurations that agree with `c` off the parties `i, j` is summing over
the labels of `i` and `j`. -/
lemma sum_agreeOff (hij : i ≠ j) {M : Type*} [AddCommMonoid M] (c : ∀ ℓ, β ℓ)
    (G : (∀ ℓ, β ℓ) → M) :
    ∑ p, (if AgreeOff i j c p then G p else 0) = ∑ x : β i × β j, G (updPair i j c x) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun p => (p i, p j)) (updPair i j c) (fun _ _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, agreeOff_updPair c x⟩)
    (fun p hp => updPair_pair (Finset.mem_filter.mp hp).2) (fun x _ => pair_updPair hij c x)
    (fun p hp => by rw [updPair_pair (Finset.mem_filter.mp hp).2])

end config

/-! ### `Y ⊗ |c⟩⟨c|` -/

section tensorProj

variable [∀ ℓ, DecidableEq (β ℓ)]

variable (i j) in
/-- The operator `Y` on the parties `i, j`, tensored with the projection onto the basis
vector `c` of the other parties. -/
def tensorProj (c : ∀ ℓ, β ℓ) (Y : Matrix (β i × β j) (β i × β j) ℂ) :
    Matrix (∀ ℓ, β ℓ) (∀ ℓ, β ℓ) ℂ :=
  Matrix.of fun p q => if AgreeOff i j c p ∧ AgreeOff i j c q then Y (p i, p j) (q i, q j) else 0

lemma tensorProj_apply (c : ∀ ℓ, β ℓ) (Y : Matrix (β i × β j) (β i × β j) ℂ) (p q : ∀ ℓ, β ℓ) :
    tensorProj i j c Y p q =
      if AgreeOff i j c p ∧ AgreeOff i j c q then Y (p i, p j) (q i, q j) else 0 := rfl

variable [∀ ℓ, Fintype (β ℓ)]

/-- `Y ⊗ |c⟩⟨c|` is the compression `D Y' D` of the operator `Y' = Y ⊗ 1` by the diagonal
projection `D` onto the configurations agreeing with `c` off `i, j`. -/
lemma tensorProj_eq_diagonal_mul (c : ∀ ℓ, β ℓ) (Y : Matrix (β i × β j) (β i × β j) ℂ) :
    tensorProj i j c Y =
      (diagonal fun p => if AgreeOff i j c p then (1 : ℂ) else 0)ᴴ *
        Y.submatrix (fun p : ∀ ℓ, β ℓ => (p i, p j)) (fun p => (p i, p j)) *
          diagonal fun p => if AgreeOff i j c p then (1 : ℂ) else 0 := by
  ext p q
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, tensorProj_apply, submatrix_apply]
  simp only [Pi.star_apply]
  by_cases hp : AgreeOff i j c p <;> by_cases hq : AgreeOff i j c q <;> simp [hp, hq]

/-- `Y ⊗ |c⟩⟨c|` is positive semidefinite if `Y` is. -/
lemma tensorProj_posSemidef (c : ∀ ℓ, β ℓ) {Y : Matrix (β i × β j) (β i × β j) ℂ}
    (hY : Y.PosSemidef) : (tensorProj i j c Y).PosSemidef := by
  rw [tensorProj_eq_diagonal_mul]
  exact (hY.submatrix _).conjTranspose_mul_mul_same _

/-- `Tr(Y ⊗ |c⟩⟨c|) = Tr Y`. -/
lemma trace_tensorProj (hij : i ≠ j) (c : ∀ ℓ, β ℓ) (Y : Matrix (β i × β j) (β i × β j) ℂ) :
    (tensorProj i j c Y).trace = Y.trace := by
  simp only [Matrix.trace, diag_apply, tensorProj_apply, and_self]
  rw [sum_agreeOff hij c fun p => Y (p i, p j) (p i, p j)]
  simp only [pair_updPair hij]

end tensorProj

/-! ### `H ⊗ 1` and the partial trace over the other parties -/

section tensorId

variable [∀ ℓ, DecidableEq (β ℓ)]

variable (i j) in
/-- The operator `H` on the parties `i, j`, tensored with the identity of the other parties. -/
def tensorId (H : Matrix (β i × β j) (β i × β j) ℂ) : Matrix (∀ ℓ, β ℓ) (∀ ℓ, β ℓ) ℂ :=
  Matrix.of fun p q => if AgreeOff i j q p then H (p i, p j) (q i, q j) else 0

lemma tensorId_apply (H : Matrix (β i × β j) (β i × β j) ℂ) (p q : ∀ ℓ, β ℓ) :
    tensorId i j H p q = if AgreeOff i j q p then H (p i, p j) (q i, q j) else 0 := rfl

/-- `1 ⊗ 1 = 1`. -/
lemma tensorId_one (hij : i ≠ j) :
    tensorId i j (1 : Matrix (β i × β j) (β i × β j) ℂ) = 1 := by
  ext p q
  rw [tensorId_apply, one_apply, one_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos (show AgreeOff i j p p from fun _ _ _ => rfl), if_pos rfl, if_pos rfl]
  · rw [if_neg hpq]
    by_cases h : AgreeOff i j q p
    · rw [if_pos h, if_neg]
      intro hpair
      apply hpq
      funext ℓ
      by_cases hli : ℓ = i
      · subst hli
        exact (Prod.mk.inj hpair).1
      by_cases hlj : ℓ = j
      · subst hlj
        exact (Prod.mk.inj hpair).2
      exact h ℓ hli hlj
    · rw [if_neg h]

lemma tensorId_sub (A B : Matrix (β i × β j) (β i × β j) ℂ) :
    tensorId i j (A - B) = tensorId i j A - tensorId i j B := by
  ext p q
  simp only [tensorId_apply, sub_apply]
  split_ifs <;> simp

lemma tensorId_add (A B : Matrix (β i × β j) (β i × β j) ℂ) :
    tensorId i j (A + B) = tensorId i j A + tensorId i j B := by
  ext p q
  simp only [tensorId_apply, add_apply]
  split_ifs <;> simp

variable [∀ ℓ, Fintype (β ℓ)]

variable (i j) in
/-- The partial trace over all parties other than `i` and `j`: the entry at `x, x'` is the sum
of the entries of `Z` at `y, y'` over all `y` with labels `x` on `i, j`, where `y'` is `y` with
the labels of `i, j` replaced by `x'`. -/
def traceRest (Z : Matrix (∀ ℓ, β ℓ) (∀ ℓ, β ℓ) ℂ) : Matrix (β i × β j) (β i × β j) ℂ :=
  Matrix.of fun x x' => ∑ y : ∀ ℓ, β ℓ, if (y i, y j) = x then Z y (updPair i j y x') else 0

lemma traceRest_apply (Z : Matrix (∀ ℓ, β ℓ) (∀ ℓ, β ℓ) ℂ) (x x' : β i × β j) :
    traceRest i j Z x x' =
      ∑ y : ∀ ℓ, β ℓ, if (y i, y j) = x then Z y (updPair i j y x') else 0 := rfl

/-- `Tr((H ⊗ 1) Z) = Tr(H Tr_rest Z)`. -/
lemma trace_tensorId_mul (hij : i ≠ j) (H : Matrix (β i × β j) (β i × β j) ℂ)
    (Z : Matrix (∀ ℓ, β ℓ) (∀ ℓ, β ℓ) ℂ) :
    (tensorId i j H * Z).trace = (H * traceRest i j Z).trace := by
  have lhs : (tensorId i j H * Z).trace =
      ∑ q : ∀ ℓ, β ℓ, ∑ x : β i × β j, H x (q i, q j) * Z q (updPair i j q x) := by
    simp only [Matrix.trace, diag_apply, mul_apply, tensorId_apply, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [sum_agreeOff hij q fun p => H (p i, p j) (q i, q j) * Z q p]
    simp only [pair_updPair hij]
  have rhs : (H * traceRest i j Z).trace =
      ∑ x : β i × β j, ∑ q : ∀ ℓ, β ℓ, H x (q i, q j) * Z q (updPair i j q x) := by
    simp only [Matrix.trace, diag_apply, mul_apply, traceRest_apply, Finset.mul_sum, mul_ite,
      mul_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  rw [lhs, rhs, Finset.sum_comm]

/-- `Tr_rest (ρ ⊗ |c⟩⟨c|) = ρ`. -/
lemma traceRest_tensorProj (hij : i ≠ j) (c : ∀ ℓ, β ℓ) (ρ : Matrix (β i × β j) (β i × β j) ℂ) :
    traceRest i j (tensorProj i j c ρ) = ρ := by
  ext x x'
  simp only [traceRest_apply, tensorProj_apply, agreeOff_updPair_iff, and_self, pair_updPair hij]
  have h : ∀ y : ∀ ℓ, β ℓ, (if (y i, y j) = x then
      (if AgreeOff i j c y then ρ (y i, y j) x' else 0) else 0) =
        if AgreeOff i j c y then (if (y i, y j) = x then ρ x x' else 0) else 0 := by
    intro y
    by_cases h1 : (y i, y j) = x <;> by_cases h2 : AgreeOff i j c y <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun y _ => h y,
    sum_agreeOff hij c fun y => if (y i, y j) = x then ρ x x' else 0]
  simp only [pair_updPair hij]
  simp

/-- `H ⊗ 1` is the sum of the operators `H ⊗ |y⟩⟨y|` over the basis vectors `y` of the other
parties. -/
lemma tensorId_eq_sum (hij : i ≠ j) (c : ∀ ℓ, β ℓ) (A : Matrix (β i × β j) (β i × β j) ℂ) :
    tensorId i j A = ∑ y ∈ Finset.univ.filter (fun y : ∀ ℓ, β ℓ => (y i, y j) = (c i, c j)),
      tensorProj i j y A := by
  ext p q
  rw [Matrix.sum_apply, Finset.sum_filter, tensorId_apply]
  have h : ∀ y : ∀ ℓ, β ℓ, (if (y i, y j) = (c i, c j) then tensorProj i j y A p q else 0) =
      if AgreeOff i j p y then
        (if (y i, y j) = (c i, c j) ∧ AgreeOff i j y q then A (p i, p j) (q i, q j) else 0)
      else 0 := by
    intro y
    have e : AgreeOff i j y p ↔ AgreeOff i j p y := agreeOff_comm y p
    rw [tensorProj_apply]
    by_cases h1 : (y i, y j) = (c i, c j) <;> by_cases h2 : AgreeOff i j p y <;>
      by_cases h3 : AgreeOff i j y q <;> simp [h1, h2, h3, e]
  rw [Finset.sum_congr rfl fun y _ => h y, sum_agreeOff hij p]
  simp only [pair_updPair hij, updPair_agreeOff_iff]
  rw [Finset.sum_eq_single (c i, c j)]
  · simp [agreeOff_comm q p]
  · intro x _ hx
    simp [hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `H ⊗ 1` is positive semidefinite if `H` is. -/
lemma tensorId_posSemidef (hij : i ≠ j) (c : ∀ ℓ, β ℓ) {A : Matrix (β i × β j) (β i × β j) ℂ}
    (hA : A.PosSemidef) : (tensorId i j A).PosSemidef := by
  rw [tensorId_eq_sum hij c]
  exact posSemidef_sum _ fun y _ => tensorProj_posSemidef y hA

end tensorId

/-! ### Separable states -/

section sep

/-- `∏_ℓ f ℓ = f i · f j · ∏_{ℓ ≠ i, j} f ℓ`. -/
lemma prod_eq_mul_mul_prod_rest (hij : i ≠ j) {M : Type*} [CommMonoid M] (f : Fin m → M) :
    ∏ ℓ, f ℓ = f i * f j * ∏ ℓ ∈ (Finset.univ.erase i).erase j, f ℓ := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) f
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), mul_assoc]

lemma mem_rest {ℓ : Fin m} : ℓ ∈ (Finset.univ.erase i).erase j ↔ ℓ ≠ i ∧ ℓ ≠ j := by
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  exact and_comm

/-- A product vector at a configuration with labels `x` on `i, j`. -/
lemma mtprod_updPair (hij : i ≠ j) (u : ∀ ℓ, β ℓ → ℂ) (y : ∀ ℓ, β ℓ) (x : β i × β j) :
    mtprod u (updPair i j y x) =
      u i x.1 * u j x.2 * ∏ ℓ ∈ (Finset.univ.erase i).erase j, u ℓ (y ℓ) := by
  unfold mtprod
  rw [prod_eq_mul_mul_prod_rest hij, updPair_left hij, updPair_right]
  congr 1
  refine Finset.prod_congr rfl fun ℓ hℓ => ?_
  obtain ⟨hi, hj⟩ := mem_rest.mp hℓ
  rw [updPair_of_ne y x hi hj]

variable [∀ ℓ, Fintype (β ℓ)] [∀ ℓ, DecidableEq (β ℓ)]

/-- The other factors of a product of unit vectors have norm `1`. -/
lemma sum_rest_mul_star (hij : i ≠ j) (c : ∀ ℓ, β ℓ) (u : ∀ ℓ, β ℓ → ℂ)
    (hu : ∀ ℓ, IsUnitVec (u ℓ)) (x : β i × β j) :
    ∑ y : ∀ ℓ, β ℓ, (if (y i, y j) = x then
      (∏ ℓ ∈ (Finset.univ.erase i).erase j, u ℓ (y ℓ)) *
        star (∏ ℓ ∈ (Finset.univ.erase i).erase j, u ℓ (y ℓ)) else 0) = 1 := by
  set E := (Finset.univ.erase i).erase j with hE
  set g : ∀ ℓ, β ℓ → ℂ := fun ℓ t =>
    if ℓ ∈ E then u ℓ t * star (u ℓ t) else if t = updPair i j c x ℓ then 1 else 0 with hg
  have hiE : i ∉ E := fun h => (mem_rest.mp h).1 rfl
  have hjE : j ∉ E := fun h => (mem_rest.mp h).2 rfl
  have key : ∀ y : ∀ ℓ, β ℓ, (if (y i, y j) = x then
      (∏ ℓ ∈ E, u ℓ (y ℓ)) * star (∏ ℓ ∈ E, u ℓ (y ℓ)) else 0) = ∏ ℓ, g ℓ (y ℓ) := by
    intro y
    rw [prod_eq_mul_mul_prod_rest hij]
    have h1 : g i (y i) = if y i = x.1 then 1 else 0 := by
      simp only [hg, if_neg hiE, updPair_left hij]
    have h2 : g j (y j) = if y j = x.2 then 1 else 0 := by
      simp only [hg, if_neg hjE, updPair_right]
    have h3 : ∏ ℓ ∈ E, g ℓ (y ℓ) = (∏ ℓ ∈ E, u ℓ (y ℓ)) * star (∏ ℓ ∈ E, u ℓ (y ℓ)) := by
      rw [star_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun ℓ hℓ => by simp only [hg, if_pos hℓ]
    rw [h1, h2, h3]
    by_cases ha : y i = x.1 <;> by_cases hb : y j = x.2 <;> simp [ha, hb, Prod.ext_iff]
  rw [Finset.sum_congr rfl fun y _ => key y, ← Fintype.prod_sum g]
  refine Finset.prod_eq_one fun ℓ _ => ?_
  by_cases hℓ : ℓ ∈ E
  · simp only [hg, if_pos hℓ]
    have h := hu ℓ
    unfold IsUnitVec at h
    rw [dotProduct] at h
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => by rw [Pi.star_apply, mul_comm]
  · simp only [hg, if_neg hℓ]
    simp

/-- The partial trace of a product of unit vectors is the product of its factors on `i, j`. -/
lemma traceRest_proj_mtprod (hij : i ≠ j) (c : ∀ ℓ, β ℓ) (u : ∀ ℓ, β ℓ → ℂ)
    (hu : ∀ ℓ, IsUnitVec (u ℓ)) :
    traceRest i j (proj (mtprod u)) = proj (tprod (u i) (u j)) := by
  ext x x'
  simp only [traceRest_apply, proj, vecMulVec_apply, Pi.star_apply, tprod_apply]
  have h : ∀ y : ∀ ℓ, β ℓ,
      (if (y i, y j) = x then mtprod u y * star (mtprod u (updPair i j y x')) else 0) =
        u i x.1 * u j x.2 * star (u i x'.1 * u j x'.2) *
          (if (y i, y j) = x then (∏ ℓ ∈ (Finset.univ.erase i).erase j, u ℓ (y ℓ)) *
            star (∏ ℓ ∈ (Finset.univ.erase i).erase j, u ℓ (y ℓ)) else 0) := by
    intro y
    split_ifs with hy
    · subst hy
      rw [show mtprod u y = mtprod u (updPair i j y (y i, y j)) by rw [updPair_self],
        mtprod_updPair hij, mtprod_updPair hij, star_mul', star_mul']
      ring
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun y _ => h y, ← Finset.mul_sum, sum_rest_mul_star hij c u hu,
    mul_one]

lemma traceRest_add (Z W : Matrix (∀ ℓ, β ℓ) (∀ ℓ, β ℓ) ℂ) :
    traceRest i j (Z + W) = traceRest i j Z + traceRest i j W := by
  ext x x'
  simp only [traceRest_apply, add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

lemma traceRest_smul (a : ℝ) (Z : Matrix (∀ ℓ, β ℓ) (∀ ℓ, β ℓ) ℂ) :
    traceRest i j (a • Z) = a • traceRest i j Z := by
  ext x x'
  simp only [traceRest_apply, smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- The partial trace of a fully separable state is separable across `i : j`. -/
lemma traceRest_mem_Sep (hij : i ≠ j) (c : ∀ ℓ, β ℓ) {σ : Matrix (∀ ℓ, β ℓ) (∀ ℓ, β ℓ) ℂ}
    (hσ : σ ∈ MSep β) : traceRest i j σ ∈ Sep (β i) (β j) := by
  have hconv :
      Convex ℝ {τ : Matrix (∀ ℓ, β ℓ) (∀ ℓ, β ℓ) ℂ | traceRest i j τ ∈ Sep (β i) (β j)} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, traceRest_add, traceRest_smul] at hx hy ⊢
    exact convex_convexHull ℝ _ hx hy ha hb hab
  refine convexHull_min ?_ hconv hσ
  rintro _ ⟨u, hu, rfl⟩
  simp only [Set.mem_setOf_eq]
  rw [traceRest_proj_mtprod hij c u hu]
  exact subset_convexHull ℝ _ ⟨u i, u j, hu i, hu j, rfl⟩

omit [∀ ℓ, DecidableEq (β ℓ)] in
/-- Fully separable states are Hermitian. -/
lemma isHermitian_of_mem_MSep {σ : Matrix (∀ ℓ, β ℓ) (∀ ℓ, β ℓ) ℂ} (hσ : σ ∈ MSep β) :
    σ.IsHermitian := by
  have hconv : Convex ℝ {τ : Matrix (∀ ℓ, β ℓ) (∀ ℓ, β ℓ) ℂ | τ.IsHermitian} := by
    intro x hx y hy s t _ _ _
    simp only [Set.mem_setOf_eq, IsHermitian, conjTranspose_add, conjTranspose_smul] at hx hy ⊢
    rw [hx, hy]
    simp
  refine convexHull_min ?_ hconv hσ
  rintro _ ⟨u, -, rfl⟩
  simp [proj, IsHermitian, conjTranspose_vecMulVec]

/-- **Transport of the distance.** If every separable state of `i : j` is at trace-norm
distance at least `δ` from `ρ`, then every fully separable state is at distance at least `δ`
from `ρ ⊗ |c⟩⟨c|`. -/
theorem le_traceNorm_tensorProj_sub (hij : i ≠ j) (c : ∀ ℓ, β ℓ)
    {ρ : Matrix (β i × β j) (β i × β j) ℂ} (hρ : ρ.PosSemidef) {δ : ℝ}
    (h : ∀ σ' ∈ Sep (β i) (β j), δ ≤ traceNorm (ρ - σ'))
    {σ : Matrix (∀ ℓ, β ℓ) (∀ ℓ, β ℓ) ℂ} (hσ : σ ∈ MSep β) :
    δ ≤ traceNorm (tensorProj i j c ρ - σ) := by
  have hτ := traceRest_mem_Sep hij c hσ
  obtain ⟨H, -, h₁, h₂, hH⟩ :=
    exists_contraction_trace_eq_traceNorm (hρ.isHermitian.sub (isHermitian_of_mem_Sep hτ))
  have e₁ : 1 - tensorId i j H = tensorId i j (1 - H) := by
    rw [tensorId_sub, tensorId_one hij]
  have e₂ : 1 + tensorId i j H = tensorId i j (1 + H) := by
    rw [tensorId_add, tensorId_one hij]
  have hle := re_trace_mul_le_traceNorm
    ((tensorProj_posSemidef c hρ).isHermitian.sub (isHermitian_of_mem_MSep hσ))
    (e₁ ▸ tensorId_posSemidef hij c h₁) (e₂ ▸ tensorId_posSemidef hij c h₂)
  have heq : (tensorId i j H * (tensorProj i j c ρ - σ)).trace =
      (H * (ρ - traceRest i j σ)).trace := by
    rw [Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_tensorId_mul hij,
      trace_tensorId_mul hij, traceRest_tensorProj hij]
  rw [heq, hH] at hle
  exact (h _ hτ).trans hle

end sep

/-! ### Several copies of each party -/

section copies

variable {ι α : Fin m → Type*}

/-- Permuting the copies of each party does not change whether a configuration agrees with a
constant configuration off `i, j`. -/
lemma agreeOff_comp_iff (c : ∀ ℓ, α ℓ) (p : ∀ ℓ, ι ℓ → α ℓ) (σ : ∀ ℓ, Equiv.Perm (ι ℓ)) :
    AgreeOff i j (fun ℓ (_ : ι ℓ) => c ℓ) (fun ℓ => p ℓ ∘ σ ℓ) ↔
      AgreeOff i j (fun ℓ (_ : ι ℓ) => c ℓ) p := by
  refine forall_congr' fun ℓ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  dsimp only
  constructor
  · intro h
    funext t
    have := congrFun h ((σ ℓ).symm t)
    simpa using this
  · intro h
    rw [h]
    rfl

/-- The configuration `x` on `i, j`, completed by a constant configuration, has the labels `a`
on the copies `cc` exactly if `x` has the labels `a i, a j` there and `a` agrees with the
constant off `i, j`. -/
lemma forall_updPair_apply_iff (hij : i ≠ j) (cc : ∀ ℓ, ι ℓ) (c a : ∀ ℓ, α ℓ)
    (x : (ι i → α i) × (ι j → α j)) :
    (∀ ℓ, updPair i j (fun ℓ (_ : ι ℓ) => c ℓ) x ℓ (cc ℓ) = a ℓ) ↔
      (x.1 (cc i) = a i ∧ x.2 (cc j) = a j) ∧ AgreeOff i j c a := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, fun ℓ hi hj => ?_⟩
    · have := h i
      rwa [updPair_left hij] at this
    · have := h j
      rwa [updPair_right] at this
    · have := h ℓ
      rw [updPair_of_ne _ _ hi hj] at this
      exact this.symm
  · rintro ⟨⟨h1, h2⟩, h3⟩ ℓ
    by_cases hj : ℓ = j
    · subst hj
      rw [updPair_right]
      exact h2
    by_cases hi : ℓ = i
    · subst hi
      rw [updPair_left hij]
      exact h1
    rw [updPair_of_ne _ _ hi hj]
    exact (h3 ℓ hi hj).symm

variable [∀ ℓ, DecidableEq (ι ℓ)]

/-- Exchanging two configurations on some copies does not change whether both agree with a
constant configuration off `i, j`. -/
lemma agreeOff_swapOn_iff (c : ∀ ℓ, α ℓ) (S : ∀ ℓ, Finset (ι ℓ)) (p q : ∀ ℓ, ι ℓ → α ℓ) :
    (AgreeOff i j (fun ℓ (_ : ι ℓ) => c ℓ) (fun ℓ => swapOn (S ℓ) (p ℓ) (q ℓ)) ∧
      AgreeOff i j (fun ℓ (_ : ι ℓ) => c ℓ) (fun ℓ => swapOn (S ℓ) (q ℓ) (p ℓ))) ↔
    (AgreeOff i j (fun ℓ (_ : ι ℓ) => c ℓ) p ∧ AgreeOff i j (fun ℓ (_ : ι ℓ) => c ℓ) q) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun ℓ hi hj => funext fun t => ?_, fun ℓ hi hj => funext fun t => ?_⟩ <;>
    · have e₁ := congrFun (h₁ ℓ hi hj) t
      have e₂ := congrFun (h₂ ℓ hi hj) t
      by_cases ht : t ∈ S ℓ <;> simp_all [swapOn]
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun ℓ hi hj => ?_, fun ℓ hi hj => ?_⟩ <;>
      simp only [h₁ ℓ hi hj, h₂ ℓ hi hj, swapOn_self]

/-- Changing the label of the copy `cc ℓ` of every party `ℓ` to `b ℓ` in a configuration that is
constant off `i, j` keeps it constant off `i, j` exactly if `b` agrees with the constant off
`i, j`. -/
lemma agreeOff_update_iff (cc : ∀ ℓ, ι ℓ) (c b : ∀ ℓ, α ℓ) (x : (ι i → α i) × (ι j → α j)) :
    AgreeOff i j (fun ℓ (_ : ι ℓ) => c ℓ)
        (fun ℓ => Function.update (updPair i j (fun ℓ (_ : ι ℓ) => c ℓ) x ℓ) (cc ℓ) (b ℓ)) ↔
      AgreeOff i j c b := by
  refine forall_congr' fun ℓ => imp_congr_right fun hi => imp_congr_right fun hj => ?_
  dsimp only
  rw [updPair_of_ne _ _ hi hj]
  constructor
  · intro h
    have := congrFun h (cc ℓ)
    simpa using this
  · intro h
    rw [h]
    exact Function.update_eq_self _ _

variable [∀ ℓ, Fintype (ι ℓ)] [∀ ℓ, Fintype (α ℓ)] [∀ ℓ, DecidableEq (α ℓ)]

/-- The marginal of an `m`-party operator on one copy `cc ℓ` of each party `ℓ`, in terms of
the entries of the operator. -/
lemma mmarginal_apply (cc : ∀ ℓ, ι ℓ) (X : MOp ι α) (a b : ∀ ℓ, α ℓ) :
    mmarginal cc X a b = ∑ p : ∀ ℓ, ι ℓ → α ℓ, if (∀ ℓ, p ℓ (cc ℓ) = a ℓ) then
      X p (fun ℓ => Function.update (p ℓ) (cc ℓ) (b ℓ)) else 0 := by
  rw [← Finset.sum_filter]
  change ∑ z : (∀ ℓ, Rest (pointEmb (cc ℓ)) → α ℓ),
      X (fun ℓ => glue (complEquiv (pointEmb (cc ℓ))) (fun _ => a ℓ) (z ℓ))
        (fun ℓ => glue (complEquiv (pointEmb (cc ℓ))) (fun _ => b ℓ) (z ℓ)) = _
  refine Finset.sum_nbij' (fun z ℓ => glue (complEquiv (pointEmb (cc ℓ))) (fun _ => a ℓ) (z ℓ))
    (fun p ℓ r => p ℓ (complEquiv (pointEmb (cc ℓ)) (Sum.inr r))) ?_ ?_ ?_ ?_ ?_
  · intro z _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ℓ =>
      glue_complEquiv_apply (pointEmb (cc ℓ)) (fun _ => a ℓ) (z ℓ) ()⟩
  · intro p _
    exact Finset.mem_univ _
  · intro z _
    funext ℓ r
    exact glue_inr _ _ _ r
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    funext ℓ t
    dsimp only
    obtain ⟨s, rfl⟩ := (complEquiv (pointEmb (cc ℓ))).surjective t
    cases s with
    | inl u => rw [glue_inl, complEquiv_inl, pointEmb_apply, hp' ℓ]
    | inr r => rw [glue_inr]
  · intro z _
    simp only [update_glue_pointEmb]

/-- `X ⊗ |c⟩⟨c|^{⊗ k}` is Bose symmetric if `X` is. -/
lemma tensorProj_mIsBose (c : ∀ ℓ, α ℓ) {X : BiOp (ι i) (α i) (ι j) (α j)} (hX : IsBose X) :
    MIsBose (tensorProj i j (fun ℓ (_ : ι ℓ) => c ℓ) X) := by
  rw [isBose_iff] at hX
  intro v σ p
  have e : ∀ q, tensorProj i j (fun ℓ (_ : ι ℓ) => c ℓ) X (fun ℓ => p ℓ ∘ σ ℓ) q =
      tensorProj i j (fun ℓ (_ : ι ℓ) => c ℓ) X p q := by
    intro q
    rw [tensorProj_apply, tensorProj_apply]
    by_cases h : AgreeOff i j (fun ℓ (_ : ι ℓ) => c ℓ) p ∧ AgreeOff i j (fun ℓ (_ : ι ℓ) => c ℓ) q
    · rw [if_pos h, if_pos ⟨(agreeOff_comp_iff c p σ).mpr h.1, h.2⟩]
      exact hX (σ i) (σ j) (p i, p j) (q i, q j)
    · rw [if_neg h, if_neg fun h' => h ⟨(agreeOff_comp_iff c p σ).mp h'.1, h'.2⟩]
  simp only [mulVec, dotProduct, e]

omit [∀ ℓ, Fintype (α ℓ)] in
/-- Partial transposes of `X ⊗ |c⟩⟨c|^{⊗ k}` act on `X` only. -/
lemma mpT_tensorProj (c : ∀ ℓ, α ℓ) (X : BiOp (ι i) (α i) (ι j) (α j))
    (S : ∀ ℓ, Finset (ι ℓ)) :
    mpT S (tensorProj i j (fun ℓ (_ : ι ℓ) => c ℓ) X) =
      tensorProj i j (fun ℓ (_ : ι ℓ) => c ℓ) (pT (S i) (S j) X) := by
  ext p q
  simp only [mpT, of_apply, tensorProj_apply, pT_apply]
  by_cases h : AgreeOff i j (fun ℓ (_ : ι ℓ) => c ℓ) p ∧ AgreeOff i j (fun ℓ (_ : ι ℓ) => c ℓ) q
  · rw [if_pos h, if_pos ((agreeOff_swapOn_iff c S p q).mpr h)]
  · rw [if_neg h, if_neg fun h' => h ((agreeOff_swapOn_iff c S p q).mp h')]

/-- The marginal of `X ⊗ |c⟩⟨c|^{⊗ k}` on one copy of each party is the marginal of `X`
tensored with `|c⟩⟨c|`. -/
lemma mmarginal_tensorProj (hij : i ≠ j) (cc : ∀ ℓ, ι ℓ) (c : ∀ ℓ, α ℓ)
    (X : BiOp (ι i) (α i) (ι j) (α j)) :
    mmarginal cc (tensorProj i j (fun ℓ (_ : ι ℓ) => c ℓ) X) =
      tensorProj i j c (marginal (cc i) (cc j) X) := by
  ext a b
  rw [mmarginal_apply, tensorProj_apply, marginal_apply_eq_sum_update]
  have step : ∀ p : ∀ ℓ, ι ℓ → α ℓ, (if ∀ ℓ, p ℓ (cc ℓ) = a ℓ then
      tensorProj i j (fun ℓ (_ : ι ℓ) => c ℓ) X p
        (fun ℓ => Function.update (p ℓ) (cc ℓ) (b ℓ)) else 0) =
      if AgreeOff i j (fun ℓ (_ : ι ℓ) => c ℓ) p then
        (if (∀ ℓ, p ℓ (cc ℓ) = a ℓ) ∧ AgreeOff i j (fun ℓ (_ : ι ℓ) => c ℓ)
            (fun ℓ => Function.update (p ℓ) (cc ℓ) (b ℓ)) then
          X (p i, p j) (Function.update (p i) (cc i) (b i), Function.update (p j) (cc j) (b j))
        else 0) else 0 := by
    intro p
    rw [tensorProj_apply]
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [Finset.sum_congr rfl fun p _ => step p, sum_agreeOff hij]
  simp only [forall_updPair_apply_iff hij, agreeOff_update_iff, updPair_left hij, updPair_right,
    Prod.mk.eta]
  by_cases hab : AgreeOff i j c a ∧ AgreeOff i j c b
  · rw [if_pos hab, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    simp only [hab.1, hab.2, and_true]
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun x _ => if_neg fun h => hab ⟨h.1.2, h.2⟩

end copies

/-! ### Extensions -/

/-- If `X` is a Bose-symmetric extension of `ρ` for the parties `i, j`, then
`X ⊗ |0⟩⟨0|^{⊗ k}` is a Bose-symmetric extension of `ρ ⊗ |0⟩⟨0|` for all parties. -/
lemma isMBoseExtension_tensorProj {d k : Fin m → ℕ} (hd : ∀ ℓ, 1 ≤ d ℓ) (hk : ∀ ℓ, 1 ≤ k ℓ)
    (hij : i ≠ j) {ρ : Op₁ (d i) (d j)} {X : Op (d i) (d j) (k i) (k j)}
    (hX : IsBoseExtension ρ X) :
    IsMBoseExtension (d := d) (k := k) (tensorProj i j (fun ℓ => (⟨0, hd ℓ⟩ : Fin (d ℓ))) ρ)
      (tensorProj i j (fun ℓ (_ : Fin (k ℓ)) => (⟨0, hd ℓ⟩ : Fin (d ℓ))) X) where
  pos := hk
  state := ⟨tensorProj_posSemidef _ hX.state.1, by rw [trace_tensorProj hij, hX.state.2]⟩
  bose := tensorProj_mIsBose _ hX.bose
  marginal_eq := by rw [mmarginal_tensorProj hij, hX.marginal_eq]

end PPTBose.MultiLower

namespace PPTBose

/-- A lower bound on the worst-case distance for Bose-symmetric extensions of a pair of parties
`i ≠ j` is a lower bound for `m` parties. -/
theorem mdeltaGE_sym_of_deltaGE {m : ℕ} (d k : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i)
    (hk : ∀ i, 1 ≤ k i) (i j : Fin m) (hij : i ≠ j) {δ : ℝ}
    (h : DeltaGE (Dsym (d i) (d j) (k i) (k j)) δ) : MDeltaGE (MDsym d k) δ := by
  obtain ⟨ρ, ⟨X, hX⟩, hρ⟩ := h
  have hρ' : ρ.PosSemidef := by
    rw [← hX.marginal_eq]
    exact marginal_posSemidef _ _ hX.state.1
  exact ⟨_, ⟨_, MultiLower.isMBoseExtension_tensorProj hd hk hij hX⟩,
    fun σ hσ => MultiLower.le_traceNorm_tensorProj_sub hij _ hρ' hρ hσ⟩

/-- The same for extensions that are PPT across every cut. -/
theorem mdeltaGE_all_of_deltaGE {m : ℕ} (d k : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i)
    (hk : ∀ i, 1 ≤ k i) (i j : Fin m) (hij : i ≠ j) {δ : ℝ}
    (h : DeltaGE (Dall (d i) (d j) (k i) (k j)) δ) : MDeltaGE (MDall d k) δ := by
  obtain ⟨ρ, ⟨X, hX, hall⟩, hρ⟩ := h
  have hρ' : ρ.PosSemidef := by
    rw [← hX.marginal_eq]
    exact marginal_posSemidef _ _ hX.state.1
  refine ⟨_, ⟨_, MultiLower.isMBoseExtension_tensorProj hd hk hij hX, fun S => ?_⟩,
    fun σ hσ => MultiLower.le_traceNorm_tensorProj_sub hij _ hρ' hρ hσ⟩
  rw [MultiLower.mpT_tensorProj]
  exact MultiLower.tensorProj_posSemidef _ (hall _ _)

end PPTBose
