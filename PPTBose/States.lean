import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Matrix.Spectrum
import PPTBose.Operators

/-!
# States, separability, trace norm, and the sets of extendible states (Sec. II)

This file contains the definitions of Sec. II of the paper for two parties:

* `IsState`, `traceNorm`, `Sep` (separable states), `pW` and `IsBlockPositive`;
* `marginal i j X`, the reduced operator of `X` on the copies `A_i B_j`;
* `IsBoseExtension ρ X`: `X` is an `(a,b)` Bose-symmetric extension of `ρ`;
* the sets `Dsym`, `Dbal`, `Dall` of the paper, the set `Dperm` of Sec. IV B and the set
  `DbipB` of Proposition 5;
* `DeltaLE D ε` and `DeltaGE D ε`, which express `Δ ≤ ε` and `Δ ≥ ε` for the worst-case
  distance `Δ = max_{ρ ∈ D} min_{σ ∈ Sep} ‖ρ - σ‖₁` without using `max` and `min`.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

variable {ι₁ ι₂ ι₁' ι₂' : Type*} {α β : Type*}

/-! ### States and the trace norm -/

/-- A density operator: positive semidefinite with unit trace. -/
def IsState {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The trace norm `‖Y‖₁ = Tr √(Y†Y)`: the sum of the square roots of the eigenvalues of
`Y†Y`, counted with multiplicity. -/
def traceNorm {n : Type*} [Fintype n] [DecidableEq n] (Y : Matrix n n ℂ) : ℝ :=
  ∑ i, Real.sqrt ((isHermitian_conjTranspose_mul_self Y).eigenvalues i)

lemma traceNorm_nonneg {n : Type*} [Fintype n] [DecidableEq n] (Y : Matrix n n ℂ) :
    0 ≤ traceNorm Y :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- `Δ ≤ ε` for `Δ = max_{ρ ∈ D} min_{σ ∈ S} ‖ρ - σ‖₁`: every element of `D` is within
trace-norm distance `ε` of some element of `S`. -/
def DistLE {n : Type*} [Fintype n] [DecidableEq n] (D S : Set (Matrix n n ℂ)) (ε : ℝ) : Prop :=
  ∀ ρ ∈ D, ∃ σ ∈ S, traceNorm (ρ - σ) ≤ ε

/-- `Δ ≥ ε` for `Δ = max_{ρ ∈ D} min_{σ ∈ S} ‖ρ - σ‖₁`: some element of `D` has trace-norm
distance at least `ε` from every element of `S`. -/
def DistGE {n : Type*} [Fintype n] [DecidableEq n] (D S : Set (Matrix n n ℂ)) (ε : ℝ) : Prop :=
  ∃ ρ ∈ D, ∀ σ ∈ S, ε ≤ traceNorm (ρ - σ)

lemma DistLE.mono {n : Type*} [Fintype n] [DecidableEq n] {D D' S : Set (Matrix n n ℂ)}
    {ε ε' : ℝ} (h : DistLE D S ε) (hD : D' ⊆ D) (hε : ε ≤ ε') : DistLE D' S ε' :=
  fun ρ hρ => let ⟨σ, hσ, hle⟩ := h ρ (hD hρ); ⟨σ, hσ, hle.trans hε⟩

lemma DistGE.mono {n : Type*} [Fintype n] [DecidableEq n] {D D' S : Set (Matrix n n ℂ)}
    {ε ε' : ℝ} (h : DistGE D S ε) (hD : D ⊆ D') (hε : ε' ≤ ε) : DistGE D' S ε' :=
  let ⟨ρ, hρ, hge⟩ := h; ⟨ρ, hD hρ, fun σ hσ => hε.trans (hge σ hσ)⟩

/-! ### Product vectors, separable states, block-positive operators -/

/-- The product vector `u ⊗ v`. -/
def tprod (u : α → ℂ) (v : β → ℂ) : α × β → ℂ := fun p => u p.1 * v p.2

@[simp] lemma tprod_apply (u : α → ℂ) (v : β → ℂ) (p : α × β) : tprod u v p = u p.1 * v p.2 :=
  rfl

/-- The rank-one operator `|w⟩⟨w|`. -/
def proj {n : Type*} (w : n → ℂ) : Matrix n n ℂ := vecMulVec w (star w)

/-- `u` is a unit vector: `⟨u|u⟩ = 1`. -/
def IsUnitVec {n : Type*} [Fintype n] (u : n → ℂ) : Prop := star u ⬝ᵥ u = 1

/-- The separable states `Sep(A:B)`: the convex hull of the pure product states
`|u⟩⟨u| ⊗ |v⟩⟨v|` with unit vectors `u`, `v`. -/
def Sep (α β : Type*) [Fintype α] [Fintype β] : Set (Matrix (α × β) (α × β) ℂ) :=
  convexHull ℝ {σ | ∃ (u : α → ℂ) (v : β → ℂ), IsUnitVec u ∧ IsUnitVec v ∧ σ = proj (tprod u v)}

/-- The partial transpose on the second factor of an operator on `A ⊗ B`. -/
def transposeB (τ : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => τ (p.1, q.2) (q.1, p.2)

@[simp] lemma transposeB_apply (τ : Matrix (α × β) (α × β) ℂ) (p q : α × β) :
    transposeB τ p q = τ (p.1, q.2) (q.1, p.2) := rfl

section

variable [Fintype α] [Fintype β]

/-- The Hermitian form `p_W(u,v) = ⟨u ⊗ v| W |u ⊗ v⟩` (real when `W` is Hermitian). -/
def pW (W : Matrix (α × β) (α × β) ℂ) (u : α → ℂ) (v : β → ℂ) : ℝ :=
  (star (tprod u v) ⬝ᵥ (W *ᵥ tprod u v)).re

/-- `W` is block-positive: Hermitian with `p_W(u,v) ≥ 0` for all `u`, `v`. -/
def IsBlockPositive (W : Matrix (α × β) (α × β) ℂ) : Prop :=
  W.IsHermitian ∧ ∀ (u : α → ℂ) (v : β → ℂ), 0 ≤ pW W u v

/-- `A ⊗ B` admits PPT-entangled states: there is a state with positive partial transpose
that is not separable. -/
def AdmitsPPTEntanglement (α β : Type*) [Fintype α] [Fintype β] : Prop :=
  ∃ τ : Matrix (α × β) (α × β) ℂ, IsState τ ∧ (transposeB τ).PosSemidef ∧ τ ∉ Sep α β

end

/-! ### Marginals of operators on several copies -/

section marginal

variable [Fintype α] [Fintype β] [Fintype ι₁] [Fintype ι₂]

/-- The reduced operator of `X` on the copy `i` of the first system and the copy `j` of the
second system, as an operator on `A ⊗ B`: all other copies are traced out. -/
def marginal (i : ι₁) (j : ι₂) (X : BiOp ι₁ α ι₂ β) : Matrix (α × β) (α × β) ℂ :=
  (ptrace (pointEmb i) (pointEmb j) X).submatrix
    (fun p : α × β => ((fun _ => p.1 : Unit → α), (fun _ => p.2 : Unit → β)))
    (fun p : α × β => ((fun _ => p.1 : Unit → α), (fun _ => p.2 : Unit → β)))

/-- For a permutation-invariant operator, reducing to some copies first does not change the
marginal on one copy of each system, and all such marginals coincide. -/
lemma marginal_ptrace_of_isPermInvariant [Fintype ι₁'] [Fintype ι₂'] {X : BiOp ι₁ α ι₂ β}
    (hX : IsPermInvariant X) (f : ι₁' ↪ ι₁) (g : ι₂' ↪ ι₂) (i' : ι₁') (j' : ι₂')
    (i : ι₁) (j : ι₂) : marginal i' j' (ptrace f g X) = marginal i j X := by
  unfold marginal
  rw [ptrace_ptrace_of_isPermInvariant hX f g (pointEmb i') (pointEmb j') (pointEmb i)
    (pointEmb j)]

end marginal

/-! ### Extensions and the sets of extendible states -/

/-- Operators on `A ⊗ B` with `A = ℂ^{d_A}` and `B = ℂ^{d_B}`. -/
abbrev Op₁ (dA dB : ℕ) := Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ

/-- Operators on `A^{⊗a} ⊗ B^{⊗b}` with `A = ℂ^{d_A}` and `B = ℂ^{d_B}`. -/
abbrev Op (dA dB a b : ℕ) := BiOp (Fin a) (Fin dA) (Fin b) (Fin dB)

variable {dA dB a b : ℕ}

/-- `X` is an `(a,b)` Bose-symmetric extension of `ρ`: `a, b ≥ 1`, `X` is a density operator
supported on `Sym^a(A) ⊗ Sym^b(B)`, and its marginal on `A_1 B_1` is `ρ`. -/
structure IsBoseExtension (ρ : Op₁ dA dB) (X : Op dA dB a b) : Prop where
  pos_a : 0 < a
  pos_b : 0 < b
  state : IsState X
  bose : IsBose X
  marginal_eq : marginal (⟨0, pos_a⟩ : Fin a) (⟨0, pos_b⟩ : Fin b) X = ρ

/-- `X` is a permutation-invariant extension of `ρ` to `(a,b)` copies: `a, b ≥ 1`, `X` is a
density operator commuting with all permutations of the copies of `A` and of the copies of `B`,
and its marginal on `A_1 B_1` is `ρ`. -/
structure IsPermExtension (ρ : Op₁ dA dB) (X : Op dA dB a b) : Prop where
  pos_a : 0 < a
  pos_b : 0 < b
  state : IsState X
  perm : IsPermInvariant X
  marginal_eq : marginal (⟨0, pos_a⟩ : Fin a) (⟨0, pos_b⟩ : Fin b) X = ρ

/-- `D^sym_{a,b}`: the states admitting an `(a,b)` Bose-symmetric extension. -/
def Dsym (dA dB a b : ℕ) : Set (Op₁ dA dB) :=
  {ρ | ∃ X : Op dA dB a b, IsBoseExtension ρ X}

/-- `D^bal_{a,b}`: the states admitting an `(a,b)` Bose-symmetric extension `X` with
`X^{T_S} ⪰ 0` for a balanced cut `S` of `⌊a/2⌋` copies of `A` and `⌊b/2⌋` copies of `B`. -/
def Dbal (dA dB a b : ℕ) : Set (Op₁ dA dB) :=
  {ρ | ∃ X : Op dA dB a b, IsBoseExtension ρ X ∧
    ∃ (SA : Finset (Fin a)) (SB : Finset (Fin b)),
      SA.card = a / 2 ∧ SB.card = b / 2 ∧ (pT SA SB X).PosSemidef}

/-- `D^all_{a,b}`: the states admitting a single `(a,b)` Bose-symmetric extension `X` with
`X^{T_S} ⪰ 0` for every set `S` of copies. -/
def Dall (dA dB a b : ℕ) : Set (Op₁ dA dB) :=
  {ρ | ∃ X : Op dA dB a b, IsBoseExtension ρ X ∧
    ∀ (SA : Finset (Fin a)) (SB : Finset (Fin b)), (pT SA SB X).PosSemidef}

/-- The states admitting an `(a,b)` Bose-symmetric extension `X` with `X^{T_{B^{⊗b}}} ⪰ 0`
(Proposition 5): only the cut between all copies of `A` and all copies of `B` is imposed. -/
def DbipB (dA dB a b : ℕ) : Set (Op₁ dA dB) :=
  {ρ | ∃ X : Op dA dB a b, IsBoseExtension ρ X ∧ (pT ∅ Finset.univ X).PosSemidef}

/-- The states admitting a permutation-invariant extension to `(a,b)` copies that is PPT
across every cut (Sec. IV B). -/
def Dperm (dA dB a b : ℕ) : Set (Op₁ dA dB) :=
  {ρ | ∃ X : Op dA dB a b, IsPermExtension ρ X ∧
    ∀ (SA : Finset (Fin a)) (SB : Finset (Fin b)), (pT SA SB X).PosSemidef}

/-- `Δ ≤ ε`, where `Δ` is the worst-case trace-norm distance from `D` to `Sep(A:B)`. -/
def DeltaLE (D : Set (Op₁ dA dB)) (ε : ℝ) : Prop := DistLE D (Sep (Fin dA) (Fin dB)) ε

/-- `Δ ≥ ε`, where `Δ` is the worst-case trace-norm distance from `D` to `Sep(A:B)`. -/
def DeltaGE (D : Set (Op₁ dA dB)) (ε : ℝ) : Prop := DistGE D (Sep (Fin dA) (Fin dB)) ε

/-! ### The inclusions `D^all ⊆ D^bal ⊆ D^sym` -/

lemma Dbal_subset_Dsym (dA dB a b : ℕ) : Dbal dA dB a b ⊆ Dsym dA dB a b :=
  fun _ ⟨X, hX, _⟩ => ⟨X, hX⟩

lemma Dall_subset_Dbal (dA dB a b : ℕ) : Dall dA dB a b ⊆ Dbal dA dB a b := by
  rintro ρ ⟨X, hX, hall⟩
  obtain ⟨SA, -, hSA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin a))) (n := a / 2) (by simp [Nat.div_le_self])
  obtain ⟨SB, -, hSB⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin b))) (n := b / 2) (by simp [Nat.div_le_self])
  exact ⟨X, hX, SA, SB, hSA, hSB, hall SA SB⟩

lemma Dall_subset_Dsym (dA dB a b : ℕ) : Dall dA dB a b ⊆ Dsym dA dB a b :=
  (Dall_subset_Dbal dA dB a b).trans (Dbal_subset_Dsym dA dB a b)

lemma Dall_subset_DbipB (dA dB a b : ℕ) : Dall dA dB a b ⊆ DbipB dA dB a b :=
  fun _ ⟨X, hX, hall⟩ => ⟨X, hX, hall _ _⟩

lemma DbipB_subset_Dsym (dA dB a b : ℕ) : DbipB dA dB a b ⊆ Dsym dA dB a b :=
  fun _ ⟨X, hX, _⟩ => ⟨X, hX⟩

/-- A Bose-symmetric extension is in particular a permutation-invariant extension. -/
lemma IsBoseExtension.isPermExtension {ρ : Op₁ dA dB} {X : Op dA dB a b}
    (hX : IsBoseExtension ρ X) : IsPermExtension ρ X :=
  ⟨hX.pos_a, hX.pos_b, hX.state, hX.bose.isPermInvariant hX.state.1.isHermitian, hX.marginal_eq⟩

lemma Dall_subset_Dperm (dA dB a b : ℕ) : Dall dA dB a b ⊆ Dperm dA dB a b :=
  fun _ ⟨X, hX, hall⟩ => ⟨X, hX.isPermExtension, hall⟩

end PPTBose
