import PPTBose.States

/-!
# Several parties (Sec. V and Appendix A)

The definitions of `PPTBose.Operators` and `PPTBose.States` for `m` parties. The parties are
indexed by a finite type `P` (in the paper `P = Fin m`); party `i` has copies indexed by `ι i`
(in the paper `Fin (k i)`) and local basis `α i` (in the paper `Fin (d i)`). A configuration
of all copies of all parties is a family `p : ∀ i, ι i → α i`, and an operator on
`⨂_i A_i^{⊗ k_i}` is a matrix indexed by such families (`MOp ι α`).

Every definition is the party-wise version of the corresponding two-party definition:
`mpT` (partial transpose), `mptraceE`/`mptrace` (partial trace), `MIsBose`, `mmarginal`,
`MSep`, `IsMBoseExtension`, and the sets `MDsym`, `MDbal`, `MDall`. They are used to state
Theorem 8, Lemma 9 and Proposition 12; their properties are proved in `PPTBose.MultiOperators`,
`PPTBose.MultiReduction`, `PPTBose.MultiLower` and `PPTBose.MultiDuality`.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

variable {P : Type*} {ι ι' κ α : P → Type*}

/-- Operators on all copies of all parties, as matrices in the product basis. -/
abbrev MOp (ι α : P → Type*) := Matrix (∀ i, ι i → α i) (∀ i, ι i → α i) ℂ

/-- The partial transpose on the copies `S i` of each party `i`. -/
def mpT [∀ i, DecidableEq (ι i)] (S : ∀ i, Finset (ι i)) (X : MOp ι α) : MOp ι α :=
  Matrix.of fun p q =>
    X (fun i => swapOn (S i) (p i) (q i)) (fun i => swapOn (S i) (q i) (p i))

/-- The vector `v` lies in `⨂_i Sym(A_i)`: it is invariant under all permutations of the
copies of each party. -/
def MIsSymVec (v : (∀ i, ι i → α i) → ℂ) : Prop :=
  ∀ (σ : ∀ i, Equiv.Perm (ι i)) (p : ∀ i, ι i → α i), v (fun i => p i ∘ σ i) = v p

section

variable [Fintype P] [DecidableEq P] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  [∀ i, Fintype (α i)]

/-- The range of `X` is contained in `⨂_i Sym(A_i)`; for a density operator this says that
`X` is supported on `⨂_i Sym(A_i)`. -/
def MIsBose (X : MOp ι α) : Prop :=
  ∀ v : (∀ i, ι i → α i) → ℂ, MIsSymVec (X *ᵥ v)

end

section

variable [Fintype P] [DecidableEq P] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  [∀ i, Fintype (α i)]

/-- The partial trace over the copies of each party discarded by the splittings `e i`. -/
def mptraceE (e : ∀ i, ι' i ⊕ κ i ≃ ι i) (X : MOp ι α) : MOp ι' α :=
  Matrix.of fun p q => ∑ z : (∀ i, κ i → α i),
    X (fun i => glue (e i) (p i) (z i)) (fun i => glue (e i) (q i) (z i))

end

section

variable [Fintype P] [DecidableEq P] [∀ i, Finite (ι i)] [∀ i, Fintype (α i)]

/-- The reduced operator on the copies in the ranges of the embeddings `f i`. -/
def mptrace (f : ∀ i, ι' i ↪ ι i) (X : MOp ι α) : MOp ι' α :=
  mptraceE (fun i => complEquiv (f i)) X

/-- The reduced operator of `X` on one copy `c i` of every party `i`, as an operator on
`⨂_i A_i`. -/
def mmarginal (c : ∀ i, ι i) (X : MOp ι α) : Matrix (∀ i, α i) (∀ i, α i) ℂ :=
  (mptrace (fun i => pointEmb (c i)) X).submatrix
    (fun (p : ∀ i, α i) (i : P) (_ : Unit) => p i) (fun (p : ∀ i, α i) (i : P) (_ : Unit) => p i)

end

/-- The product vector `u_1 ⊗ ⋯ ⊗ u_m`. -/
def mtprod [Fintype P] {α : P → Type*} (u : ∀ i, α i → ℂ) : (∀ i, α i) → ℂ :=
  fun p => ∏ i, u i (p i)

/-- The fully separable states `Sep(A_1 : ⋯ : A_m)`: the convex hull of the pure product
states. -/
def MSep [Fintype P] (α : P → Type*) [∀ i, Fintype (α i)] :
    Set (Matrix (∀ i, α i) (∀ i, α i) ℂ) :=
  convexHull ℝ {σ | ∃ u : ∀ i, α i → ℂ, (∀ i, IsUnitVec (u i)) ∧ σ = proj (mtprod u)}

/-! ### Copy counts `k` and dimensions `d` -/

variable {m : ℕ}

/-- Operators on `⨂_i A_i` with `A_i = ℂ^{d_i}`. -/
abbrev MOp₁ (d : Fin m → ℕ) := Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ

/-- Operators on `⨂_i A_i^{⊗ k_i}` with `A_i = ℂ^{d_i}`. -/
abbrev MOpN (d k : Fin m → ℕ) := MOp (fun i => Fin (k i)) (fun i => Fin (d i))

/-- `X` is a density operator supported on `⨂_i Sym^{k_i}(A_i)`, all `k_i ≥ 1`, whose
`(1,…,1)` marginal is `ρ`. -/
structure IsMBoseExtension {d k : Fin m → ℕ} (ρ : MOp₁ d) (X : MOpN d k) : Prop where
  pos : ∀ i, 0 < k i
  state : IsState X
  bose : MIsBose X
  marginal_eq : mmarginal (fun i => (⟨0, pos i⟩ : Fin (k i))) X = ρ

/-- `D^sym_k` for `m` parties. -/
def MDsym (d k : Fin m → ℕ) : Set (MOp₁ d) :=
  {ρ | ∃ X : MOpN d k, IsMBoseExtension ρ X}

/-- `D^bal_k` for `m` parties: one balanced cut of `⌊k_i/2⌋` copies of each `A_i`. -/
def MDbal (d k : Fin m → ℕ) : Set (MOp₁ d) :=
  {ρ | ∃ X : MOpN d k, IsMBoseExtension ρ X ∧
    ∃ S : ∀ i, Finset (Fin (k i)), (∀ i, (S i).card = k i / 2) ∧ (mpT S X).PosSemidef}

/-- `D^all_k` for `m` parties: every cut. -/
def MDall (d k : Fin m → ℕ) : Set (MOp₁ d) :=
  {ρ | ∃ X : MOpN d k, IsMBoseExtension ρ X ∧
    ∀ S : ∀ i, Finset (Fin (k i)), (mpT S X).PosSemidef}

/-- `Δ ≤ ε` for the worst-case trace-norm distance from `D` to `Sep(A_1 : ⋯ : A_m)`. -/
def MDeltaLE {d : Fin m → ℕ} (D : Set (MOp₁ d)) (ε : ℝ) : Prop :=
  DistLE D (MSep fun i => Fin (d i)) ε

/-- `Δ ≥ ε` for the worst-case trace-norm distance from `D` to `Sep(A_1 : ⋯ : A_m)`. -/
def MDeltaGE {d : Fin m → ℕ} (D : Set (MOp₁ d)) (ε : ℝ) : Prop :=
  DistGE D (MSep fun i => Fin (d i)) ε

lemma MDbal_subset_MDsym (d k : Fin m → ℕ) : MDbal d k ⊆ MDsym d k :=
  fun _ ⟨X, hX, _⟩ => ⟨X, hX⟩

lemma MDall_subset_MDbal (d k : Fin m → ℕ) : MDall d k ⊆ MDbal d k := by
  rintro ρ ⟨X, hX, hall⟩
  have h : ∀ i, ∃ S : Finset (Fin (k i)), S.card = k i / 2 := fun i => by
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (k i)))) (n := k i / 2) (by simp [Nat.div_le_self])
    exact ⟨S, hS⟩
  choose S hS using h
  exact ⟨X, hX, S, hS, hall S⟩

end PPTBose
