import PPTBose.TraceNorm

/-!
# Exchange of the two parties

The paper states several results for copy counts `(1, n)` or `a ≤ b` and obtains the cases
`(n, 1)` and `a > b` "symmetrically". This file provides that symmetry. `exch M` is the operator
`M` on `A ⊗ B` regarded as an operator on `B ⊗ A`. It preserves positivity, the trace, the
trace norm and separability, and it commutes with partial transposes, partial traces and
marginals, so that

* `exch` maps `D^sym_{a,b}`, `D^bal_{a,b}`, `D^all_{a,b}`, `D^perm_{a,b}` and the set of
  Proposition 5 for `(d_A, d_B)` into the corresponding set for `(d_B, d_A)` and `(b, a)`;
* bounds on worst-case distances can be transported (`DeltaLE.exch`, `DeltaGE.exch`).
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

variable {γ δ : Type*}

/-- The operator `M` on `A ⊗ B`, regarded as an operator on `B ⊗ A`. -/
def exch (M : Matrix (γ × δ) (γ × δ) ℂ) : Matrix (δ × γ) (δ × γ) ℂ :=
  M.submatrix Prod.swap Prod.swap

@[simp] lemma exch_apply (M : Matrix (γ × δ) (γ × δ) ℂ) (p q : δ × γ) :
    exch M p q = M p.swap q.swap := rfl

@[simp] lemma exch_exch (M : Matrix (γ × δ) (γ × δ) ℂ) : exch (exch M) = M := by
  ext p q; simp

lemma exch_add (M N : Matrix (γ × δ) (γ × δ) ℂ) : exch (M + N) = exch M + exch N := rfl

lemma exch_sub (M N : Matrix (γ × δ) (γ × δ) ℂ) : exch (M - N) = exch M - exch N := rfl

lemma exch_smul {R : Type*} [SMul R ℂ] (c : R) (M : Matrix (γ × δ) (γ × δ) ℂ) :
    exch (c • M) = c • exch M := rfl

lemma exch_isHermitian {M : Matrix (γ × δ) (γ × δ) ℂ} (h : M.IsHermitian) :
    (exch M).IsHermitian := h.submatrix _

lemma exch_posSemidef {M : Matrix (γ × δ) (γ × δ) ℂ} (h : M.PosSemidef) :
    (exch M).PosSemidef := h.submatrix _

lemma exch_proj_tprod (u : γ → ℂ) (v : δ → ℂ) : exch (proj (tprod u v)) = proj (tprod v u) := by
  ext p q
  simp only [exch_apply, proj, vecMulVec_apply, tprod_apply, Prod.fst_swap, Prod.snd_swap,
    Pi.star_apply, star_mul']
  ring

section fintype

variable [Fintype γ] [Fintype δ]

lemma exch_mul (M N : Matrix (γ × δ) (γ × δ) ℂ) : exch (M * N) = exch M * exch N := by
  ext p q
  simp only [exch_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (Equiv.prodComm δ γ) fun r => M p.swap r * N r q.swap).symm

omit [Fintype γ] [Fintype δ] in
lemma exch_one [DecidableEq γ] [DecidableEq δ] : exch (1 : Matrix (γ × δ) (γ × δ) ℂ) = 1 := by
  ext p q
  simp [Matrix.one_apply, Prod.swap_inj]

lemma trace_exch (M : Matrix (γ × δ) (γ × δ) ℂ) : (exch M).trace = M.trace :=
  Equiv.sum_comp (Equiv.prodComm δ γ) fun r => M r r

lemma exch_isState {M : Matrix (γ × δ) (γ × δ) ℂ} (h : IsState M) : IsState (exch M) :=
  ⟨exch_posSemidef h.1, by rw [trace_exch, h.2]⟩

lemma traceNorm_exch [DecidableEq γ] [DecidableEq δ] (M : Matrix (γ × δ) (γ × δ) ℂ) :
    traceNorm (exch M) = traceNorm M :=
  traceNorm_reindex (Equiv.prodComm γ δ) M

/-- Exchanging the parties maps separable states to separable states. -/
lemma exch_mem_Sep {σ : Matrix (γ × δ) (γ × δ) ℂ} (hσ : σ ∈ Sep γ δ) : exch σ ∈ Sep δ γ := by
  have hconv : Convex ℝ {τ : Matrix (γ × δ) (γ × δ) ℂ | exch τ ∈ Sep δ γ} := by
    intro x hx y hy s t hs ht hst
    show exch (s • x + t • y) ∈ Sep δ γ
    rw [exch_add, exch_smul, exch_smul]
    exact convex_convexHull ℝ _ hx hy hs ht hst
  refine convexHull_min ?_ hconv hσ
  rintro _ ⟨u, v, hu, hv, rfl⟩
  show exch (proj (tprod u v)) ∈ Sep δ γ
  rw [exch_proj_tprod]
  exact subset_convexHull ℝ _ ⟨v, u, hv, hu, rfl⟩

lemma pW_exch (W : Matrix (γ × δ) (γ × δ) ℂ) (v : δ → ℂ) (u : γ → ℂ) :
    pW (exch W) v u = pW W u v := by
  unfold pW
  congr 1
  simp only [dotProduct, mulVec, exch_apply, Pi.star_apply, tprod_apply]
  rw [← Equiv.sum_comp (Equiv.prodComm δ γ)
    fun p => star (u p.1 * v p.2) * ∑ q, W p q * (u q.1 * v q.2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [← Equiv.sum_comp (Equiv.prodComm δ γ) fun q => W p.swap q * (u q.1 * v q.2)]
  simp [mul_comm]

end fintype

/-! ### Operators on several copies -/

section copies

variable {ι₁ ι₂ ι₁' ι₂' κ₁ κ₂ : Type*} {α β : Type*}

lemma pT_exch [DecidableEq ι₁] [DecidableEq ι₂] (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (X : BiOp ι₁ α ι₂ β) : pT S₂ S₁ (exch X) = exch (pT S₁ S₂ X) := rfl

lemma IsPermInvariant.exch {X : BiOp ι₁ α ι₂ β} (hX : IsPermInvariant X) :
    IsPermInvariant (PPTBose.exch X) :=
  fun σ₂ σ₁ p q => hX σ₁ σ₂ p.swap q.swap

lemma IsBose.exch [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] {X : BiOp ι₁ α ι₂ β} (hX : IsBose X) :
    IsBose (PPTBose.exch X) := by
  rw [isBose_iff] at hX ⊢
  exact fun σ₂ σ₁ p q => hX σ₁ σ₂ p.swap q.swap

lemma ptraceE_exch [Fintype α] [Fintype β] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
    [DecidableEq κ₂] (e₁ : ι₁' ⊕ κ₁ ≃ ι₁) (e₂ : ι₂' ⊕ κ₂ ≃ ι₂) (X : BiOp ι₁ α ι₂ β) :
    ptraceE e₂ e₁ (exch X) = exch (ptraceE e₁ e₂ X) := by
  ext p q
  simp only [ptraceE_apply, exch_apply]
  exact Finset.sum_comm

lemma ptrace_exch [Fintype α] [Fintype β] [Fintype ι₁] [Fintype ι₂] (f : ι₁' ↪ ι₁)
    (g : ι₂' ↪ ι₂) (X : BiOp ι₁ α ι₂ β) : ptrace g f (exch X) = exch (ptrace f g X) :=
  ptraceE_exch _ _ X

lemma marginal_exch [Fintype α] [Fintype β] [Fintype ι₁] [Fintype ι₂] (i : ι₁) (j : ι₂)
    (X : BiOp ι₁ α ι₂ β) : marginal j i (exch X) = exch (marginal i j X) := by
  unfold marginal
  rw [ptrace_exch]
  rfl

/-- Positivity of `X^{T_{A^{⊗a}}}` and of `X^{T_{B^{⊗b}}}` are equivalent. -/
lemma pT_univ_empty_posSemidef_iff' [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype α] [Fintype β] (X : BiOp ι₁ α ι₂ β) :
    (pT Finset.univ ∅ X).PosSemidef ↔ (pT ∅ Finset.univ X).PosSemidef := by
  have h := pT_compl_posSemidef_iff (∅ : Finset ι₁) (Finset.univ : Finset ι₂) X
  simpa using h

end copies

/-! ### The sets of extendible states and the worst-case distances -/

variable {dA dB a b : ℕ}

lemma IsBoseExtension.exch {ρ : Op₁ dA dB} {X : Op dA dB a b} (hX : IsBoseExtension ρ X) :
    IsBoseExtension (PPTBose.exch ρ) (PPTBose.exch X : Op dB dA b a) where
  pos_a := hX.pos_b
  pos_b := hX.pos_a
  state := exch_isState hX.state
  bose := hX.bose.exch
  marginal_eq := by rw [marginal_exch, hX.marginal_eq]

lemma IsPermExtension.exch {ρ : Op₁ dA dB} {X : Op dA dB a b} (hX : IsPermExtension ρ X) :
    IsPermExtension (PPTBose.exch ρ) (PPTBose.exch X : Op dB dA b a) where
  pos_a := hX.pos_b
  pos_b := hX.pos_a
  state := exch_isState hX.state
  perm := hX.perm.exch
  marginal_eq := by rw [marginal_exch, hX.marginal_eq]

lemma exch_mem_Dsym {ρ : Op₁ dA dB} (h : ρ ∈ Dsym dA dB a b) : exch ρ ∈ Dsym dB dA b a := by
  obtain ⟨X, hX⟩ := h
  exact ⟨exch X, hX.exch⟩

lemma exch_mem_Dbal {ρ : Op₁ dA dB} (h : ρ ∈ Dbal dA dB a b) : exch ρ ∈ Dbal dB dA b a := by
  obtain ⟨X, hX, SA, SB, hSA, hSB, hS⟩ := h
  exact ⟨exch X, hX.exch, SB, SA, hSB, hSA, by rw [pT_exch]; exact exch_posSemidef hS⟩

lemma exch_mem_Dall {ρ : Op₁ dA dB} (h : ρ ∈ Dall dA dB a b) : exch ρ ∈ Dall dB dA b a := by
  obtain ⟨X, hX, hall⟩ := h
  exact ⟨exch X, hX.exch, fun SB SA => by rw [pT_exch]; exact exch_posSemidef (hall SA SB)⟩

lemma exch_mem_Dperm {ρ : Op₁ dA dB} (h : ρ ∈ Dperm dA dB a b) : exch ρ ∈ Dperm dB dA b a := by
  obtain ⟨X, hX, hall⟩ := h
  exact ⟨exch X, hX.exch, fun SB SA => by rw [pT_exch]; exact exch_posSemidef (hall SA SB)⟩

lemma exch_mem_DbipB {ρ : Op₁ dA dB} (h : ρ ∈ DbipB dA dB a b) : exch ρ ∈ DbipB dB dA b a := by
  obtain ⟨X, hX, hS⟩ := h
  refine ⟨exch X, hX.exch, ?_⟩
  rw [← pT_univ_empty_posSemidef_iff', pT_exch]
  exact exch_posSemidef hS

/-- An upper bound on the worst-case distance is transported by the exchange of the parties. -/
theorem DeltaLE.exch {D : Set (Op₁ dA dB)} {D' : Set (Op₁ dB dA)} {ε : ℝ} (h : DeltaLE D ε)
    (hD : ∀ ρ ∈ D', PPTBose.exch ρ ∈ D) : DeltaLE D' ε := by
  intro ρ hρ
  obtain ⟨σ, hσ, hle⟩ := h (PPTBose.exch ρ) (hD ρ hρ)
  refine ⟨PPTBose.exch σ, exch_mem_Sep hσ, ?_⟩
  rwa [← traceNorm_exch, exch_sub, exch_exch] at hle

/-- A lower bound on the worst-case distance is transported by the exchange of the parties. -/
theorem DeltaGE.exch {D : Set (Op₁ dA dB)} {D' : Set (Op₁ dB dA)} {ε : ℝ} (h : DeltaGE D ε)
    (hD : ∀ ρ ∈ D, PPTBose.exch ρ ∈ D') : DeltaGE D' ε := by
  obtain ⟨ρ, hρ, hge⟩ := h
  refine ⟨PPTBose.exch ρ, hD ρ hρ, fun σ hσ => ?_⟩
  have h' := hge (PPTBose.exch σ) (exch_mem_Sep hσ)
  rwa [← traceNorm_exch, exch_sub, exch_exch] at h'

end PPTBose
