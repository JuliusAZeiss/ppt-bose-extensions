import Mathlib.RingTheory.MvPolynomial.Basic
import PPTBose.AppendixUpperDefs
import PPTBose.Reduction
import PPTBose.UpperPoly

/-!
# The moment functional of a Bose-symmetric extension (Lemma 9 for two parties)

Let `X` be a density operator on `A^{⊗a} ⊗ B^{⊗b}` supported on `Sym^a(A) ⊗ Sym^b(B)`, with
marginal `ρ` on one copy of each system. For `r ≤ a` and `s ≤ b` let `X_{r,s}` be the reduced
operator of `X` on `r` copies of `A` and `s` copies of `B`; by Bose symmetry it does not depend on
which copies are retained. The *moment functional* of `X` is the linear functional `L` on the
polynomials in the entries of `u ∈ A`, `v ∈ B` and their conjugates with

`L(u_I v_{I'} ū_J v̄_{J'}) = ⟨I, I'| X_{r,s} |J, J'⟩`

for lists `I`, `J` of `r ≤ a` basis labels of `A` and lists `I'`, `J'` of `s ≤ b` basis labels of
`B`, and with `L = 0` on the monomials in which the numbers of entries of `u` and of `ū` differ,
or those of `v` and `v̄` differ. This file constructs `L` (`momentL`) and proves Lemma 9 of the
paper for two parties (`moment_functional_two`):

* `momentL_mon`, `momentL_mon_eq_zero`: the values of `L` on monomials. The value is well defined
  because `⟨I, I'| X_{r,s} |J, J'⟩` does not change when the lists are reordered
  (`ptrace_eq_of_expo_eq`);
* (i) `L(1) = 1` and `L(⟨u ⊗ v| M |u ⊗ v⟩) = Tr(Mρ)` (`momentL_one`, `momentL_formPolyB`);
* (ii) `L(‖u‖^{2k} ‖v‖^{2l} g) = L(g)` if `deg_A g + 2k ≤ 2a` and `deg_B g + 2l ≤ 2b`
  (`momentL_normSq_mul`), because summing a monomial value over an additional pair of equal row
  and column labels is a partial trace;
* (iii) if `X^{T_S} ⪰ 0` for every set `S` of copies, then `L(|q|²) ≥ 0` whenever `deg_A q ≤ a`
  and `deg_B q ≤ b` (`momentL_conj_mul_self_nonneg`). For the proof, every monomial of `q` is
  multiplied by powers of `‖u‖²` and `‖v‖²`, which does not change `L(|q|²)` by (ii), so that
  the monomials are grouped into blocks with fixed numbers `P, N, P', N'` of entries of
  `u, ū, v, v̄`. Different blocks do not interact, and on one block `L(|q|²)` is a quadratic form
  of the partial transpose of `X_{P+N, P'+N'}` on `P` copies of `A` and `P'` copies of `B`.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

/-! ### Reduced operators and relabelling of the retained copies -/

section reindex

variable {ι ι' ι'' κ : Type*} {ι₁ ι₂ ι₁' ι₂' ι₁'' ι₂'' κ₁ κ₂ : Type*} {α β : Type*}

/-- Relabelling the retained copies along an equivalence does not change the glued
configuration. -/
lemma glue_sumCongr_trans (e : ι' ⊕ κ ≃ ι) (π : ι'' ≃ ι') (x : ι' → α) (z : κ → α) :
    glue ((Equiv.sumCongr π (Equiv.refl κ)).trans e) (x ∘ π) z = glue e x z := by
  funext i
  obtain ⟨s, rfl⟩ := e.surjective i
  cases s <;> simp [glue]

/-- Exchanging two configurations on the second summand of a sum of two sets of copies. -/
lemma swapOn_inr_elim [Fintype κ] [DecidableEq ι] [DecidableEq κ] (x₁ y₁ : ι → α)
    (x₂ y₂ : κ → α) :
    swapOn ((Finset.univ : Finset κ).map Function.Embedding.inr) (Sum.elim x₁ x₂)
      (Sum.elim y₁ y₂) = Sum.elim x₁ y₂ := by
  funext i
  cases i <;> simp [swapOn]

variable [Fintype α] [Fintype β] [Fintype ι₁] [Fintype ι₂]

/-- For a permutation-invariant operator, the entries of a reduced operator do not change when
the retained copies are relabelled along equivalences (and other copies are retained). -/
lemma ptrace_comp_equiv [Fintype ι₁'] [Fintype ι₂'] [Fintype ι₁''] [Fintype ι₂'']
    {X : BiOp ι₁ α ι₂ β} (hX : IsPermInvariant X) (f : ι₁' ↪ ι₁) (g : ι₂' ↪ ι₂)
    (f' : ι₁'' ↪ ι₁) (g' : ι₂'' ↪ ι₂) (π₁ : ι₁'' ≃ ι₁') (π₂ : ι₂'' ≃ ι₂')
    (x x' : ι₁' → α) (y y' : ι₂' → β) :
    ptrace f' g' X (x ∘ π₁, y ∘ π₂) (x' ∘ π₁, y' ∘ π₂) = ptrace f g X (x, y) (x', y') := by
  have h : ptrace f' g' X =
      ptraceE ((Equiv.sumCongr π₁ (Equiv.refl _)).trans (complEquiv f))
        ((Equiv.sumCongr π₂ (Equiv.refl _)).trans (complEquiv g)) X :=
    ptraceE_eq_of_isPermInvariant hX _ _ _ _
  rw [h]
  simp only [ptrace, ptraceE_apply, glue_sumCongr_trans]

/-- For a Bose-symmetric, permutation-invariant operator, an entry of a reduced operator does
not change when the row labels and the column labels are reordered independently. -/
lemma ptrace_comp_equivs [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq α] [DecidableEq β]
    [Fintype ι₁'] [DecidableEq ι₁'] [Fintype ι₂'] [DecidableEq ι₂'] [Fintype ι₁''] [Fintype ι₂'']
    {X : BiOp ι₁ α ι₂ β} (hB : IsBose X) (hP : IsPermInvariant X) (f : ι₁' ↪ ι₁) (g : ι₂' ↪ ι₂)
    (f' : ι₁'' ↪ ι₁) (g' : ι₂'' ↪ ι₂) (π₁ π₂ : ι₁'' ≃ ι₁') (π₃ π₄ : ι₂'' ≃ ι₂')
    (x x' : ι₁' → α) (y y' : ι₂' → β) :
    ptrace f' g' X (x ∘ π₁, y ∘ π₃) (x' ∘ π₂, y' ∘ π₄) = ptrace f g X (x, y) (x', y') := by
  have h1 := ptrace_comp_equiv hP f g f' g' π₂ π₄ (x ∘ (π₂.symm.trans π₁)) x'
    (y ∘ (π₄.symm.trans π₃)) y'
  have h2 := isBose_iff.mp (hB.ptrace f g) (π₂.symm.trans π₁) (π₄.symm.trans π₃) (x, y) (x', y')
  have e1 : (x ∘ ⇑(π₂.symm.trans π₁)) ∘ ⇑π₂ = x ∘ π₁ := by funext k; simp
  have e2 : (y ∘ ⇑(π₄.symm.trans π₃)) ∘ ⇑π₄ = y ∘ π₃ := by funext k; simp
  rw [e1, e2] at h1
  rw [h1]
  exact h2

/-- Summing the entries of a reduced operator over equal row and column labels on some of the
retained copies gives the entries of the reduced operator on the other retained copies. -/
lemma sum_ptrace_elim [Fintype ι₁'] [Fintype ι₂'] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
    [DecidableEq κ₂] {X : BiOp ι₁ α ι₂ β} (hX : IsPermInvariant X) (f' : ι₁' ⊕ κ₁ ↪ ι₁)
    (g' : ι₂' ⊕ κ₂ ↪ ι₂) (f : ι₁' ↪ ι₁) (g : ι₂' ↪ ι₂) (x x' : ι₁' → α) (y y' : ι₂' → β) :
    ∑ z : κ₁ → α, ∑ w : κ₂ → β,
      ptrace f' g' X (Sum.elim x z, Sum.elim y w) (Sum.elim x' z, Sum.elim y' w) =
        ptrace f g X (x, y) (x', y') := by
  have h1 : ptraceE (Equiv.refl (ι₁' ⊕ κ₁)) (Equiv.refl (ι₂' ⊕ κ₂)) (ptrace f' g' X) =
      ptrace f g X := by
    unfold ptrace
    rw [ptraceE_ptraceE]
    exact ptraceE_eq_of_isPermInvariant hX _ _ _ _
  rw [← h1]
  rfl

end reindex

/-! ### Lists with the same multiplicities -/

/-- Two lists in which every label occurs equally often differ by a reordering. -/
lemma exists_equiv_comp_eq {ι ι' α : Type*} [Fintype ι] [Fintype ι'] [DecidableEq α]
    (I : ι → α) (I₂ : ι' → α)
    (h : ∀ c, Fintype.card {k // I₂ k = c} = Fintype.card {k // I k = c}) :
    ∃ π : ι' ≃ ι, I₂ = I ∘ π :=
  ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (h c),
    funext fun k => (Equiv.ofFiberEquiv_map _ k).symm⟩

/-- A list in which the label `i` occurs `m i` times. -/
lemma exists_list_prod {d : ℕ} {M : Type*} [CommMonoid M] (m : Fin d → ℕ) (F : Fin d → M) :
    ∃ I : Fin (∑ i, m i) → Fin d, ∏ k, F (I k) = ∏ i, F i ^ m i := by
  refine ⟨fun k => (finSigmaFinEquiv.symm k).1, ?_⟩
  rw [Equiv.prod_comp finSigmaFinEquiv.symm (fun x : (i : Fin d) × Fin (m i) => F x.1),
    Fintype.prod_sigma]
  simp

/-! ### Monomials and their exponents -/

section monomials

variable {dA dB : ℕ}
variable {ι₁ ι₂ ι₃ ι₄ κ₁ κ₂ κ₃ κ₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
  [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] [Fintype κ₄]

/-- The exponent of the monomial `u_I v_{I'} ū_J v̄_{J'}`. -/
def expo (I : ι₁ → Fin dA) (I' : ι₃ → Fin dB) (J : ι₂ → Fin dA) (J' : ι₄ → Fin dB) :
    BVar dA dB →₀ ℕ :=
  (∑ k, Finsupp.single (Sum.inl (Sum.inl (I k))) 1 +
      ∑ k, Finsupp.single (Sum.inr (Sum.inl (I' k))) 1) +
    (∑ k, Finsupp.single (Sum.inl (Sum.inr (J k))) 1 +
      ∑ k, Finsupp.single (Sum.inr (Sum.inr (J' k))) 1)

lemma mon_eq_monomial (I : ι₁ → Fin dA) (I' : ι₃ → Fin dB) (J : ι₂ → Fin dA)
    (J' : ι₄ → Fin dB) :
    (monU I * monV I' * (monUbar J * monVbar J') : BPoly dA dB) =
      MvPolynomial.monomial (expo I I' J J') 1 := by
  simp only [monU, monV, monUbar, monVbar, polU, polV, polUbar, polVbar, expo, MvPolynomial.X,
    ← MvPolynomial.monomial_sum_one, MvPolynomial.monomial_mul, mul_one]

lemma expo_inl_inl (I : ι₁ → Fin dA) (I' : ι₃ → Fin dB) (J : ι₂ → Fin dA) (J' : ι₄ → Fin dB)
    (c : Fin dA) : expo I I' J J' (Sum.inl (Sum.inl c)) = Fintype.card {k // I k = c} := by
  simp [expo, Finsupp.single_apply, Fintype.card_subtype]

lemma expo_inl_inr (I : ι₁ → Fin dA) (I' : ι₃ → Fin dB) (J : ι₂ → Fin dA) (J' : ι₄ → Fin dB)
    (c : Fin dA) : expo I I' J J' (Sum.inl (Sum.inr c)) = Fintype.card {k // J k = c} := by
  simp [expo, Finsupp.single_apply, Fintype.card_subtype]

lemma expo_inr_inl (I : ι₁ → Fin dA) (I' : ι₃ → Fin dB) (J : ι₂ → Fin dA) (J' : ι₄ → Fin dB)
    (c : Fin dB) : expo I I' J J' (Sum.inr (Sum.inl c)) = Fintype.card {k // I' k = c} := by
  simp [expo, Finsupp.single_apply, Fintype.card_subtype]

lemma expo_inr_inr (I : ι₁ → Fin dA) (I' : ι₃ → Fin dB) (J : ι₂ → Fin dA) (J' : ι₄ → Fin dB)
    (c : Fin dB) : expo I I' J J' (Sum.inr (Sum.inr c)) = Fintype.card {k // J' k = c} := by
  simp [expo, Finsupp.single_apply, Fintype.card_subtype]

/-- Two quadruples of lists with the same monomial differ by reorderings of the four lists. -/
lemma exists_equivs_of_expo_eq {I : ι₁ → Fin dA} {I' : ι₃ → Fin dB} {J : ι₂ → Fin dA}
    {J' : ι₄ → Fin dB} {I₂ : κ₁ → Fin dA} {I₂' : κ₃ → Fin dB} {J₂ : κ₂ → Fin dA}
    {J₂' : κ₄ → Fin dB} (h : expo I I' J J' = expo I₂ I₂' J₂ J₂') :
    ∃ (π₁ : κ₁ ≃ ι₁) (π₂ : κ₂ ≃ ι₂) (π₃ : κ₃ ≃ ι₃) (π₄ : κ₄ ≃ ι₄),
      I₂ = I ∘ π₁ ∧ J₂ = J ∘ π₂ ∧ I₂' = I' ∘ π₃ ∧ J₂' = J' ∘ π₄ := by
  obtain ⟨π₁, h₁⟩ := exists_equiv_comp_eq I I₂ fun c => by
    rw [← expo_inl_inl I₂ I₂' J₂ J₂', ← expo_inl_inl I I' J J', h]
  obtain ⟨π₂, h₂⟩ := exists_equiv_comp_eq J J₂ fun c => by
    rw [← expo_inl_inr I₂ I₂' J₂ J₂', ← expo_inl_inr I I' J J', h]
  obtain ⟨π₃, h₃⟩ := exists_equiv_comp_eq I' I₂' fun c => by
    rw [← expo_inr_inl I₂ I₂' J₂ J₂', ← expo_inr_inl I I' J J', h]
  obtain ⟨π₄, h₄⟩ := exists_equiv_comp_eq J' J₂' fun c => by
    rw [← expo_inr_inr I₂ I₂' J₂ J₂', ← expo_inr_inr I I' J J', h]
  exact ⟨π₁, π₂, π₃, π₄, h₁, h₂, h₃, h₄⟩

/-- Reordering the lists does not change the monomial. -/
lemma expo_comp (e₁ : κ₁ ≃ ι₁) (e₂ : κ₂ ≃ ι₂) (e₃ : κ₃ ≃ ι₃) (e₄ : κ₄ ≃ ι₄) (I : ι₁ → Fin dA)
    (I' : ι₃ → Fin dB) (J : ι₂ → Fin dA) (J' : ι₄ → Fin dB) :
    expo (I ∘ e₁) (I' ∘ e₃) (J ∘ e₂) (J' ∘ e₄) = expo I I' J J' := by
  unfold expo
  congr 2 <;> exact Fintype.sum_equiv _ _ _ fun _ => rfl

lemma monU_elim (I : ι₁ → Fin dA) (z : κ₁ → Fin dA) :
    (monU (Sum.elim I z) : BPoly dA dB) = monU I * monU z := by
  simp [monU]

lemma monUbar_elim (I : ι₁ → Fin dA) (z : κ₁ → Fin dA) :
    (monUbar (Sum.elim I z) : BPoly dA dB) = monUbar I * monUbar z := by
  simp [monUbar]

lemma monV_elim (I : ι₁ → Fin dB) (z : κ₁ → Fin dB) :
    (monV (Sum.elim I z) : BPoly dA dB) = monV I * monV z := by
  simp [monV]

lemma monVbar_elim (I : ι₁ → Fin dB) (z : κ₁ → Fin dB) :
    (monVbar (Sum.elim I z) : BPoly dA dB) = monVbar I * monVbar z := by
  simp [monVbar]

lemma monU_comp (e : κ₁ ≃ ι₁) (I : ι₁ → Fin dA) :
    (monU (I ∘ e) : BPoly dA dB) = monU I :=
  Fintype.prod_equiv e _ _ fun _ => rfl

lemma monUbar_comp (e : κ₁ ≃ ι₁) (I : ι₁ → Fin dA) :
    (monUbar (I ∘ e) : BPoly dA dB) = monUbar I :=
  Fintype.prod_equiv e _ _ fun _ => rfl

lemma monV_comp (e : κ₁ ≃ ι₁) (I : ι₁ → Fin dB) :
    (monV (I ∘ e) : BPoly dA dB) = monV I :=
  Fintype.prod_equiv e _ _ fun _ => rfl

lemma monVbar_comp (e : κ₁ ≃ ι₁) (I : ι₁ → Fin dB) :
    (monVbar (I ∘ e) : BPoly dA dB) = monVbar I :=
  Fintype.prod_equiv e _ _ fun _ => rfl

/-- The number of entries of `u` in the monomial with exponent `s`. -/
def cntU (s : BVar dA dB →₀ ℕ) : ℕ := ∑ i : Fin dA, s (Sum.inl (Sum.inl i))

/-- The number of entries of `ū` in the monomial with exponent `s`. -/
def cntUbar (s : BVar dA dB →₀ ℕ) : ℕ := ∑ i : Fin dA, s (Sum.inl (Sum.inr i))

/-- The number of entries of `v` in the monomial with exponent `s`. -/
def cntV (s : BVar dA dB →₀ ℕ) : ℕ := ∑ j : Fin dB, s (Sum.inr (Sum.inl j))

/-- The number of entries of `v̄` in the monomial with exponent `s`. -/
def cntVbar (s : BVar dA dB →₀ ℕ) : ℕ := ∑ j : Fin dB, s (Sum.inr (Sum.inr j))

/-- Every monomial is of the form `u_I v_{I'} ū_J v̄_{J'}`. -/
lemma exists_mon_eq_monomial (s : BVar dA dB →₀ ℕ) :
    ∃ (I : Fin (cntU s) → Fin dA) (I' : Fin (cntV s) → Fin dB) (J : Fin (cntUbar s) → Fin dA)
      (J' : Fin (cntVbar s) → Fin dB),
      MvPolynomial.monomial s (1 : ℂ) = monU I * monV I' * (monUbar J * monVbar J') := by
  obtain ⟨I, hI⟩ : ∃ I : Fin (cntU s) → Fin dA,
      ∏ k, (polU (I k) : BPoly dA dB) = ∏ i, polU i ^ s (Sum.inl (Sum.inl i)) :=
    exists_list_prod (fun i => s (Sum.inl (Sum.inl i))) polU
  obtain ⟨I', hI'⟩ : ∃ I' : Fin (cntV s) → Fin dB,
      ∏ k, (polV (I' k) : BPoly dA dB) = ∏ j, polV j ^ s (Sum.inr (Sum.inl j)) :=
    exists_list_prod (fun j => s (Sum.inr (Sum.inl j))) polV
  obtain ⟨J, hJ⟩ : ∃ J : Fin (cntUbar s) → Fin dA,
      ∏ k, (polUbar (J k) : BPoly dA dB) = ∏ i, polUbar i ^ s (Sum.inl (Sum.inr i)) :=
    exists_list_prod (fun i => s (Sum.inl (Sum.inr i))) polUbar
  obtain ⟨J', hJ'⟩ : ∃ J' : Fin (cntVbar s) → Fin dB,
      ∏ k, (polVbar (J' k) : BPoly dA dB) = ∏ j, polVbar j ^ s (Sum.inr (Sum.inr j)) :=
    exists_list_prod (fun j => s (Sum.inr (Sum.inr j))) polVbar
  refine ⟨I, I', J, J', ?_⟩
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, monU, monV, monUbar,
    monVbar, hI, hI', hJ, hJ']
  simp only [Fintype.prod_sum_type, map_one, one_mul, polU, polV, polUbar, polVbar]
  ring

lemma cnt_le_degA {g : BPoly dA dB} {s : BVar dA dB →₀ ℕ} (hs : s ∈ g.support) :
    cntU s + cntUbar s ≤ degA g := by
  have h := Finset.le_sup (f := fun s : BVar dA dB →₀ ℕ => ∑ x : Fin dA ⊕ Fin dA, s (Sum.inl x)) hs
  simpa [degA, cntU, cntUbar, Fintype.sum_sum_type] using h

lemma cnt_le_degB {g : BPoly dA dB} {s : BVar dA dB →₀ ℕ} (hs : s ∈ g.support) :
    cntV s + cntVbar s ≤ degB g := by
  have h := Finset.le_sup (f := fun s : BVar dA dB →₀ ℕ => ∑ y : Fin dB ⊕ Fin dB, s (Sum.inr y)) hs
  simpa [degB, cntV, cntVbar, Fintype.sum_sum_type] using h

lemma monomial_eq_smul_one (s : BVar dA dB →₀ ℕ) (c : ℂ) :
    (MvPolynomial.monomial s c : BPoly dA dB) = c • MvPolynomial.monomial s 1 := by
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- A polynomial is the sum of its monomials, weighted with its coefficients. -/
lemma eq_sum_smul_monomial (g : BPoly dA dB) :
    g = ∑ s ∈ g.support, MvPolynomial.coeff s g • MvPolynomial.monomial s 1 := by
  conv_lhs => rw [g.as_sum]
  exact Finset.sum_congr rfl fun s _ => monomial_eq_smul_one s _

/-- `‖u‖^{2k} = ∑_z u_z ū_z`, summed over all lists `z` of `k` basis labels of `A`. -/
lemma normSqA_pow (k : ℕ) :
    (normSqA : BPoly dA dB) ^ k = ∑ z : Fin k → Fin dA, monU z * monUbar z := by
  rw [normSqA, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]
  rfl

/-- `‖v‖^{2l} = ∑_w v_w v̄_w`, summed over all lists `w` of `l` basis labels of `B`. -/
lemma normSqB_pow (l : ℕ) :
    (normSqB : BPoly dA dB) ^ l = ∑ w : Fin l → Fin dB, monV w * monVbar w := by
  rw [normSqB, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]
  rfl

/-- `‖u‖^{2k} ‖v‖^{2l} u_I v_{I'} ū_J v̄_{J'}` is the sum, over all lists `z` of `k` labels of
`A` and `w` of `l` labels of `B`, of the monomials of the lists `I`, `J` extended by `z` and
`I'`, `J'` extended by `w`. -/
lemma normSq_pow_mul_mon (k l : ℕ) (I : ι₁ → Fin dA) (I' : ι₃ → Fin dB) (J : ι₂ → Fin dA)
    (J' : ι₄ → Fin dB) :
    (normSqA ^ k * normSqB ^ l * (monU I * monV I' * (monUbar J * monVbar J')) :
        BPoly dA dB) =
      ∑ z : Fin k → Fin dA, ∑ w : Fin l → Fin dB,
        monU (Sum.elim I z) * monV (Sum.elim I' w) *
          (monUbar (Sum.elim J z) * monVbar (Sum.elim J' w)) := by
  rw [normSqA_pow, normSqB_pow, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [monU_elim, monV_elim, monUbar_elim, monVbar_elim]
  ring

end monomials

/-! ### Complex conjugation of polynomials

The basic rules for `conjB` (`conjB_mul`, `conjB_sum`, `conjB_polU`, …) are in
`PPTBose.UpperPoly`. -/

section conj

variable {dA dB : ℕ}

/-- Complex conjugation `conjB` as a ring homomorphism. -/
def conjHom : BPoly dA dB →+* BPoly dA dB :=
  (MvPolynomial.rename (Sum.map Sum.swap Sum.swap) :
    BPoly dA dB →ₐ[ℂ] BPoly dA dB).toRingHom.comp (MvPolynomial.map (starRingEnd ℂ))

lemma conjHom_apply (f : BPoly dA dB) : conjHom f = conjB f := rfl

lemma conjB_prod {γ : Type*} (S : Finset γ) (F : γ → BPoly dA dB) :
    conjB (∏ i ∈ S, F i) = ∏ i ∈ S, conjB (F i) := by
  simp only [← conjHom_apply, map_prod]

lemma conjB_smul (c : ℂ) (f : BPoly dA dB) : conjB (c • f) = star c • conjB f := by
  simp only [conjB, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
    MvPolynomial.rename_C]
  rfl

lemma conjB_monU {ι : Type*} [Fintype ι] (I : ι → Fin dA) :
    conjB (monU I : BPoly dA dB) = monUbar I := by
  simp only [monU, monUbar, conjB_prod, conjB_polU]

lemma conjB_monUbar {ι : Type*} [Fintype ι] (I : ι → Fin dA) :
    conjB (monUbar I : BPoly dA dB) = monU I := by
  simp only [monU, monUbar, conjB_prod, conjB_polUbar]

lemma conjB_monV {ι : Type*} [Fintype ι] (I : ι → Fin dB) :
    conjB (monV I : BPoly dA dB) = monVbar I := by
  simp only [monV, monVbar, conjB_prod, conjB_polV]

lemma conjB_monVbar {ι : Type*} [Fintype ι] (I : ι → Fin dB) :
    conjB (monVbar I : BPoly dA dB) = monV I := by
  simp only [monV, monVbar, conjB_prod, conjB_polVbar]

lemma conjB_normSqA : conjB (normSqA : BPoly dA dB) = normSqA := by
  simp only [normSqA, conjB_sum, conjB_mul, conjB_polU, conjB_polUbar, mul_comm]

lemma conjB_normSqB : conjB (normSqB : BPoly dA dB) = normSqB := by
  simp only [normSqB, conjB_sum, conjB_mul, conjB_polV, conjB_polVbar, mul_comm]

/-- The conjugate of `u_I v_{I'} ū_J v̄_{J'}` times `u_K v_{K'} ū_M v̄_{M'}`, as a monomial. -/
lemma conjB_mon_mul_mon {ι₁ ι₂ ι₃ ι₄ κ₁ κ₂ κ₃ κ₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] [Fintype κ₄]
    (I : ι₁ → Fin dA) (I' : ι₃ → Fin dB) (J : ι₂ → Fin dA) (J' : ι₄ → Fin dB)
    (K : κ₁ → Fin dA) (K' : κ₃ → Fin dB) (M : κ₂ → Fin dA) (M' : κ₄ → Fin dB) :
    conjB (monU I * monV I' * (monUbar J * monVbar J')) *
        (monU K * monV K' * (monUbar M * monVbar M')) =
      (monU (Sum.elim K J) * monV (Sum.elim K' J') *
        (monUbar (Sum.elim I M) * monVbar (Sum.elim I' M')) : BPoly dA dB) := by
  simp only [conjB_mul, conjB_monU, conjB_monV, conjB_monUbar, conjB_monVbar, monU_elim,
    monV_elim, monUbar_elim, monVbar_elim]
  ring

/-- Expansion of `L(conj(∑ c_i F_i) ∑ c'_j F'_j)` for a linear functional `L`. -/
lemma map_conjB_sum_mul_sum (L : BPoly dA dB →ₗ[ℂ] ℂ) {γ γ' : Type*} (S : Finset γ)
    (S' : Finset γ') (c : γ → ℂ) (F : γ → BPoly dA dB) (c' : γ' → ℂ) (F' : γ' → BPoly dA dB) :
    L (conjB (∑ i ∈ S, c i • F i) * ∑ j ∈ S', c' j • F' j) =
      ∑ i ∈ S, ∑ j ∈ S', star (c i) * c' j * L (conjB (F i) * F' j) := by
  simp only [conjB_sum, conjB_smul, Finset.sum_mul_sum, map_sum, smul_mul_smul_comm, map_smul,
    smul_eq_mul]

/-- `L(conj(∑_τ F_τ) ∑_τ F_τ) = ∑_τ L(conj(F_τ) F_τ)` for a linear functional `L` if
`L(conj(F_τ) F_{τ'}) = 0` whenever `τ ≠ τ'`. -/
lemma map_conjB_sum_mul_sum_of_orth (L : BPoly dA dB →ₗ[ℂ] ℂ) {γ : Type*} (T : Finset γ)
    (F : γ → BPoly dA dB) (h : ∀ τ ∈ T, ∀ τ' ∈ T, τ ≠ τ' → L (conjB (F τ) * F τ') = 0) :
    L (conjB (∑ τ ∈ T, F τ) * ∑ τ ∈ T, F τ) = ∑ τ ∈ T, L (conjB (F τ) * F τ) := by
  rw [conjB_sum, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [map_sum, Finset.sum_eq_single τ]
  · exact fun τ' hτ' hne => h τ hτ τ' hτ' (Ne.symm hne)
  · exact fun h' => absurd hτ h'

end conj

/-! ### The moment functional -/

section moment

variable {dA dB a b : ℕ}

/-- The candidate values of the moment functional on the monomial with exponent `s`: the
entries `⟨I, I'| X_{r,r'} |J, J'⟩` for all ways of writing the monomial as
`u_I v_{I'} ū_J v̄_{J'}` with lists `I`, `J` of the same length `r` and lists `I'`, `J'` of the
same length `r'`, and all choices of `r` copies of `A` and `r'` copies of `B`. -/
def momentVals (X : Op dA dB a b) (s : BVar dA dB →₀ ℕ) : Set ℂ :=
  {z | ∃ (r r' : ℕ) (f : Fin r ↪ Fin a) (g : Fin r' ↪ Fin b) (I J : Fin r → Fin dA)
      (I' J' : Fin r' → Fin dB), s = expo I I' J J' ∧ z = ptrace f g X (I, I') (J, J')}

open Classical in
/-- The value of the moment functional on the monomial with exponent `s`. -/
def momentCoeff (X : Op dA dB a b) (s : BVar dA dB →₀ ℕ) : ℂ :=
  if h : (momentVals X s).Nonempty then h.some else 0

/-- The moment functional `L_X` of an operator `X` on `A^{⊗a} ⊗ B^{⊗b}`. -/
def momentL (X : Op dA dB a b) : BPoly dA dB →ₗ[ℂ] ℂ :=
  (MvPolynomial.basisMonomials (BVar dA dB) ℂ).constr ℂ (momentCoeff X)

lemma momentL_monomial (X : Op dA dB a b) (s : BVar dA dB →₀ ℕ) :
    momentL X (MvPolynomial.monomial s 1) = momentCoeff X s := by
  have h := (MvPolynomial.basisMonomials (BVar dA dB) ℂ).constr_basis ℂ (momentCoeff X) s
  rwa [MvPolynomial.coe_basisMonomials] at h

variable {X : Op dA dB a b}

/-- Well-definedness of the moment functional: two ways of writing a monomial as
`u_I v_{I'} ū_J v̄_{J'}` give the same entry of the reduced operator, whichever copies are
retained. -/
lemma ptrace_eq_of_expo_eq (hB : IsBose X) (hH : X.IsHermitian)
    {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype κ₁] [Fintype κ₂] (f : ι₁ ↪ Fin a) (g : ι₂ ↪ Fin b) (f' : κ₁ ↪ Fin a)
    (g' : κ₂ ↪ Fin b) {I J : ι₁ → Fin dA} {I' J' : ι₂ → Fin dB} {I₂ J₂ : κ₁ → Fin dA}
    {I₂' J₂' : κ₂ → Fin dB} (h : expo I I' J J' = expo I₂ I₂' J₂ J₂') :
    ptrace f' g' X (I₂, I₂') (J₂, J₂') = ptrace f g X (I, I') (J, J') := by
  obtain ⟨π₁, π₂, π₃, π₄, rfl, rfl, rfl, rfl⟩ := exists_equivs_of_expo_eq h
  exact ptrace_comp_equivs hB (hB.isPermInvariant hH) f g f' g' π₁ π₂ π₃ π₄ I J I' J'

/-- **The moment functional on monomials.** For lists `I`, `J` of basis labels of `A` indexed by
a finite type `ι₁`, lists `I'`, `J'` of basis labels of `B` indexed by a finite type `ι₂`, and
any choice `f`, `g` of copies of `A` and of `B` labelled by `ι₁` and `ι₂`, the value of the
moment functional on `u_I v_{I'} ū_J v̄_{J'}` is the entry `⟨I, I'| · |J, J'⟩` of the reduced
operator of `X` on these copies. -/
theorem momentL_mon (hB : IsBose X) (hH : X.IsHermitian) {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (f : ι₁ ↪ Fin a) (g : ι₂ ↪ Fin b)
    (I J : ι₁ → Fin dA) (I' J' : ι₂ → Fin dB) :
    momentL X (monU I * monV I' * (monUbar J * monVbar J')) = ptrace f g X (I, I') (J, J') := by
  rw [mon_eq_monomial, momentL_monomial]
  let e₁ := Fintype.equivFin ι₁
  let e₂ := Fintype.equivFin ι₂
  have hne : (momentVals X (expo I I' J J')).Nonempty :=
    ⟨_, _, _, e₁.symm.toEmbedding.trans f, e₂.symm.toEmbedding.trans g, I ∘ e₁.symm,
      J ∘ e₁.symm, I' ∘ e₂.symm, J' ∘ e₂.symm,
      (expo_comp e₁.symm e₁.symm e₂.symm e₂.symm _ _ _ _).symm, rfl⟩
  rw [momentCoeff, dif_pos hne]
  obtain ⟨r, r', f₂, g₂, I₂, J₂, I₂', J₂', hs, hz⟩ := hne.some_mem
  rw [hz]
  exact ptrace_eq_of_expo_eq hB hH f g f₂ g₂ hs

/-- The moment functional vanishes on `u_I v_{I'} ū_J v̄_{J'}` if the lists `I` and `J` have
different lengths, or the lists `I'` and `J'` have different lengths. -/
theorem momentL_mon_eq_zero (X : Op dA dB a b) {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype ι₃] [Fintype ι₄] (I : ι₁ → Fin dA) (I' : ι₃ → Fin dB) (J : ι₂ → Fin dA)
    (J' : ι₄ → Fin dB)
    (h : Fintype.card ι₁ ≠ Fintype.card ι₂ ∨ Fintype.card ι₃ ≠ Fintype.card ι₄) :
    momentL X (monU I * monV I' * (monUbar J * monVbar J')) = 0 := by
  rw [mon_eq_monomial, momentL_monomial, momentCoeff, dif_neg]
  rintro ⟨z, r, r', f, g, I₂, J₂, I₂', J₂', hs, -⟩
  obtain ⟨π₁, π₂, π₃, π₄, -⟩ := exists_equivs_of_expo_eq hs
  rcases h with h | h
  · exact h ((Fintype.card_congr π₁).symm.trans (Fintype.card_congr π₂))
  · exact h ((Fintype.card_congr π₃).symm.trans (Fintype.card_congr π₄))

/-- The functional `momentL X` has the values required of the moment functional. -/
theorem isMomentFunctionalTwo_momentL (hB : IsBose X) (hH : X.IsHermitian) :
    IsMomentFunctionalTwo X (momentL X) := by
  refine ⟨fun r s hr hs I J I' J' => momentL_mon hB hH _ _ I J I' J', ?_⟩
  intro r r₂ s s₂ I J I' J' h
  exact momentL_mon_eq_zero X I I' J J' (by simpa using h)

end moment

/-! ### Property (i): normalisation and the marginal -/

section normalisation

variable {dA dB a b : ℕ} {X : Op dA dB a b}

/-- **Property (i), first part.** `L(1) = 1` for a Hermitian Bose-symmetric operator of unit
trace: `1` is the monomial of four empty lists, and the reduced operator on no copies is the
`1 × 1` matrix `Tr X`. -/
theorem momentL_one (hB : IsBose X) (hH : X.IsHermitian) (htr : X.trace = 1) :
    momentL X 1 = 1 := by
  have h1 : (1 : BPoly dA dB) =
      monU (Fin.elim0 : Fin 0 → Fin dA) * monV (Fin.elim0 : Fin 0 → Fin dB) *
        (monUbar (Fin.elim0 : Fin 0 → Fin dA) * monVbar (Fin.elim0 : Fin 0 → Fin dB)) := by
    simp [monU, monV, monUbar, monVbar]
  let f : Fin 0 ↪ Fin a := Function.Embedding.ofIsEmpty
  let g : Fin 0 ↪ Fin b := Function.Embedding.ofIsEmpty
  rw [h1, momentL_mon hB hH f g, ← htr, ← trace_ptrace f g X, Matrix.trace,
    Fintype.sum_subsingleton _ ((Fin.elim0, Fin.elim0) : (Fin 0 → Fin dA) × (Fin 0 → Fin dB))]
  rfl

/-- **Property (i), second part.** `L(⟨u ⊗ v| M |u ⊗ v⟩) = Tr(Mρ)` for a Bose-symmetric extension
`X` of `ρ`: the value of `L` on `ū_p v̄_{p'} u_q v_{q'}` is the entry `⟨q, q'| ρ |p, p'⟩` of the
marginal of `X` on one copy of each system. -/
theorem momentL_formPolyB {ρ : Op₁ dA dB} (hX : IsBoseExtension ρ X) (M : Op₁ dA dB) :
    momentL X (formPolyB M) = (M * ρ).trace := by
  have hH := hX.state.1.isHermitian
  have key : ∀ p q : Fin dA × Fin dB,
      momentL X (polUbar p.1 * polVbar p.2 * (polU q.1 * polV q.2)) = ρ q p := by
    intro p q
    have h1 : (polUbar p.1 * polVbar p.2 * (polU q.1 * polV q.2) : BPoly dA dB) =
        monU (fun _ : Unit => q.1) * monV (fun _ : Unit => q.2) *
          (monUbar (fun _ : Unit => p.1) * monVbar (fun _ : Unit => p.2)) := by
      simp only [monU, monV, monUbar, monVbar, Finset.univ_unique, Finset.prod_singleton]
      ring
    rw [h1, momentL_mon hX.bose hH (pointEmb ⟨0, hX.pos_a⟩) (pointEmb ⟨0, hX.pos_b⟩)]
    exact congrFun (congrFun hX.marginal_eq q) p
  simp only [formPolyB, map_sum, MvPolynomial.C_mul', map_smul, smul_eq_mul, key]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

end normalisation

/-! ### Property (ii): multiplication by `‖u‖²` and `‖v‖²` -/

section normSq

variable {dA dB a b : ℕ} {X : Op dA dB a b}

/-- Multiplying the monomial `u_I v_{I'} ū_J v̄_{J'}` by `‖u‖^{2k} ‖v‖^{2l}` does not change the
value of the moment functional if `|I| + |J| + 2k ≤ 2a` and `|I'| + |J'| + 2l ≤ 2b`. If `I`, `J`
have the same length and `I'`, `J'` have the same length, the product is the sum over all lists
`z`, `w` of the monomials of the lists extended by `z` and `w` (`normSq_pow_mul_mon`); their
values are entries of the reduced operator on `|I| + k` copies of `A` and `|I'| + l` copies of
`B`, and the sum over `z`, `w` is a partial trace (`sum_ptrace_elim`). Otherwise both sides
vanish. -/
theorem momentL_normSq_pow_mul_mon (hB : IsBose X) (hH : X.IsHermitian)
    {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    (I : ι₁ → Fin dA) (I' : ι₃ → Fin dB) (J : ι₂ → Fin dA) (J' : ι₄ → Fin dB) (k l : ℕ)
    (hA : Fintype.card ι₁ + Fintype.card ι₂ + 2 * k ≤ 2 * a)
    (hB' : Fintype.card ι₃ + Fintype.card ι₄ + 2 * l ≤ 2 * b) :
    momentL X (normSqA ^ k * normSqB ^ l * (monU I * monV I' * (monUbar J * monVbar J'))) =
      momentL X (monU I * monV I' * (monUbar J * monVbar J')) := by
  classical
  rw [normSq_pow_mul_mon, map_sum]
  simp_rw [map_sum]
  by_cases h : Fintype.card ι₁ = Fintype.card ι₂ ∧ Fintype.card ι₃ = Fintype.card ι₄
  · obtain ⟨h₁, h₃⟩ := h
    let π : ι₁ ≃ ι₂ := Fintype.equivOfCardEq h₁
    let π' : ι₃ ≃ ι₄ := Fintype.equivOfCardEq h₃
    obtain ⟨f'⟩ : Nonempty (ι₁ ⊕ Fin k ↪ Fin a) :=
      Function.Embedding.nonempty_of_card_le (by
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega)
    obtain ⟨g'⟩ : Nonempty (ι₃ ⊕ Fin l ↪ Fin b) :=
      Function.Embedding.nonempty_of_card_le (by
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega)
    obtain ⟨f⟩ : Nonempty (ι₁ ↪ Fin a) :=
      Function.Embedding.nonempty_of_card_le (by
        simp only [Fintype.card_fin]
        omega)
    obtain ⟨g⟩ : Nonempty (ι₃ ↪ Fin b) :=
      Function.Embedding.nonempty_of_card_le (by
        simp only [Fintype.card_fin]
        omega)
    have eJ : ∀ z : Fin k → Fin dA,
        (monUbar (Sum.elim J z) : BPoly dA dB) = monUbar (Sum.elim (J ∘ π) z) := by
      intro z
      rw [monUbar_elim, monUbar_elim, monUbar_comp]
    have eJ' : ∀ w : Fin l → Fin dB,
        (monVbar (Sum.elim J' w) : BPoly dA dB) = monVbar (Sum.elim (J' ∘ π') w) := by
      intro w
      rw [monVbar_elim, monVbar_elim, monVbar_comp]
    simp_rw [eJ, eJ', momentL_mon hB hH f' g']
    rw [sum_ptrace_elim (hB.isPermInvariant hH) f' g' f g, ← monUbar_comp π J,
      ← monVbar_comp π' J', momentL_mon hB hH f g]
  · rw [momentL_mon_eq_zero X I I' J J' (by omega)]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun w _ => ?_
    refine momentL_mon_eq_zero X _ _ _ _ ?_
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega

/-- **Property (ii).** `L(‖u‖^{2k} ‖v‖^{2l} g) = L(g)` if `deg_A g + 2k ≤ 2a` and
`deg_B g + 2l ≤ 2b`. -/
theorem momentL_normSq_mul (hB : IsBose X) (hH : X.IsHermitian) (k l : ℕ) (g : BPoly dA dB)
    (hgA : degA g + 2 * k ≤ 2 * a) (hgB : degB g + 2 * l ≤ 2 * b) :
    momentL X (normSqA ^ k * normSqB ^ l * g) = momentL X g := by
  rw [eq_sum_smul_monomial g, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨I, I', J, J', h⟩ := exists_mon_eq_monomial s
  have hA := cnt_le_degA hs
  have hB' := cnt_le_degB hs
  rw [mul_smul_comm, map_smul, map_smul, h,
    momentL_normSq_pow_mul_mon hB hH I I' J J' k l
      (by simp only [Fintype.card_fin]; omega) (by simp only [Fintype.card_fin]; omega)]

end normSq

/-! ### Property (iii): positivity

A configuration `x` of `P + N` copies of `A` and `P' + N'` copies of `B` (an element of
`BCfg dA dB P N P' N'`) defines the monomial `monCfg x`, in which the labels of the first `P`
copies of `A` are entries of `u`, those of the last `N` copies of `A` are entries of `ū`, and
likewise for `B`, `v` and `v̄`. For two such configurations, `L(conj(monCfg x) monCfg y)` is the
entry `(x, y)` of the partial transpose, on the first `P` copies of `A` and the first `P'` copies
of `B`, of the reduced operator of `X` on `P + N` copies of `A` and `P' + N'` copies of `B`
(`momentL_conjB_monCfg_mul`). Hence `L(|f|²) ≥ 0` for every `f` in the span of these monomials
if all partial transposes of `X` are positive (`momentL_conj_mul_self_nonneg_of_mem`), and
`L(conj(f) g) = 0` if `f` and `g` lie in the spans for `(P, N, P', N')` and `(P₂, N₂, P₂', N₂')`
with `P - N ≠ P₂ - N₂` or `P' - N' ≠ P₂' - N₂'` (`momentL_conjB_mul_eq_zero_of_mem`). -/

/-- Configurations of `P + N` copies of `A` and `P' + N'` copies of `B`. -/
abbrev BCfg (dA dB P N P' N' : ℕ) := (Fin P ⊕ Fin N → Fin dA) × (Fin P' ⊕ Fin N' → Fin dB)

section blocks

variable {dA dB a b : ℕ}

/-- The monomial `u_I v_{I'} ū_J v̄_{J'}` of a configuration `x`: `I` and `I'` are the labels of
the first `P` copies of `A` and the first `P'` copies of `B`, and `J` and `J'` the labels of the
last `N` copies of `A` and the last `N'` copies of `B`. -/
def monCfg {P N P' N' : ℕ} (x : BCfg dA dB P N P' N') : BPoly dA dB :=
  monU (x.1 ∘ Sum.inl) * monV (x.2 ∘ Sum.inl) *
    (monUbar (x.1 ∘ Sum.inr) * monVbar (x.2 ∘ Sum.inr))

/-- The span of the monomials of the configurations of `P + N` copies of `A` and `P' + N'`
copies of `B`: the polynomials all of whose monomials have `P`, `N`, `P'`, `N'` entries of `u`,
`ū`, `v`, `v̄`. -/
abbrev cfgSpan (dA dB P N P' N' : ℕ) : Submodule ℂ (BPoly dA dB) :=
  Submodule.span ℂ (Set.range (monCfg : BCfg dA dB P N P' N' → BPoly dA dB))

/-- Exchanging two configurations on the first summand of a sum of two sets of copies. -/
lemma swapOn_map_inl {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (x y : ι ⊕ κ → α) :
    swapOn ((Finset.univ : Finset ι).map Function.Embedding.inl) x y =
      Sum.elim (y ∘ Sum.inl) (x ∘ Sum.inr) := by
  funext i
  cases i <;> simp [swapOn]

/-- A monomial `u_I v_{I'} ū_J v̄_{J'}` with lists of lengths `P`, `P'`, `N`, `N'` is the monomial
of a configuration. -/
lemma mon_mem_range_monCfg {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] {P N P' N' : ℕ} (I : ι₁ → Fin dA) (I' : ι₃ → Fin dB) (J : ι₂ → Fin dA)
    (J' : ι₄ → Fin dB) (h₁ : Fintype.card ι₁ = P) (h₂ : Fintype.card ι₂ = N)
    (h₃ : Fintype.card ι₃ = P') (h₄ : Fintype.card ι₄ = N') :
    monU I * monV I' * (monUbar J * monVbar J') ∈
      Set.range (monCfg : BCfg dA dB P N P' N' → BPoly dA dB) := by
  refine ⟨(Sum.elim (I ∘ (Fintype.equivFinOfCardEq h₁).symm)
      (J ∘ (Fintype.equivFinOfCardEq h₂).symm),
    Sum.elim (I' ∘ (Fintype.equivFinOfCardEq h₃).symm)
      (J' ∘ (Fintype.equivFinOfCardEq h₄).symm)), ?_⟩
  simp only [monCfg, Sum.elim_comp_inl, Sum.elim_comp_inr, monU_comp, monV_comp, monUbar_comp,
    monVbar_comp]

variable {X : Op dA dB a b}

/-- If all partial transposes of `X` are positive, then so are all partial transposes of its
reduced operators. -/
lemma posSemidef_pT_ptrace_of_forall
    (hPPT : ∀ (SA : Finset (Fin a)) (SB : Finset (Fin b)), (pT SA SB X).PosSemidef)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (φ : ι₁ ↪ Fin a) (ψ : ι₂ ↪ Fin b) (S₁ : Finset ι₁) (S₂ : Finset ι₂) :
    (pT S₁ S₂ (ptrace φ ψ X)).PosSemidef := by
  rw [← ptrace_pT φ ψ (S₁.map φ) (S₂.map ψ) S₁ S₂ (fun _ => Finset.mem_map' φ)
    (fun _ => Finset.mem_map' ψ)]
  exact ptrace_posSemidef φ ψ (hPPT _ _)

/-- `L(conj(monCfg x) monCfg y)` is the entry `(x, y)` of the partial transpose, on the first `P`
copies of `A` and the first `P'` copies of `B`, of the reduced operator of `X` on `P + N`
copies of `A` and `P' + N'` copies of `B`. -/
lemma momentL_conjB_monCfg_mul (hB : IsBose X) (hH : X.IsHermitian) {P N P' N' : ℕ}
    (φ : Fin P ⊕ Fin N ↪ Fin a) (ψ : Fin P' ⊕ Fin N' ↪ Fin b) (x y : BCfg dA dB P N P' N') :
    momentL X (conjB (monCfg x) * monCfg y) =
      pT ((Finset.univ : Finset (Fin P)).map Function.Embedding.inl)
        ((Finset.univ : Finset (Fin P')).map Function.Embedding.inl) (ptrace φ ψ X) x y := by
  rw [monCfg, monCfg, conjB_mon_mul_mon, momentL_mon hB hH φ ψ, pT_apply, swapOn_map_inl,
    swapOn_map_inl, swapOn_map_inl, swapOn_map_inl]

/-- Positivity on one block: if all partial transposes of `X` are positive, `P + N ≤ a` and
`P' + N' ≤ b`, then `L(|f|²) ≥ 0` for every `f` in the span of the monomials of the
configurations of `P + N` copies of `A` and `P' + N'` copies of `B`. -/
lemma momentL_conj_mul_self_nonneg_of_mem (hB : IsBose X) (hH : X.IsHermitian)
    (hPPT : ∀ (SA : Finset (Fin a)) (SB : Finset (Fin b)), (pT SA SB X).PosSemidef)
    {P N P' N' : ℕ} (hA : P + N ≤ a) (hB' : P' + N' ≤ b) {f : BPoly dA dB}
    (hf : f ∈ cfgSpan dA dB P N P' N') :
    0 ≤ momentL X (conjB f * f) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  obtain ⟨φ⟩ : Nonempty (Fin P ⊕ Fin N ↪ Fin a) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hA)
  obtain ⟨ψ⟩ : Nonempty (Fin P' ⊕ Fin N' ↪ Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hB')
  have hZ := posSemidef_pT_ptrace_of_forall hPPT φ ψ
    ((Finset.univ : Finset (Fin P)).map Function.Embedding.inl)
    ((Finset.univ : Finset (Fin P')).map Function.Embedding.inl)
  rw [map_conjB_sum_mul_sum]
  simp_rw [momentL_conjB_monCfg_mul hB hH φ ψ]
  convert hZ.dotProduct_mulVec_nonneg c using 1
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Different blocks are orthogonal: `L(conj(f) g) = 0` if `f` and `g` lie in the spans of the
monomials of configurations of `(P, N, P', N')` and `(P₂, N₂, P₂', N₂')` copies with
`P - N ≠ P₂ - N₂` or `P' - N' ≠ P₂' - N₂'`, because then every monomial of `conj(f) g` has
different numbers of entries of `u` and `ū`, or of `v` and `v̄`. -/
lemma momentL_conjB_mul_eq_zero_of_mem {P N P' N' P₂ N₂ P₂' N₂' : ℕ}
    (h : P₂ + N ≠ P + N₂ ∨ P₂' + N' ≠ P' + N₂') {f g : BPoly dA dB}
    (hf : f ∈ cfgSpan dA dB P N P' N') (hg : g ∈ cfgSpan dA dB P₂ N₂ P₂' N₂') :
    momentL X (conjB f * g) = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hg
  rw [map_conjB_sum_mul_sum]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rw [monCfg, monCfg, conjB_mon_mul_mon, momentL_mon_eq_zero, mul_zero]
  simpa only [Fintype.card_sum, Fintype.card_fin] using h

end blocks

/-! The monomial `m_s` with exponent `s` has `p_A + n_A` entries of `u` and `ū` and `p_B + n_B`
entries of `v` and `v̄`. If `p_A + n_A ≤ a` and `p_B + n_B ≤ b`, it is padded to
`‖u‖^{2e_A} ‖v‖^{2e_B} m_s` with `e_A = ⌊(a - p_A - n_A)/2⌋` and `e_B = ⌊(b - p_B - n_B)/2⌋`
(`padMon`). This lies in the block of `P = p_A + e_A`, `N = n_A + e_A`, `P' = p_B + e_B`,
`N' = n_B + e_B` (`padType`, `padMon_mem`). Since `P + N` is `a` or `a - 1` and `P' + N'` is `b`
or `b - 1`, the type is determined by `P - N` and `P' - N'`, so the blocks of two padded
monomials of different types are orthogonal (`padType_orth`). By (ii), padding does not change
`L(conj(m_s) m_t)` (`momentL_conjB_padMon_mul_padMon`). -/

section pad

variable {dA dB a b : ℕ}

/-- The number of factors `‖u‖²` by which the monomial with exponent `s` is padded. -/
def padExpA (a : ℕ) (s : BVar dA dB →₀ ℕ) : ℕ := (a - (cntU s + cntUbar s)) / 2

/-- The number of factors `‖v‖²` by which the monomial with exponent `s` is padded. -/
def padExpB (b : ℕ) (s : BVar dA dB →₀ ℕ) : ℕ := (b - (cntV s + cntVbar s)) / 2

/-- The padded monomial `‖u‖^{2e_A} ‖v‖^{2e_B} m_s`. -/
def padMon (a b : ℕ) (s : BVar dA dB →₀ ℕ) : BPoly dA dB :=
  normSqA ^ padExpA a s * normSqB ^ padExpB b s * MvPolynomial.monomial s 1

/-- The numbers of entries of `u`, `ū`, `v`, `v̄` in the monomials of the padded monomial. -/
def padType (a b : ℕ) (s : BVar dA dB →₀ ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (cntU s + padExpA a s, cntUbar s + padExpA a s, cntV s + padExpB b s,
    cntVbar s + padExpB b s)

/-- The padded monomial lies in the block of its type. -/
lemma padMon_mem (a b : ℕ) (s : BVar dA dB →₀ ℕ) :
    padMon a b s ∈ cfgSpan dA dB (padType a b s).1 (padType a b s).2.1 (padType a b s).2.2.1
      (padType a b s).2.2.2 := by
  obtain ⟨I, I', J, J', h⟩ := exists_mon_eq_monomial s
  rw [padMon, h, normSq_pow_mul_mon]
  refine Submodule.sum_mem _ fun z _ => Submodule.sum_mem _ fun w _ => Submodule.subset_span ?_
  exact mon_mem_range_monCfg _ _ _ _ (by simp [padType]) (by simp [padType])
    (by simp [padType]) (by simp [padType])

/-- Padded monomials of different types lie in orthogonal blocks. -/
lemma padType_orth {s t : BVar dA dB →₀ ℕ} (hsA : cntU s + cntUbar s ≤ a)
    (hsB : cntV s + cntVbar s ≤ b) (htA : cntU t + cntUbar t ≤ a)
    (htB : cntV t + cntVbar t ≤ b) (hne : padType a b s ≠ padType a b t) :
    (padType a b t).1 + (padType a b s).2.1 ≠ (padType a b s).1 + (padType a b t).2.1 ∨
      (padType a b t).2.2.1 + (padType a b s).2.2.2 ≠
        (padType a b s).2.2.1 + (padType a b t).2.2.2 := by
  by_contra h
  push_neg at h
  obtain ⟨h₁, h₂⟩ := h
  apply hne
  simp only [padType, padExpA, padExpB] at h₁ h₂ ⊢
  ext <;> simp only <;> omega

variable {X : Op dA dB a b}

/-- Padding does not change `L(conj(m_s) m_t)`, by (ii). -/
lemma momentL_conjB_padMon_mul_padMon (hB : IsBose X) (hH : X.IsHermitian)
    {s t : BVar dA dB →₀ ℕ} (hsA : cntU s + cntUbar s ≤ a) (hsB : cntV s + cntVbar s ≤ b)
    (htA : cntU t + cntUbar t ≤ a) (htB : cntV t + cntVbar t ≤ b) :
    momentL X (conjB (padMon a b s) * padMon a b t) =
      momentL X (conjB (MvPolynomial.monomial s 1) * MvPolynomial.monomial t 1) := by
  obtain ⟨I, I', J, J', hs⟩ := exists_mon_eq_monomial s
  obtain ⟨K, K', M, M', ht⟩ := exists_mon_eq_monomial t
  have e : conjB (padMon a b s) * padMon a b t =
      normSqA ^ (padExpA a s + padExpA a t) * normSqB ^ (padExpB b s + padExpB b t) *
        (conjB (MvPolynomial.monomial s 1) * MvPolynomial.monomial t 1) := by
    simp only [padMon, conjB_mul, conjB_pow, conjB_normSqA, conjB_normSqB]
    ring
  rw [e, hs, ht, conjB_mon_mul_mon]
  apply momentL_normSq_pow_mul_mon hB hH
  · simp only [Fintype.card_sum, Fintype.card_fin, padExpA]
    omega
  · simp only [Fintype.card_sum, Fintype.card_fin, padExpB]
    omega

/-- **Property (iii).** If all partial transposes of `X` are positive, then `L(|q|²) ≥ 0`
whenever `deg_A q ≤ a` and `deg_B q ≤ b`. The monomials of `q` are padded, which does not
change `L(|q|²)`, and grouped into orthogonal blocks, on each of which `L(|·|²)` is positive. -/
theorem momentL_conj_mul_self_nonneg (hB : IsBose X) (hH : X.IsHermitian)
    (hPPT : ∀ (SA : Finset (Fin a)) (SB : Finset (Fin b)), (pT SA SB X).PosSemidef)
    (q : BPoly dA dB) (hqA : degA q ≤ a) (hqB : degB q ≤ b) :
    0 ≤ momentL X (conjB q * q) := by
  classical
  have hbd : ∀ s ∈ q.support, cntU s + cntUbar s ≤ a ∧ cntV s + cntVbar s ≤ b :=
    fun s hs => ⟨(cnt_le_degA hs).trans hqA, (cnt_le_degB hs).trans hqB⟩
  -- Padding the monomials of `q` does not change `L(|q|²)`.
  have h1 : momentL X (conjB q * q) = momentL X
      (conjB (∑ s ∈ q.support, MvPolynomial.coeff s q • padMon a b s) *
        ∑ s ∈ q.support, MvPolynomial.coeff s q • padMon a b s) := by
    conv_lhs => rw [eq_sum_smul_monomial q]
    rw [map_conjB_sum_mul_sum, map_conjB_sum_mul_sum]
    refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
    rw [momentL_conjB_padMon_mul_padMon hB hH (hbd s hs).1 (hbd s hs).2 (hbd t ht).1
      (hbd t ht).2]
  -- The padded polynomial is the sum of its parts `F τ` in the blocks `τ`.
  set F : ℕ × ℕ × ℕ × ℕ → BPoly dA dB := fun τ =>
    ∑ s ∈ q.support with padType a b s = τ, MvPolynomial.coeff s q • padMon a b s
  have h2 : ∑ s ∈ q.support, MvPolynomial.coeff s q • padMon a b s =
      ∑ τ ∈ q.support.image (padType a b), F τ :=
    (Finset.sum_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem _ hs) _).symm
  have hmem : ∀ s ∈ q.support, F (padType a b s) ∈ cfgSpan dA dB (padType a b s).1
      (padType a b s).2.1 (padType a b s).2.2.1 (padType a b s).2.2.2 := by
    intro s _
    refine Submodule.sum_mem _ fun t ht => ?_
    rw [← (Finset.mem_filter.mp ht).2]
    exact Submodule.smul_mem _ _ (padMon_mem a b t)
  rw [h1, h2, map_conjB_sum_mul_sum_of_orth]
  · refine Finset.sum_nonneg fun τ hτ => ?_
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hτ
    refine momentL_conj_mul_self_nonneg_of_mem hB hH hPPT ?_ ?_ (hmem s hs)
    · have := (hbd s hs).1
      simp only [padType, padExpA]
      omega
    · have := (hbd s hs).2
      simp only [padType, padExpB]
      omega
  · intro τ hτ τ' hτ' hne
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hτ
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hτ'
    exact momentL_conjB_mul_eq_zero_of_mem
      (padType_orth (hbd s hs).1 (hbd s hs).2 (hbd t ht).1 (hbd t ht).2 hne)
      (hmem s hs) (hmem t ht)

end pad

/-! ### Lemma 9 for two parties -/

/-- **Lemma 9 for two parties.** The moment functional of a Bose-symmetric extension. -/
theorem moment_functional_two {dA dB a b : ℕ} {ρ : Op₁ dA dB} {X : Op dA dB a b}
    (hX : IsBoseExtension ρ X) :
    ∃ L : BPoly dA dB →ₗ[ℂ] ℂ, IsMomentFunctionalTwo X L ∧
      (L 1 = 1 ∧ ∀ M : Op₁ dA dB, L (formPolyB M) = (M * ρ).trace) ∧
      (∀ g : BPoly dA dB, degA g + 2 ≤ 2 * a → degB g ≤ 2 * b →
        L ((normSqA - 1) * g) = 0) ∧
      (∀ g : BPoly dA dB, degA g ≤ 2 * a → degB g + 2 ≤ 2 * b →
        L ((normSqB - 1) * g) = 0) ∧
      ((∀ (SA : Finset (Fin a)) (SB : Finset (Fin b)), (pT SA SB X).PosSemidef) →
        ∀ q : BPoly dA dB, degA q ≤ a → degB q ≤ b → 0 ≤ L (conjB q * q)) := by
  have hB := hX.bose
  have hH := hX.state.1.isHermitian
  refine ⟨momentL X, isMomentFunctionalTwo_momentL hB hH,
    ⟨momentL_one hB hH hX.state.2, momentL_formPolyB hX⟩, ?_, ?_,
    fun hPPT q hqA hqB => momentL_conj_mul_self_nonneg hB hH hPPT q hqA hqB⟩
  · intro g hgA hgB
    have h := momentL_normSq_mul hB hH 1 0 g (by omega) (by omega)
    rw [show (normSqA - 1) * g = normSqA ^ 1 * normSqB ^ 0 * g - g by ring, map_sub, h,
      sub_self]
  · intro g hgA hgB
    have h := momentL_normSq_mul hB hH 0 1 g (by omega) (by omega)
    rw [show (normSqB - 1) * g = normSqA ^ 0 * normSqB ^ 1 * g - g by ring, map_sub, h,
      sub_self]

end PPTBose
