import Mathlib.RingTheory.MvPolynomial.Basic
import PPTBose.MultiOperators
import PPTBose.AppendixUpperDefs
import PPTBose.UpperPoly

/-!
# The moment functional of a Bose-symmetric extension (Lemma 9 for `m` parties)

Let `X` be a density operator on `⨂_i A_i^{⊗ k_i}` supported on `⨂_i Sym^{k_i}(A_i)`, with
marginal `ρ` on one copy of each `A_i`. For `r ≤ k` let `X_r` be the reduced operator of `X`
on `r_i` copies of each `A_i`; by Bose symmetry it does not depend on which copies are
retained. The *moment functional* of `X` is the linear functional `L` on the polynomials in
the entries of `u_1, …, u_m` and their conjugates with

`L(u_I ū_J) = ⟨I| X_r |J⟩`

for families `I`, `J` of lists of `r_i ≤ k_i` basis labels of each `A_i`, and with `L = 0` on
the monomials in which, for some party `i`, the numbers of entries of `u_i` and of `ū_i`
differ. This file constructs `L` (`momentLM`) and proves Lemma 9 of the paper
(`moment_functional_multi`). The proof is that of the two-party file `PPTBose.Moment`, party by
party:

* `MomentMulti.momentLM_mon`, `MomentMulti.momentLM_mon_eq_zero`: the values of `L` on
  monomials, for lists indexed by arbitrary finite types. The value is well defined because
  `⟨I| X_r |J⟩` does not change when the lists of each party are reordered
  (`MomentMulti.mptrace_eq_of_mexpo_eq`);
* (i) `L(1) = 1` and `L(⟨u_1 ⊗ ⋯ ⊗ u_m| M |u_1 ⊗ ⋯ ⊗ u_m⟩) = Tr(Mρ)`;
* (ii) `L((∏_i ‖u_i‖^{2 n_i}) g) = L(g)` if `deg_i g + 2 n_i ≤ 2 k_i` for all `i`
  (`MomentMulti.momentLM_prod_normSq_pow_mul`), because summing a monomial value over an
  additional pair of equal row and column labels is a partial trace;
* (iii) if `X^{T_S} ⪰ 0` for every cut `S`, then `L(|q|²) ≥ 0` whenever `deg_i q ≤ k_i` for all
  `i` (`MomentMulti.momentLM_conj_mul_self_nonneg`). Every monomial of `q` is multiplied by
  powers of the `‖u_i‖²`, which does not change `L(|q|²)` by (ii), so that the monomials are
  grouped into blocks with fixed numbers `P_i`, `N_i` of entries of `u_i` and `ū_i`. Different
  blocks do not interact, and on one block `L(|q|²)` is a quadratic form of the partial
  transpose of `X_{P+N}` on the `P_i` copies of each `A_i` that carry the entries of `u_i`.

Apart from `momentLM` and `moment_functional_multi`, all declarations are in the namespace
`PPTBose.MomentMulti`.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

namespace MomentMulti

/-! ### Reduced operators and relabelling of the retained copies -/

section reindex

/-- Relabelling the retained copies along an equivalence does not change the glued
configuration. -/
lemma glue_sumCongr_trans {ι ι' ι'' κ α : Type*} (e : ι' ⊕ κ ≃ ι) (π : ι'' ≃ ι') (x : ι' → α)
    (z : κ → α) : glue ((Equiv.sumCongr π (Equiv.refl κ)).trans e) (x ∘ π) z = glue e x z := by
  funext i
  obtain ⟨s, rfl⟩ := e.surjective i
  cases s <;> simp [glue]

variable {P : Type*} [Fintype P] [DecidableEq P] {ι ι' ι'' κ α : P → Type*}
  [∀ i, Fintype (α i)] [∀ i, Fintype (ι i)]

/-- For a permutation-invariant operator, the entries of a reduced operator do not change when
the retained copies are relabelled along equivalences (and other copies are retained). -/
lemma mptrace_comp_equiv [∀ i, Fintype (ι' i)] [∀ i, Fintype (ι'' i)] {X : MOp ι α}
    (hX : IsMPermInvariant X) (f : ∀ i, ι' i ↪ ι i) (f' : ∀ i, ι'' i ↪ ι i)
    (π : ∀ i, ι'' i ≃ ι' i) (x x' : ∀ i, ι' i → α i) :
    mptrace f' X (fun i => x i ∘ π i) (fun i => x' i ∘ π i) = mptrace f X x x' := by
  have h : mptrace f' X = mptraceE
      (fun i => (Equiv.sumCongr (π i) (Equiv.refl _)).trans (complEquiv (f i))) X :=
    mptraceE_eq_of_isMPermInvariant hX _ _
  rw [h]
  simp only [mptrace, mptraceE_apply, glue_sumCongr_trans]

/-- For a Bose-symmetric Hermitian operator, an entry of a reduced operator does not change
when the row labels and the column labels are reordered independently. -/
lemma mptrace_comp_equivs [∀ i, DecidableEq (ι i)] [∀ i, Fintype (ι' i)] [∀ i, Fintype (ι'' i)]
    {X : MOp ι α} (hB : MIsBose X) (hH : X.IsHermitian) (f : ∀ i, ι' i ↪ ι i)
    (f' : ∀ i, ι'' i ↪ ι i) (π₁ π₂ : ∀ i, ι'' i ≃ ι' i) (x x' : ∀ i, ι' i → α i) :
    mptrace f' X (fun i => x i ∘ π₁ i) (fun i => x' i ∘ π₂ i) = mptrace f X x x' := by
  classical
  have e1 : (fun i => (x i ∘ ⇑((π₂ i).symm.trans (π₁ i))) ∘ ⇑(π₂ i)) = fun i => x i ∘ π₁ i := by
    funext i k
    simp
  rw [← e1]
  exact (mptrace_comp_equiv (hB.isMPermInvariant hH) f f' π₂ _ x').trans
    (mIsBose_iff.mp (hB.mptrace f) (fun i => (π₂ i).symm.trans (π₁ i)) x x')

/-- Summing the entries of a reduced operator over equal row and column labels on some of the
retained copies gives the entries of the reduced operator on the other retained copies. -/
lemma sum_mptrace_elim [∀ i, Fintype (ι' i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {X : MOp ι α} (hX : IsMPermInvariant X) (f' : ∀ i, ι' i ⊕ κ i ↪ ι i)
    (f : ∀ i, ι' i ↪ ι i) (x x' : ∀ i, ι' i → α i) :
    ∑ z : (∀ i, κ i → α i), mptrace f' X (fun i => Sum.elim (x i) (z i))
      (fun i => Sum.elim (x' i) (z i)) = mptrace f X x x' := by
  have h1 : mptraceE (fun i => Equiv.refl (ι' i ⊕ κ i)) (mptrace f' X) = mptrace f X := by
    unfold mptrace
    rw [mptraceE_mptraceE]
    exact mptraceE_eq_of_isMPermInvariant hX _ _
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

/-- A list in which the label `c` occurs `n c` times. -/
lemma exists_list_prod {d : ℕ} {M : Type*} [CommMonoid M] (n : Fin d → ℕ) (F : Fin d → M) :
    ∃ I : Fin (∑ c, n c) → Fin d, ∏ k, F (I k) = ∏ c, F c ^ n c := by
  refine ⟨fun k => (finSigmaFinEquiv.symm k).1, ?_⟩
  rw [Equiv.prod_comp finSigmaFinEquiv.symm (fun x : (c : Fin d) × Fin (n c) => F x.1),
    Fintype.prod_sigma]
  simp

/-! ### Monomials and their exponents -/

section monomials

variable {m : ℕ} {d : Fin m → ℕ}

/-- The monomial `u_I` for lists `I i` of basis labels of `A_i` indexed by finite types. -/
def umon {ι : Fin m → Type*} [∀ i, Fintype (ι i)] (I : ∀ i, ι i → Fin (d i)) : UPoly d :=
  ∏ i, ∏ c, uX i (I i c)

/-- The monomial `ū_J` for lists `J i` of basis labels of `A_i` indexed by finite types. -/
def ubarmon {ι : Fin m → Type*} [∀ i, Fintype (ι i)] (J : ∀ i, ι i → Fin (d i)) : UPoly d :=
  ∏ i, ∏ c, ubarX i (J i c)

/-- For lists indexed by `Fin (r i)`, `umon` is the monomial `uMon` of
`PPTBose.AppendixUpperDefs`. -/
lemma uMon_eq_umon {r : Fin m → ℕ} (I : ∀ i, Fin (r i) → Fin (d i)) : uMon I = umon I := rfl

/-- For lists indexed by `Fin (r i)`, `ubarmon` is the monomial `ubarMon` of
`PPTBose.AppendixUpperDefs`. -/
lemma ubarMon_eq_ubarmon {r : Fin m → ℕ} (J : ∀ i, Fin (r i) → Fin (d i)) :
    ubarMon J = ubarmon J := rfl

variable {ι κ ι₁ ι₂ κ₁ κ₂ : Fin m → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
  [∀ i, Fintype (ι₁ i)] [∀ i, Fintype (ι₂ i)] [∀ i, Fintype (κ₁ i)] [∀ i, Fintype (κ₂ i)]

/-- The exponent of the monomial `u_I ū_J`. -/
def mexpo (I : ∀ i, ι i → Fin (d i)) (J : ∀ i, κ i → Fin (d i)) : UVar d →₀ ℕ :=
  ∑ i, ∑ c, Finsupp.single (⟨i, Sum.inl (I i c)⟩ : UVar d) 1 +
    ∑ i, ∑ c, Finsupp.single (⟨i, Sum.inr (J i c)⟩ : UVar d) 1

/-- `u_I ū_J` is the monomial with exponent `mexpo I J`. -/
lemma mon_eq_monomial (I : ∀ i, ι i → Fin (d i)) (J : ∀ i, κ i → Fin (d i)) :
    umon I * ubarmon J = MvPolynomial.monomial (mexpo I J) (1 : ℂ) := by
  simp only [umon, ubarmon, uX, ubarX, mexpo, MvPolynomial.X, ← MvPolynomial.monomial_sum_one,
    MvPolynomial.monomial_mul, mul_one]

/-- Variables of different parties are different. -/
lemma uvar_ne_of_fst_ne {j i : Fin m} (a : Fin (d j) ⊕ Fin (d j)) (b : Fin (d i) ⊕ Fin (d i))
    (h : j ≠ i) : (⟨j, a⟩ : UVar d) ≠ ⟨i, b⟩ :=
  fun h' => h (congrArg Sigma.fst h')

/-- An entry of some `u_j` is not the conjugate of an entry of some `u_i`. -/
lemma uvar_inl_ne_inr {j i : Fin m} (a : Fin (d j)) (b : Fin (d i)) :
    (⟨j, Sum.inl a⟩ : UVar d) ≠ ⟨i, Sum.inr b⟩ := by
  intro h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
  exact Sum.inl_ne_inr (eq_of_heq h2)

/-- The conjugate of an entry of some `u_j` is not an entry of some `u_i`. -/
lemma uvar_inr_ne_inl {j i : Fin m} (a : Fin (d j)) (b : Fin (d i)) :
    (⟨j, Sum.inr a⟩ : UVar d) ≠ ⟨i, Sum.inl b⟩ := by
  intro h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
  exact Sum.inr_ne_inl (eq_of_heq h2)

/-- The exponent of a variable `u_{i,c}` in a sum of variables of party `i`. -/
lemma sum_single_apply {τ : Type*} [Fintype τ] (i : Fin m) (I : τ → Fin (d i) ⊕ Fin (d i))
    (c : Fin (d i) ⊕ Fin (d i)) :
    (∑ x, Finsupp.single (⟨i, I x⟩ : UVar d) 1) ⟨i, c⟩ = Fintype.card {x // I x = c} := by
  classical
  rw [Finsupp.finset_sum_apply, Fintype.card_subtype, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.single_apply]
  simp

/-- The exponent of `u_{i,c}` in `u_I ū_J` is the number of occurrences of `c` in `I i`. -/
lemma mexpo_inl (I : ∀ i, ι i → Fin (d i)) (J : ∀ i, κ i → Fin (d i)) (i : Fin m)
    (c : Fin (d i)) : mexpo I J ⟨i, Sum.inl c⟩ = Fintype.card {x // I i x = c} := by
  have h1 : (∑ j, ∑ x, Finsupp.single (⟨j, Sum.inr (J j x)⟩ : UVar d) 1) ⟨i, Sum.inl c⟩ = 0 := by
    rw [Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finsupp.finset_sum_apply]
    exact Finset.sum_eq_zero fun x _ => Finsupp.single_eq_of_ne (uvar_inl_ne_inr _ _)
  have h2 : (∑ j, ∑ x, Finsupp.single (⟨j, Sum.inl (I j x)⟩ : UVar d) 1) ⟨i, Sum.inl c⟩ =
      (∑ x, Finsupp.single (⟨i, Sum.inl (I i x)⟩ : UVar d) 1) ⟨i, Sum.inl c⟩ := by
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single i]
    · intro j _ hj
      rw [Finsupp.finset_sum_apply]
      exact Finset.sum_eq_zero fun x _ =>
        Finsupp.single_eq_of_ne (uvar_ne_of_fst_ne _ _ hj).symm
    · simp
  rw [mexpo, Finsupp.add_apply, h1, add_zero, h2, sum_single_apply]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => Sum.inl_injective.eq_iff)

/-- The exponent of `ū_{i,c}` in `u_I ū_J` is the number of occurrences of `c` in `J i`. -/
lemma mexpo_inr (I : ∀ i, ι i → Fin (d i)) (J : ∀ i, κ i → Fin (d i)) (i : Fin m)
    (c : Fin (d i)) : mexpo I J ⟨i, Sum.inr c⟩ = Fintype.card {x // J i x = c} := by
  have h1 : (∑ j, ∑ x, Finsupp.single (⟨j, Sum.inl (I j x)⟩ : UVar d) 1) ⟨i, Sum.inr c⟩ = 0 := by
    rw [Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finsupp.finset_sum_apply]
    exact Finset.sum_eq_zero fun x _ => Finsupp.single_eq_of_ne (uvar_inr_ne_inl _ _)
  have h2 : (∑ j, ∑ x, Finsupp.single (⟨j, Sum.inr (J j x)⟩ : UVar d) 1) ⟨i, Sum.inr c⟩ =
      (∑ x, Finsupp.single (⟨i, Sum.inr (J i x)⟩ : UVar d) 1) ⟨i, Sum.inr c⟩ := by
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single i]
    · intro j _ hj
      rw [Finsupp.finset_sum_apply]
      exact Finset.sum_eq_zero fun x _ =>
        Finsupp.single_eq_of_ne (uvar_ne_of_fst_ne _ _ hj).symm
    · simp
  rw [mexpo, Finsupp.add_apply, h1, zero_add, h2, sum_single_apply]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => Sum.inr_injective.eq_iff)

/-- Two pairs of families of lists with the same monomial differ by reorderings of the lists of
each party. -/
lemma exists_equivs_of_mexpo_eq {I : ∀ i, ι₁ i → Fin (d i)} {J : ∀ i, ι₂ i → Fin (d i)}
    {I₂ : ∀ i, κ₁ i → Fin (d i)} {J₂ : ∀ i, κ₂ i → Fin (d i)} (h : mexpo I J = mexpo I₂ J₂) :
    ∃ (π₁ : ∀ i, κ₁ i ≃ ι₁ i) (π₂ : ∀ i, κ₂ i ≃ ι₂ i),
      (∀ i, I₂ i = I i ∘ π₁ i) ∧ (∀ i, J₂ i = J i ∘ π₂ i) := by
  have h₁ : ∀ i, ∃ π : κ₁ i ≃ ι₁ i, I₂ i = I i ∘ π := fun i =>
    exists_equiv_comp_eq (I i) (I₂ i) fun c => by
      rw [← mexpo_inl I₂ J₂, ← mexpo_inl I J, h]
  have h₂ : ∀ i, ∃ π : κ₂ i ≃ ι₂ i, J₂ i = J i ∘ π := fun i =>
    exists_equiv_comp_eq (J i) (J₂ i) fun c => by
      rw [← mexpo_inr I₂ J₂, ← mexpo_inr I J, h]
  choose π₁ hπ₁ using h₁
  choose π₂ hπ₂ using h₂
  exact ⟨π₁, π₂, hπ₁, hπ₂⟩

/-- Reordering the lists does not change the monomial. -/
lemma mexpo_comp (e₁ : ∀ i, κ₁ i ≃ ι₁ i) (e₂ : ∀ i, κ₂ i ≃ ι₂ i) (I : ∀ i, ι₁ i → Fin (d i))
    (J : ∀ i, ι₂ i → Fin (d i)) :
    mexpo (fun i => I i ∘ e₁ i) (fun i => J i ∘ e₂ i) = mexpo I J := by
  unfold mexpo
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Fintype.sum_equiv (e₁ i) _ _ fun _ => rfl
  · exact Finset.sum_congr rfl fun i _ => Fintype.sum_equiv (e₂ i) _ _ fun _ => rfl

/-- Reordering the lists does not change `u_I`. -/
lemma umon_comp (e : ∀ i, κ i ≃ ι i) (I : ∀ i, ι i → Fin (d i)) :
    umon (fun i => I i ∘ e i) = umon I :=
  Finset.prod_congr rfl fun i _ => Fintype.prod_equiv (e i) _ _ fun _ => rfl

/-- Reordering the lists does not change `ū_J`. -/
lemma ubarmon_comp (e : ∀ i, κ i ≃ ι i) (J : ∀ i, ι i → Fin (d i)) :
    ubarmon (fun i => J i ∘ e i) = ubarmon J :=
  Finset.prod_congr rfl fun i _ => Fintype.prod_equiv (e i) _ _ fun _ => rfl

/-- The monomial of concatenated lists is the product of the monomials. -/
lemma umon_elim (I : ∀ i, ι i → Fin (d i)) (z : ∀ i, κ i → Fin (d i)) :
    umon (fun i => Sum.elim (I i) (z i)) = umon I * umon z := by
  simp only [umon, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib]

/-- The conjugate monomial of concatenated lists is the product of the conjugate monomials. -/
lemma ubarmon_elim (J : ∀ i, ι i → Fin (d i)) (z : ∀ i, κ i → Fin (d i)) :
    ubarmon (fun i => Sum.elim (J i) (z i)) = ubarmon J * ubarmon z := by
  simp only [ubarmon, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib]

/-- The number of entries of `u_i` in the monomial with exponent `s`. -/
def cntU (s : UVar d →₀ ℕ) (i : Fin m) : ℕ := ∑ c : Fin (d i), s ⟨i, Sum.inl c⟩

/-- The number of entries of `ū_i` in the monomial with exponent `s`. -/
def cntUbar (s : UVar d →₀ ℕ) (i : Fin m) : ℕ := ∑ c : Fin (d i), s ⟨i, Sum.inr c⟩

/-- Every monomial is of the form `u_I ū_J`. -/
lemma exists_mon_eq_monomial (s : UVar d →₀ ℕ) :
    ∃ (I : ∀ i, Fin (cntU s i) → Fin (d i)) (J : ∀ i, Fin (cntUbar s i) → Fin (d i)),
      MvPolynomial.monomial s (1 : ℂ) = umon I * ubarmon J := by
  have hI : ∀ i, ∃ I : Fin (cntU s i) → Fin (d i),
      ∏ x, (uX i (I x) : UPoly d) = ∏ c, uX i c ^ s ⟨i, Sum.inl c⟩ :=
    fun i => exists_list_prod (fun c => s ⟨i, Sum.inl c⟩) (uX i)
  have hJ : ∀ i, ∃ J : Fin (cntUbar s i) → Fin (d i),
      ∏ x, (ubarX i (J x) : UPoly d) = ∏ c, ubarX i c ^ s ⟨i, Sum.inr c⟩ :=
    fun i => exists_list_prod (fun c => s ⟨i, Sum.inr c⟩) (ubarX i)
  choose I hI using hI
  choose J hJ using hJ
  refine ⟨I, J, ?_⟩
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, umon, ubarmon]
  simp only [hI, hJ]
  rw [Fintype.prod_sigma]
  simp only [Fintype.prod_sum_type, map_one, one_mul, uX, ubarX]
  rw [← Finset.prod_mul_distrib]

/-- Every monomial of `g` has at most `deg_i g` entries of `u_i` and `ū_i`. -/
lemma cnt_le_partyDegree {g : UPoly d} {s : UVar d →₀ ℕ} (hs : s ∈ g.support) (i : Fin m) :
    cntU s i + cntUbar s i ≤ partyDegree i g := by
  have h := Finset.le_sup
    (f := fun s : UVar d →₀ ℕ => ∑ c : Fin (d i) ⊕ Fin (d i), s ⟨i, c⟩) hs
  simpa [partyDegree, cntU, cntUbar, Fintype.sum_sum_type] using h

/-- A polynomial is the sum of its monomials, weighted with its coefficients. -/
lemma eq_sum_smul_monomial (g : UPoly d) :
    g = ∑ s ∈ g.support, MvPolynomial.coeff s g • MvPolynomial.monomial s 1 := by
  conv_lhs => rw [g.as_sum]
  exact Finset.sum_congr rfl fun s _ => by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

end monomials

/-! ### Complex conjugation of polynomials

`conjPoly` is a ring homomorphism (`conjHom`); the rules below are the `m`-party versions of
the rules for `conjB` in `PPTBose.UpperPoly` and `PPTBose.Moment`. -/

section conj

variable {m : ℕ} {d : Fin m → ℕ}

/-- Complex conjugation `conjPoly` as a ring homomorphism. -/
def conjHom : UPoly d →+* UPoly d :=
  (MvPolynomial.rename (fun v : UVar d => (⟨v.1, v.2.swap⟩ : UVar d)) :
    UPoly d →ₐ[ℂ] UPoly d).toRingHom.comp (MvPolynomial.map (starRingEnd ℂ))

lemma conjPoly_eq_conjHom (f : UPoly d) : conjPoly f = conjHom f := rfl

lemma conjPoly_mul (f g : UPoly d) : conjPoly (f * g) = conjPoly f * conjPoly g := by
  simp only [conjPoly_eq_conjHom, map_mul]

lemma conjPoly_pow (f : UPoly d) (n : ℕ) : conjPoly (f ^ n) = conjPoly f ^ n := by
  simp only [conjPoly_eq_conjHom, map_pow]

lemma conjPoly_sum {γ : Type*} (S : Finset γ) (F : γ → UPoly d) :
    conjPoly (∑ i ∈ S, F i) = ∑ i ∈ S, conjPoly (F i) := by
  simp only [conjPoly_eq_conjHom, map_sum]

lemma conjPoly_prod {γ : Type*} (S : Finset γ) (F : γ → UPoly d) :
    conjPoly (∏ i ∈ S, F i) = ∏ i ∈ S, conjPoly (F i) := by
  simp only [conjPoly_eq_conjHom, map_prod]

lemma conjPoly_smul (c : ℂ) (f : UPoly d) : conjPoly (c • f) = star c • conjPoly f := by
  simp only [conjPoly, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
    MvPolynomial.rename_C]
  rfl

lemma conjPoly_uX (i : Fin m) (c : Fin (d i)) : conjPoly (uX i c : UPoly d) = ubarX i c := by
  simp [conjPoly, uX, ubarX]

lemma conjPoly_ubarX (i : Fin m) (c : Fin (d i)) : conjPoly (ubarX i c : UPoly d) = uX i c := by
  simp [conjPoly, uX, ubarX]

lemma conjPoly_umon {ι : Fin m → Type*} [∀ i, Fintype (ι i)] (I : ∀ i, ι i → Fin (d i)) :
    conjPoly (umon I) = ubarmon I := by
  simp only [umon, ubarmon, conjPoly_prod, conjPoly_uX]

lemma conjPoly_ubarmon {ι : Fin m → Type*} [∀ i, Fintype (ι i)] (I : ∀ i, ι i → Fin (d i)) :
    conjPoly (ubarmon I) = umon I := by
  simp only [umon, ubarmon, conjPoly_prod, conjPoly_ubarX]

lemma conjPoly_normSqPoly (i : Fin m) : conjPoly (normSqPoly i : UPoly d) = normSqPoly i := by
  simp only [normSqPoly, conjPoly_sum, conjPoly_mul, conjPoly_uX, conjPoly_ubarX, mul_comm]

/-- The conjugate of `u_I ū_J` times `u_K ū_M`, as a monomial. -/
lemma conjPoly_mon_mul_mon {ι₁ ι₂ κ₁ κ₂ : Fin m → Type*} [∀ i, Fintype (ι₁ i)]
    [∀ i, Fintype (ι₂ i)] [∀ i, Fintype (κ₁ i)] [∀ i, Fintype (κ₂ i)]
    (I : ∀ i, ι₁ i → Fin (d i)) (J : ∀ i, ι₂ i → Fin (d i)) (K : ∀ i, κ₁ i → Fin (d i))
    (M : ∀ i, κ₂ i → Fin (d i)) :
    conjPoly (umon I * ubarmon J) * (umon K * ubarmon M) =
      umon (fun i => Sum.elim (K i) (J i)) * ubarmon (fun i => Sum.elim (I i) (M i)) := by
  rw [conjPoly_mul, conjPoly_umon, conjPoly_ubarmon, umon_elim, ubarmon_elim]
  ring

/-- Expansion of `L(conj(∑ c_i F_i) ∑ c'_j F'_j)` for a linear functional `L`. -/
lemma map_conjPoly_sum_mul_sum (L : UPoly d →ₗ[ℂ] ℂ) {γ γ' : Type*} (S : Finset γ)
    (S' : Finset γ') (c : γ → ℂ) (F : γ → UPoly d) (c' : γ' → ℂ) (F' : γ' → UPoly d) :
    L (conjPoly (∑ i ∈ S, c i • F i) * ∑ j ∈ S', c' j • F' j) =
      ∑ i ∈ S, ∑ j ∈ S', star (c i) * c' j * L (conjPoly (F i) * F' j) := by
  simp only [conjPoly_sum, conjPoly_smul, Finset.sum_mul_sum, map_sum, smul_mul_smul_comm,
    map_smul, smul_eq_mul]

/-- `L(conj(∑_τ F_τ) ∑_τ F_τ) = ∑_τ L(conj(F_τ) F_τ)` for a linear functional `L` if
`L(conj(F_τ) F_{τ'}) = 0` whenever `τ ≠ τ'`. -/
lemma map_conjPoly_sum_mul_sum_of_orth (L : UPoly d →ₗ[ℂ] ℂ) {γ : Type*} (T : Finset γ)
    (F : γ → UPoly d) (h : ∀ τ ∈ T, ∀ τ' ∈ T, τ ≠ τ' → L (conjPoly (F τ) * F τ') = 0) :
    L (conjPoly (∑ τ ∈ T, F τ) * ∑ τ ∈ T, F τ) = ∑ τ ∈ T, L (conjPoly (F τ) * F τ) := by
  rw [conjPoly_sum, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [map_sum, Finset.sum_eq_single τ]
  · exact fun τ' hτ' hne => h τ hτ τ' hτ' (Ne.symm hne)
  · exact fun h' => absurd hτ h'

end conj

/-! ### The candidate values of the moment functional -/

section vals

variable {m : ℕ} {d k : Fin m → ℕ}

/-- The candidate values of the moment functional on the monomial with exponent `s`: the
entries `⟨I| X_r |J⟩` for all ways of writing the monomial as `u_I ū_J` with families of lists
`I`, `J` of the same lengths `r i`, and all choices of `r i` copies of each `A_i`. -/
def momentVals (X : MOpN d k) (s : UVar d →₀ ℕ) : Set ℂ :=
  {z | ∃ (r : Fin m → ℕ) (f : ∀ i, Fin (r i) ↪ Fin (k i)) (I J : ∀ i, Fin (r i) → Fin (d i)),
    s = mexpo I J ∧ z = mptrace f X I J}

open Classical in
/-- The value of the moment functional on the monomial with exponent `s`. -/
def momentCoeff (X : MOpN d k) (s : UVar d →₀ ℕ) : ℂ :=
  if h : (momentVals X s).Nonempty then h.some else 0

end vals

end MomentMulti

/-- The moment functional `L_X` of an operator `X` on `⨂_i A_i^{⊗ k_i}`: the linear functional
on `UPoly d` that takes the value `MomentMulti.momentCoeff X s` on the monomial with exponent
`s`. -/
def momentLM {m : ℕ} {d k : Fin m → ℕ} (X : MOpN d k) : UPoly d →ₗ[ℂ] ℂ :=
  (MvPolynomial.basisMonomials (UVar d) ℂ).constr ℂ (MomentMulti.momentCoeff X)

namespace MomentMulti

/-! ### The moment functional on monomials -/

section moment

variable {m : ℕ} {d k : Fin m → ℕ}

/-- The value of `momentLM X` on the monomial with exponent `s`. -/
lemma momentLM_monomial (X : MOpN d k) (s : UVar d →₀ ℕ) :
    momentLM X (MvPolynomial.monomial s 1) = momentCoeff X s := by
  have h := (MvPolynomial.basisMonomials (UVar d) ℂ).constr_basis ℂ (momentCoeff X) s
  rwa [MvPolynomial.coe_basisMonomials] at h

variable {X : MOpN d k}

/-- Well-definedness of the moment functional: two ways of writing a monomial as `u_I ū_J`
give the same entry of the reduced operator, whichever copies are retained. -/
lemma mptrace_eq_of_mexpo_eq (hB : MIsBose X) (hH : X.IsHermitian) {ι κ : Fin m → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] (f : ∀ i, ι i ↪ Fin (k i))
    (f' : ∀ i, κ i ↪ Fin (k i)) {I J : ∀ i, ι i → Fin (d i)} {I₂ J₂ : ∀ i, κ i → Fin (d i)}
    (h : mexpo I J = mexpo I₂ J₂) : mptrace f' X I₂ J₂ = mptrace f X I J := by
  obtain ⟨π₁, π₂, h₁, h₂⟩ := exists_equivs_of_mexpo_eq h
  rw [show I₂ = fun i => I i ∘ π₁ i from funext h₁, show J₂ = fun i => J i ∘ π₂ i from funext h₂]
  exact mptrace_comp_equivs hB hH f f' π₁ π₂ I J

/-- **The moment functional on monomials.** For families `I`, `J` of lists of basis labels
indexed by finite types `ι i`, and any choice `f` of copies of each `A_i` labelled by `ι i`,
the value of the moment functional on `u_I ū_J` is the entry `⟨I| · |J⟩` of the reduced
operator of `X` on these copies. -/
theorem momentLM_mon (hB : MIsBose X) (hH : X.IsHermitian) {ι : Fin m → Type*}
    [∀ i, Fintype (ι i)] (f : ∀ i, ι i ↪ Fin (k i)) (I J : ∀ i, ι i → Fin (d i)) :
    momentLM X (umon I * ubarmon J) = mptrace f X I J := by
  rw [mon_eq_monomial, momentLM_monomial]
  let e : ∀ i, ι i ≃ Fin (Fintype.card (ι i)) := fun i => Fintype.equivFin (ι i)
  have hne : (momentVals X (mexpo I J)).Nonempty :=
    ⟨_, fun i => Fintype.card (ι i), fun i => (e i).symm.toEmbedding.trans (f i),
      fun i => I i ∘ (e i).symm, fun i => J i ∘ (e i).symm,
      (mexpo_comp (fun i => (e i).symm) (fun i => (e i).symm) I J).symm, rfl⟩
  rw [momentCoeff, dif_pos hne]
  obtain ⟨r, f₂, I₂, J₂, hs, hz⟩ := hne.some_mem
  rw [hz]
  exact mptrace_eq_of_mexpo_eq hB hH f f₂ hs

/-- The moment functional vanishes on `u_I ū_J` if for some party the lists `I i` and `J i`
have different lengths. -/
theorem momentLM_mon_eq_zero (X : MOpN d k) {ι κ : Fin m → Type*} [∀ i, Fintype (ι i)]
    [∀ i, Fintype (κ i)] (I : ∀ i, ι i → Fin (d i)) (J : ∀ i, κ i → Fin (d i))
    (h : ∃ i, Fintype.card (ι i) ≠ Fintype.card (κ i)) :
    momentLM X (umon I * ubarmon J) = 0 := by
  rw [mon_eq_monomial, momentLM_monomial, momentCoeff, dif_neg]
  rintro ⟨z, r, f, I₂, J₂, hs, -⟩
  obtain ⟨π₁, π₂, -⟩ := exists_equivs_of_mexpo_eq hs
  obtain ⟨i, hi⟩ := h
  exact hi ((Fintype.card_congr (π₁ i)).symm.trans (Fintype.card_congr (π₂ i)))

/-- The functional `momentLM X` has the values required of the moment functional. -/
theorem isMomentFunctional_momentLM (hB : MIsBose X) (hH : X.IsHermitian) :
    IsMomentFunctional X (momentLM X) := by
  refine ⟨fun r hr I J => momentLM_mon hB hH _ I J, ?_⟩
  intro r r' I J h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact momentLM_mon_eq_zero X I J ⟨i, by simpa using hi⟩

end moment

/-! ### Property (i): normalisation and the marginal -/

section normalisation

variable {m : ℕ} {d k : Fin m → ℕ} {X : MOpN d k}

/-- **Property (i), first part.** `L(1) = 1` for a Hermitian Bose-symmetric operator of unit
trace: `1` is the monomial of empty lists, and the reduced operator on no copies is the
`1 × 1` matrix `Tr X`. -/
theorem momentLM_one (hB : MIsBose X) (hH : X.IsHermitian) (htr : X.trace = 1) :
    momentLM X 1 = 1 := by
  have h1 : (1 : UPoly d) = umon (fun i => (Fin.elim0 : Fin 0 → Fin (d i))) *
      ubarmon (fun i => (Fin.elim0 : Fin 0 → Fin (d i))) := by
    simp [umon, ubarmon]
  let f : ∀ i, Fin 0 ↪ Fin (k i) := fun _ => Function.Embedding.ofIsEmpty
  rw [h1, momentLM_mon hB hH f, ← htr, ← trace_mptrace f X, Matrix.trace,
    Fintype.sum_subsingleton _ (fun i => (Fin.elim0 : Fin 0 → Fin (d i)))]
  rfl

/-- **Property (i), second part.** `L(⟨u_1 ⊗ ⋯ ⊗ u_m| M |u_1 ⊗ ⋯ ⊗ u_m⟩) = Tr(Mρ)` for a
Bose-symmetric extension `X` of `ρ`: the value of `L` on `∏_i ū_{i,p_i} u_{i,q_i}` is the entry
`⟨q| ρ |p⟩` of the marginal of `X` on one copy of each `A_i`. -/
theorem momentLM_formPoly {ρ : MOp₁ d} (hX : IsMBoseExtension ρ X) (M : MOp₁ d) :
    momentLM X (formPoly M) = (M * ρ).trace := by
  have hH := hX.state.1.isHermitian
  have key : ∀ p q : ∀ i, Fin (d i),
      momentLM X (∏ i, (ubarX i (p i) * uX i (q i))) = ρ q p := by
    intro p q
    have h1 : (∏ i, (ubarX i (p i) * uX i (q i)) : UPoly d) =
        umon (fun i (_ : Unit) => q i) * ubarmon (fun i (_ : Unit) => p i) := by
      simp only [umon, ubarmon, Finset.univ_unique, Finset.prod_singleton,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => mul_comm _ _
    rw [h1, momentLM_mon hX.bose hH (fun i => pointEmb (⟨0, hX.pos i⟩ : Fin (k i)))]
    exact congrFun (congrFun hX.marginal_eq q) p
  simp only [formPoly, map_sum, MvPolynomial.C_mul', map_smul, smul_eq_mul, key]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

end normalisation

/-! ### Property (ii): multiplication by powers of `‖u_i‖²` -/

section normSq

variable {m : ℕ} {d k : Fin m → ℕ}

/-- `‖u_i‖^{2n} = ∑_z ∏_c u_{i,z_c} ū_{i,z_c}`, summed over all lists `z` of `n` basis labels
of `A_i`. -/
lemma normSqPoly_pow (i : Fin m) (n : ℕ) :
    (normSqPoly i : UPoly d) ^ n = ∑ z : Fin n → Fin (d i), ∏ c, (uX i (z c) * ubarX i (z c)) := by
  rw [normSqPoly, Fintype.sum_pow]

/-- `∏_i ‖u_i‖^{2 n_i} = ∑_z u_z ū_z`, summed over all families `z` of lists of `n_i` basis
labels of each `A_i`. -/
lemma prod_normSqPoly_pow (n : Fin m → ℕ) :
    (∏ i, (normSqPoly i : UPoly d) ^ n i) =
      ∑ z : (∀ i, Fin (n i) → Fin (d i)), umon z * ubarmon z := by
  simp_rw [normSqPoly_pow]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [umon, ubarmon, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_mul_distrib

/-- `(∏_i ‖u_i‖^{2 n_i}) u_I ū_J` is the sum, over all families `z` of lists of `n_i` labels of
each `A_i`, of the monomials of the lists `I i`, `J i` extended by `z i`. -/
lemma prod_normSqPoly_pow_mul_mon {ι κ : Fin m → Type*} [∀ i, Fintype (ι i)]
    [∀ i, Fintype (κ i)] (n : Fin m → ℕ) (I : ∀ i, ι i → Fin (d i))
    (J : ∀ i, κ i → Fin (d i)) :
    (∏ i, (normSqPoly i : UPoly d) ^ n i) * (umon I * ubarmon J) =
      ∑ z : (∀ i, Fin (n i) → Fin (d i)),
        umon (fun i => Sum.elim (I i) (z i)) * ubarmon (fun i => Sum.elim (J i) (z i)) := by
  rw [prod_normSqPoly_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [umon_elim, ubarmon_elim]
  ring

variable {X : MOpN d k}

/-- Multiplying the monomial `u_I ū_J` by `∏_i ‖u_i‖^{2 n_i}` does not change the value of the
moment functional if `|I i| + |J i| + 2 n_i ≤ 2 k_i` for all `i`. If `I i` and `J i` have the
same length for every `i`, the product is the sum over all families `z` of the monomials of
the lists extended by `z` (`prod_normSqPoly_pow_mul_mon`); their values are entries of the
reduced operator on `|I i| + n_i` copies of each `A_i`, and the sum over `z` is a partial trace
(`sum_mptrace_elim`). Otherwise both sides vanish. -/
theorem momentLM_normSq_pow_mul_mon (hB : MIsBose X) (hH : X.IsHermitian)
    {ι κ : Fin m → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    (I : ∀ i, ι i → Fin (d i)) (J : ∀ i, κ i → Fin (d i)) (n : Fin m → ℕ)
    (hn : ∀ i, Fintype.card (ι i) + Fintype.card (κ i) + 2 * n i ≤ 2 * k i) :
    momentLM X ((∏ i, normSqPoly i ^ n i) * (umon I * ubarmon J)) =
      momentLM X (umon I * ubarmon J) := by
  classical
  rw [prod_normSqPoly_pow_mul_mon, map_sum]
  by_cases h : ∀ i, Fintype.card (ι i) = Fintype.card (κ i)
  · let π : ∀ i, ι i ≃ κ i := fun i => Fintype.equivOfCardEq (h i)
    have hf' : ∀ i, Nonempty (ι i ⊕ Fin (n i) ↪ Fin (k i)) := fun i =>
      Function.Embedding.nonempty_of_card_le (by
        have := hn i
        have := h i
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega)
    have hf : ∀ i, Nonempty (ι i ↪ Fin (k i)) := fun i =>
      Function.Embedding.nonempty_of_card_le (by
        have := hn i
        have := h i
        simp only [Fintype.card_fin]
        omega)
    let f' : ∀ i, ι i ⊕ Fin (n i) ↪ Fin (k i) := fun i => (hf' i).some
    let f : ∀ i, ι i ↪ Fin (k i) := fun i => (hf i).some
    have eJ : ∀ z : (∀ i, Fin (n i) → Fin (d i)),
        ubarmon (fun i => Sum.elim (J i) (z i)) =
          ubarmon (fun i => Sum.elim (J i ∘ π i) (z i)) := by
      intro z
      rw [ubarmon_elim, ubarmon_elim, ubarmon_comp]
    simp_rw [eJ, momentLM_mon hB hH f']
    rw [sum_mptrace_elim (hB.isMPermInvariant hH) f' f, ← ubarmon_comp π J,
      momentLM_mon hB hH f]
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    rw [momentLM_mon_eq_zero X I J ⟨i, hi⟩]
    refine Finset.sum_eq_zero fun z _ => momentLM_mon_eq_zero X _ _ ⟨i, ?_⟩
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega

/-- **Property (ii), iterated form.** `L((∏_i ‖u_i‖^{2 n_i}) g) = L(g)` if
`deg_i g + 2 n_i ≤ 2 k_i` for all `i`. -/
theorem momentLM_prod_normSq_pow_mul (hB : MIsBose X) (hH : X.IsHermitian) (n : Fin m → ℕ)
    (g : UPoly d) (hg : ∀ i, partyDegree i g + 2 * n i ≤ 2 * k i) :
    momentLM X ((∏ i, normSqPoly i ^ n i) * g) = momentLM X g := by
  rw [eq_sum_smul_monomial g, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨I, J, h⟩ := exists_mon_eq_monomial s
  rw [mul_smul_comm, map_smul, map_smul, h,
    momentLM_normSq_pow_mul_mon hB hH I J n fun i => by
      have := cnt_le_partyDegree hs i
      have := hg i
      simp only [Fintype.card_fin]
      omega]

/-- **Property (ii).** `L((‖u_i‖² - 1) g) = 0` if `deg_i g + 2 ≤ 2 k_i` and
`deg_j g ≤ 2 k_j` for all `j ≠ i`. -/
theorem momentLM_normSqPoly_sub_one_mul (hB : MIsBose X) (hH : X.IsHermitian) (i : Fin m)
    (g : UPoly d) (hgi : partyDegree i g + 2 ≤ 2 * k i)
    (hgj : ∀ j, j ≠ i → partyDegree j g ≤ 2 * k j) :
    momentLM X ((normSqPoly i - 1) * g) = 0 := by
  have h := momentLM_prod_normSq_pow_mul hB hH (fun j => if j = i then 1 else 0) g fun j => by
    by_cases hj : j = i
    · subst hj
      simpa using hgi
    · simpa [hj] using hgj j hj
  have e : (∏ j, (normSqPoly j : UPoly d) ^ (if j = i then 1 else 0)) = normSqPoly i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [e] at h
  rw [sub_mul, one_mul, map_sub, h, sub_self]

end normSq

/-! ### Property (iii): positivity

A configuration `x` of `P i + N i` copies of each `A_i` (an element of `MCfg d P N`) defines the
monomial `monCfg x`, in which the labels of the first `P i` copies of `A_i` are entries of `u_i`
and those of the last `N i` copies are entries of `ū_i`. For two such configurations,
`L(conj(monCfg x) monCfg y)` is the entry `(x, y)` of the partial transpose, on the first `P i`
copies of each `A_i`, of the reduced operator of `X` on `P i + N i` copies of each `A_i`
(`momentLM_conjPoly_monCfg_mul`). Hence `L(|f|²) ≥ 0` for every `f` in the span of these
monomials if all partial transposes of `X` are positive
(`momentLM_conj_mul_self_nonneg_of_mem`), and `L(conj(f) g) = 0` if `f` and `g` lie in the spans
for `(P, N)` and `(P₂, N₂)` with `P i - N i ≠ P₂ i - N₂ i` for some `i`
(`momentLM_conjPoly_mul_eq_zero_of_mem`). -/

/-- Configurations of `P i + N i` copies of each `A_i`. -/
abbrev MCfg {m : ℕ} (d P N : Fin m → ℕ) := ∀ i, Fin (P i) ⊕ Fin (N i) → Fin (d i)

section blocks

variable {m : ℕ} {d k : Fin m → ℕ}

/-- The monomial `u_I ū_J` of a configuration `x`: `I i` are the labels of the first `P i`
copies of `A_i`, and `J i` the labels of the last `N i` copies. -/
def monCfg {P N : Fin m → ℕ} (x : MCfg d P N) : UPoly d :=
  umon (fun i => x i ∘ Sum.inl) * ubarmon (fun i => x i ∘ Sum.inr)

/-- The span of the monomials of the configurations of `P i + N i` copies of each `A_i`: the
polynomials all of whose monomials have `P i` entries of `u_i` and `N i` entries of `ū_i`. -/
abbrev cfgSpan (d P N : Fin m → ℕ) : Submodule ℂ (UPoly d) :=
  Submodule.span ℂ (Set.range (monCfg : MCfg d P N → UPoly d))

/-- Exchanging two configurations on the first summand of a sum of two sets of copies. -/
lemma swapOn_map_inl {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (x y : ι ⊕ κ → α) :
    swapOn ((Finset.univ : Finset ι).map Function.Embedding.inl) x y =
      Sum.elim (y ∘ Sum.inl) (x ∘ Sum.inr) := by
  funext i
  cases i <;> simp [swapOn]

/-- A monomial `u_I ū_J` with lists of lengths `P i` and `N i` is the monomial of a
configuration. -/
lemma mon_mem_range_monCfg {ι κ : Fin m → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    {P N : Fin m → ℕ} (I : ∀ i, ι i → Fin (d i)) (J : ∀ i, κ i → Fin (d i))
    (hP : ∀ i, Fintype.card (ι i) = P i) (hN : ∀ i, Fintype.card (κ i) = N i) :
    umon I * ubarmon J ∈ Set.range (monCfg : MCfg d P N → UPoly d) := by
  refine ⟨fun i => Sum.elim (I i ∘ (Fintype.equivFinOfCardEq (hP i)).symm)
    (J i ∘ (Fintype.equivFinOfCardEq (hN i)).symm), ?_⟩
  simp only [monCfg, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [umon_comp (fun i => (Fintype.equivFinOfCardEq (hP i)).symm) I,
    ubarmon_comp (fun i => (Fintype.equivFinOfCardEq (hN i)).symm) J]

variable {X : MOpN d k}

/-- If all partial transposes of `X` are positive, then so are all partial transposes of its
reduced operators. -/
lemma posSemidef_mpT_mptrace_of_forall
    (hPPT : ∀ S : ∀ i, Finset (Fin (k i)), (mpT S X).PosSemidef) {ι : Fin m → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (φ : ∀ i, ι i ↪ Fin (k i))
    (S : ∀ i, Finset (ι i)) : (mpT S (mptrace φ X)).PosSemidef := by
  rw [← mptrace_mpT φ (fun i => (S i).map (φ i)) S fun i _ => Finset.mem_map' (φ i)]
  exact mptrace_posSemidef φ (hPPT _)

/-- `L(conj(monCfg x) monCfg y)` is the entry `(x, y)` of the partial transpose, on the first
`P i` copies of each `A_i`, of the reduced operator of `X` on `P i + N i` copies of each
`A_i`. -/
lemma momentLM_conjPoly_monCfg_mul (hB : MIsBose X) (hH : X.IsHermitian) {P N : Fin m → ℕ}
    (φ : ∀ i, Fin (P i) ⊕ Fin (N i) ↪ Fin (k i)) (x y : MCfg d P N) :
    momentLM X (conjPoly (monCfg x) * monCfg y) =
      mpT (fun i => (Finset.univ : Finset (Fin (P i))).map Function.Embedding.inl)
        (mptrace φ X) x y := by
  rw [monCfg, monCfg, conjPoly_mon_mul_mon, momentLM_mon hB hH φ, mpT_apply]
  simp only [swapOn_map_inl]

/-- Positivity on one block: if all partial transposes of `X` are positive and
`P i + N i ≤ k i` for all `i`, then `L(|f|²) ≥ 0` for every `f` in the span of the monomials of
the configurations of `P i + N i` copies of each `A_i`. -/
lemma momentLM_conj_mul_self_nonneg_of_mem (hB : MIsBose X) (hH : X.IsHermitian)
    (hPPT : ∀ S : ∀ i, Finset (Fin (k i)), (mpT S X).PosSemidef) {P N : Fin m → ℕ}
    (hk : ∀ i, P i + N i ≤ k i) {f : UPoly d} (hf : f ∈ cfgSpan d P N) :
    0 ≤ momentLM X (conjPoly f * f) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  have hφ : ∀ i, Nonempty (Fin (P i) ⊕ Fin (N i) ↪ Fin (k i)) := fun i =>
    Function.Embedding.nonempty_of_card_le (by simpa using hk i)
  let φ : ∀ i, Fin (P i) ⊕ Fin (N i) ↪ Fin (k i) := fun i => (hφ i).some
  have hZ := posSemidef_mpT_mptrace_of_forall hPPT φ
    (fun i => (Finset.univ : Finset (Fin (P i))).map Function.Embedding.inl)
  rw [map_conjPoly_sum_mul_sum]
  simp_rw [momentLM_conjPoly_monCfg_mul hB hH φ]
  convert hZ.dotProduct_mulVec_nonneg c using 1
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Different blocks are orthogonal: `L(conj(f) g) = 0` if `f` and `g` lie in the spans of the
monomials of configurations of `(P, N)` and `(P₂, N₂)` copies with `P i - N i ≠ P₂ i - N₂ i`
for some `i`, because then every monomial of `conj(f) g` has different numbers of entries of
`u_i` and `ū_i`. -/
lemma momentLM_conjPoly_mul_eq_zero_of_mem {P N P₂ N₂ : Fin m → ℕ}
    (h : ∃ i, P₂ i + N i ≠ P i + N₂ i) {f g : UPoly d} (hf : f ∈ cfgSpan d P N)
    (hg : g ∈ cfgSpan d P₂ N₂) : momentLM X (conjPoly f * g) = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hg
  rw [map_conjPoly_sum_mul_sum]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rw [monCfg, monCfg, conjPoly_mon_mul_mon, momentLM_mon_eq_zero, mul_zero]
  simpa only [Fintype.card_sum, Fintype.card_fin] using h

end blocks

/-! The monomial `m_s` with exponent `s` has `a_i + b_i` entries of `u_i` and `ū_i`. If
`a_i + b_i ≤ k_i` for all `i`, it is padded to `(∏_i ‖u_i‖^{2 e_i}) m_s` with
`e_i = ⌊(k_i - a_i - b_i)/2⌋` (`padMon`). This lies in the block of `P i = a_i + e_i`,
`N i = b_i + e_i` (`padType`, `padMon_mem`). Since `P i + N i` is `k_i` or `k_i - 1`, the type
is determined by the differences `P i - N i`, so the blocks of two padded monomials of
different types are orthogonal (`padType_orth`). By (ii), padding does not change
`L(conj(m_s) m_t)` (`momentLM_conjPoly_padMon_mul_padMon`). -/

section pad

variable {m : ℕ} {d : Fin m → ℕ}

/-- The number of factors `‖u_i‖²` by which the monomial with exponent `s` is padded. -/
def padExp (k : Fin m → ℕ) (s : UVar d →₀ ℕ) (i : Fin m) : ℕ :=
  (k i - (cntU s i + cntUbar s i)) / 2

/-- The padded monomial `(∏_i ‖u_i‖^{2 e_i}) m_s`. -/
def padMon (k : Fin m → ℕ) (s : UVar d →₀ ℕ) : UPoly d :=
  (∏ i, normSqPoly i ^ padExp k s i) * MvPolynomial.monomial s 1

/-- The numbers of entries of `u_i` and of `ū_i` in the monomials of the padded monomial. -/
def padType (k : Fin m → ℕ) (s : UVar d →₀ ℕ) : (Fin m → ℕ) × (Fin m → ℕ) :=
  (fun i => cntU s i + padExp k s i, fun i => cntUbar s i + padExp k s i)

/-- The padded monomial lies in the block of its type. -/
lemma padMon_mem (k : Fin m → ℕ) (s : UVar d →₀ ℕ) :
    padMon k s ∈ cfgSpan d (padType k s).1 (padType k s).2 := by
  obtain ⟨I, J, h⟩ := exists_mon_eq_monomial s
  rw [padMon, h, prod_normSqPoly_pow_mul_mon]
  refine Submodule.sum_mem _ fun z _ => Submodule.subset_span ?_
  exact mon_mem_range_monCfg _ _ (fun i => by simp [padType]) (fun i => by simp [padType])

/-- Padded monomials of different types lie in orthogonal blocks. -/
lemma padType_orth {k : Fin m → ℕ} {s t : UVar d →₀ ℕ} (hs : ∀ i, cntU s i + cntUbar s i ≤ k i)
    (ht : ∀ i, cntU t i + cntUbar t i ≤ k i) (hne : padType k s ≠ padType k t) :
    ∃ i, (padType k t).1 i + (padType k s).2 i ≠ (padType k s).1 i + (padType k t).2 i := by
  by_contra h
  push_neg at h
  have key : ∀ i, (padType k s).1 i = (padType k t).1 i ∧
      (padType k s).2 i = (padType k t).2 i := by
    intro i
    have h1 := h i
    have h2 := hs i
    have h3 := ht i
    simp only [padType, padExp] at h1 ⊢
    omega
  exact hne (Prod.ext (funext fun i => (key i).1) (funext fun i => (key i).2))

variable {k : Fin m → ℕ} {X : MOpN d k}

/-- Padding does not change `L(conj(m_s) m_t)`, by (ii). -/
lemma momentLM_conjPoly_padMon_mul_padMon (hB : MIsBose X) (hH : X.IsHermitian)
    {s t : UVar d →₀ ℕ} (hs : ∀ i, cntU s i + cntUbar s i ≤ k i)
    (ht : ∀ i, cntU t i + cntUbar t i ≤ k i) :
    momentLM X (conjPoly (padMon k s) * padMon k t) =
      momentLM X (conjPoly (MvPolynomial.monomial s 1) * MvPolynomial.monomial t 1) := by
  obtain ⟨I, J, hsI⟩ := exists_mon_eq_monomial s
  obtain ⟨K, M, htK⟩ := exists_mon_eq_monomial t
  have e : conjPoly (padMon k s) * padMon k t =
      (∏ i, normSqPoly i ^ (padExp k s i + padExp k t i)) *
        (conjPoly (MvPolynomial.monomial s 1) * MvPolynomial.monomial t 1) := by
    simp only [padMon, conjPoly_mul, conjPoly_prod, conjPoly_pow, conjPoly_normSqPoly, pow_add,
      Finset.prod_mul_distrib]
    ring
  rw [e, hsI, htK, conjPoly_mon_mul_mon]
  refine momentLM_normSq_pow_mul_mon hB hH _ _ _ fun i => ?_
  have := hs i
  have := ht i
  simp only [Fintype.card_sum, Fintype.card_fin, padExp]
  omega

/-- **Property (iii).** If all partial transposes of `X` are positive, then `L(|q|²) ≥ 0`
whenever `deg_i q ≤ k_i` for all `i`. The monomials of `q` are padded, which does not change
`L(|q|²)`, and grouped into orthogonal blocks, on each of which `L(|·|²)` is positive. -/
theorem momentLM_conj_mul_self_nonneg (hB : MIsBose X) (hH : X.IsHermitian)
    (hPPT : ∀ S : ∀ i, Finset (Fin (k i)), (mpT S X).PosSemidef) (q : UPoly d)
    (hq : ∀ i, partyDegree i q ≤ k i) : 0 ≤ momentLM X (conjPoly q * q) := by
  classical
  have hbd : ∀ s ∈ q.support, ∀ i, cntU s i + cntUbar s i ≤ k i :=
    fun s hs i => (cnt_le_partyDegree hs i).trans (hq i)
  -- Padding the monomials of `q` does not change `L(|q|²)`.
  have h1 : momentLM X (conjPoly q * q) = momentLM X
      (conjPoly (∑ s ∈ q.support, MvPolynomial.coeff s q • padMon k s) *
        ∑ s ∈ q.support, MvPolynomial.coeff s q • padMon k s) := by
    conv_lhs => rw [eq_sum_smul_monomial q]
    rw [map_conjPoly_sum_mul_sum, map_conjPoly_sum_mul_sum]
    refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
    rw [momentLM_conjPoly_padMon_mul_padMon hB hH (hbd s hs) (hbd t ht)]
  -- The padded polynomial is the sum of its parts `F τ` in the blocks `τ`.
  set F : (Fin m → ℕ) × (Fin m → ℕ) → UPoly d := fun τ =>
    ∑ s ∈ q.support with padType k s = τ, MvPolynomial.coeff s q • padMon k s
  have h2 : ∑ s ∈ q.support, MvPolynomial.coeff s q • padMon k s =
      ∑ τ ∈ q.support.image (padType k), F τ :=
    (Finset.sum_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem _ hs) _).symm
  have hmem : ∀ s ∈ q.support,
      F (padType k s) ∈ cfgSpan d (padType k s).1 (padType k s).2 := by
    intro s _
    refine Submodule.sum_mem _ fun t ht => ?_
    rw [← (Finset.mem_filter.mp ht).2]
    exact Submodule.smul_mem _ _ (padMon_mem k t)
  rw [h1, h2, map_conjPoly_sum_mul_sum_of_orth]
  · refine Finset.sum_nonneg fun τ hτ => ?_
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hτ
    refine momentLM_conj_mul_self_nonneg_of_mem hB hH hPPT (fun i => ?_) (hmem s hs)
    have := hbd s hs i
    simp only [padType, padExp]
    omega
  · intro τ hτ τ' hτ' hne
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hτ
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hτ'
    exact momentLM_conjPoly_mul_eq_zero_of_mem (padType_orth (hbd s hs) (hbd t ht) hne)
      (hmem s hs) (hmem t ht)

end pad

end MomentMulti

/-! ### Lemma 9 for `m` parties -/

/-- **Lemma 9 for `m` parties.** The moment functional of a Bose-symmetric extension. -/
theorem moment_functional_multi {m : ℕ} {d k : Fin m → ℕ} {ρ : MOp₁ d} {X : MOpN d k}
    (hX : IsMBoseExtension ρ X) :
    ∃ L : UPoly d →ₗ[ℂ] ℂ, IsMomentFunctional X L ∧
      (L 1 = 1 ∧ ∀ M : MOp₁ d, L (formPoly M) = (M * ρ).trace) ∧
      (∀ (i : Fin m) (g : UPoly d), partyDegree i g + 2 ≤ 2 * k i →
        (∀ j, j ≠ i → partyDegree j g ≤ 2 * k j) → L ((normSqPoly i - 1) * g) = 0) ∧
      ((∀ S : ∀ i, Finset (Fin (k i)), (mpT S X).PosSemidef) →
        ∀ q : UPoly d, (∀ i, partyDegree i q ≤ k i) → 0 ≤ L (conjPoly q * q)) := by
  have hB := hX.bose
  have hH := hX.state.1.isHermitian
  exact ⟨momentLM X, MomentMulti.isMomentFunctional_momentLM hB hH,
    ⟨MomentMulti.momentLM_one hB hH hX.state.2, MomentMulti.momentLM_formPoly hX⟩,
    fun i g hgi hgj => MomentMulti.momentLM_normSqPoly_sub_one_mul hB hH i g hgi hgj,
    fun hPPT q hq => MomentMulti.momentLM_conj_mul_self_nonneg hB hH hPPT q hq⟩

end PPTBose
