import PPTBose.MultiOperators
import PPTBose.Config

/-!
# Proposition 4 for `m` parties: reduction from a single balanced cut

`MDbal_subset_MDall_half` is Eq. (reduction) for `m` parties: if at most one party has a
single copy, then `D^bal_k ⊆ D^all_{k'}` with `k'_i = max(1, ⌊k_i/2⌋)`. The proof of
Eq. (multipartite-ppt) in Appendix `app:separate` uses this inclusion to pass from the balanced
cut to all cuts.

The proof is that of Proposition 4, applied party by party. Let `X` be a Bose-symmetric
extension of `ρ` with `X^{T_S} ⪰ 0` for a balanced cut `S`, and let `Y` be the reduced operator
of `X` on `k'_i` copies of each party `i`; it is a Bose-symmetric extension of `ρ`
(`IsMBoseExtension.mptrace`). Given a cut `R` of `Y`, choose the retained copies of each party
`i` so that a retained copy lies in `S i` exactly when the corresponding copy of `Y` lies in
`R i`. Then `Y^{T_R}` is a partial trace of `X^{T_S}` (`mptrace_mpT`), and by Bose symmetry it
does not matter which copies were retained (`mptrace_eq_of_isMPermInvariant`). Such a choice is
possible in every party with `k_i ≥ 2`, since `S i` and its complement both have at least
`k'_i` elements. A party with `k_i = 1` has `S i = ∅`, so there the choice requires `R i = ∅`.
If instead `R i` is the single copy of that party, replace `R` by its complement in every
party; this does not affect the positivity of `Y^{T_R}` (`mpT_compl_posSemidef_iff`), and the
parties with `k_i ≥ 2` allow either cut. Since at most one party has a single copy, the choice
is possible in every party for `R` or for its complement.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

namespace MultiReduction

section core

variable {P : Type*} [Fintype P] [DecidableEq P] {ι ι' α : P → Type*}
  [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Fintype (ι' i)]
  [∀ i, DecidableEq (ι' i)] [∀ i, Fintype (α i)]

/-- The core of Proposition 4 for several parties. Let `X` be permutation invariant with
`X^{T_S} ⪰ 0`, and let `R` be a cut of the retained copies such that in every party `i`, `R i`
has at most as many elements as `S i` and its complement at most as many as the complement of
`S i`. Then the reduced operator `Y` of `X` on any choice of retained copies satisfies
`Y^{T_R} ⪰ 0`. -/
theorem mpT_mptrace_posSemidef {X : MOp ι α} (hX : IsMPermInvariant X)
    (S : ∀ i, Finset (ι i)) (hS : (mpT S X).PosSemidef) (f₀ : ∀ i, ι' i ↪ ι i)
    (R : ∀ i, Finset (ι' i))
    (hR : ∀ i, (R i).card ≤ (S i).card ∧ (R i)ᶜ.card ≤ (S i)ᶜ.card) :
    (mpT R (mptrace f₀ X)).PosSemidef := by
  -- retain the copies of `R i` inside `S i` and the other copies outside `S i`
  choose f hf using fun i => exists_embedding_mem_iff (R i) (S i) (hR i).1 (hR i).2
  rw [mptrace_eq_of_isMPermInvariant hX f₀ f, ← mptrace_mpT f S R hf X]
  exact mptrace_posSemidef f hS

/-- The same conclusion when the complement of `R` satisfies the counting condition: then
`Y^{T_{R^c}} ⪰ 0`, and `Y^{T_{R^c}}` is the transpose of `Y^{T_R}`. -/
theorem mpT_mptrace_posSemidef_of_compl {X : MOp ι α} (hX : IsMPermInvariant X)
    (S : ∀ i, Finset (ι i)) (hS : (mpT S X).PosSemidef) (f₀ : ∀ i, ι' i ↪ ι i)
    (R : ∀ i, Finset (ι' i))
    (hR : ∀ i, (R i)ᶜ.card ≤ (S i).card ∧ (R i).card ≤ (S i)ᶜ.card) :
    (mpT R (mptrace f₀ X)).PosSemidef := by
  rw [← mpT_compl_posSemidef_iff]
  exact mpT_mptrace_posSemidef hX S hS f₀ _ fun i => by rw [compl_compl]; exact hR i

end core

/-! ### Counting copies in one party -/

/-- Let a party have `n ≥ 1` copies, `⌊n/2⌋` of them in `S`, and let `R` be a set of copies
among `max(1, ⌊n/2⌋)` retained ones. Then `R` has at most as many elements as `S`, and its
complement at most as many as the complement of `S`, unless `n = 1` and `R` is nonempty. -/
lemma card_fit {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) (hS : S.card = n / 2)
    (R : Finset (Fin (max 1 (n / 2)))) (hR : n = 1 → R.card = 0) :
    R.card ≤ S.card ∧ Rᶜ.card ≤ Sᶜ.card := by
  have h : R.card ≤ max 1 (n / 2) := by simpa using R.card_le_univ
  simp only [Finset.card_compl, Fintype.card_fin, hS]
  omega

/-- In the same situation, the complement of `R` has at most as many elements as `S`, and `R`
at most as many as the complement of `S`, unless `n = 1` and `R` is empty. -/
lemma card_fit_compl {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) (hS : S.card = n / 2)
    (R : Finset (Fin (max 1 (n / 2)))) (hR : n = 1 → R.card ≠ 0) :
    Rᶜ.card ≤ S.card ∧ R.card ≤ Sᶜ.card := by
  have h : R.card ≤ max 1 (n / 2) := by simpa using R.card_le_univ
  simp only [Finset.card_compl, Fintype.card_fin, hS]
  omega

end MultiReduction

/-- **Proposition 4 for `m` parties**, Eq. (reduction) applied party by party: if at most one
party has a single copy, then `D^bal_k ⊆ D^all_{k'}` with `k'_i = max(1, ⌊k_i/2⌋)`. -/
theorem MDbal_subset_MDall_half {m : ℕ} (d k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hone : ∀ i j, k i = 1 → k j = 1 → i = j) :
    MDbal d k ⊆ MDall d (fun i => max 1 (k i / 2)) := by
  rintro ρ ⟨X, hX, S, hScard, hS⟩
  have hperm : IsMPermInvariant X := hX.bose.isMPermInvariant hX.state.1.isHermitian
  have hle : ∀ i, max 1 (k i / 2) ≤ k i := fun i => max_le (hk i) (Nat.div_le_self _ _)
  have hpos : ∀ i, 0 < max 1 (k i / 2) := fun _ => lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  let f₀ : ∀ i, Fin (max 1 (k i / 2)) ↪ Fin (k i) := fun i => Fin.castLEEmb (hle i)
  refine ⟨mptrace f₀ X, hX.mptrace hpos f₀, fun R => ?_⟩
  by_cases h : ∃ i₀, k i₀ = 1 ∧ (R i₀).card ≠ 0
  · -- the party `i₀` has a single copy and it lies in `R`: pass to the complement of `R`
    obtain ⟨i₀, hi₀, hR⟩ := h
    refine MultiReduction.mpT_mptrace_posSemidef_of_compl hperm S hS f₀ R fun i =>
      MultiReduction.card_fit_compl (hk i) (S i) (hScard i) (R i) fun hi => ?_
    obtain rfl := hone i i₀ hi hi₀
    exact hR
  · -- every party with a single copy has `R i = ∅`
    push_neg at h
    exact MultiReduction.mpT_mptrace_posSemidef hperm S hS f₀ R fun i =>
      MultiReduction.card_fit (hk i) (S i) (hScard i) (R i) (h i)

end PPTBose
