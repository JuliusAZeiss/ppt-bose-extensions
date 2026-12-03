import PPTBose.States

/-!
# Proposition 4: reduction from a single cut

`prop_reduction` is the general statement of Proposition 4 (label `prop:reduction`) for a cut
with `s_A` transposed copies of `A` and `s_B` transposed copies of `B`, and
`Dbal_subset_Dall_half` is the inclusion `D^bal_{a,b} ⊆ D^all_{a',b'}` of Eq. (reduction).

The proof follows the paper. The reduced operator `Y` of `X` on `a'` copies of `A` and `b'`
copies of `B` is a Bose-symmetric extension of `ρ` (`IsBoseExtension.ptrace`). For a cut `R` of
`Y` one chooses the retained copies so that exactly the copies in `R` come from the transposed
set `S` (or exactly those outside `R`, which is the case needed when one party has a single
copy); then `Y^{T_R}` (respectively its transpose) is a partial trace of `X^{T_S}`
(`ptrace_pT`), and by Bose symmetry it does not matter which copies were retained
(`ptrace_eq_of_isPermInvariant`).
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

variable {dA dB a b a' b' : ℕ}

/-- Tracing out copies of a Bose-symmetric extension of `ρ` gives a Bose-symmetric extension
of `ρ`, whichever copies are retained. -/
theorem IsBoseExtension.ptrace {ρ : Op₁ dA dB} {X : Op dA dB a b} (hX : IsBoseExtension ρ X)
    (ha' : 0 < a') (hb' : 0 < b') (f : Fin a' ↪ Fin a) (g : Fin b' ↪ Fin b) :
    IsBoseExtension ρ (PPTBose.ptrace f g X : Op dA dB a' b') where
  pos_a := ha'
  pos_b := hb'
  state := ⟨ptrace_posSemidef f g hX.state.1, by rw [trace_ptrace, hX.state.2]⟩
  bose := hX.bose.ptrace f g
  marginal_eq := by
    rw [marginal_ptrace_of_isPermInvariant (hX.bose.isPermInvariant hX.state.1.isHermitian)
      f g _ _ ⟨0, hX.pos_a⟩ ⟨0, hX.pos_b⟩]
    exact hX.marginal_eq

/-- The same statement for permutation-invariant extensions. -/
theorem IsPermExtension.ptrace {ρ : Op₁ dA dB} {X : Op dA dB a b} (hX : IsPermExtension ρ X)
    (ha' : 0 < a') (hb' : 0 < b') (f : Fin a' ↪ Fin a) (g : Fin b' ↪ Fin b) :
    IsPermExtension ρ (PPTBose.ptrace f g X : Op dA dB a' b') where
  pos_a := ha'
  pos_b := hb'
  state := ⟨ptrace_posSemidef f g hX.state.1, by rw [trace_ptrace, hX.state.2]⟩
  perm := hX.perm.ptrace f g
  marginal_eq := by
    rw [marginal_ptrace_of_isPermInvariant hX.perm f g _ _ ⟨0, hX.pos_a⟩ ⟨0, hX.pos_b⟩]
    exact hX.marginal_eq

/-- Discarding copies: `D^sym_{a,b} ⊆ D^sym_{a',b'}` for `1 ≤ a' ≤ a` and `1 ≤ b' ≤ b`. -/
theorem Dsym_subset_of_le (dA dB : ℕ) (ha' : 0 < a') (hb' : 0 < b') (ha : a' ≤ a) (hb : b' ≤ b) :
    Dsym dA dB a b ⊆ Dsym dA dB a' b' :=
  fun _ ⟨_, hX⟩ => ⟨_, hX.ptrace ha' hb' (Fin.castLEEmb ha) (Fin.castLEEmb hb)⟩

/-- The core of Proposition 4. Let `X` be permutation invariant with `X^{T_S} ⪰ 0` for
`S = S_A ∪ S_B`, and let `R = R_A ∪ R_B` be a cut of `(a', b')` copies. If `R_A` and its
complement fit into `S_A` and its complement, and likewise for `B`, or if the same holds with
`R` replaced by its complement, then the reduced operator `Y` of `X` on any `a'` copies of `A`
and `b'` copies of `B` satisfies `Y^{T_R} ⪰ 0`. -/
theorem pT_ptrace_posSemidef {X : Op dA dB a b} (hX : IsPermInvariant X)
    (SA : Finset (Fin a)) (SB : Finset (Fin b)) (hS : (pT SA SB X).PosSemidef)
    (f₀ : Fin a' ↪ Fin a) (g₀ : Fin b' ↪ Fin b) (RA : Finset (Fin a')) (RB : Finset (Fin b'))
    (hcard :
      (RA.card ≤ SA.card ∧ RAᶜ.card ≤ SAᶜ.card ∧ RB.card ≤ SB.card ∧ RBᶜ.card ≤ SBᶜ.card) ∨
      (RAᶜ.card ≤ SA.card ∧ RA.card ≤ SAᶜ.card ∧ RBᶜ.card ≤ SB.card ∧ RB.card ≤ SBᶜ.card)) :
    (pT RA RB (PPTBose.ptrace f₀ g₀ X : Op dA dB a' b')).PosSemidef := by
  rcases hcard with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · -- retain the copies of `R` inside `S` and the others outside `S`
    obtain ⟨f, hf⟩ := exists_embedding_mem_iff RA SA h₁ h₂
    obtain ⟨g, hg⟩ := exists_embedding_mem_iff RB SB h₃ h₄
    rw [ptrace_eq_of_isPermInvariant hX f₀ f g₀ g, ← ptrace_pT f g SA SB RA RB hf hg X]
    exact ptrace_posSemidef f g hS
  · -- retain the copies outside `R` inside `S` and the copies of `R` outside `S`
    obtain ⟨f, hf⟩ := exists_embedding_mem_iff RAᶜ SA h₁ (by simpa using h₂)
    obtain ⟨g, hg⟩ := exists_embedding_mem_iff RBᶜ SB h₃ (by simpa using h₄)
    rw [← pT_compl_posSemidef_iff, ptrace_eq_of_isPermInvariant hX f₀ f g₀ g,
      ← ptrace_pT f g SA SB RAᶜ RBᶜ hf hg X]
    exact ptrace_posSemidef f g hS

/-- The number of copies of a party that Proposition 4 retains: `min(s, k - s)` if the party
has `k ≥ 2` copies of which `s` are transposed, and `1` if `k = 1`. -/
def reducedCount (k s : ℕ) : ℕ := if k = 1 then 1 else min s (k - s)

lemma reducedCount_le (k s : ℕ) (hk : 0 < k) : reducedCount k s ≤ k := by
  unfold reducedCount
  split_ifs <;> omega

/-- For the balanced cut, `reducedCount k ⌊k/2⌋ = max(1, ⌊k/2⌋)`. -/
lemma reducedCount_half (k : ℕ) (hk : 0 < k) : reducedCount k (k / 2) = max 1 (k / 2) := by
  unfold reducedCount
  split_ifs <;> omega

/-- The counting behind Proposition 4: a cut with `r_A ≤ a'` and `r_B ≤ b'` transposed copies,
or its complement, fits into the cut `S` and its complement. The complement is needed only
when one party has a single copy. -/
lemma reducedCount_fit {a b sA sB rA rB : ℕ} (hsA : sA ≤ a)
    (hsB : sB ≤ b) (hrA : rA ≤ reducedCount a sA) (hrB : rB ≤ reducedCount b sB)
    (hab : 2 ≤ max a b) :
    (rA ≤ sA ∧ reducedCount a sA - rA ≤ a - sA ∧ rB ≤ sB ∧ reducedCount b sB - rB ≤ b - sB) ∨
    (reducedCount a sA - rA ≤ sA ∧ rA ≤ a - sA ∧ reducedCount b sB - rB ≤ sB ∧ rB ≤ b - sB) := by
  unfold reducedCount at *
  split_ifs at * <;> omega

/-- **Proposition 4** (`prop:reduction`), general statement. Suppose `X` is an `(a,b)`
Bose-symmetric extension of `ρ` with `X^{T_S} ⪰ 0` for a set `S` of `s_A` copies of `A` and
`s_B` copies of `B`. Let `a' = min(s_A, a - s_A)` if `a ≥ 2` and `a' = 1` if `a = 1`, and
define `b'` in the same way from `(b, s_B)`. If `a', b' ≥ 1` and `max(a,b) ≥ 2`, then `ρ`
admits an `(a',b')` Bose-symmetric extension that is PPT across every cut. -/
theorem prop_reduction {ρ : Op₁ dA dB} {X : Op dA dB a b} (hX : IsBoseExtension ρ X)
    (SA : Finset (Fin a)) (SB : Finset (Fin b)) (hS : (pT SA SB X).PosSemidef)
    (ha' : 1 ≤ reducedCount a SA.card) (hb' : 1 ≤ reducedCount b SB.card)
    (hab : 2 ≤ max a b) :
    ρ ∈ Dall dA dB (reducedCount a SA.card) (reducedCount b SB.card) := by
  have hperm : IsPermInvariant X := hX.bose.isPermInvariant hX.state.1.isHermitian
  have hSA : SA.card ≤ a := by simpa using SA.card_le_univ
  have hSB : SB.card ≤ b := by simpa using SB.card_le_univ
  let f₀ : Fin (reducedCount a SA.card) ↪ Fin a := Fin.castLEEmb (reducedCount_le a _ hX.pos_a)
  let g₀ : Fin (reducedCount b SB.card) ↪ Fin b := Fin.castLEEmb (reducedCount_le b _ hX.pos_b)
  refine ⟨PPTBose.ptrace f₀ g₀ X, hX.ptrace ha' hb' f₀ g₀, fun RA RB => ?_⟩
  refine pT_ptrace_posSemidef hperm SA SB hS f₀ g₀ RA RB ?_
  have hRA : RA.card ≤ reducedCount a SA.card := by simpa using RA.card_le_univ
  have hRB : RB.card ≤ reducedCount b SB.card := by simpa using RB.card_le_univ
  simpa [Finset.card_compl] using reducedCount_fit hSA hSB hRA hRB hab

/-- **Proposition 4** (`prop:reduction`), Eq. (reduction): for `a' = max(1, ⌊a/2⌋)` and
`b' = max(1, ⌊b/2⌋)`, `D^bal_{a,b} ⊆ D^all_{a',b'}` whenever `max(a,b) ≥ 2`. -/
theorem Dbal_subset_Dall_half (dA dB : ℕ) {a b : ℕ} (hab : 2 ≤ max a b) :
    Dbal dA dB a b ⊆ Dall dA dB (max 1 (a / 2)) (max 1 (b / 2)) := by
  rintro ρ ⟨X, hX, SA, SB, hSA, hSB, hS⟩
  have h := prop_reduction hX SA SB hS
    (by rw [hSA, reducedCount_half a hX.pos_a]; exact le_max_left 1 _)
    (by rw [hSB, reducedCount_half b hX.pos_b]; exact le_max_left 1 _) hab
  rwa [hSA, hSB, reducedCount_half a hX.pos_a, reducedCount_half b hX.pos_b] at h

end PPTBose
