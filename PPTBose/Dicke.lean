import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import PPTBose.LocalEmbedding
import PPTBose.Reduction

/-!
# Dicke states: the lower bound of Proposition 3

Following the proof of Proposition 3, let `|D⟩` be the equal superposition of all binary
strings of length `2n` and Hamming weight `n`, grouped into two registers of `n` qubits. Then
`X = |D⟩⟨D|` (`dickeOp n`) is an `(n,n)` Bose-symmetric extension of its marginal `ρ` on
`A_1 B_1`, and the observable `W = 2 (|ψ⟩⟨ψ|)^{T_B}`, `|ψ⟩ = (|00⟩ - |11⟩)/√2` (`dickeW`), is
block-positive with `-1 ≤ W ≤ 1` and `Tr(Wρ) = -1/(2n - 1)`.

The marginal is computed by counting binary configurations of a given weight
(`card_wt_add_eq`). Tracing out copies of `A` and embedding `ℂ² ⊗ ℂ²` into larger local
dimensions gives `prop_bose_only_lower_witness`: `Δ^sym_{a,b} ≥ 1/(2b - 1)` for `1 ≤ a ≤ b` and
`d_A, d_B ≥ 2`.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

/-! ### Binary configurations of a given weight -/

section weight

/-- The weight of a binary configuration: the number of copies carrying the label `1`. -/
def wt {κ : Type*} [Fintype κ] (z : κ → Fin 2) : ℕ := ∑ i, (z i : ℕ)

lemma wt_comp_perm {κ : Type*} [Fintype κ] (σ : Equiv.Perm κ) (z : κ → Fin 2) :
    wt (z ∘ σ) = wt z :=
  Equiv.sum_comp σ fun i => (z i : ℕ)

/-- The number of binary configurations of weight `k` on a set of `N` copies is `C(N, k)`. -/
lemma card_wt_eq (κ : Type*) [Fintype κ] [DecidableEq κ] (k : ℕ) :
    (Finset.univ.filter fun z : κ → Fin 2 => wt z = k).card = (Fintype.card κ).choose k := by
  rw [← Finset.card_univ (α := κ), ← Finset.card_powersetCard k (Finset.univ : Finset κ)]
  have h2 : ∀ t : Fin 2, (if t = 1 then 1 else 0) = (t : ℕ) := by decide
  have h2' : ∀ t : Fin 2, (if t = 1 then (1 : Fin 2) else 0) = t := by decide
  refine Finset.card_bij' (fun z _ => Finset.univ.filter fun i => z i = 1)
    (fun S _ => fun i => if i ∈ S then 1 else 0) ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter] at hz
    rw [Finset.mem_powersetCard_univ, Finset.card_filter, ← hz.2]
    exact Finset.sum_congr rfl fun i _ => h2 (z i)
  · intro S hS
    have hS' := Finset.mem_powersetCard_univ.mp hS
    show (fun i => if i ∈ S then (1 : Fin 2) else 0) ∈
      Finset.univ.filter fun z : κ → Fin 2 => wt z = k
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hS']
    simp [wt, apply_ite Fin.val]
  · intro z _
    funext i
    simpa using h2' (z i)
  · intro S _
    ext i
    simp

/-- The number of pairs of binary configurations of total weight `k`. -/
lemma card_wt_add_eq (κ₁ κ₂ : Type*) [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁]
    [DecidableEq κ₂] (k : ℕ) :
    (Finset.univ.filter fun zw : (κ₁ → Fin 2) × (κ₂ → Fin 2) => wt zw.1 + wt zw.2 = k).card =
      (Fintype.card κ₁ + Fintype.card κ₂).choose k := by
  rw [← Fintype.card_sum, ← card_wt_eq (κ₁ ⊕ κ₂) k]
  refine Finset.card_bij' (fun zw _ => Sum.elim zw.1 zw.2)
    (fun z _ => (z ∘ Sum.inl, z ∘ Sum.inr)) ?_ ?_ ?_ ?_
  · intro zw h
    have h' := (Finset.mem_filter.mp h).2
    show Sum.elim zw.1 zw.2 ∈ Finset.univ.filter fun z : κ₁ ⊕ κ₂ → Fin 2 => wt z = k
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← h']
    simp [wt, Fintype.sum_sum_type]
  · intro z h
    have h' := (Finset.mem_filter.mp h).2
    show (z ∘ Sum.inl, z ∘ Sum.inr) ∈
      Finset.univ.filter fun zw : (κ₁ → Fin 2) × (κ₂ → Fin 2) => wt zw.1 + wt zw.2 = k
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← h']
    simp [wt, Fintype.sum_sum_type]
  · intro zw _
    rfl
  · intro z _
    funext s
    cases s <;> rfl

/-- The number of pairs of binary configurations `(z, w)` with `wt z + wt w + c = k`, as a
sum of indicators. -/
lemma sum_wt_indicator (κ₁ κ₂ : Type*) [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁]
    [DecidableEq κ₂] (c k : ℕ) :
    (∑ z : κ₁ → Fin 2, ∑ w : κ₂ → Fin 2, if wt z + wt w + c = k then (1 : ℂ) else 0) =
      if c ≤ k then (((Fintype.card κ₁ + Fintype.card κ₂).choose (k - c) : ℕ) : ℂ) else 0 := by
  have hsum : (∑ z : κ₁ → Fin 2, ∑ w : κ₂ → Fin 2,
      if wt z + wt w + c = k then (1 : ℂ) else 0) =
      ∑ zw : (κ₁ → Fin 2) × (κ₂ → Fin 2), if wt zw.1 + wt zw.2 + c = k then (1 : ℂ) else 0 :=
    (Fintype.sum_prod_type (fun zw : (κ₁ → Fin 2) × (κ₂ → Fin 2) =>
      if wt zw.1 + wt zw.2 + c = k then (1 : ℂ) else 0)).symm
  rw [hsum, Finset.sum_boole]
  split_ifs with hc
  · rw [← card_wt_add_eq κ₁ κ₂ (k - c)]
    congr 2
    ext zw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · have : (Finset.univ.filter fun zw : (κ₁ → Fin 2) × (κ₂ → Fin 2) =>
        wt zw.1 + wt zw.2 + c = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro zw _
      omega
    rw [this]
    simp

/-- The weight of a configuration in terms of the label on one copy and the other copies. -/
lemma wt_glue_pointEmb {ι : Type*} [Fintype ι] (i : ι) (s : Fin 2)
    (z : Rest (pointEmb i) → Fin 2) :
    wt (glue (complEquiv (pointEmb i)) (fun _ => s) z) = (s : ℕ) + wt z := by
  unfold wt
  have hi : glue (complEquiv (pointEmb i)) (fun _ => s) z i = s :=
    glue_complEquiv_apply (pointEmb i) (fun _ => s) z ()
  rw [← (complEquiv (pointEmb i)).sum_comp, Fintype.sum_sum_type]
  simp [hi, glue_inr]

end weight

/-! ### The Dicke state -/

/-- The Dicke vector on two registers of `n` qubits, not normalised: amplitude `1` on every
pair of binary configurations of total weight `n`. -/
def dickeVec (n : ℕ) : (Fin n → Fin 2) × (Fin n → Fin 2) → ℂ :=
  fun p => if wt p.1 + wt p.2 = n then 1 else 0

/-- The Dicke state `|D⟩⟨D|` as an operator on `(ℂ²)^{⊗n} ⊗ (ℂ²)^{⊗n}`. -/
def dickeOp (n : ℕ) : Op 2 2 n n :=
  ((((2 * n).choose n : ℕ) : ℂ)⁻¹) • vecMulVec (dickeVec n) (star (dickeVec n))

lemma dickeOp_apply (n : ℕ) (p q : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    dickeOp n p q = (((2 * n).choose n : ℕ) : ℂ)⁻¹ *
      (if wt p.1 + wt p.2 = n ∧ wt q.1 + wt q.2 = n then 1 else 0) := by
  simp only [dickeOp, smul_apply, vecMulVec_apply, dickeVec, Pi.star_apply, smul_eq_mul]
  by_cases h1 : wt p.1 + wt p.2 = n <;> by_cases h2 : wt q.1 + wt q.2 = n <;> simp [h1, h2]

lemma dickeOp_posSemidef (n : ℕ) : (dickeOp n).PosSemidef :=
  PosSemidef.smul (posSemidef_vecMulVec_self_star _) (inv_natCast_nonneg _)

lemma trace_dickeOp (n : ℕ) : (dickeOp n).trace = 1 := by
  have hN : ((((2 * n).choose n : ℕ)) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
  have h := sum_wt_indicator (Fin n) (Fin n) 0 n
  simp only [add_zero, Nat.zero_le, if_true, Nat.sub_zero, Fintype.card_fin, ← two_mul] at h
  simp only [Matrix.trace, diag_apply, dickeOp_apply, and_self, ← Finset.mul_sum,
    Fintype.sum_prod_type]
  rw [h]
  exact inv_mul_cancel₀ hN

lemma dickeOp_isBose (n : ℕ) : IsBose (dickeOp n) := by
  rw [isBose_iff]
  intro σ₁ σ₂ p q
  simp only [dickeOp_apply, wt_comp_perm]

/-- The marginal of the Dicke state on `A_1 B_1`. -/
lemma marginal_dickeOp (m : ℕ) (p q : Fin 2 × Fin 2) :
    marginal (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) (⟨0, Nat.succ_pos m⟩ : Fin (m + 1))
        (dickeOp (m + 1)) p q =
      (((2 * (m + 1)).choose (m + 1) : ℕ) : ℂ)⁻¹ *
        (if (p.1 : ℕ) + p.2 = q.1 + q.2 then
          (if (p.1 : ℕ) + p.2 ≤ m + 1 then
            (((2 * m).choose (m + 1 - ((p.1 : ℕ) + p.2)) : ℕ) : ℂ) else 0) else 0) := by
  rw [marginal_apply]
  simp only [dickeOp_apply, wt_glue_pointEmb, ← Finset.mul_sum]
  congr 1
  have hc := card_rest_pointEmb (⟨0, Nat.succ_pos m⟩ : Fin (m + 1))
  rw [Fintype.card_fin] at hc
  have hc' : Fintype.card (Rest (pointEmb (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)))) = m := by
    omega
  by_cases hpq : (p.1 : ℕ) + p.2 = q.1 + q.2
  · have hcond : ∀ z w : Rest (pointEmb (⟨0, Nat.succ_pos m⟩ : Fin (m + 1))) → Fin 2,
        ((p.1 : ℕ) + wt z + ((p.2 : ℕ) + wt w) = m + 1 ∧
          (q.1 : ℕ) + wt z + ((q.2 : ℕ) + wt w) = m + 1) ↔
          wt z + wt w + ((p.1 : ℕ) + p.2) = m + 1 := by
      intro z w
      omega
    simp only [hcond]
    rw [sum_wt_indicator, if_pos hpq, hc', ← two_mul]
  · have hcond : ∀ z w : Rest (pointEmb (⟨0, Nat.succ_pos m⟩ : Fin (m + 1))) → Fin 2,
        ¬((p.1 : ℕ) + wt z + ((p.2 : ℕ) + wt w) = m + 1 ∧
          (q.1 : ℕ) + wt z + ((q.2 : ℕ) + wt w) = m + 1) := by
      intro z w
      omega
    simp only [hcond, if_false, Finset.sum_const_zero, if_neg hpq]

/-! ### The witness -/

/-- The vector `|00⟩ - |11⟩`. -/
def psiMinus : Fin 2 × Fin 2 → ℂ :=
  fun p => if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0

/-- The observable `W = 2 (|ψ⟩⟨ψ|)^{T_B} = |00⟩⟨00| + |11⟩⟨11| - |01⟩⟨10| - |10⟩⟨01|` of the
proof of Proposition 3, with `|ψ⟩ = (|00⟩ - |11⟩)/√2`. -/
def dickeW : Op₁ 2 2 := transposeB (proj psiMinus)

lemma dickeW_apply (p q : Fin 2 × Fin 2) :
    dickeW p q = if q = p.swap then (if p.1 = p.2 then 1 else -1) else 0 := by
  obtain ⟨i, k⟩ := p
  obtain ⟨i', k'⟩ := q
  fin_cases i <;> fin_cases k <;> fin_cases i' <;> fin_cases k' <;>
    simp [dickeW, proj, vecMulVec_apply, psiMinus]

/-- `W` is block-positive, being the partial transpose of a positive operator. -/
lemma dickeW_blockPositive (u v : Fin 2 → ℂ) : 0 ≤ pW dickeW u v := by
  unfold dickeW
  rw [pW_transposeB]
  exact pW_nonneg_of_posSemidef (posSemidef_vecMulVec_self_star _) _ _

/-- The vector `|01⟩ + |10⟩`. -/
def phiPlus : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) ∨ p = (1, 0) then 1 else 0

/-- The vector `|01⟩ - |10⟩`. -/
def phiMinus : Fin 2 × Fin 2 → ℂ :=
  fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

lemma one_sub_dickeW : 1 - dickeW = proj phiPlus := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  fin_cases i <;> fin_cases k <;> fin_cases i' <;> fin_cases k' <;>
    simp [dickeW_apply, proj, vecMulVec_apply, phiPlus]

lemma one_add_dickeW :
    1 + dickeW = (2 : ℂ) • proj (Pi.single (0, 0) 1) + (2 : ℂ) • proj (Pi.single (1, 1) 1) +
      proj phiMinus := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  fin_cases i <;> fin_cases k <;> fin_cases i' <;> fin_cases k' <;>
    simp [dickeW_apply, proj, vecMulVec_apply, phiMinus] <;>
    norm_num

lemma one_sub_dickeW_posSemidef : (1 - dickeW).PosSemidef := by
  rw [one_sub_dickeW]
  exact posSemidef_vecMulVec_self_star _

lemma one_add_dickeW_posSemidef : (1 + dickeW).PosSemidef := by
  rw [one_add_dickeW]
  have h2 : (0 : ℂ) ≤ 2 := by norm_num
  exact ((PosSemidef.smul (posSemidef_vecMulVec_self_star _) h2).add
    (PosSemidef.smul (posSemidef_vecMulVec_self_star _) h2)).add
    (posSemidef_vecMulVec_self_star _)

lemma trace_dickeW_mul (ρ : Op₁ 2 2) :
    (dickeW * ρ).trace =
      ρ (0, 0) (0, 0) + ρ (1, 1) (1, 1) - ρ (1, 0) (0, 1) - ρ (0, 1) (1, 0) := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, dickeW_apply]
  simp
  ring

/-! ### The lower bound -/

/-- The counting identities behind `Tr(Wρ) = -1/(2n - 1)` for `n = m + 1`. -/
lemma choose_dicke (m : ℕ) :
    (2 * (m + 1)).choose (m + 1) = 2 * (2 * m).choose m + 2 * (2 * m).choose (m + 1) ∧
    (if 2 ≤ m + 1 then (2 * m).choose (m + 1 - 2) else 0) = (2 * m).choose (m + 1) ∧
    (2 * m).choose (m + 1) * (m + 1) = (2 * m).choose m * m := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (2 * (m + 1)).choose (m + 1) =
        (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := Nat.choose_succ_succ' (2 * m + 1) m
    have h2 := Nat.choose_symm_half m
    have h3 : (2 * m + 1).choose (m + 1) = (2 * m).choose m + (2 * m).choose (m + 1) :=
      Nat.choose_succ_succ' (2 * m) m
    omega
  · cases m with
    | zero => simp
    | succ k =>
      have : 2 ≤ k + 1 + 1 := by omega
      rw [if_pos this]
      exact Nat.choose_symm_of_eq_add (by omega)
  · have h := Nat.choose_succ_right_eq (2 * m) m
    rwa [show 2 * m - m = m by omega] at h

/-- The Dicke state on `2n` qubits certifies `Δ^sym_{n,n} ≥ 1/(2n - 1)` in dimension
`2 × 2` (`n = m + 1`). -/
theorem dicke_witness (m : ℕ) :
    WitnessGE (Dsym 2 2 (m + 1) (m + 1)) (1 / (2 * ((m + 1 : ℕ) : ℝ) - 1)) := by
  have hext : IsBoseExtension
      (marginal (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) (⟨0, Nat.succ_pos m⟩ : Fin (m + 1))
        (dickeOp (m + 1))) (dickeOp (m + 1)) :=
    ⟨Nat.succ_pos m, Nat.succ_pos m, ⟨dickeOp_posSemidef _, trace_dickeOp _⟩,
      dickeOp_isBose _, rfl⟩
  refine ⟨_, ⟨_, hext⟩, (marginal_posSemidef _ _ (dickeOp_posSemidef _)).isHermitian, dickeW,
    one_sub_dickeW_posSemidef, one_add_dickeW_posSemidef, dickeW_blockPositive, ?_⟩
  obtain ⟨hN, h11, hk⟩ := choose_dicke m
  rw [trace_dickeW_mul]
  simp only [marginal_dickeOp]
  have e00 : ((((0 : Fin 2) : ℕ)) + ((0 : Fin 2) : ℕ) = 0) := rfl
  have e11 : ((((1 : Fin 2) : ℕ)) + ((1 : Fin 2) : ℕ) = 2) := rfl
  have e10 : ((((1 : Fin 2) : ℕ)) + ((0 : Fin 2) : ℕ) = 1) := rfl
  have e01 : ((((0 : Fin 2) : ℕ)) + ((1 : Fin 2) : ℕ) = 1) := rfl
  simp only [e00, e11, e10, e01, if_true, Nat.zero_le, Nat.sub_zero, Nat.add_sub_cancel,
    show (1 : ℕ) ≤ m + 1 by omega]
  have h11' : (if 2 ≤ m + 1 then ((((2 * m).choose (m + 1 - 2) : ℕ)) : ℂ) else 0) =
      (((2 * m).choose (m + 1) : ℕ) : ℂ) := by
    rw [← h11]
    split_ifs <;> simp
  rw [h11', hN]
  have hcpos : (0 : ℝ) < ((2 * m).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
  have hc'nn : (0 : ℝ) ≤ ((2 * m).choose (m + 1) : ℝ) := Nat.cast_nonneg _
  have hkR : ((2 * m).choose (m + 1) : ℝ) * ((m : ℝ) + 1) = ((2 * m).choose m : ℝ) * (m : ℝ) := by
    exact_mod_cast hk
  have hre : (((2 * (2 * m).choose m + 2 * (2 * m).choose (m + 1) : ℕ) : ℂ)⁻¹ *
        (((2 * m).choose (m + 1) : ℕ) : ℂ) +
      ((2 * (2 * m).choose m + 2 * (2 * m).choose (m + 1) : ℕ) : ℂ)⁻¹ *
        (((2 * m).choose (m + 1) : ℕ) : ℂ) -
      ((2 * (2 * m).choose m + 2 * (2 * m).choose (m + 1) : ℕ) : ℂ)⁻¹ *
        (((2 * m).choose m : ℕ) : ℂ) -
      ((2 * (2 * m).choose m + 2 * (2 * m).choose (m + 1) : ℕ) : ℂ)⁻¹ *
        (((2 * m).choose m : ℕ) : ℂ)) =
      (((2 * ((2 * m).choose (m + 1) : ℝ) - 2 * ((2 * m).choose m : ℝ)) /
        (2 * ((2 * m).choose m : ℝ) + 2 * ((2 * m).choose (m + 1) : ℝ)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hre, Complex.ofReal_re]
  have hden : (0 : ℝ) < 2 * ((2 * m).choose m : ℝ) + 2 * ((2 * m).choose (m + 1) : ℝ) := by
    linarith
  have hm : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) - 1 := by
    push_cast
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  rw [← neg_div, div_le_div_iff₀ hm hden]
  push_cast
  nlinarith [hkR]

/-- **Proposition 3** (`prop:bose-only`), lower bound of Eq. (bose-only), in the form of a
witness: `Δ^sym_{a,b} ≥ 1/(2b - 1)` for `1 ≤ a ≤ b` and `d_A, d_B ≥ 2`. The `(b,b)` Dicke
extension is reduced to `a` copies of `A` and embedded into the larger local dimensions. -/
theorem prop_bose_only_lower_witness (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 2 ≤ dB) (a b : ℕ)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    WitnessGE (Dsym dA dB a b) (1 / (2 * (b : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  have h := (dicke_witness m).emb (Fin.castLE_injective hA) (Fin.castLE_injective hB)
    (D' := Dsym dA dB (m + 1) (m + 1))
    (fun ρ hρ => extZ_mem_Dsym (Fin.castLE_injective hA) (Fin.castLE_injective hB) hρ)
  exact h.mono (Dsym_subset_of_le dA dB ha (Nat.succ_pos m) hab le_rfl) le_rfl

end PPTBose
