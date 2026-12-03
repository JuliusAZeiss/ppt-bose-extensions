import PPTBose.Reduction
import PPTBose.Flagged
import PPTBose.Witness
import PPTBose.Exchange
import PPTBose.Dicke
import PPTBose.Bipartition
import PPTBose.Literature
import PPTBose.LowerBound
import PPTBose.AppendixUpper
import PPTBose.MultiLower
import PPTBose.MultiReduction

/-!
# Statements of the results of Secs. II, IV and V

Theorem 1, Corollary 2, Proposition 3, Proposition 5, Proposition 6, Conjecture 7 and
Theorem 8 of the paper. (Proposition 4 is proved in `PPTBose.Reduction`.)

All statements are proved. Statements that follow from other statements of this file or from
a result of the literature are proved from them; the literature results are explicit
hypotheses (see `PPTBose.Literature`). Conjecture 7 is recorded as a proposition without
proof.

Worst-case distances are written with `DeltaLE` and `DeltaGE`:
`DeltaLE (Dbal dA dB a b) ε` is `Δ^bal_{a,b} ≤ ε` and `DeltaGE (Dall dA dB a b) ε` is
`Δ^all_{a,b} ≥ ε`.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

variable {dA dB a b : ℕ}

lemma DeltaLE.mono {D D' : Set (Op₁ dA dB)} {ε ε' : ℝ} (h : DeltaLE D ε) (hD : D' ⊆ D)
    (hε : ε ≤ ε') : DeltaLE D' ε' := DistLE.mono h hD hε

lemma DeltaGE.mono {D D' : Set (Op₁ dA dB)} {ε ε' : ℝ} (h : DeltaGE D ε) (hD : D ⊆ D')
    (hε : ε' ≤ ε) : DeltaGE D' ε' := DistGE.mono h hD hε

/-! ## Theorem 1 (`thm:main`) -/

/-- Reducing each positive copy count to its rounded-down half (at least one) costs a
factor of at most `3⁴` in the product rate. The constant also covers the diameter bound. -/
private lemma half_copy_bound (C : ℝ) :
    ∃ C' : ℝ, 2 ≤ C' ∧ ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      C / ((max 1 (a / 2) : ℕ) ^ 2 * (max 1 (b / 2) : ℕ) ^ 2 : ℝ) ≤
        C' / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) := by
  refine ⟨max 2 (81 * |C|), le_max_left _ _, fun a b ha hb => ?_⟩
  let r (n : ℕ) : ℝ := (max 1 (n / 2) : ℕ)
  change C / (r a ^ 2 * r b ^ 2) ≤ _
  have hr (n : ℕ) : 0 < r n := by
    dsimp [r]
    exact_mod_cast (show 0 < max 1 (n / 2) by omega)
  have h (n : ℕ) : (n : ℝ) ≤ 3 * r n := by
    dsimp [r]
    exact_mod_cast (show n ≤ 3 * max 1 (n / 2) by omega)
  rw [div_le_div_iff₀ (by have := hr a; have := hr b; positivity) (by positivity)]
  calc
    C * ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) ≤ |C| * ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) := by
      gcongr
      exact le_abs_self C
    _ ≤ |C| * ((3 * r a) ^ 2 * (3 * r b) ^ 2) := by gcongr <;> apply h
    _ = (81 * |C|) * (r a ^ 2 * r b ^ 2) := by ring
    _ ≤ max 2 (81 * |C|) * (r a ^ 2 * r b ^ 2) := by
      gcongr
      exact le_max_right _ _

/-- **Theorem 1(i)** (`thm:main`, Eq. (main-upper)). For all local dimensions there is a
constant `C` with `Δ^bal_{a,b} ≤ C/(a²b²)` for all `a, b ≥ 1`. Proved as in the paper: for
`(a,b) = (1,1)` the distance is at most `2`; otherwise Proposition 4 gives
`D^bal_{a,b} ⊆ D^all_{a',b'}` with `a' = max(1, ⌊a/2⌋) ≥ a/3` and `b' = max(1, ⌊b/2⌋) ≥ b/3`,
and Proposition 12 for two parties (`prop_all_cuts_upper_two`) applies. The hypotheses are
Theorem 3 of Navascués, Owari and Plenio, which the paper uses when one party has a single
copy, and Lemma 10.6 of Zhao and Gan (Lemma 11 of the paper). -/
theorem thm_main_upper (hNOP : NOP_Theorem3) (hZG : ZhaoGan_Lemma10_6) (dA dB : ℕ) :
    ∃ C : ℝ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      DeltaLE (Dbal dA dB a b) (C / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) := by
  obtain ⟨C, hC⟩ := prop_all_cuts_upper_two hNOP hZG dA dB
  obtain ⟨C', h2, hhalf⟩ := half_copy_bound C
  refine ⟨C', fun a b ha hb => ?_⟩
  by_cases h11 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h11
    intro ρ hρ
    obtain ⟨X, hX, -⟩ := hρ
    obtain ⟨σ, hσ, hle⟩ := exists_sep_traceNorm_le_two hX.isState
    exact ⟨σ, hσ, by simpa using hle.trans h2⟩
  · have hsub := Dbal_subset_Dall_half dA dB (show 2 ≤ max a b by omega)
    exact (hC _ _ (le_max_left _ _) (le_max_left _ _)).mono hsub (hhalf a b ha hb)

/-- **Theorem 1(i)**, the inequality `Δ^all_{a,b} ≤ Δ^bal_{a,b}`: the bound of
`thm_main_upper` holds for `D^all` as well, because `D^all ⊆ D^bal`. -/
theorem thm_main_upper_all (hNOP : NOP_Theorem3) (hZG : ZhaoGan_Lemma10_6) (dA dB : ℕ) :
    ∃ C : ℝ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      DeltaLE (Dall dA dB a b) (C / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) := by
  obtain ⟨C, hC⟩ := thm_main_upper hNOP hZG dA dB
  exact ⟨C, fun a b ha hb => (hC a b ha hb).mono (Dall_subset_Dbal dA dB a b) le_rfl⟩

/-- The assertion of Theorem 1(ii) for a given constant `c`: `c > 0`, and
`Δ^all_{a,b} ≥ c/(a²b²)` for all `a, b ≥ 1` in all dimensions with `d_A, d_B ≥ 2` and
`d_A d_B > 6`. -/
def MainLower (c : ℝ) : Prop :=
  0 < c ∧ ∀ dA dB : ℕ, 2 ≤ dA → 2 ≤ dB → 6 < dA * dB → ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    DeltaGE (Dall dA dB a b) (c / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2))

/-- **Theorem 1(ii)** (`thm:main`, Eq. (main-lower)). There is an absolute constant `c > 0`
with `Δ^all_{a,b} ≥ c/(a²b²)` whenever `d_A, d_B ≥ 2` and `d_A d_B > 6`. Proved in
`PPTBose.LowerBound` (`main_lower_core`) from Lemmas 13, 14 and 16, which are proved. The
proof of Lemma 14 uses Fawzi's result that the affine restrictions of the Choi form and of the
Ha–Kye form are not sums of squares; these are the hypotheses `Fawzi_ChoiNotSOS` and
`Fawzi_HaKyeNotSOS`. -/
theorem thm_main_lower (hChoi : Fawzi_ChoiNotSOS) (hHK : Fawzi_HaKyeNotSOS) :
    ∃ c : ℝ, MainLower c :=
  main_lower_core (lem_biaffine_dist_choi hChoi) (lem_biaffine_dist_haKye hHK)

/-! ## Corollary 2 (`cor:one-sided`) -/

/-- The four one-sided errors, for either party and either set of PPT cuts, lie between
`c/n²` and `C/n²` with common constants. -/
def OneSidedRates (dA dB : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    (DeltaGE (Dall dA dB 1 n) (c / (n : ℝ) ^ 2) ∧ DeltaLE (Dall dA dB 1 n) (C / (n : ℝ) ^ 2)) ∧
    (DeltaGE (Dbal dA dB 1 n) (c / (n : ℝ) ^ 2) ∧ DeltaLE (Dbal dA dB 1 n) (C / (n : ℝ) ^ 2)) ∧
    (DeltaGE (Dall dA dB n 1) (c / (n : ℝ) ^ 2) ∧ DeltaLE (Dall dA dB n 1) (C / (n : ℝ) ^ 2)) ∧
    (DeltaGE (Dbal dA dB n 1) (c / (n : ℝ) ^ 2) ∧ DeltaLE (Dbal dA dB n 1) (C / (n : ℝ) ^ 2))

private lemma one_sided_balanced_upper (hNOP : NOP_Theorem3) (dA dB : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → DeltaLE (Dbal dA dB 1 n) (C / (n : ℝ) ^ 2) := by
  obtain ⟨C, hC⟩ := hNOP dA dB
  refine ⟨max 2 C, fun n hn => ?_⟩
  by_cases hn' : 2 ≤ n
  · exact (hC n hn').mono subset_rfl (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · obtain rfl : n = 1 := by omega
    intro ρ ⟨X, hX, _⟩
    obtain ⟨σ, hσ, hle⟩ := exists_sep_traceNorm_le_two hX.isState
    exact ⟨σ, hσ, by simpa using hle.trans (le_max_left 2 C)⟩

/-- **Corollary 2** (`cor:one-sided`). The upper bounds follow from the one-sided
Navascués–Owari–Plenio theorem for `n ≥ 2` and the trace-norm diameter for `n = 1`.
The lower bounds are Theorem 1(ii) at copy counts `(1,n)` and `(n,1)`. -/
theorem cor_one_sided_of_nop (hNOP : NOP_Theorem3) (hChoi : Fawzi_ChoiNotSOS)
    (hHK : Fawzi_HaKyeNotSOS) (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 2 ≤ dB) (h6 : 6 < dA * dB) :
    OneSidedRates dA dB := by
  obtain ⟨CA, hAupper⟩ := one_sided_balanced_upper hNOP dB dA
  obtain ⟨CB, hBupper⟩ := one_sided_balanced_upper hNOP dA dB
  obtain ⟨c, hc, hlow⟩ := thm_main_lower hChoi hHK
  refine ⟨c, max CA CB, hc, fun n hn => ?_⟩
  have hLowerB := hlow dA dB hA hB h6 1 n le_rfl hn
  have hLowerA := hlow dA dB hA hB h6 n 1 hn le_rfl
  simp only [Nat.cast_one, one_pow, one_mul, mul_one] at hLowerB hLowerA
  have hUpperB := (hBupper n hn).mono subset_rfl
    (div_le_div_of_nonneg_right (le_max_right CA CB) (sq_nonneg _))
  have hUpperA := ((hAupper n hn).exch (fun _ hρ => exch_mem_Dbal hρ)).mono subset_rfl
    (div_le_div_of_nonneg_right (le_max_left CA CB) (sq_nonneg _))
  exact ⟨⟨hLowerB, hUpperB.mono (Dall_subset_Dbal dA dB 1 n) le_rfl⟩,
    ⟨hLowerB.mono (Dall_subset_Dbal dA dB 1 n) le_rfl, hUpperB⟩,
    ⟨hLowerA, hUpperA.mono (Dall_subset_Dbal dA dB n 1) le_rfl⟩,
    ⟨hLowerA.mono (Dall_subset_Dbal dA dB n 1) le_rfl, hUpperA⟩⟩

set_option linter.unusedVariables false in
/-- Corollary 2 with the original hypothesis list, retaining the named argument `hZG`. -/
theorem cor_one_sided (hNOP : NOP_Theorem3) (hZG : ZhaoGan_Lemma10_6) (hChoi : Fawzi_ChoiNotSOS)
    (hHK : Fawzi_HaKyeNotSOS) (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 2 ≤ dB) (h6 : 6 < dA * dB) :
    OneSidedRates dA dB :=
  cor_one_sided_of_nop hNOP hChoi hHK dA dB hA hB h6

/-! ## Proposition 3 (`prop:bose-only`) -/

/-- **Proposition 3** (`prop:bose-only`), lower bound of Eq. (bose-only):
`Δ^sym_{a,b} ≥ 1/(2b - 1)` for `1 ≤ a ≤ b` and `d_A, d_B ≥ 2`. Proved with the Dicke state
and the witness of the paper (`prop_bose_only_lower_witness` in `PPTBose.Dicke`). -/
theorem prop_bose_only_lower (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 2 ≤ dB) (a b : ℕ) (ha : 1 ≤ a)
    (hab : a ≤ b) : DeltaGE (Dsym dA dB a b) (1 / (2 * (b : ℝ) - 1)) :=
  (prop_bose_only_lower_witness dA dB hA hB a b ha hab).distGE

/-- **Proposition 3** (`prop:bose-only`), upper bound of Eq. (bose-only):
`Δ^sym_{a,b} ≤ 2(d_B - 1)/(b + d_B - 1)`. Proved from Corollary 5 of Navascués, Owari and
Plenio by tracing out all but one copy of `A`. (The paper states it for `1 ≤ a ≤ b` and
`d_A, d_B ≥ 2`; the proof needs only `a, b ≥ 1`.) -/
theorem prop_bose_only_upper (hNOP : NOP_Corollary5) (dA dB a b : ℕ) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    DeltaLE (Dsym dA dB a b) (2 * ((dB : ℝ) - 1) / ((b : ℝ) + (dB : ℝ) - 1)) :=
  (hNOP dA dB b hb).mono (Dsym_subset_of_le dA dB Nat.one_pos hb ha le_rfl) le_rfl

/-- **Proposition 3** (`prop:bose-only`), last sentence: `Δ^sym_{a,b} = Θ(1/max(a,b))` for
fixed `d_A, d_B ≥ 2` and all `a, b ≥ 1`, with the constants `c = 1/2` and `C = 2(d_A + d_B)`.
Proved from the two bounds of Eq. (bose-only); for `a > b` the two parties are exchanged. -/
theorem prop_bose_only_theta (hNOP : NOP_Corollary5) (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 2 ≤ dB) :
    ∃ c C : ℝ, 0 < c ∧ ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      DeltaGE (Dsym dA dB a b) (c / max (a : ℝ) (b : ℝ)) ∧
      DeltaLE (Dsym dA dB a b) (C / max (a : ℝ) (b : ℝ)) := by
  refine ⟨1 / 2, 2 * ((dA : ℝ) + dB), by norm_num, fun a b ha hb => ?_⟩
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hdA : (2 : ℝ) ≤ dA := by exact_mod_cast hA
  have hdB : (2 : ℝ) ≤ dB := by exact_mod_cast hB
  rcases le_total a b with hab | hab
  · rw [max_eq_right (by exact_mod_cast hab : (a : ℝ) ≤ b)]
    constructor
    · refine (prop_bose_only_lower dA dB hA hB a b ha hab).mono subset_rfl ?_
      rw [div_div, div_le_div_iff₀ (by positivity) (by linarith)]
      linarith
    · refine (prop_bose_only_upper hNOP dA dB a b ha hb).mono subset_rfl ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ dA) (by linarith : (0 : ℝ) ≤ b + dB - 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ dB) (by linarith : (0 : ℝ) ≤ (dB : ℝ) - 1)]
  · rw [max_eq_left (by exact_mod_cast hab : (b : ℝ) ≤ a)]
    constructor
    · refine ((prop_bose_only_lower dB dA hB hA b a hb hab).exch
        (fun ρ hρ => exch_mem_Dsym hρ)).mono subset_rfl ?_
      rw [div_div, div_le_div_iff₀ (by positivity) (by linarith)]
      linarith
    · refine ((prop_bose_only_upper hNOP dB dA b a hb ha).exch
        (fun ρ hρ => exch_mem_Dsym hρ)).mono subset_rfl ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ dB) (by linarith : (0 : ℝ) ≤ a + dA - 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ dA) (by linarith : (0 : ℝ) ≤ (dA : ℝ) - 1)]

/-! ## Proposition 5 (`prop:bipartition`) -/

/-! The constants `c₀ = 8/√3 - 4` and `c_bip = c₀² / [64 (1 + c₀/8 + c₀²/128)]` are defined in
`PPTBose.Bipartition` (`c₀`, `cBip`). -/

/-- **Proposition 5** (`prop:bipartition`), the numerical claim `c_bip > 0.0055`. -/
theorem cBip_gt : (0.0055 : ℝ) < cBip := by
  have h3 : (1.7320 : ℝ) < Real.sqrt 3 := by
    rw [show (1.7320 : ℝ) = Real.sqrt (1.7320 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3' : Real.sqrt 3 < 1.7321 := by
    rw [show (1.7321 : ℝ) = Real.sqrt (1.7321 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 3 := by linarith
  have hlo : (0.6186 : ℝ) < c₀ := by
    unfold c₀
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos]
    nlinarith
  have hhi : c₀ < 0.6190 := by
    unfold c₀
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]
    nlinarith
  unfold cBip
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr hlo) (sub_pos.mpr hlo)]

/-- **Proposition 5** (`prop:bipartition`), Eq. (bipartition-lower): for `d_A, d_B ≥ 3` and
all `a, b ≥ 1`, some state with an `(a,b)` Bose-symmetric extension `X` with
`X^{T_{B^{⊗b}}} ⪰ 0` has distance at least `c_bip/(a + b)` from the separable states.
Proved with the construction of Appendix C (`prop_bipartition_witness` in
`PPTBose.Bipartition`). -/
theorem prop_bipartition (dA dB : ℕ) (hA : 3 ≤ dA) (hB : 3 ≤ dB) (a b : ℕ) (ha : 1 ≤ a)
    (hb : 1 ≤ b) : DeltaGE (DbipB dA dB a b) (cBip / ((a : ℝ) + (b : ℝ))) :=
  (prop_bipartition_witness dA dB hA hB a b ha hb).distGE

/-- **Proposition 5** (`prop:bipartition`), the parenthetical remark: `X^{T_{B^{⊗b}}} ⪰ 0` is
equivalent to `X^{T_{A^{⊗a}}} ⪰ 0`. -/
theorem pT_univ_empty_posSemidef_iff (X : Op dA dB a b) :
    (pT Finset.univ ∅ X).PosSemidef ↔ (pT ∅ Finset.univ X).PosSemidef := by
  have h := pT_compl_posSemidef_iff (∅ : Finset (Fin a)) (Finset.univ : Finset (Fin b)) X
  simpa using h

/-- **Proposition 5** (`prop:bipartition`), last sentence: the worst-case distance is
`Θ(1/max(a,b))` for fixed `d_A, d_B ≥ 3`. Proved from `prop_bipartition` and
`prop_bose_only_theta`; the upper bound uses Corollary 5 of Navascués, Owari and Plenio. -/
theorem prop_bipartition_theta (hNOP : NOP_Corollary5) (dA dB : ℕ) (hA : 3 ≤ dA)
    (hB : 3 ≤ dB) :
    ∃ c C : ℝ, 0 < c ∧ ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      DeltaGE (DbipB dA dB a b) (c / max (a : ℝ) (b : ℝ)) ∧
      DeltaLE (DbipB dA dB a b) (C / max (a : ℝ) (b : ℝ)) := by
  obtain ⟨_, C, -, hC⟩ := prop_bose_only_theta hNOP dA dB (by omega) (by omega)
  have hcpos : (0 : ℝ) < cBip := lt_trans (by norm_num) cBip_gt
  refine ⟨cBip / 2, C, by positivity, fun a b ha hb => ⟨?_, ?_⟩⟩
  · refine (prop_bipartition dA dB hA hB a b ha hb).mono subset_rfl ?_
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hmax : (0 : ℝ) < max (a : ℝ) (b : ℝ) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (a : ℝ) ≤ max (a : ℝ) (b : ℝ) := le_max_left _ _
    have h2 : (b : ℝ) ≤ max (a : ℝ) (b : ℝ) := le_max_right _ _
    nlinarith
  · exact (hC a b ha hb).2.mono (DbipB_subset_Dsym dA dB a b) le_rfl

/-! ## Proposition 6 (`prop:perm-one-sided`) -/

/-- **Proposition 6** (`prop:perm-one-sided`), upper bound: `Δ^perm_{1,n} = O_{d_B}(1/n)` for
all local dimensions. This is Theorem II.7′ of Christandl, König, Mitchison and Renner. -/
theorem prop_perm_one_sided_upper (hCKMR : CKMR_TheoremII7') (dB : ℕ) :
    ∃ C : ℝ, ∀ dA n : ℕ, 1 ≤ n → DeltaLE (Dperm dA dB 1 n) (C / (n : ℝ)) :=
  ⟨4 * (dB : ℝ) ^ 2, fun dA n _ ρ ⟨X, hX, _⟩ => hCKMR dA dB n ρ X hX⟩

/-- **Proposition 6** (`prop:perm-one-sided`), lower bound: if `A ⊗ ℂ^{d}` admits PPT
entanglement, then `Δ^perm_{1,n} ≥ c/n` for the pair `A`, `B = ℂ^{d+1}`, with `c > 0`
independent of `n`. Proved: the flagged-state construction of the paper is
`perm_lower_of_witness`, and the entanglement witness for the PPT-entangled state is provided
by `exists_witness_of_not_mem_Sep`. -/
theorem prop_perm_one_sided_lower (dA d : ℕ) (hτ : AdmitsPPTEntanglement (Fin dA) (Fin d)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → DeltaGE (Dperm dA (d + 1) 1 n) (c / (n : ℝ)) := by
  obtain ⟨τ, hstate, hppt, hns⟩ := hτ
  obtain ⟨W, h₁, h₂, hbp, hneg⟩ := exists_witness_of_not_mem_Sep hstate hns
  exact ⟨-((W * τ).trace).re, by linarith, fun n hn =>
    perm_lower_of_witness τ W hstate hppt h₁ h₂ hbp n hn⟩

/-- **Proposition 6** (`prop:perm-one-sided`), second sentence: `Δ^perm_{1,n} = Θ(1/n)` when
`d_A ≥ 2`, `d_B ≥ 3` and `d_A (d_B - 1) > 6`. Proved from the two bounds above and the
existence of PPT-entangled states on `A ⊗ ℂ^{d_B - 1}`. -/
theorem prop_perm_one_sided (hCKMR : CKMR_TheoremII7') (hPPT : PPTEntanglementExists)
    (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 3 ≤ dB) (h6 : 6 < dA * (dB - 1)) :
    ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      DeltaGE (Dperm dA dB 1 n) (c / (n : ℝ)) ∧ DeltaLE (Dperm dA dB 1 n) (C / (n : ℝ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, dB = d + 1 := ⟨dB - 1, by omega⟩
  obtain ⟨C, hC⟩ := prop_perm_one_sided_upper hCKMR (d + 1)
  obtain ⟨c, hc, hlow⟩ :=
    prop_perm_one_sided_lower dA d (hPPT dA d hA (by omega) (by simpa using h6))
  exact ⟨c, C, hc, fun n hn => ⟨hlow n hn, hC dA n hn⟩⟩

/-- **Proposition 6** (`prop:perm-one-sided`), last clause: the same for `Δ^perm_{n,1}` when
`d_A ≥ 3`, `d_B ≥ 2` and `(d_A - 1) d_B > 6`. Proved from `prop_perm_one_sided` by exchanging
the two parties (`PPTBose.Exchange`). -/
theorem prop_perm_one_sided_symm (hCKMR : CKMR_TheoremII7') (hPPT : PPTEntanglementExists)
    (dA dB : ℕ) (hA : 3 ≤ dA) (hB : 2 ≤ dB) (h6 : 6 < (dA - 1) * dB) :
    ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      DeltaGE (Dperm dA dB n 1) (c / (n : ℝ)) ∧ DeltaLE (Dperm dA dB n 1) (C / (n : ℝ)) := by
  obtain ⟨c, C, hc, h⟩ :=
    prop_perm_one_sided hCKMR hPPT dB dA hB hA (by rwa [Nat.mul_comm] at h6)
  exact ⟨c, C, hc, fun n hn =>
    ⟨(h n hn).1.exch (fun ρ hρ => exch_mem_Dperm hρ),
      (h n hn).2.exch (fun ρ hρ => exch_mem_Dperm hρ)⟩⟩

/-! ## Conjecture 7 (`conj:perm-two-sided`) -/

/-- **Conjecture 7** (`conj:perm-two-sided`): in fixed local dimensions,
`Δ^perm_{a,b} = O(1/(ab))`. A proposition without proof. -/
def conj_perm_two_sided : Prop :=
  ∀ dA dB : ℕ, ∃ C : ℝ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    DeltaLE (Dperm dA dB a b) (C / ((a : ℝ) * (b : ℝ)))

/-! ## Theorem 8 (`thm:multipartite`) -/

section multipartite

variable {m : ℕ}

lemma MDeltaLE.mono {d : Fin m → ℕ} {D D' : Set (MOp₁ d)} {ε ε' : ℝ} (h : MDeltaLE D ε)
    (hD : D' ⊆ D) (hε : ε ≤ ε') : MDeltaLE D' ε' := DistLE.mono h hD hε

lemma MDeltaGE.mono {d : Fin m → ℕ} {D D' : Set (MOp₁ d)} {ε ε' : ℝ} (h : MDeltaGE D ε)
    (hD : D ⊆ D') (hε : ε' ≤ ε) : MDeltaGE D' ε' := DistGE.mono h hD hε

/-- **Theorem 8(i)** (`thm:multipartite`), Eq. (multi-sym-upper): `Δ^sym_k ≤ C_d/k_2` for
copy counts `1 ≤ k_1 ≤ ⋯ ≤ k_m`. Proved from Corollary 1 of Brandão and Christandl, with
`C_d = 4 ∑_i d_i`. -/
theorem thm_multipartite_sym_upper (hBC : BC_Corollary1) (m : ℕ) (hm : 2 ≤ m)
    (d : Fin m → ℕ) :
    ∃ C : ℝ, ∀ k : Fin m → ℕ, Monotone k → (∀ i, 1 ≤ k i) →
      MDeltaLE (MDsym d k) (C / (k ⟨1, hm⟩ : ℝ)) := by
  refine ⟨4 * ∑ i, (d i : ℝ), fun k hmono hk => ?_⟩
  refine (hBC m d k hk ⟨0, by omega⟩).mono subset_rfl ?_
  have hk1 : (0 : ℝ) < (k ⟨1, hm⟩ : ℝ) := by exact_mod_cast hk _
  rw [mul_div_assoc, Finset.sum_div]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), (d i : ℝ) / (k i : ℝ)
      ≤ ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), (d i : ℝ) / (k ⟨1, hm⟩ : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
        have hle : (⟨1, hm⟩ : Fin m) ≤ i := by
          rw [Fin.le_def]
          have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          show 1 ≤ i.val
          omega
        have hki : (k ⟨1, hm⟩ : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hmono hle
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk1 hki
    _ ≤ ∑ i, (d i : ℝ) / (k ⟨1, hm⟩ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun i _ _ => by positivity

/-- **Theorem 8(i)** (`thm:multipartite`), Eq. (multi-sym-lower): for every pair `i ≠ j` of
parties with `d_i, d_j ≥ 2`, `Δ^sym_k ≥ 1/(2 max(k_i, k_j) - 1)`. Proved as in the paper: the
two-party lower bound of Proposition 3 for the parties `i` and `j` (in the order with the
smaller copy count first), embedded into `m` parties by fixing product states on the other
parties (`mdeltaGE_sym_of_deltaGE` in `PPTBose.MultiLower`). -/
theorem thm_multipartite_sym_lower (m : ℕ) (d k : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i)
    (hk : ∀ i, 1 ≤ k i) (i j : Fin m) (hij : i ≠ j) (hi : 2 ≤ d i) (hj : 2 ≤ d j) :
    MDeltaGE (MDsym d k) (1 / (2 * max (k i : ℝ) (k j : ℝ) - 1)) := by
  rcases le_total (k i) (k j) with hle | hle
  · rw [max_eq_right (by exact_mod_cast hle : (k i : ℝ) ≤ k j)]
    exact mdeltaGE_sym_of_deltaGE d k hd hk i j hij
      (prop_bose_only_lower (d i) (d j) hi hj (k i) (k j) (hk i) hle)
  · rw [max_eq_left (by exact_mod_cast hle : (k j : ℝ) ≤ k i)]
    exact mdeltaGE_sym_of_deltaGE d k hd hk j i (Ne.symm hij)
      (prop_bose_only_lower (d j) (d i) hj hi (k j) (k i) (hk j) hle)

/-- **Theorem 8(ii)** (`thm:multipartite`), Eq. (multipartite-ppt):
`Δ^bal_k ≤ C'_d/(k_1² k_2²)` for copy counts `1 ≤ k_1 ≤ ⋯ ≤ k_m`. Proved as at the end of
Appendix A: if `k_1 = k_2 = 1`, every state is within distance `2` of a fully separable state
(`exists_msep_traceNorm_le_two`); otherwise at most the first party has a single copy,
Proposition 4 for `m` parties gives `D^bal_k ⊆ D^all_{k'}` with `k'_i = max(1, ⌊k_i/2⌋) ≥ k_i/3`
(`MDbal_subset_MDall_half` in `PPTBose.MultiReduction`), and Proposition 12 applies. Lemma 11
enters through Proposition 12 as the hypothesis `ZhaoGan_Lemma10_6`, which the statement
therefore carries in addition to `BC_Corollary2`. -/
theorem thm_multipartite_ppt_upper (hBC : BC_Corollary2) (hZG : ZhaoGan_Lemma10_6) (m : ℕ)
    (hm : 2 ≤ m) (d : Fin m → ℕ) :
    ∃ C : ℝ, ∀ k : Fin m → ℕ, Monotone k → (∀ i, 1 ≤ k i) →
      MDeltaLE (MDbal d k)
        (C / ((k ⟨0, by omega⟩ : ℝ) ^ 2 * (k ⟨1, hm⟩ : ℝ) ^ 2)) := by
  obtain ⟨C₀, hC₀⟩ := prop_all_cuts_upper hBC hZG m hm d
  obtain ⟨C', h2, hhalf⟩ := half_copy_bound C₀
  refine ⟨C', fun k hmono hk => ?_⟩
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, hm⟩
  have h01 : i0 ≤ i1 := Fin.le_iff_val_le_val.mpr (Nat.zero_le 1)
  rcases Nat.lt_or_ge (k i1) 2 with hk1 | hk1
  · have e1 : k i1 = 1 := by have := hk i1; omega
    have e0 : k i0 = 1 := by have := hk i0; have := hmono h01; omega
    intro ρ hρ
    obtain ⟨X, hX, -⟩ := hρ
    obtain ⟨σ, hσ, hle⟩ := exists_msep_traceNorm_le_two hX.isState
    refine ⟨σ, hσ, ?_⟩
    change traceNorm (ρ - σ) ≤ C' / ((k i0 : ℝ) ^ 2 * (k i1 : ℝ) ^ 2)
    simpa [e0, e1] using hle.trans h2
  · have honly : ∀ i, k i = 1 → i = i0 := by
      intro i hi
      by_contra hi0
      have hi1 : i1 ≤ i := Fin.le_iff_val_le_val.mpr (Nat.one_le_iff_ne_zero.mpr
        fun h => hi0 (Fin.ext h))
      have := hmono hi1
      omega
    let k' (i : Fin m) := max 1 (k i / 2)
    have hmono' : Monotone k' := fun i j hij =>
      max_le_max le_rfl (Nat.div_le_div_right (hmono hij))
    have hsub := MDbal_subset_MDall_half d k hk fun i j hi hj => (honly i hi).trans (honly j hj).symm
    exact (hC₀ k' hmono' (fun _ => le_max_left _ _)).mono hsub (hhalf _ _ (hk i0) (hk i1))

/-- **Theorem 8(ii)**, the inequality `Δ^all_k ≤ Δ^bal_k`: the bound of
`thm_multipartite_ppt_upper` holds for `D^all_k` as well. -/
theorem thm_multipartite_ppt_upper_all (hBC : BC_Corollary2) (hZG : ZhaoGan_Lemma10_6) (m : ℕ)
    (hm : 2 ≤ m) (d : Fin m → ℕ) :
    ∃ C : ℝ, ∀ k : Fin m → ℕ, Monotone k → (∀ i, 1 ≤ k i) →
      MDeltaLE (MDall d k)
        (C / ((k ⟨0, by omega⟩ : ℝ) ^ 2 * (k ⟨1, hm⟩ : ℝ) ^ 2)) := by
  obtain ⟨C, hC⟩ := thm_multipartite_ppt_upper hBC hZG m hm d
  exact ⟨C, fun k hmono hk => (hC k hmono hk).mono (MDall_subset_MDbal d k) le_rfl⟩

/-- **Theorem 8(ii)** (`thm:multipartite`), Eq. (multi-ppt-lower): with the constant `c` of
Theorem 1(ii), `Δ^all_k ≥ c/(k_i² k_j²)` for every pair `i ≠ j` of parties with
`d_i, d_j ≥ 2` and `d_i d_j > 6`. Proved as in the paper: the two-party lower bound of
Theorem 1(ii) for the parties `i` and `j`, embedded into `m` parties by fixing product states
on the other parties (`mdeltaGE_all_of_deltaGE` in `PPTBose.MultiLower`). -/
theorem thm_multipartite_ppt_lower (c : ℝ) (hc : MainLower c) (m : ℕ) (d k : Fin m → ℕ)
    (hd : ∀ i, 1 ≤ d i) (hk : ∀ i, 1 ≤ k i) (i j : Fin m) (hij : i ≠ j) (hi : 2 ≤ d i)
    (hj : 2 ≤ d j) (h6 : 6 < d i * d j) :
    MDeltaGE (MDall d k) (c / ((k i : ℝ) ^ 2 * (k j : ℝ) ^ 2)) :=
  mdeltaGE_all_of_deltaGE d k hd hk i j hij (hc.2 (d i) (d j) hi hj h6 (k i) (k j) (hk i) (hk j))

end multipartite

end PPTBose
