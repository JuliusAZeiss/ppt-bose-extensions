import PPTBose.AppendixUpperDefs
import PPTBose.Literature
import PPTBose.Exchange
import PPTBose.Marginal
import PPTBose.Moment
import PPTBose.Reduction
import PPTBose.SphereKernels
import PPTBose.TraceDuality
import PPTBose.UpperBound
import PPTBose.MomentMulti
import PPTBose.MultiDuality
import PPTBose.UpperBoundMulti

/-!
# Appendix A (upper bounds)

Lemma 9 (`lem:moment`), Lemma 10 (`lem:kernels`), Lemma 11 (`lem:cubic`) and Proposition 12
(`prop:all-cuts-upper`).

* Lemma 9 is proved (`lem_moment`, from `moment_functional_multi` in `PPTBose.MomentMulti`).
  The two-party form used in the two-party proofs is `moment_functional_two`
  (`PPTBose.Moment`).
* Lemma 10 is proved (`lem_kernels`, from `kernels_exist` in `PPTBose.SphereKernels`).
* Lemma 11 is Lemma 10.6 of Zhao and Gan, which the paper cites without proof. It is the named
  hypothesis `ZhaoGan_Lemma10_6` (`PPTBose.Literature`), and `lem_cubic` is proved from it.
* Proposition 12 is proved (`prop_all_cuts_upper`), from Lemmas 9 and 10, the hypothesis
  `ZhaoGan_Lemma10_6` and, when the smallest copy count is below `m`, Corollary 2 of Brandão
  and Christandl (`BC_Corollary2`). The main estimate is `upper_core_multi` in
  `PPTBose.UpperBoundMulti`; the step from it to the trace norm is the duality
  `exists_msep_traceNorm_le` (`PPTBose.MultiDuality`). The two-party version
  `prop_all_cuts_upper_two` uses Theorem 3 of Navascués, Owari and Plenio (`NOP_Theorem3`) in
  place of Corollary 2 and holds for all copy counts `a, b ≥ 1`; its main estimate is
  `upper_core` (`PPTBose.UpperBound`).

## Encoding of polynomials

* Lemma 9 concerns polynomials in the entries of vectors `u_i ∈ A_i` and their conjugates.
  These are elements of `UPoly d = MvPolynomial (UVar d) ℂ`, where the variable
  `⟨i, Sum.inl c⟩` stands for the entry `u_{i,c}` and `⟨i, Sum.inr c⟩` for its conjugate.
  `partyDegree i f` is the combined degree `deg_i f`, `conjPoly` is complex conjugation, so
  that `conjPoly q * q` is `|q|²`, and `formPoly M` is `⟨u_1 ⊗ ⋯ ⊗ u_m| M |u_1 ⊗ ⋯ ⊗ u_m⟩`.
  For two parties the same objects are `BPoly`, `degA`, `degB`, `conjB` and `formPolyB`
  (`PPTBose.AppendixUpperDefs`).
* Lemmas 10 and 11 concern real polynomials: `Polynomial ℝ` in one variable and
  `MvPolynomial (Fin N) ℝ` in `N` variables.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

/-! ## Lemma 9 (`lem:moment`): the moment functional -/

section moment

variable {m : ℕ} {d k : Fin m → ℕ}

/-- **Lemma 9** (`lem:moment`). Let `X` be a density operator supported on
`⨂_i Sym^{k_i}(A_i)` with `(1,…,1)` marginal `ρ`. There is a linear functional `L = L_X`,
given on monomials as in `IsMomentFunctional`, such that

* (i) `L(1) = 1` and `L(⟨u_1 ⊗ ⋯ ⊗ u_m| M |u_1 ⊗ ⋯ ⊗ u_m⟩) = Tr(Mρ)` for every operator `M`;
* (ii) `L((‖u_i‖² - 1) g) = 0` whenever `deg_i g ≤ 2k_i - 2` and `deg_j g ≤ 2k_j` for `j ≠ i`;
* (iii) if `X^{T_S} ⪰ 0` for every cut `S`, then `L(|q|²) ≥ 0` whenever `deg_i q ≤ k_i` for
  all `i`.

The proof is `moment_functional_multi` (`PPTBose.MomentMulti`). -/
theorem lem_moment {ρ : MOp₁ d} {X : MOpN d k} (hX : IsMBoseExtension ρ X) :
    ∃ L : UPoly d →ₗ[ℂ] ℂ, IsMomentFunctional X L ∧
      (L 1 = 1 ∧ ∀ M : MOp₁ d, L (formPoly M) = (M * ρ).trace) ∧
      (∀ (i : Fin m) (g : UPoly d), partyDegree i g + 2 ≤ 2 * k i →
        (∀ j, j ≠ i → partyDegree j g ≤ 2 * k j) → L ((normSqPoly i - 1) * g) = 0) ∧
      ((∀ S : ∀ i, Finset (Fin (k i)), (mpT S X).PosSemidef) →
        ∀ q : UPoly d, (∀ i, partyDegree i q ≤ k i) → 0 ≤ L (conjPoly q * q)) :=
  moment_functional_multi hX

end moment

/-! ## Lemma 10 (`lem:kernels`): localization kernels on the sphere -/

section kernels

open MeasureTheory

/-- **Lemma 10** (`lem:kernels`). Let `D ≥ 2`. There is a constant `C(D)` such that for every
`l ≥ 0` there are a real polynomial `g_l` of degree at most `l`, a number `β_l` and
polynomials `h_{l,0}`, `h_{l,4}` on `ℝ^D` with: for `K_l(u,c) = g_l(u·c)²` and all unit
vectors `u`, `∫ K_l(u,c) dc = 1` and `∫ K_l(u,c) ‖u - c‖⁴ dc = β_l ≤ C(D)(l+1)^{-4}`; the
degree of `h_{l,0}` is at most `max(0, 2l - 2)`, `h_{0,0} = 0`, the degree of `h_{l,4}` is at
most `2l + 2`; and for all `u ∈ ℝ^D`, `∫ K_l(u,c) dc - 1 = (‖u‖² - 1) h_{l,0}(u)` and
`∫ K_l(u,c) ‖u - c‖⁴ dc - β_l = (‖u‖² - 1) h_{l,4}(u)`. Proved in `PPTBose.SphereKernels`
(Fejér kernels, rotation invariance of the sphere measure, and bounds for the measure of
caps). -/
theorem lem_kernels (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℝ, ∀ l : ℕ, ∃ (g : Polynomial ℝ) (β : ℝ) (h₀ h₄ : MvPolynomial (Fin D) ℝ),
      g.natDegree ≤ l ∧
      (∀ u : EuclideanSpace ℝ (Fin D), ‖u‖ = 1 → kernelMass D g u = 1) ∧
      (∀ u : EuclideanSpace ℝ (Fin D), ‖u‖ = 1 → kernelFourthMoment D g u = β) ∧
      β ≤ C * ((l : ℝ) + 1) ^ (-4 : ℤ) ∧
      h₀.totalDegree ≤ 2 * l - 2 ∧ (l = 0 → h₀ = 0) ∧ h₄.totalDegree ≤ 2 * l + 2 ∧
      (∀ u : EuclideanSpace ℝ (Fin D),
        kernelMass D g u - 1 = (‖u‖ ^ 2 - 1) * MvPolynomial.eval (fun i => u i) h₀) ∧
      (∀ u : EuclideanSpace ℝ (Fin D),
        kernelFourthMoment D g u - β = (‖u‖ ^ 2 - 1) * MvPolynomial.eval (fun i => u i) h₄) :=
  kernels_exist D hD

/-- Lemma 10 in the form used by the main estimate (`PPTBose.UpperBound`). -/
theorem kernelsStatement : KernelsStatement := fun D hD => kernels_exist D hD

end kernels

/-! ## Lemma 11 (`lem:cubic`): the cubic sum-of-squares lemma of Zhao and Gan -/

section cubic

/-- **Lemma 11** (`lem:cubic`), first sentence (Zhao–Gan, Lemma 10.6). If `J` is a real
polynomial of total degree at most `3` in `N` variables with `J(t) ≥ -M ‖t‖⁴` for all `t`,
where `M ≥ 0`, then `J(t) + C_N M ‖t‖⁴` with `C_N = 6000 N⁶` is a sum of squares of
polynomials of degree at most `2`. The paper cites this lemma without proof; it is the named
hypothesis `ZhaoGan_Lemma10_6` for `N ≥ 1`. For `N = 0`, a nonnegative constant is a square. -/
theorem lem_cubic (hZG : ZhaoGan_Lemma10_6) (N : ℕ) (J : MvPolynomial (Fin N) ℝ)
    (hJ : J.totalDegree ≤ 3) (M : ℝ) (hM : 0 ≤ M)
    (hlow : ∀ t : Fin N → ℝ, -M * (∑ i, t i ^ 2) ^ 2 ≤ MvPolynomial.eval t J) :
    ∃ (n : ℕ) (q : Fin n → MvPolynomial (Fin N) ℝ), (∀ j, (q j).totalDegree ≤ 2) ∧
      J + MvPolynomial.C (6000 * (N : ℝ) ^ 6 * M) * sqNormPoly N ^ 2 = ∑ j, q j ^ 2 := by
  simpa [sqNormPoly] using zhaoGan_gen hZG J hJ M hM hlow

/-- **Lemma 11** (`lem:cubic`), second sentence. A linear functional `Λ` that is nonnegative
on squares of polynomials of degree at most `2` satisfies `Λ(J) ≥ -C_N M Λ(‖t‖⁴)`. Proved
from `lem_cubic`. (The paper takes `Λ` on polynomials of degree at most `4`; only the values
of `Λ` on such polynomials enter the statement.) -/
theorem lem_cubic_functional (hZG : ZhaoGan_Lemma10_6) (N : ℕ) (J : MvPolynomial (Fin N) ℝ)
    (hJ : J.totalDegree ≤ 3) (M : ℝ) (hM : 0 ≤ M)
    (hlow : ∀ t : Fin N → ℝ, -M * (∑ i, t i ^ 2) ^ 2 ≤ MvPolynomial.eval t J)
    (Λ : MvPolynomial (Fin N) ℝ →ₗ[ℝ] ℝ)
    (hΛ : ∀ q : MvPolynomial (Fin N) ℝ, q.totalDegree ≤ 2 → 0 ≤ Λ (q ^ 2)) :
    -(6000 * (N : ℝ) ^ 6 * M) * Λ (sqNormPoly N ^ 2) ≤ Λ J := by
  obtain ⟨n, q, hq, hsos⟩ := lem_cubic hZG N J hJ M hM hlow
  have h1 : Λ (J + MvPolynomial.C (6000 * (N : ℝ) ^ 6 * M) * sqNormPoly N ^ 2) =
      ∑ j, Λ (q j ^ 2) := by rw [hsos, map_sum]
  have h2 : 0 ≤ ∑ j, Λ (q j ^ 2) := Finset.sum_nonneg fun j _ => hΛ _ (hq j)
  rw [map_add, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at h1
  linarith

private lemma square_mem_degree_four {N : ℕ} {q : MvPolynomial (Fin N) ℝ}
    (hq : q.totalDegree ≤ 2) : q ^ 2 ∈ MvPolynomial.restrictTotalDegree (Fin N) ℝ 4 :=
  (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    ((MvPolynomial.totalDegree_pow q 2).trans (Nat.mul_le_mul_left 2 hq))

/-- **Lemma 11**, dual inequality for a functional whose domain consists of the
polynomials of total degree at most four. -/
theorem lem_cubic_functional_truncated (hZG : ZhaoGan_Lemma10_6) (N : ℕ)
    (J : MvPolynomial (Fin N) ℝ) (hJ : J.totalDegree ≤ 3) (M : ℝ) (hM : 0 ≤ M)
    (hlow : ∀ t : Fin N → ℝ, -M * (∑ i, t i ^ 2) ^ 2 ≤ MvPolynomial.eval t J)
    (Λ : MvPolynomial.restrictTotalDegree (Fin N) ℝ 4 →ₗ[ℝ] ℝ)
    (hΛ : ∀ (q : MvPolynomial (Fin N) ℝ) (hq : q.totalDegree ≤ 2),
      0 ≤ Λ ⟨q ^ 2, square_mem_degree_four hq⟩) :
    -(6000 * (N : ℝ) ^ 6 * M) *
        Λ ⟨sqNormPoly N ^ 2, square_mem_degree_four (totalDegree_sqNormPoly N)⟩ ≤
      Λ ⟨J, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hJ.trans (by decide))⟩ := by
  obtain ⟨L, hL⟩ := Λ.exists_extend
  have agree (p : MvPolynomial (Fin N) ℝ) (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin N) ℝ 4) :
      L p = Λ ⟨p, hp⟩ := LinearMap.congr_fun hL ⟨p, hp⟩
  rw [← agree, ← agree]
  apply lem_cubic_functional hZG N J hJ M hM hlow L
  intro q hq
  rw [agree _ (square_mem_degree_four hq)]
  exact hΛ q hq

end cubic

/-! ## Proposition 12 (`prop:all-cuts-upper`) -/

/-- Relabelling the single copy of every party does not change the trace. -/
lemma trace_submatrix_unit {m : ℕ} {d : Fin m → ℕ}
    (Y : Matrix (∀ i : Fin m, Unit → Fin (d i)) (∀ i : Fin m, Unit → Fin (d i)) ℂ) :
    (Y.submatrix (fun (p : ∀ i, Fin (d i)) (i : Fin m) (_ : Unit) => p i)
      (fun (p : ∀ i, Fin (d i)) (i : Fin m) (_ : Unit) => p i)).trace = Y.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp (Equiv.piCongrRight fun i => (Equiv.funUnique Unit (Fin (d i))).symm)
    (fun q => Y q q)

/-- The marginal `ρ` of a Bose-symmetric extension for `m` parties is a state. -/
lemma IsMBoseExtension.isState {m : ℕ} {d k : Fin m → ℕ} {ρ : MOp₁ d} {X : MOpN d k}
    (hX : IsMBoseExtension ρ X) : IsState ρ := by
  rw [← hX.marginal_eq]
  refine ⟨(PPTBose.mptrace_posSemidef _ hX.state.1).submatrix _, ?_⟩
  unfold mmarginal
  rw [trace_submatrix_unit, PPTBose.trace_mptrace, hX.state.2]

/-- **Proposition 12** (`prop:all-cuts-upper`). Fix `m ≥ 2` and the dimensions `d`. There is a
constant `C_d` such that for copy counts `1 ≤ k_1 ≤ ⋯ ≤ k_m`, every state with an extension
supported on `⨂_i Sym^{k_i}(A_i)` that is PPT across every cut is within trace-norm distance
`C_d/(k_1² k_2²)` of a fully separable state. The proof is that of the paper: Corollary 2 of
Brandão and Christandl when `k_1 < m`, and otherwise Lemmas 9 and 10, the main estimate
`upper_core_multi` and trace-norm duality. Lemma 11 enters as the hypothesis
`ZhaoGan_Lemma10_6`, which the statement therefore carries in addition to `BC_Corollary2`. -/
theorem prop_all_cuts_upper (hBC : BC_Corollary2) (hZG : ZhaoGan_Lemma10_6) (m : ℕ)
    (hm : 2 ≤ m) (d : Fin m → ℕ) :
    ∃ C : ℝ, ∀ k : Fin m → ℕ, Monotone k → (∀ i, 1 ≤ k i) →
      MDeltaLE (MDall d k)
        (C / ((k ⟨0, by omega⟩ : ℝ) ^ 2 * (k ⟨1, hm⟩ : ℝ) ^ 2)) := by
  by_cases hd : ∀ i, 1 ≤ d i
  · obtain ⟨C₁, hC₁, h₁⟩ := upper_core_multi hZG kernelsStatement hm hd
    obtain ⟨C₂, h₂⟩ := hBC m d
    refine ⟨2 * C₁ + |C₂| * (m : ℝ) ^ 3, fun k hk hk1 => ?_⟩
    set i0 : Fin m := ⟨0, by omega⟩ with hi0
    set i1 : Fin m := ⟨1, hm⟩ with hi1
    have hapos : (0 : ℝ) < (k i0 : ℝ) := by
      have := hk1 i0
      exact_mod_cast (show 0 < k i0 by omega)
    have hbpos : (0 : ℝ) < (k i1 : ℝ) := by
      have := hk1 i1
      exact_mod_cast (show 0 < k i1 by omega)
    have hX4 : (0 : ℝ) < (k i0 : ℝ) ^ 2 * (k i1 : ℝ) ^ 2 := by positivity
    have hm3 : (0 : ℝ) ≤ |C₂| * (m : ℝ) ^ 3 := mul_nonneg (abs_nonneg _) (by positivity)
    by_cases hk0 : m ≤ k i0
    · -- the main estimate
      have hkm : ∀ i, m ≤ k i := fun i =>
        le_trans hk0 (hk (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
      intro ρ hρ
      obtain ⟨X, hX, hall⟩ := hρ
      obtain ⟨L, -, ⟨hL1, hLM⟩, hn, hpos⟩ := moment_functional_multi hX
      have hLp : MMomentProps k L := ⟨hn, hpos hall⟩
      have hε : 0 ≤ C₁ / ((k i0 : ℝ) ^ 2 * (k i1 : ℝ) ^ 2) := div_nonneg hC₁ hX4.le
      obtain ⟨σ, hσ, hle⟩ := exists_msep_traceNorm_le hX.isState hε
        fun W h1 h2 hbp => h₁ k hk hkm ρ L hL1 hLM hLp W h1 h2 hbp
      refine ⟨σ, hσ, hle.trans ?_⟩
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hX4.le
    · -- Corollary 2 of Brandão and Christandl, omitting the first party
      push_neg at hk0
      refine DistLE.mono (h₂ k hk1 i0) subset_rfl ?_
      have hS : ∑ i ∈ Finset.univ.erase i0, 1 / (k i : ℝ) ^ 2 ≤
          ∑ i ∈ Finset.univ.erase i0, 1 / (k i1 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i hi => by
          have hi' := Finset.ne_of_mem_erase hi
          have hle : k i1 ≤ k i := hk (Fin.le_iff_val_le_val.mpr (by
            have : i.val ≠ 0 := fun h => hi' (Fin.ext h)
            show 1 ≤ i.val
            omega))
          have : (k i1 : ℝ) ≤ k i := by exact_mod_cast hle
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hbpos.le this 2)
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hS
      set S := ∑ i ∈ Finset.univ.erase i0, 1 / (k i : ℝ) ^ 2 with hSdef
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
      have hm1 : ((m - 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le m 1)
      have hk0' : (k i0 : ℝ) ≤ m := by exact_mod_cast hk0.le
      have hSk : S * (k i1 : ℝ) ^ 2 ≤ m := by
        have h := mul_le_mul_of_nonneg_right hS (sq_nonneg (k i1 : ℝ))
        rw [mul_assoc, one_div, inv_mul_cancel₀ (by positivity), mul_one] at h
        linarith
      have hk02 : (k i0 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hapos.le hk0' 2
      have hT : S * ((k i0 : ℝ) ^ 2 * (k i1 : ℝ) ^ 2) ≤ (m : ℝ) ^ 3 := by
        calc S * ((k i0 : ℝ) ^ 2 * (k i1 : ℝ) ^ 2) = (S * (k i1 : ℝ) ^ 2) * (k i0 : ℝ) ^ 2 := by
              ring
          _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul hSk hk02 (by positivity) (by positivity)
          _ = (m : ℝ) ^ 3 := by ring
      have hT0 : 0 ≤ S * ((k i0 : ℝ) ^ 2 * (k i1 : ℝ) ^ 2) := by positivity
      have h3 : C₂ * S * ((k i0 : ℝ) ^ 2 * (k i1 : ℝ) ^ 2) ≤ |C₂| * (m : ℝ) ^ 3 := by
        rw [mul_assoc]
        calc C₂ * (S * ((k i0 : ℝ) ^ 2 * (k i1 : ℝ) ^ 2))
            ≤ |C₂| * (S * ((k i0 : ℝ) ^ 2 * (k i1 : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right (le_abs_self C₂) hT0
          _ ≤ |C₂| * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hT (abs_nonneg C₂)
      rw [le_div_iff₀ hX4]
      linarith
  · -- some party has dimension `0`: there are no states
    refine ⟨0, fun k _ _ ρ hρ => ?_⟩
    obtain ⟨X, hX, -⟩ := hρ
    exfalso
    have h := hX.isState.2
    push_neg at hd
    obtain ⟨i, hi⟩ := hd
    have hi0 : d i = 0 := by omega
    have : IsEmpty (Fin (d i)) := by rw [hi0]; infer_instance
    have hempty : IsEmpty (∀ i, Fin (d i)) := isEmpty_pi.mpr ⟨i, this⟩
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at h
    exact zero_ne_one h

/-! ## Proposition 12 for two parties -/

section twoParties

variable {dA dB a b : ℕ}

/-- The marginal `ρ` of a Bose-symmetric extension is a state. -/
lemma IsBoseExtension.isState {ρ : Op₁ dA dB} {X : Op dA dB a b} (hX : IsBoseExtension ρ X) :
    IsState ρ := by
  rw [← hX.marginal_eq]
  exact ⟨marginal_posSemidef _ _ hX.state.1, by rw [trace_marginal, hX.state.2]⟩

/-- Every state is within trace-norm distance `2` of a separable state. -/
lemma exists_sep_traceNorm_le_two {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsState ρ) :
    ∃ σ ∈ Sep α β, traceNorm (ρ - σ) ≤ 2 := by
  have h := exists_sep_traceNorm_le hρ (ε := 1) zero_le_one fun W h1 h2 _ => by
    have := abs_re_trace_mul_le_of_isState (c := 1) hρ (by simpa using h1) (by simpa using h2)
    exact (abs_le.mp this).1
  simpa using h

/-- Proposition 12 for two parties with `2 ≤ a ≤ b`: Lemmas 9 and 10, the main estimate
`upper_core` and trace-norm duality. -/
theorem all_cuts_upper_two_le (hZG : ZhaoGan_Lemma10_6) (dA dB : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      DeltaLE (Dall dA dB a b) (C / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) := by
  by_cases hd : 1 ≤ dA ∧ 1 ≤ dB
  · obtain ⟨C, hC0, hC⟩ := upper_core hZG kernelsStatement dA dB hd.1 hd.2
    refine ⟨2 * C, by positivity, fun a b ha hab ρ hρ => ?_⟩
    obtain ⟨X, hX, hall⟩ := hρ
    obtain ⟨L, -, ⟨hL1, hLM⟩, hnA, hnB, hpos⟩ := moment_functional_two hX
    have hLp : MomentProps a b L := ⟨hnA, hnB, hpos hall⟩
    have hε : 0 ≤ C / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) := by positivity
    obtain ⟨σ, hσ, hle⟩ := exists_sep_traceNorm_le hX.isState hε
      fun W h1 h2 hbp => hC a b ha hab ρ L hL1 hLM hLp W h1 h2 hbp
    exact ⟨σ, hσ, by rwa [mul_div_assoc]⟩
  · refine ⟨0, le_rfl, fun a b _ _ ρ hρ => ?_⟩
    obtain ⟨X, hX, -⟩ := hρ
    exfalso
    have h := hX.isState.2
    have hempty : IsEmpty (Fin dA × Fin dB) := by
      rcases not_and_or.mp hd with h | h
      · have : dA = 0 := by omega
        subst this; infer_instance
      · have : dB = 0 := by omega
        subst this; infer_instance
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at h
    exact zero_ne_one h

/-- **Proposition 12 for two parties** (`prop:all-cuts-upper` with `m = 2`). For all local
dimensions there is a constant `C` such that every state with an `(a,b)` Bose-symmetric
extension that is PPT across every cut is within trace-norm distance `C/(a² b²)` of a
separable state, for all `a, b ≥ 1`. The proof is that of the paper: when one party has a
single copy, Theorem 3 of Navascués, Owari and Plenio (which is Corollary 2 of Brandão and
Christandl for `m = 2`); otherwise the main estimate, for `a > b` after exchanging the
parties. Lemma 11 enters as the hypothesis `ZhaoGan_Lemma10_6`. -/
theorem prop_all_cuts_upper_two (hNOP : NOP_Theorem3) (hZG : ZhaoGan_Lemma10_6) (dA dB : ℕ) :
    ∃ C : ℝ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      DeltaLE (Dall dA dB a b) (C / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := all_cuts_upper_two_le hZG dA dB
  obtain ⟨C₂, hC₂, h₂⟩ := all_cuts_upper_two_le hZG dB dA
  obtain ⟨N₁, hN₁⟩ := hNOP dA dB
  obtain ⟨N₂, hN₂⟩ := hNOP dB dA
  have hN₁' := le_abs_self N₁
  have hN₂' := le_abs_self N₂
  have hN₁'' := abs_nonneg N₁
  have hN₂'' := abs_nonneg N₂
  refine ⟨C₁ + C₂ + |N₁| + |N₂| + 2, fun a b ha hb => ?_⟩
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hX : (0 : ℝ) < (a : ℝ) ^ 2 * (b : ℝ) ^ 2 := by positivity
  have mono : ∀ c : ℝ, c ≤ C₁ + C₂ + |N₁| + |N₂| + 2 →
      c / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) ≤ (C₁ + C₂ + |N₁| + |N₂| + 2) / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) :=
    fun c hc => div_le_div_of_nonneg_right hc hX.le
  rcases Nat.lt_or_ge a 2 with ha2 | ha2 <;> rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · -- one copy of each party: the trivial bound `2`
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    intro ρ hρ
    obtain ⟨X, hX', -⟩ := hρ
    obtain ⟨σ, hσ, hle⟩ := exists_sep_traceNorm_le_two hX'.isState
    refine ⟨σ, hσ, hle.trans ?_⟩
    norm_num
    linarith
  · -- one copy of `A`: Navascués, Owari and Plenio
    obtain rfl : a = 1 := by omega
    refine DistLE.mono (hN₁ b hb2) (Dall_subset_Dbal dA dB 1 b) ?_
    have := mono N₁ (by linarith)
    simpa using this
  · -- one copy of `B`: exchange the parties
    obtain rfl : b = 1 := by omega
    have h : DeltaLE (Dall dA dB a 1) (N₂ / (a : ℝ) ^ 2) :=
      DeltaLE.exch (hN₂ a ha2) fun ρ hρ => Dall_subset_Dbal dB dA 1 a (exch_mem_Dall hρ)
    refine DistLE.mono h subset_rfl ?_
    have := mono N₂ (by linarith)
    simpa using this
  · rcases le_total a b with hab | hab
    · exact DistLE.mono (h₁ a b ha2 hab) subset_rfl (mono _ (by linarith))
    · have h : DeltaLE (Dall dA dB a b) (C₂ / ((b : ℝ) ^ 2 * (a : ℝ) ^ 2)) :=
        DeltaLE.exch (h₂ b a hb2 hab) fun ρ hρ => exch_mem_Dall hρ
      refine DistLE.mono h subset_rfl ?_
      rw [mul_comm ((b : ℝ) ^ 2)]
      exact mono _ (by linarith)

end twoParties

end PPTBose
