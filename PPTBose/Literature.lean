import PPTBose.AppendixLowerDefs
import PPTBose.AppendixUpperDefs
import PPTBose.Multipartite

/-!
# Results taken from the literature

The paper uses the following published theorems without proof. Each one is recorded here as a
proposition (`def … : Prop`), in the form in which the paper applies it, and appears as an
explicit hypothesis of every theorem of this development that depends on it. None of them is
an axiom, and none is proved here.

* `NOP_Corollary5`: Navascués, Owari, Plenio, Phys. Rev. A 80, 052306 (2009), Corollary 5,
  Eq. (16).
* `NOP_Theorem3`: the same paper, Theorem 3 with Corollary 5, Eq. (19).
* `BC_Corollary1`, `BC_Corollary2`: Brandão, Christandl, Phys. Rev. Lett. 109, 160502 (2012),
  Corollaries 1 and 2.
* `CKMR_TheoremII7'`: Christandl, König, Mitchison, Renner, Commun. Math. Phys. 273, 473
  (2007), Theorem II.7′.
* `PPTEntanglementExists`: existence of PPT-entangled states in all dimensions with
  `d_A, d_B ≥ 2` and `d_A d_B > 6` (P. Horodecki, Phys. Lett. A 232, 333 (1997), for `3 × 3`
  and `2 × 4`).
* `Fawzi_ChoiNotSOS`, `Fawzi_HaKyeNotSOS`: H. Fawzi, "The set of separable states has no finite
  semidefinite representation except in dimension 3 × 2", Commun. Math. Phys. 386, 1319
  (2021), Sec. 5 and Appendix A: the affine restrictions of the Choi form and of the Ha–Kye
  form used in Appendix B 2 of the paper are not sums of squares of real polynomials.
* `ZhaoGan_Lemma10_6`: Y. Zhao, T. Gan, "Sharp degree bounds for Putinar certificates in terms
  of the positivity margin via analytic sums of squares", arXiv:2610.26976v2 (2026),
  Lemma 10.6: the cubic sum-of-squares lemma, which is Lemma 11 of the paper.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

/-- **Navascués–Owari–Plenio, Corollary 5, Eq. (16).** Every state with a Bose-symmetric
extension to `n` copies of `B` is within trace-norm distance `2(d_B - 1)/(n + d_B - 1)` of a
separable state. -/
def NOP_Corollary5 : Prop :=
  ∀ dA dB n : ℕ, 1 ≤ n →
    DeltaLE (Dsym dA dB 1 n) (2 * ((dB : ℝ) - 1) / ((n : ℝ) + (dB : ℝ) - 1))

/-- **Navascués–Owari–Plenio, Theorem 3 with Corollary 5, Eq. (19).** Every state with a
Bose-symmetric extension to `n ≥ 2` copies of `B` that is PPT across the cut
`A B^{⌈n/2⌉} | B^{⌊n/2⌋}` is within trace-norm distance `g_n` of a separable state, where
`g_n = O(d_B²/n²)` is given by the largest zero of a Jacobi polynomial. Only the consequence
used in the paper is recorded: a bound `C/n²` with `C` independent of `n` (in the source `C`
depends on `d_B` only). In the notation of this development the set of such states is
`Dbal dA dB 1 n`. -/
def NOP_Theorem3 : Prop :=
  ∀ dA dB : ℕ, ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → DeltaLE (Dbal dA dB 1 n) (C / (n : ℝ) ^ 2)

/-- **Brandão–Christandl, Corollary 1.** A state with a Bose-symmetric extension to `k_i`
copies of each of `m` parties is within trace-norm distance `4 ∑_i d_i/k_i` of a fully
separable state, where the sum omits one party. The source omits the last party; since the
statement is symmetric under relabelling the parties, it is recorded for an arbitrary omitted
party `i₀`. -/
def BC_Corollary1 : Prop :=
  ∀ (m : ℕ) (d k : Fin m → ℕ), (∀ i, 1 ≤ k i) → ∀ i₀ : Fin m,
    MDeltaLE (MDsym d k) (4 * ∑ i ∈ Finset.univ.erase i₀, (d i : ℝ) / (k i : ℝ))

/-- **Brandão–Christandl, Corollary 2.** A state with a Bose-symmetric extension to `k_i`
copies of each of `m` parties that is PPT across every cut is within trace-norm distance
`O(∑_i d_i²/k_i²)` of a fully separable state, where the sum omits one party. Only the
consequence used in the paper is recorded: for fixed `m` and dimensions there is a constant
`C` with the bound `C ∑_{i ≠ i₀} 1/k_i²`. -/
def BC_Corollary2 : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), ∃ C : ℝ, ∀ k : Fin m → ℕ, (∀ i, 1 ≤ k i) → ∀ i₀ : Fin m,
    MDeltaLE (MDall d k) (C * ∑ i ∈ Finset.univ.erase i₀, 1 / (k i : ℝ) ^ 2)

/-- **Christandl–König–Mitchison–Renner, Theorem II.7′** for `k = 1`. If a state on
`A ⊗ B^{⊗n}` is invariant under permutations of the copies of `B`, its marginal on `A B_1` is
`ε`-close in trace distance, `ε = 2 d_B²/n`, to a mixture `∫ ξ_σ ⊗ σ dm(σ)`, which is a
separable state. The source measures the trace distance with the norm `½ Tr|·|`, so the trace
norm of the difference is at most `4 d_B²/n`. -/
def CKMR_TheoremII7' : Prop :=
  ∀ (dA dB n : ℕ) (ρ : Op₁ dA dB) (X : Op dA dB 1 n), IsPermExtension ρ X →
    ∃ σ ∈ Sep (Fin dA) (Fin dB), traceNorm (ρ - σ) ≤ 4 * (dB : ℝ) ^ 2 / (n : ℝ)

/-- **Existence of PPT-entangled states** whenever `d_A, d_B ≥ 2` and `d_A d_B > 6`. -/
def PPTEntanglementExists : Prop :=
  ∀ dA dB : ℕ, 2 ≤ dA → 2 ≤ dB → 6 < dA * dB → AdmitsPPTEntanglement (Fin dA) (Fin dB)

/-- **Fawzi, Sec. 5.** The affine restriction `(ξ, ζ) ↦ p_{W₃}((ξ₁, ξ₂, 1), (ζ₁, ζ₂, 1))` of
the Choi form is not a sum of squares of real polynomials. It is recorded in the form in which
the paper uses it: `ξ, ζ ∈ ℂ²`, and the polynomials are real polynomials in the real and
imaginary parts of the entries of `ξ` and `ζ`. (If the source is read for real `ξ, ζ`, this
form follows from it, because a sum of squares stays a sum of squares when the imaginary parts
are set to zero.) -/
def Fawzi_ChoiNotSOS : Prop :=
  ¬ ∃ (N : ℕ) (Pv : Fin N → RPoly 2 2), ∀ x : (Fin 2 → ℂ) × (Fin 2 → ℂ),
    pW choiW (Fin.snoc x.1 1 : Fin 3 → ℂ) (Fin.snoc x.2 1 : Fin 3 → ℂ) =
      ∑ j, MvPolynomial.eval (realCoords x.1 x.2) (Pv j) ^ 2

/-- **Fawzi, Appendix A.** The affine restriction `(ξ, ζ) ↦ p_{W_{4,2}}((1, ξ), (1, ζ))` of the
Ha–Kye form in the chart `u₁ = v₁ = 1`, with `ξ ∈ ℂ³` and `ζ ∈ ℂ`, is not a sum of squares of
real polynomials in the real and imaginary parts of the entries of `ξ` and `ζ`. -/
def Fawzi_HaKyeNotSOS : Prop :=
  ¬ ∃ (N : ℕ) (Pv : Fin N → RPoly 3 1), ∀ x : (Fin 3 → ℂ) × (Fin 1 → ℂ),
    pW haKyeW (Fin.cons 1 x.1 : Fin 4 → ℂ) (Fin.cons 1 x.2 : Fin 2 → ℂ) =
      ∑ j, MvPolynomial.eval (realCoords x.1 x.2) (Pv j) ^ 2

/-- **Zhao–Gan, Lemma 10.6** (the cubic sum-of-squares lemma; Lemma 11 of the paper, first
sentence). If `J` is a real polynomial of total degree at most `3` in `N ≥ 1` variables with
`J(t) ≥ -M ‖t‖⁴` for all `t ∈ ℝ^N`, where `M ≥ 0`, then `J(t) + C_N M ‖t‖⁴` with
`C_N = 6000 N⁶` is a sum of squares of polynomials of degree at most `2`. The paper cites this
lemma without proof. -/
def ZhaoGan_Lemma10_6 : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ J : MvPolynomial (Fin N) ℝ, J.totalDegree ≤ 3 → ∀ M : ℝ, 0 ≤ M →
    (∀ t : Fin N → ℝ, -M * (∑ i, t i ^ 2) ^ 2 ≤ MvPolynomial.eval t J) →
    ∃ (n : ℕ) (q : Fin n → MvPolynomial (Fin N) ℝ), (∀ j, (q j).totalDegree ≤ 2) ∧
      J + MvPolynomial.C (6000 * (N : ℝ) ^ 6 * M) * sqNormPoly N ^ 2 = ∑ j, q j ^ 2

end PPTBose
