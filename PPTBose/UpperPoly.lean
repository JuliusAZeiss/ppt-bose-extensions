import Mathlib.Data.Finsupp.Weight
import PPTBose.AppendixUpperDefs
import PPTBose.DualityPoly

/-!
# Polynomial tools for the upper bound (Appendix A)

Tools for the proof of Proposition 12 for two parties.

* `wdeg w f`: the degree of `f` for a weight `w` of the variables, with the usual rules. The
  degrees `degA`, `degB` of `PPTBose.AppendixUpperDefs` and the total degree are of this form
  (`degA_eq_wdeg`, `degB_eq_wdeg`, `totalDegree_eq_wdeg`), and `wdeg_aeval_le` bounds the degree
  of the image of a polynomial under a substitution of the variables.
* `conjB` is a ring homomorphism (`conjBHom`).
* `embR`: a real polynomial in the real and imaginary parts of the entries of `u` and `v` as a
  polynomial in the entries of `u`, `v` and their conjugates, with `Re u_i = (u_i + ū_i)/2` and
  `Im u_i = (u_i - ū_i)/(2i)`; `toReal` goes back, and `embR (reP (toReal G)) = G` when `G` is
  invariant under conjugation (`embR_reP_toReal`).
-/

open scoped ComplexOrder
open Matrix MvPolynomial

noncomputable section

namespace PPTBose

/-! ### Weighted degrees -/

section wdeg

variable {σ τ : Type*} {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The degree of `f` when the variable `i` has weight `w i`. -/
def wdeg (w : σ → ℕ) (f : MvPolynomial σ R) : ℕ := f.support.sup fun s => Finsupp.weight w s

lemma wdeg_le_iff (w : σ → ℕ) (f : MvPolynomial σ R) (n : ℕ) :
    wdeg w f ≤ n ↔ ∀ s ∈ f.support, Finsupp.weight w s ≤ n := Finset.sup_le_iff

lemma weight_le_wdeg (w : σ → ℕ) {f : MvPolynomial σ R} {s : σ →₀ ℕ} (hs : s ∈ f.support) :
    Finsupp.weight w s ≤ wdeg w f :=
  Finset.le_sup (f := fun s => Finsupp.weight w s) hs

@[simp] lemma wdeg_zero (w : σ → ℕ) : wdeg w (0 : MvPolynomial σ R) = 0 := by
  simp [wdeg]

lemma wdeg_monomial_le (w : σ → ℕ) (s : σ →₀ ℕ) (r : R) :
    wdeg w (monomial s r) ≤ Finsupp.weight w s := by
  rw [wdeg_le_iff]
  intro t ht
  have := Finset.mem_singleton.mp (support_monomial_subset ht)
  rw [this]

@[simp] lemma wdeg_C (w : σ → ℕ) (r : R) : wdeg w (C r : MvPolynomial σ R) = 0 := by
  have h := wdeg_monomial_le w (0 : σ →₀ ℕ) r
  rw [map_zero] at h
  exact Nat.le_zero.mp h

@[simp] lemma wdeg_one (w : σ → ℕ) : wdeg w (1 : MvPolynomial σ R) = 0 := wdeg_C w 1

lemma wdeg_X_le (w : σ → ℕ) (i : σ) : wdeg w (X i : MvPolynomial σ R) ≤ w i := by
  have h := wdeg_monomial_le w (Finsupp.single i 1) (1 : R)
  rwa [Finsupp.weight_single, one_smul] at h

lemma wdeg_add_le (w : σ → ℕ) (f g : MvPolynomial σ R) :
    wdeg w (f + g) ≤ max (wdeg w f) (wdeg w g) := by
  classical
  rw [wdeg_le_iff]
  intro s hs
  rcases Finset.mem_union.mp (support_add hs) with h | h
  · exact (weight_le_wdeg w h).trans (le_max_left _ _)
  · exact (weight_le_wdeg w h).trans (le_max_right _ _)

lemma wdeg_add_le_of (w : σ → ℕ) {f g : MvPolynomial σ R} {n : ℕ} (hf : wdeg w f ≤ n)
    (hg : wdeg w g ≤ n) : wdeg w (f + g) ≤ n :=
  (wdeg_add_le w f g).trans (max_le hf hg)

lemma wdeg_sum_le (w : σ → ℕ) {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) (n : ℕ)
    (h : ∀ i ∈ s, wdeg w (f i) ≤ n) : wdeg w (∑ i ∈ s, f i) ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact wdeg_add_le_of w (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma wdeg_mul_le (w : σ → ℕ) (f g : MvPolynomial σ R) :
    wdeg w (f * g) ≤ wdeg w f + wdeg w g := by
  classical
  rw [wdeg_le_iff]
  intro s hs
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul f g hs)
  rw [map_add]
  exact add_le_add (weight_le_wdeg w hx) (weight_le_wdeg w hy)

lemma wdeg_mul_le_of (w : σ → ℕ) {f g : MvPolynomial σ R} {m n : ℕ} (hf : wdeg w f ≤ m)
    (hg : wdeg w g ≤ n) : wdeg w (f * g) ≤ m + n :=
  (wdeg_mul_le w f g).trans (add_le_add hf hg)

lemma wdeg_pow_le (w : σ → ℕ) (f : MvPolynomial σ R) (k : ℕ) :
    wdeg w (f ^ k) ≤ k * wdeg w f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc wdeg w (f ^ k * f) ≤ wdeg w (f ^ k) + wdeg w f := wdeg_mul_le w _ _
      _ ≤ k * wdeg w f + wdeg w f := Nat.add_le_add_right ih _
      _ = (k + 1) * wdeg w f := by ring

lemma wdeg_prod_le (w : σ → ℕ) {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    wdeg w (∏ i ∈ s, f i) ≤ ∑ i ∈ s, wdeg w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (wdeg_mul_le w _ _).trans (Nat.add_le_add_left ih _)

lemma wdeg_C_mul_le (w : σ → ℕ) (r : R) (f : MvPolynomial σ R) :
    wdeg w (C r * f) ≤ wdeg w f := by
  have h := wdeg_mul_le w (C r) f
  rwa [wdeg_C, zero_add] at h

/-- The degree of the image of `f` under the substitution `i ↦ F i`. -/
lemma wdeg_aeval_le [Algebra R S] (w : σ → ℕ) (w' : τ → ℕ) (F : τ → MvPolynomial σ S)
    (hF : ∀ k, wdeg w (F k) ≤ w' k) (f : MvPolynomial τ R) :
    wdeg w (aeval F f) ≤ wdeg w' f := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine wdeg_sum_le w _ _ _ fun s hs => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (wdeg_C_mul_le w _ _).trans ?_
  refine le_trans ?_ (weight_le_wdeg w' hs)
  rw [Finsupp.weight_apply]
  unfold Finsupp.prod Finsupp.sum
  refine (wdeg_prod_le w _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (wdeg_pow_le w _ _).trans ?_
  show s i * wdeg w (F i) ≤ s i * w' i
  exact Nat.mul_le_mul_left _ (hF i)

lemma totalDegree_eq_wdeg (f : MvPolynomial σ R) :
    f.totalDegree = wdeg (fun _ => 1) f := by
  unfold totalDegree wdeg
  refine congrArg _ (funext fun s => ?_)
  rw [Finsupp.weight_apply]
  simp [Finsupp.sum]

end wdeg

section wdegRing

variable {σ : Type*} {R : Type*} [CommRing R]

@[simp] lemma wdeg_neg (w : σ → ℕ) (f : MvPolynomial σ R) : wdeg w (-f) = wdeg w f := by
  unfold wdeg
  rw [support_neg]

lemma wdeg_sub_le_of (w : σ → ℕ) {f g : MvPolynomial σ R} {n : ℕ} (hf : wdeg w f ≤ n)
    (hg : wdeg w g ≤ n) : wdeg w (f - g) ≤ n := by
  rw [sub_eq_add_neg]
  exact wdeg_add_le_of w hf (by rwa [wdeg_neg])

end wdegRing

/-! ### The degrees `degA` and `degB` -/

section deg

variable {dA dB : ℕ}

/-- Weight `1` on the variables `u_i`, `ū_i` and `0` on `v_j`, `v̄_j`. -/
def wtA (dA dB : ℕ) : BVar dA dB → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

/-- Weight `0` on the variables `u_i`, `ū_i` and `1` on `v_j`, `v̄_j`. -/
def wtB (dA dB : ℕ) : BVar dA dB → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

lemma weight_wtA (s : BVar dA dB →₀ ℕ) :
    Finsupp.weight (wtA dA dB) s = ∑ x : Fin dA ⊕ Fin dA, s (Sum.inl x) := by
  rw [Finsupp.weight_apply,
    Finsupp.sum_fintype s (fun i c => c • wtA dA dB i) (fun i => zero_smul ℕ _),
    Fintype.sum_sum_type]
  simp [wtA]

lemma weight_wtB (s : BVar dA dB →₀ ℕ) :
    Finsupp.weight (wtB dA dB) s = ∑ y : Fin dB ⊕ Fin dB, s (Sum.inr y) := by
  rw [Finsupp.weight_apply,
    Finsupp.sum_fintype s (fun i c => c • wtB dA dB i) (fun i => zero_smul ℕ _),
    Fintype.sum_sum_type]
  simp [wtB]

lemma degA_eq_wdeg (f : BPoly dA dB) : degA f = wdeg (wtA dA dB) f := by
  unfold degA wdeg
  exact congrArg _ (funext fun s => (weight_wtA s).symm)

lemma degB_eq_wdeg (f : BPoly dA dB) : degB f = wdeg (wtB dA dB) f := by
  unfold degB wdeg
  exact congrArg _ (funext fun s => (weight_wtB s).symm)

end deg

/-! ### Conjugation -/

section conj

variable {dA dB : ℕ}

/-- Complex conjugation of polynomials as a ring homomorphism. -/
def conjBHom : BPoly dA dB →+* BPoly dA dB :=
  (rename (Sum.map Sum.swap Sum.swap) : BPoly dA dB →ₐ[ℂ] BPoly dA dB).toRingHom.comp
    (map (starRingEnd ℂ))

lemma conjB_eq (f : BPoly dA dB) : conjB f = conjBHom f := rfl

lemma conjB_mul (f g : BPoly dA dB) : conjB (f * g) = conjB f * conjB g := by
  simp only [conjB_eq, map_mul]

lemma conjB_add (f g : BPoly dA dB) : conjB (f + g) = conjB f + conjB g := by
  simp only [conjB_eq, map_add]

lemma conjB_sub (f g : BPoly dA dB) : conjB (f - g) = conjB f - conjB g := by
  simp only [conjB_eq, map_sub]

lemma conjB_neg (f : BPoly dA dB) : conjB (-f) = -conjB f := by
  simp only [conjB_eq, map_neg]

lemma conjB_pow (f : BPoly dA dB) (k : ℕ) : conjB (f ^ k) = conjB f ^ k := by
  simp only [conjB_eq, map_pow]

lemma conjB_sum {ι : Type*} (s : Finset ι) (f : ι → BPoly dA dB) :
    conjB (∑ i ∈ s, f i) = ∑ i ∈ s, conjB (f i) := by
  simp only [conjB_eq, map_sum]

lemma conjB_C (z : ℂ) : conjB (C z : BPoly dA dB) = C (star z) := by
  simp [conjB]

lemma conjB_one : conjB (1 : BPoly dA dB) = 1 := by
  simp only [conjB_eq, map_one]

lemma conjB_polU (i : Fin dA) : conjB (polU i : BPoly dA dB) = polUbar i := by
  simp [conjB, polU, polUbar]

lemma conjB_polUbar (i : Fin dA) : conjB (polUbar i : BPoly dA dB) = polU i := by
  simp [conjB, polU, polUbar]

lemma conjB_polV (j : Fin dB) : conjB (polV j : BPoly dA dB) = polVbar j := by
  simp [conjB, polV, polVbar]

lemma conjB_polVbar (j : Fin dB) : conjB (polVbar j : BPoly dA dB) = polV j := by
  simp [conjB, polV, polVbar]

end conj

/-! ### Real and imaginary parts of the entries as polynomials -/

section real

variable {dA dB : ℕ}

/-- `Re u_i = (u_i + ū_i)/2`. -/
def reA (i : Fin dA) : BPoly dA dB := C (1 / 2 : ℂ) * (polU i + polUbar i)

/-- `Im u_i = (u_i - ū_i)/(2i)`. -/
def imA (i : Fin dA) : BPoly dA dB := C (-Complex.I / 2 : ℂ) * (polU i - polUbar i)

/-- `Re v_j = (v_j + v̄_j)/2`. -/
def reB (j : Fin dB) : BPoly dA dB := C (1 / 2 : ℂ) * (polV j + polVbar j)

/-- `Im v_j = (v_j - v̄_j)/(2i)`. -/
def imB (j : Fin dB) : BPoly dA dB := C (-Complex.I / 2 : ℂ) * (polV j - polVbar j)

/-- The polynomials `Re u_i`, `Im u_i`, `Re v_j`, `Im v_j`, indexed by the real variables. -/
def realGen (dA dB : ℕ) : RVar dA dB → BPoly dA dB :=
  Sum.elim (Sum.elim reA imA) (Sum.elim reB imB)

/-- A real polynomial in the real and imaginary parts of the entries of `u` and `v`, as a
polynomial in the entries of `u`, `v` and their conjugates. -/
def embR : RPoly dA dB →ₐ[ℝ] BPoly dA dB := aeval (realGen dA dB)

/-- The same map for polynomials with complex coefficients. -/
def embRC : MvPolynomial (RVar dA dB) ℂ →ₐ[ℂ] BPoly dA dB := aeval (realGen dA dB)

/-- A real polynomial in the real coordinates of `u ∈ ℂ^{d_A} = ℝ^{2 d_A}` alone. -/
def embA : MvPolynomial (Fin (dA + dA)) ℝ →ₐ[ℝ] BPoly dA dB :=
  aeval fun k => Sum.elim reA imA (finSumFinEquiv.symm k)

/-- A real polynomial in the real coordinates of `v ∈ ℂ^{d_B} = ℝ^{2 d_B}` alone. -/
def embB : MvPolynomial (Fin (dB + dB)) ℝ →ₐ[ℝ] BPoly dA dB :=
  aeval fun k => Sum.elim reB imB (finSumFinEquiv.symm k)

/-- A polynomial in the entries of `u`, `v` and their conjugates as a polynomial with complex
coefficients in the real and imaginary parts: `u_i = Re u_i + i Im u_i`,
`ū_i = Re u_i - i Im u_i`. -/
def toReal : BPoly dA dB →ₐ[ℂ] MvPolynomial (RVar dA dB) ℂ :=
  aeval (Sum.elim (Sum.elim (fun i => linA Complex.I i) (fun i => linA (-Complex.I) i))
    (Sum.elim (fun j => linB Complex.I j) (fun j => linB (-Complex.I) j)))

lemma C_half_mul_two : (C (1 / 2 : ℂ) : BPoly dA dB) * 2 = 1 := by
  have h : (C (1 / 2 : ℂ) : BPoly dA dB) * C 2 = 1 := by
    rw [← C_mul]
    norm_num
  simpa using h

lemma conjB_reA (i : Fin dA) : conjB (reA i : BPoly dA dB) = reA i := by
  simp only [reA, conjB_mul, conjB_C, conjB_add, conjB_polU, conjB_polUbar]
  rw [show star (1 / 2 : ℂ) = 1 / 2 by simp, add_comm]

lemma conjB_reB (j : Fin dB) : conjB (reB j : BPoly dA dB) = reB j := by
  simp only [reB, conjB_mul, conjB_C, conjB_add, conjB_polV, conjB_polVbar]
  rw [show star (1 / 2 : ℂ) = 1 / 2 by simp, add_comm]

lemma star_neg_I_div_two : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by
  simp

lemma conjB_imA (i : Fin dA) : conjB (imA i : BPoly dA dB) = imA i := by
  simp only [imA, conjB_mul, conjB_C, conjB_sub, conjB_polU, conjB_polUbar, star_neg_I_div_two]
  rw [neg_div, C_neg]
  ring

lemma conjB_imB (j : Fin dB) : conjB (imB j : BPoly dA dB) = imB j := by
  simp only [imB, conjB_mul, conjB_C, conjB_sub, conjB_polV, conjB_polVbar, star_neg_I_div_two]
  rw [neg_div, C_neg]
  ring

lemma conjB_realGen (x : RVar dA dB) : conjB (realGen dA dB x) = realGen dA dB x := by
  rcases x with (i | i) | (j | j)
  · exact conjB_reA i
  · exact conjB_imA i
  · exact conjB_reB j
  · exact conjB_imB j

/-- Images of real polynomials are invariant under conjugation. -/
lemma conjB_aeval_real {τ : Type*} (F : τ → BPoly dA dB) (hF : ∀ k, conjB (F k) = F k)
    (q : MvPolynomial τ ℝ) : conjB (aeval F q) = aeval F q := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, MvPolynomial.algebraMap_apply, conjB_C]
    simp
  | add p q hp hq => rw [map_add, conjB_add, hp, hq]
  | mul_X p k hp => rw [map_mul, conjB_mul, hp, aeval_X, hF]

lemma conjB_embR (q : RPoly dA dB) : conjB (embR q) = embR q :=
  conjB_aeval_real _ conjB_realGen q

lemma conjB_embA (q : MvPolynomial (Fin (dA + dA)) ℝ) :
    conjB (embA q : BPoly dA dB) = embA q :=
  conjB_aeval_real _ (fun k => by
    rcases finSumFinEquiv.symm k with i | i
    · exact conjB_reA i
    · exact conjB_imA i) q

lemma conjB_embB (q : MvPolynomial (Fin (dB + dB)) ℝ) :
    conjB (embB q : BPoly dA dB) = embB q :=
  conjB_aeval_real _ (fun k => by
    rcases finSumFinEquiv.symm k with j | j
    · exact conjB_reB j
    · exact conjB_imB j) q

lemma neg_I_div_two_sq : (-Complex.I / 2 : ℂ) ^ 2 = -(1 / 4) := by
  rw [div_pow, neg_sq, Complex.I_sq]
  norm_num

lemma C_quarter_mul_four : (C (1 / 4 : ℂ) : BPoly dA dB) * 4 = 1 := by
  have h : (C (1 / 4 : ℂ) : BPoly dA dB) * C 4 = 1 := by
    rw [← C_mul]
    norm_num
  simpa using h

/-- `(Re u_i)² + (Im u_i)² = u_i ū_i`. -/
lemma reA_sq_add_imA_sq (i : Fin dA) :
    (reA i : BPoly dA dB) ^ 2 + imA i ^ 2 = polU i * polUbar i := by
  simp only [reA, imA, mul_pow, ← C_pow, neg_I_div_two_sq]
  rw [show ((1 / 2 : ℂ)) ^ 2 = 1 / 4 by norm_num, C_neg]
  linear_combination (polU i * polUbar i) * C_quarter_mul_four (dA := dA) (dB := dB)

/-- `(Re v_j)² + (Im v_j)² = v_j v̄_j`. -/
lemma reB_sq_add_imB_sq (j : Fin dB) :
    (reB j : BPoly dA dB) ^ 2 + imB j ^ 2 = polV j * polVbar j := by
  simp only [reB, imB, mul_pow, ← C_pow, neg_I_div_two_sq]
  rw [show ((1 / 2 : ℂ)) ^ 2 = 1 / 4 by norm_num, C_neg]
  linear_combination (polV j * polVbar j) * C_quarter_mul_four (dA := dA) (dB := dB)

lemma embA_sqNormPoly : (embA (sqNormPoly (dA + dA)) : BPoly dA dB) = normSqA := by
  simp only [sqNormPoly, embA, map_sum, map_pow, aeval_X]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => reA_sq_add_imA_sq i

lemma embB_sqNormPoly : (embB (sqNormPoly (dB + dB)) : BPoly dA dB) = normSqB := by
  simp only [sqNormPoly, embB, map_sum, map_pow, aeval_X]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => reB_sq_add_imB_sq j

end real

/-! ### Degrees of the embedded polynomials -/

section realDeg

variable {dA dB : ℕ}

lemma wdeg_zero_weight {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    wdeg (fun _ => 0) f = 0 := by
  refine Nat.le_zero.mp ((wdeg_le_iff _ _ _).mpr fun s _ => ?_)
  rw [Finsupp.weight_apply]
  simp [Finsupp.sum]

lemma wdegA_polU (i : Fin dA) : wdeg (wtA dA dB) (polU i : BPoly dA dB) ≤ 1 :=
  wdeg_X_le (wtA dA dB) (Sum.inl (Sum.inl i))

lemma wdegA_polUbar (i : Fin dA) : wdeg (wtA dA dB) (polUbar i : BPoly dA dB) ≤ 1 :=
  wdeg_X_le (wtA dA dB) (Sum.inl (Sum.inr i))

lemma wdegA_polV (j : Fin dB) : wdeg (wtA dA dB) (polV j : BPoly dA dB) ≤ 0 :=
  wdeg_X_le (wtA dA dB) (Sum.inr (Sum.inl j))

lemma wdegA_polVbar (j : Fin dB) : wdeg (wtA dA dB) (polVbar j : BPoly dA dB) ≤ 0 :=
  wdeg_X_le (wtA dA dB) (Sum.inr (Sum.inr j))

lemma wdegB_polU (i : Fin dA) : wdeg (wtB dA dB) (polU i : BPoly dA dB) ≤ 0 :=
  wdeg_X_le (wtB dA dB) (Sum.inl (Sum.inl i))

lemma wdegB_polUbar (i : Fin dA) : wdeg (wtB dA dB) (polUbar i : BPoly dA dB) ≤ 0 :=
  wdeg_X_le (wtB dA dB) (Sum.inl (Sum.inr i))

lemma wdegB_polV (j : Fin dB) : wdeg (wtB dA dB) (polV j : BPoly dA dB) ≤ 1 :=
  wdeg_X_le (wtB dA dB) (Sum.inr (Sum.inl j))

lemma wdegB_polVbar (j : Fin dB) : wdeg (wtB dA dB) (polVbar j : BPoly dA dB) ≤ 1 :=
  wdeg_X_le (wtB dA dB) (Sum.inr (Sum.inr j))

lemma wdegA_reA (i : Fin dA) : wdeg (wtA dA dB) (reA i : BPoly dA dB) ≤ 1 :=
  (wdeg_C_mul_le _ _ _).trans (wdeg_add_le_of _ (wdegA_polU i) (wdegA_polUbar i))

lemma wdegA_imA (i : Fin dA) : wdeg (wtA dA dB) (imA i : BPoly dA dB) ≤ 1 :=
  (wdeg_C_mul_le _ _ _).trans (wdeg_sub_le_of _ (wdegA_polU i) (wdegA_polUbar i))

lemma wdegB_reA (i : Fin dA) : wdeg (wtB dA dB) (reA i : BPoly dA dB) ≤ 0 :=
  (wdeg_C_mul_le _ _ _).trans (wdeg_add_le_of _ (wdegB_polU i) (wdegB_polUbar i))

lemma wdegB_imA (i : Fin dA) : wdeg (wtB dA dB) (imA i : BPoly dA dB) ≤ 0 :=
  (wdeg_C_mul_le _ _ _).trans (wdeg_sub_le_of _ (wdegB_polU i) (wdegB_polUbar i))

lemma wdegA_reB (j : Fin dB) : wdeg (wtA dA dB) (reB j : BPoly dA dB) ≤ 0 :=
  (wdeg_C_mul_le _ _ _).trans (wdeg_add_le_of _ (wdegA_polV j) (wdegA_polVbar j))

lemma wdegA_imB (j : Fin dB) : wdeg (wtA dA dB) (imB j : BPoly dA dB) ≤ 0 :=
  (wdeg_C_mul_le _ _ _).trans (wdeg_sub_le_of _ (wdegA_polV j) (wdegA_polVbar j))

lemma wdegB_reB (j : Fin dB) : wdeg (wtB dA dB) (reB j : BPoly dA dB) ≤ 1 :=
  (wdeg_C_mul_le _ _ _).trans (wdeg_add_le_of _ (wdegB_polV j) (wdegB_polVbar j))

lemma wdegB_imB (j : Fin dB) : wdeg (wtB dA dB) (imB j : BPoly dA dB) ≤ 1 :=
  (wdeg_C_mul_le _ _ _).trans (wdeg_sub_le_of _ (wdegB_polV j) (wdegB_polVbar j))

lemma degA_embA_le (f : MvPolynomial (Fin (dA + dA)) ℝ) :
    degA (embA f : BPoly dA dB) ≤ f.totalDegree := by
  rw [degA_eq_wdeg, totalDegree_eq_wdeg]
  refine wdeg_aeval_le _ _ _ (fun k => ?_) f
  rcases finSumFinEquiv.symm k with i | i
  · exact wdegA_reA i
  · exact wdegA_imA i

lemma degB_embA (f : MvPolynomial (Fin (dA + dA)) ℝ) : degB (embA f : BPoly dA dB) = 0 := by
  rw [degB_eq_wdeg]
  have h := wdeg_aeval_le (R := ℝ) (wtB dA dB) (fun _ : Fin (dA + dA) => 0)
    (fun k => Sum.elim reA imA (finSumFinEquiv.symm k)) (fun k => by
      show wdeg (wtB dA dB) (Sum.elim reA imA (finSumFinEquiv.symm k)) ≤ 0
      rcases finSumFinEquiv.symm k with i | i
      · exact wdegB_reA i
      · exact wdegB_imA i) f
  rw [wdeg_zero_weight] at h
  exact Nat.le_zero.mp h

lemma degB_embB_le (f : MvPolynomial (Fin (dB + dB)) ℝ) :
    degB (embB f : BPoly dA dB) ≤ f.totalDegree := by
  rw [degB_eq_wdeg, totalDegree_eq_wdeg]
  refine wdeg_aeval_le _ _ _ (fun k => ?_) f
  rcases finSumFinEquiv.symm k with j | j
  · exact wdegB_reB j
  · exact wdegB_imB j

lemma degA_embB (f : MvPolynomial (Fin (dB + dB)) ℝ) : degA (embB f : BPoly dA dB) = 0 := by
  rw [degA_eq_wdeg]
  have h := wdeg_aeval_le (R := ℝ) (wtA dA dB) (fun _ : Fin (dB + dB) => 0)
    (fun k => Sum.elim reB imB (finSumFinEquiv.symm k)) (fun k => by
      show wdeg (wtA dA dB) (Sum.elim reB imB (finSumFinEquiv.symm k)) ≤ 0
      rcases finSumFinEquiv.symm k with j | j
      · exact wdegA_reB j
      · exact wdegA_imB j) f
  rw [wdeg_zero_weight] at h
  exact Nat.le_zero.mp h

lemma degA_embR_le (q : RPoly dA dB) : degA (embR q) ≤ q.totalDegree := by
  rw [degA_eq_wdeg, totalDegree_eq_wdeg]
  refine wdeg_aeval_le _ _ _ (fun x => ?_) q
  rcases x with (i | i) | (j | j)
  · exact wdegA_reA i
  · exact wdegA_imA i
  · exact (wdegA_reB j).trans zero_le_one
  · exact (wdegA_imB j).trans zero_le_one

lemma degB_embR_le (q : RPoly dA dB) : degB (embR q) ≤ q.totalDegree := by
  rw [degB_eq_wdeg, totalDegree_eq_wdeg]
  refine wdeg_aeval_le _ _ _ (fun x => ?_) q
  rcases x with (i | i) | (j | j)
  · exact (wdegB_reA i).trans zero_le_one
  · exact (wdegB_imA i).trans zero_le_one
  · exact wdegB_reB j
  · exact wdegB_imB j

end realDeg

/-! ### Back and forth between the two polynomial rings -/

section back

variable {dA dB : ℕ}

lemma I_mul_neg_I_div_two : Complex.I * (-Complex.I / 2) = 1 / 2 := by
  rw [mul_div_assoc', mul_neg, Complex.I_mul_I]
  norm_num

lemma embRC_linA_I (i : Fin dA) :
    embRC (linA (n₂ := dB) Complex.I i) = (polU i : BPoly dA dB) := by
  have hI : (C Complex.I : BPoly dA dB) * C (-Complex.I / 2) = C (1 / 2) := by
    rw [← C_mul, I_mul_neg_I_div_two]
  simp only [linA, embRC, map_add, map_mul, aeval_X, aeval_C, realGen, Sum.elim_inl,
    Sum.elim_inr, MvPolynomial.algebraMap_eq, reA, imA]
  linear_combination (polU i - polUbar i) * hI + polU i * C_half_mul_two (dA := dA) (dB := dB)

lemma embRC_linA_neg_I (i : Fin dA) :
    embRC (linA (n₂ := dB) (-Complex.I) i) = (polUbar i : BPoly dA dB) := by
  have hI : (C (-Complex.I) : BPoly dA dB) * C (-Complex.I / 2) = -C (1 / 2) := by
    rw [← C_mul, neg_mul, I_mul_neg_I_div_two, C_neg]
  simp only [linA, embRC, map_add, map_mul, aeval_X, aeval_C, realGen, Sum.elim_inl,
    Sum.elim_inr, MvPolynomial.algebraMap_eq, reA, imA]
  linear_combination (polU i - polUbar i) * hI +
    polUbar i * C_half_mul_two (dA := dA) (dB := dB)

lemma embRC_linB_I (j : Fin dB) :
    embRC (linB (n₁ := dA) Complex.I j) = (polV j : BPoly dA dB) := by
  have hI : (C Complex.I : BPoly dA dB) * C (-Complex.I / 2) = C (1 / 2) := by
    rw [← C_mul, I_mul_neg_I_div_two]
  simp only [linB, embRC, map_add, map_mul, aeval_X, aeval_C, realGen, Sum.elim_inl,
    Sum.elim_inr, MvPolynomial.algebraMap_eq, reB, imB]
  linear_combination (polV j - polVbar j) * hI + polV j * C_half_mul_two (dA := dA) (dB := dB)

lemma embRC_linB_neg_I (j : Fin dB) :
    embRC (linB (n₁ := dA) (-Complex.I) j) = (polVbar j : BPoly dA dB) := by
  have hI : (C (-Complex.I) : BPoly dA dB) * C (-Complex.I / 2) = -C (1 / 2) := by
    rw [← C_mul, neg_mul, I_mul_neg_I_div_two, C_neg]
  simp only [linB, embRC, map_add, map_mul, aeval_X, aeval_C, realGen, Sum.elim_inl,
    Sum.elim_inr, MvPolynomial.algebraMap_eq, reB, imB]
  linear_combination (polV j - polVbar j) * hI +
    polVbar j * C_half_mul_two (dA := dA) (dB := dB)

/-- `toReal` is a right inverse of the complexified embedding. -/
lemma embRC_toReal (f : BPoly dA dB) : embRC (toReal f) = f := by
  have h : (embRC.comp toReal : BPoly dA dB →ₐ[ℂ] BPoly dA dB) = AlgHom.id ℂ _ := by
    refine MvPolynomial.algHom_ext fun x => ?_
    rcases x with (i | i) | (j | j)
    · simpa [toReal, polU] using embRC_linA_I (dB := dB) i
    · simpa [toReal, polUbar] using embRC_linA_neg_I (dB := dB) i
    · simpa [toReal, polV] using embRC_linB_I (dA := dA) j
    · simpa [toReal, polVbar] using embRC_linB_neg_I (dA := dA) j
  exact DFunLike.congr_fun h f

lemma embRC_map (q : RPoly dA dB) : embRC (map (algebraMap ℝ ℂ) q) = embR q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [embRC, embR, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, hp, map_X]
    simp [embRC, embR]

lemma coeff_reP {σ : Type*} (q : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    coeff d (reP q) = (coeff d q).re := by
  classical
  rw [reP, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' q.support d]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h]
    simp

lemma coeff_imP {σ : Type*} (q : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    coeff d (imP q) = (coeff d q).im := by
  classical
  rw [imP, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' q.support d]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h]
    simp

/-- A polynomial with complex coefficients is its real part plus `i` times its imaginary
part. -/
lemma map_reP_add_imP {σ : Type*} (q : MvPolynomial σ ℂ) :
    map (algebraMap ℝ ℂ) (reP q) + C Complex.I * map (algebraMap ℝ ℂ) (imP q) = q := by
  ext d
  rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, coeff_reP, coeff_imP]
  simp only [Complex.coe_algebraMap]
  rw [mul_comm]
  exact Complex.re_add_im _

lemma totalDegree_reP_le {σ : Type*} (q : MvPolynomial σ ℂ) :
    (reP q).totalDegree ≤ q.totalDegree :=
  Finset.sup_mono (support_reP_subset q)

/-- A polynomial that is invariant under conjugation is the image of the real part of its
expression in real coordinates. -/
lemma embR_reP_toReal (G : BPoly dA dB) (hG : conjB G = G) : embR (reP (toReal G)) = G := by
  set R : BPoly dA dB := embR (reP (toReal G)) with hR
  set S : BPoly dA dB := embR (imP (toReal G)) with hS
  have h : G = R + C Complex.I * S := by
    have h1 := congrArg embRC (map_reP_add_imP (toReal G))
    rw [map_add, map_mul, embRC_map, embRC_map, embRC_toReal] at h1
    rw [← h1]
    simp [embRC, hR, hS, MvPolynomial.algebraMap_eq]
  have hc : conjB G = R - C Complex.I * S := by
    rw [h, conjB_add, conjB_mul, conjB_C, hR, hS, conjB_embR, conjB_embR]
    simp
    ring
  have h3 : C Complex.I * S + C Complex.I * S = 0 := by
    linear_combination -h + hc - hG
  have fact : (C (-Complex.I / 2) : BPoly dA dB) * C Complex.I * 2 = 1 := by
    have h' : (C (-Complex.I / 2) : BPoly dA dB) * C Complex.I * C 2 = 1 := by
      rw [← C_mul, ← C_mul]
      have : -Complex.I / 2 * Complex.I * 2 = 1 := by
        rw [neg_div, neg_mul, neg_mul, div_mul_eq_mul_div, Complex.I_mul_I]
        norm_num
      rw [this, C_1]
    simpa using h'
  have hS0 : S = 0 := by
    linear_combination (C (-Complex.I / 2)) * h3 - S * fact
  rw [h, hS0, mul_zero, add_zero]

end back

end PPTBose
