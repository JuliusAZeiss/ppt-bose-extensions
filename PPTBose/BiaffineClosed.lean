import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import PPTBose.AppendixLowerDefs

/-!
# The cone of sums of squares of biaffine polynomials is closed

This file proves the first claim of Lemma 14 (`lem:biaffine-dist`): the cone `𝒞` of functions
that agree on `K = {(ξ,ζ) : ‖ξ‖ ≤ 1, ‖ζ‖ ≤ 1}` with a sum of squares of biaffine polynomials is
closed under uniform convergence on `K` (`biaffine_cone_closed`).

The proof follows the paper with two changes: the integral over `K` is replaced by a sum over
finitely many points of `K`, and the limit is taken for square coefficient matrices `B`, with Gram
matrix `G₀ = BᵀB`, instead of the Gram matrices `G₀` themselves.

* *Monomials.* The biaffine monomials `1`, `ξ_a`, `ζ_b`, `ξ_a ζ_b` in the real coordinates are
  indexed by `BiaffineIdx n₁ n₂`: at most one real coordinate of `ξ` and at most one real
  coordinate of `ζ`. We write `biaffineVal c x` for the value at `x` of the linear combination of
  the monomials with coefficient vector `c`. Every biaffine polynomial has this form
  (`IsBiaffine.exists_coeff`), and every such linear combination is a biaffine polynomial
  (`exists_isBiaffine_eval_eq`).
* *A fixed number of squares.* Let `w` be the vector of the monomials. A sum of squares
  `∑_i (c_i · w)²` is the quadratic form `wᵀ (CᵀC) w` of a positive semidefinite matrix, and
  `CᵀC = BᵀB` for a square matrix `B`. Hence a function belongs to `𝒞` if and only if it is on `K`
  a sum of `|BiaffineIdx n₁ n₂|` squares of linear combinations of the monomials
  (`mem_biaffineCone_iff_exists_square_repr`).
* *Bound on the coefficients.* The test points `x_k = biaffineTestPt k ∈ K`, for
  `k ∈ BiaffineIdx n₁ n₂`, are the pairs whose components are `0` or a real standard basis
  vector. A coefficient of a linear combination `p` of the monomials is a sum, with signs, of at
  most four values of `p` at test points (`coeff_eq_biaffineVal_testCoords`), so that
  `c_j² ≤ 16 ∑_k p(x_k)²` (`coeff_sq_le_sum_biaffineVal_testCoords`). If `g = ∑_i p_i²` on `K`,
  the square of every coefficient of every `p_i` is therefore at most `16 ∑_k g(x_k)`.
* *Compactness.* Let `g_n → g'` uniformly on `K` with `g_n ∈ 𝒞`, and let `B_n` be a square
  coefficient matrix of `g_n`. The numbers `∑_k g_n(x_k)` converge, so the matrices `B_n` are
  bounded and a subsequence converges to a matrix `B'`. For `x ∈ K` the values `g_n(x)` converge
  along this subsequence both to `g'(x)` and to the sum of squares with coefficient matrix `B'`.
-/

open Filter Topology

noncomputable section

namespace PPTBose

variable {n₁ n₂ : ℕ}

/-! ## The biaffine monomials -/

/-- The index set of the biaffine monomials: at most one of the `2 n₁` real coordinates of `ξ`
and at most one of the `2 n₂` real coordinates of `ζ`. -/
abbrev BiaffineIdx (n₁ n₂ : ℕ) := Option (Fin n₁ ⊕ Fin n₁) × Option (Fin n₂ ⊕ Fin n₂)

/-- The value of the biaffine monomial with index `j` at the point with real coordinates `x`. -/
def biaffineMonoVal (x : RVar n₁ n₂ → ℝ) (j : BiaffineIdx n₁ n₂) : ℝ :=
  j.1.elim 1 (fun a => x (Sum.inl a)) * j.2.elim 1 (fun b => x (Sum.inr b))

/-- The value at the point with real coordinates `x` of the linear combination of the biaffine
monomials with coefficient vector `c`. -/
def biaffineVal (c : BiaffineIdx n₁ n₂ → ℝ) (x : RVar n₁ n₂ → ℝ) : ℝ :=
  ∑ j, c j * biaffineMonoVal x j

/-- A monomial whose exponents sum to at most one is `1` or a single variable. -/
lemma exists_prod_pow_eq_option_elim {α : Type*} [Fintype α] (t : α → ℕ) (ht : ∑ a, t a ≤ 1) :
    ∃ o : Option α, ∀ y : α → ℝ, ∏ a, y a ^ t a = o.elim 1 y := by
  classical
  by_cases h : ∃ a₀, t a₀ ≠ 0
  · obtain ⟨a₀, ha₀⟩ := h
    have hsplit := Finset.add_sum_erase Finset.univ t (Finset.mem_univ a₀)
    have h0 : ∀ a, a ≠ a₀ → t a = 0 := by
      intro a ha
      have := Finset.single_le_sum (f := t) (s := Finset.univ.erase a₀)
        (fun i _ => Nat.zero_le (t i)) (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
      omega
    have h1 : t a₀ = 1 := by omega
    refine ⟨some a₀, fun y => ?_⟩
    rw [Fintype.prod_eq_single a₀ (fun a ha => by rw [h0 a ha, pow_zero]), h1, pow_one]
    rfl
  · push_neg at h
    exact ⟨none, fun y => by simp [h]⟩

/-- A monomial of degree at most one in the coordinates of `ξ` and of degree at most one in the
coordinates of `ζ` is one of the biaffine monomials. -/
lemma exists_prod_pow_eq_biaffineMonoVal (s : RVar n₁ n₂ →₀ ℕ)
    (h₁ : ∑ a : Fin n₁ ⊕ Fin n₁, s (Sum.inl a) ≤ 1)
    (h₂ : ∑ b : Fin n₂ ⊕ Fin n₂, s (Sum.inr b) ≤ 1) :
    ∃ j : BiaffineIdx n₁ n₂, ∀ x : RVar n₁ n₂ → ℝ, ∏ i, x i ^ s i = biaffineMonoVal x j := by
  obtain ⟨o₁, ho₁⟩ := exists_prod_pow_eq_option_elim (fun a => s (Sum.inl a)) h₁
  obtain ⟨o₂, ho₂⟩ := exists_prod_pow_eq_option_elim (fun b => s (Sum.inr b)) h₂
  refine ⟨(o₁, o₂), fun x => ?_⟩
  have e₁ : ∏ a, x (Sum.inl a) ^ s (Sum.inl a) = o₁.elim 1 (fun a => x (Sum.inl a)) := ho₁ _
  have e₂ : ∏ b, x (Sum.inr b) ^ s (Sum.inr b) = o₂.elim 1 (fun b => x (Sum.inr b)) := ho₂ _
  rw [Fintype.prod_sum_type, e₁, e₂]
  rfl

/-- Every biaffine polynomial is a linear combination of the biaffine monomials. -/
theorem IsBiaffine.exists_coeff {P : RPoly n₁ n₂} (hP : IsBiaffine P) :
    ∃ c : BiaffineIdx n₁ n₂ → ℝ, ∀ x : RVar n₁ n₂ → ℝ,
      MvPolynomial.eval x P = biaffineVal c x := by
  have h : ∀ s : RVar n₁ n₂ →₀ ℕ, ∃ j : BiaffineIdx n₁ n₂, s ∈ P.support →
      ∀ x : RVar n₁ n₂ → ℝ, ∏ i, x i ^ s i = biaffineMonoVal x j := by
    intro s
    by_cases hs : s ∈ P.support
    · obtain ⟨j, hj⟩ := exists_prod_pow_eq_biaffineMonoVal s (hP s hs).1 (hP s hs).2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨(none, none), fun h => absurd h hs⟩
  choose jf hjf using h
  refine ⟨fun j => ∑ s ∈ P.support, if jf s = j then P.coeff s else 0, fun x => ?_⟩
  rw [MvPolynomial.eval_eq', biaffineVal]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hjf s hs x]
  simp [ite_mul]

/-- The exponent vector of the biaffine monomial with index `j`. -/
def biaffineMonoExp (j : BiaffineIdx n₁ n₂) : RVar n₁ n₂ →₀ ℕ :=
  j.1.elim 0 (fun a => Finsupp.single (Sum.inl a) 1) +
    j.2.elim 0 (fun b => Finsupp.single (Sum.inr b) 1)

/-- The biaffine monomials have degree at most one in the coordinates of `ξ` and in the
coordinates of `ζ`. -/
lemma biaffineMonoExp_sum_le (j : BiaffineIdx n₁ n₂) :
    (∑ a : Fin n₁ ⊕ Fin n₁, biaffineMonoExp j (Sum.inl a)) ≤ 1 ∧
      (∑ b : Fin n₂ ⊕ Fin n₂, biaffineMonoExp j (Sum.inr b)) ≤ 1 := by
  rcases j with ⟨_ | a, _ | b⟩ <;> simp [biaffineMonoExp, Finsupp.single_apply]

/-- The evaluation of a multiple of the biaffine monomial with index `j`. -/
lemma eval_monomial_biaffineMonoExp (x : RVar n₁ n₂ → ℝ) (j : BiaffineIdx n₁ n₂) (r : ℝ) :
    MvPolynomial.eval x (MvPolynomial.monomial (biaffineMonoExp j) r) =
      r * biaffineMonoVal x j := by
  rcases j with ⟨_ | a, _ | b⟩ <;>
    simp [biaffineMonoExp, biaffineMonoVal, MvPolynomial.eval_monomial, Finsupp.prod_add_index',
      pow_add]

/-- Every linear combination of the biaffine monomials is the evaluation of a biaffine
polynomial. -/
theorem exists_isBiaffine_eval_eq (c : BiaffineIdx n₁ n₂ → ℝ) :
    ∃ P : RPoly n₁ n₂, IsBiaffine P ∧ ∀ x : RVar n₁ n₂ → ℝ,
      MvPolynomial.eval x P = biaffineVal c x := by
  refine ⟨∑ j, MvPolynomial.monomial (biaffineMonoExp j) (c j), ?_, fun x => ?_⟩
  · intro s hs
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hj)]
    exact biaffineMonoExp_sum_le j
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => eval_monomial_biaffineMonoExp x j (c j)

/-! ## Reduction to a fixed number of squares -/

/-- A sum of squares of linear forms is the quadratic form of the Gram matrix of the coefficient
vectors. -/
lemma sum_sq_eq_dotProduct_gram_mulVec {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (w : n → ℝ) :
    ∑ i, (∑ j, M i j * w j) ^ 2 = w ⬝ᵥ ((M.conjTranspose * M).mulVec w) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec, sq]

open scoped MatrixOrder in
/-- Every element of the cone `𝒞` is on `K` a sum of `|BiaffineIdx n₁ n₂|` squares of linear
combinations of the biaffine monomials. -/
theorem exists_square_repr_of_mem_biaffineCone {g : (Fin n₁ → ℂ) × (Fin n₂ → ℂ) → ℝ}
    (hg : g ∈ biaffineCone n₁ n₂) :
    ∃ B : BiaffineIdx n₁ n₂ → BiaffineIdx n₁ n₂ → ℝ, ∀ x ∈ ballK n₁ n₂,
      g x = ∑ i, biaffineVal (B i) (realCoords x.1 x.2) ^ 2 := by
  obtain ⟨N, Pv, hbi, hgx⟩ := hg
  choose c hc using fun i => (hbi i).exists_coeff
  -- the Gram matrix of the `N` coefficient vectors is the Gram matrix of a square matrix
  obtain ⟨B, hB⟩ : ∃ B : Matrix (BiaffineIdx n₁ n₂) (BiaffineIdx n₁ n₂) ℝ,
      (Matrix.of c).conjTranspose * Matrix.of c = B.conjTranspose * B :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      (Matrix.posSemidef_conjTranspose_mul_self (Matrix.of c)).nonneg
  refine ⟨B, fun x hx => ?_⟩
  rw [hgx x hx]
  simp only [biaffineVal]
  rw [sum_sq_eq_dotProduct_gram_mulVec B, ← hB, ← sum_sq_eq_dotProduct_gram_mulVec]
  exact Finset.sum_congr rfl fun i _ => by rw [hc i]; rfl

/-- A function that is on `K` a sum of squares of linear combinations of the biaffine monomials
belongs to the cone `𝒞`. -/
theorem mem_biaffineCone_of_square_repr {g : (Fin n₁ → ℂ) × (Fin n₂ → ℂ) → ℝ}
    (B : BiaffineIdx n₁ n₂ → BiaffineIdx n₁ n₂ → ℝ)
    (hB : ∀ x ∈ ballK n₁ n₂, g x = ∑ i, biaffineVal (B i) (realCoords x.1 x.2) ^ 2) :
    g ∈ biaffineCone n₁ n₂ := by
  choose Q hQ hQe using fun i => exists_isBiaffine_eval_eq (B i)
  refine ⟨Fintype.card (BiaffineIdx n₁ n₂),
    fun m => Q ((Fintype.equivFin (BiaffineIdx n₁ n₂)).symm m), fun m => hQ _, fun x hx => ?_⟩
  rw [hB x hx]
  refine (Equiv.sum_comp (Fintype.equivFin (BiaffineIdx n₁ n₂)).symm
    (fun i => biaffineVal (B i) (realCoords x.1 x.2) ^ 2)).symm.trans ?_
  exact Finset.sum_congr rfl fun m _ => by rw [hQe]

/-- A function belongs to the cone `𝒞` if and only if it is on `K` a sum of
`|BiaffineIdx n₁ n₂|` squares of linear combinations of the biaffine monomials. -/
theorem mem_biaffineCone_iff_exists_square_repr {g : (Fin n₁ → ℂ) × (Fin n₂ → ℂ) → ℝ} :
    g ∈ biaffineCone n₁ n₂ ↔ ∃ B : BiaffineIdx n₁ n₂ → BiaffineIdx n₁ n₂ → ℝ,
      ∀ x ∈ ballK n₁ n₂, g x = ∑ i, biaffineVal (B i) (realCoords x.1 x.2) ^ 2 :=
  ⟨exists_square_repr_of_mem_biaffineCone, fun ⟨B, hB⟩ => mem_biaffineCone_of_square_repr B hB⟩

/-! ## The test points and the bound on the coefficients -/

/-- The indicator vector of an optional index: the zero vector for `none` and the standard basis
vector `e_a` for `some a`. -/
def optIndicator {α : Type*} [DecidableEq α] (o : Option α) (a : α) : ℝ :=
  if o = some a then 1 else 0

/-- The number `0` for `none` and `1` for `some a`. -/
def someIndicator {α : Type*} (o : Option α) : ℝ := if o = none then 0 else 1

/-- The complex vector with real coordinates `y`. -/
def vecOfRealCoords {n : ℕ} (y : Fin n ⊕ Fin n → ℝ) (i : Fin n) : ℂ :=
  ⟨y (Sum.inl i), y (Sum.inr i)⟩

/-- The test point with index `k`: each of its two components is `0` or a real standard basis
vector (a vector with one entry equal to `1` or to `i` and all other entries `0`). -/
def biaffineTestPt (k : BiaffineIdx n₁ n₂) : (Fin n₁ → ℂ) × (Fin n₂ → ℂ) :=
  (vecOfRealCoords (optIndicator k.1), vecOfRealCoords (optIndicator k.2))

/-- The real coordinates of the test point with index `k`. -/
def biaffineTestCoords (k : BiaffineIdx n₁ n₂) : RVar n₁ n₂ → ℝ :=
  realCoords (biaffineTestPt k).1 (biaffineTestPt k).2

/-- The squared Euclidean norm of a complex vector in terms of its real coordinates. -/
lemma sum_normSq_vecOfRealCoords {n : ℕ} (y : Fin n ⊕ Fin n → ℝ) :
    ∑ i, Complex.normSq (vecOfRealCoords y i) = ∑ a, y a ^ 2 := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [vecOfRealCoords, Complex.normSq_apply, sq]

/-- The indicator vector of an optional index has squared Euclidean norm `0` or `1`. -/
lemma sum_optIndicator_sq_le {α : Type*} [Fintype α] [DecidableEq α] (o : Option α) :
    ∑ a, optIndicator o a ^ 2 ≤ 1 := by
  rcases o with _ | a <;> simp [optIndicator]

/-- The test points lie in `K`. -/
lemma biaffineTestPt_mem_ballK (k : BiaffineIdx n₁ n₂) : biaffineTestPt k ∈ ballK n₁ n₂ :=
  And.intro ((sum_normSq_vecOfRealCoords _).trans_le (sum_optIndicator_sq_le _))
    ((sum_normSq_vecOfRealCoords _).trans_le (sum_optIndicator_sq_le _))

/-- The real coordinates of a pair of complex vectors given by their real coordinates. -/
lemma realCoords_vecOfRealCoords (y : Fin n₁ ⊕ Fin n₁ → ℝ) (z : Fin n₂ ⊕ Fin n₂ → ℝ) :
    realCoords (vecOfRealCoords y) (vecOfRealCoords z) = Sum.elim y z := by
  funext v
  rcases v with (i | i) | (j | j) <;> rfl

/-- The value of the monomial with index `i` at the test point with index `k`. -/
lemma biaffineMonoVal_testCoords (k i : BiaffineIdx n₁ n₂) :
    biaffineMonoVal (biaffineTestCoords k) i =
      i.1.elim 1 (optIndicator k.1) * i.2.elim 1 (optIndicator k.2) := by
  show biaffineMonoVal
    (realCoords (vecOfRealCoords (optIndicator k.1)) (vecOfRealCoords (optIndicator k.2))) i = _
  rw [realCoords_vecOfRealCoords]
  rfl

/-- The number `someIndicator o` is `0` or `1`. -/
lemma someIndicator_eq {α : Type*} (o : Option α) : someIndicator o = 0 ∨ someIndicator o = 1 := by
  rcases o with _ | a <;> simp [someIndicator]

/-- Inversion in one factor: the indicator of the index `o` is a combination of the monomial
vectors of the test points `o` and `none`. -/
lemma option_elim_optIndicator_sub {α : Type*} [DecidableEq α] (o o' : Option α) :
    o'.elim 1 (optIndicator o) - someIndicator o * o'.elim 1 (optIndicator none) =
      if o' = o then 1 else 0 := by
  rcases o with _ | a <;> rcases o' with _ | a' <;> simp [optIndicator, someIndicator, eq_comm]

/-- Inversion: the indicator of the index `j` is a combination, with coefficients `0` and `±1`,
of the monomial vectors of four test points. -/
lemma biaffineMonoVal_testCoords_inversion (j i : BiaffineIdx n₁ n₂) :
    biaffineMonoVal (biaffineTestCoords j) i -
        someIndicator j.2 * biaffineMonoVal (biaffineTestCoords (j.1, none)) i -
        someIndicator j.1 * biaffineMonoVal (biaffineTestCoords (none, j.2)) i +
        someIndicator j.1 * someIndicator j.2 *
          biaffineMonoVal (biaffineTestCoords (none, none)) i =
      if i = j then 1 else 0 := by
  have h₁ := option_elim_optIndicator_sub j.1 i.1
  have h₂ := option_elim_optIndicator_sub j.2 i.2
  have h : (if i = j then (1 : ℝ) else 0) =
      (if i.1 = j.1 then 1 else 0) * (if i.2 = j.2 then 1 else 0) := by
    by_cases e₁ : i.1 = j.1 <;> by_cases e₂ : i.2 = j.2 <;> simp [Prod.ext_iff, e₁, e₂]
  rw [h, ← h₁, ← h₂]
  simp only [biaffineMonoVal_testCoords]
  ring

/-- A coefficient of a linear combination of the biaffine monomials is a combination, with
coefficients `0` and `±1`, of its values at four test points. -/
theorem coeff_eq_biaffineVal_testCoords (c : BiaffineIdx n₁ n₂ → ℝ) (j : BiaffineIdx n₁ n₂) :
    c j = biaffineVal c (biaffineTestCoords j) -
      someIndicator j.2 * biaffineVal c (biaffineTestCoords (j.1, none)) -
      someIndicator j.1 * biaffineVal c (biaffineTestCoords (none, j.2)) +
      someIndicator j.1 * someIndicator j.2 * biaffineVal c (biaffineTestCoords (none, none)) := by
  have h : c j = ∑ i, c i * (if i = j then 1 else 0) := by simp
  rw [h]
  simp only [biaffineVal, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← biaffineMonoVal_testCoords_inversion j i]
  ring

/-- The coefficients of a linear combination of the biaffine monomials are bounded by its values
at the test points. -/
theorem coeff_sq_le_sum_biaffineVal_testCoords (c : BiaffineIdx n₁ n₂ → ℝ)
    (j : BiaffineIdx n₁ n₂) :
    c j ^ 2 ≤ 16 * ∑ k, biaffineVal c (biaffineTestCoords k) ^ 2 := by
  have hk : ∀ k, biaffineVal c (biaffineTestCoords k) ^ 2 ≤
      ∑ k, biaffineVal c (biaffineTestCoords k) ^ 2 := fun k =>
    Finset.single_le_sum (f := fun k => biaffineVal c (biaffineTestCoords k) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h₁ := hk j
  have h₂ := hk (j.1, none)
  have h₃ := hk (none, j.2)
  have h₄ := hk (none, none)
  rw [coeff_eq_biaffineVal_testCoords c j]
  generalize biaffineVal c (biaffineTestCoords j) = L₁ at *
  generalize biaffineVal c (biaffineTestCoords (j.1, none)) = L₂ at *
  generalize biaffineVal c (biaffineTestCoords (none, j.2)) = L₃ at *
  generalize biaffineVal c (biaffineTestCoords (none, none)) = L₄ at *
  generalize ∑ k, biaffineVal c (biaffineTestCoords k) ^ 2 = S at *
  rcases someIndicator_eq j.1 with e₁ | e₁ <;> rcases someIndicator_eq j.2 with e₂ | e₂ <;>
    rw [e₁, e₂] <;>
    nlinarith [sq_nonneg (L₁ + L₂), sq_nonneg (L₁ + L₃), sq_nonneg (L₁ - L₄),
      sq_nonneg (L₂ - L₃), sq_nonneg (L₂ + L₄), sq_nonneg (L₃ + L₄), sq_nonneg L₁]

/-! ## Closedness of the cone -/

/-- The value of a linear combination of the biaffine monomials is continuous in the coefficient
vector. -/
lemma tendsto_biaffineVal {c : ℕ → BiaffineIdx n₁ n₂ → ℝ} {c' : BiaffineIdx n₁ n₂ → ℝ}
    (h : Tendsto c atTop (𝓝 c')) (x : RVar n₁ n₂ → ℝ) :
    Tendsto (fun n => biaffineVal (c n) x) atTop (𝓝 (biaffineVal c' x)) :=
  tendsto_finset_sum _ fun j _ => ((tendsto_pi_nhds.mp h) j).mul_const _

/-- **Lemma 14** (`lem:biaffine-dist`), first claim: the cone `𝒞` of functions that agree on `K`
with a sum of squares of biaffine polynomials is closed under uniform convergence on `K`. -/
theorem biaffine_cone_closed (n₁ n₂ : ℕ) (g : ℕ → (Fin n₁ → ℂ) × (Fin n₂ → ℂ) → ℝ)
    (g' : (Fin n₁ → ℂ) × (Fin n₂ → ℂ) → ℝ) (hg : ∀ n, g n ∈ biaffineCone n₁ n₂)
    (hlim : TendstoUniformlyOn g g' Filter.atTop (ballK n₁ n₂)) :
    g' ∈ biaffineCone n₁ n₂ := by
  -- pointwise convergence on `K`
  have hpt : ∀ x ∈ ballK n₁ n₂, Tendsto (fun n => g n x) atTop (𝓝 (g' x)) :=
    fun x hx => hlim.tendsto_at hx
  -- a square coefficient matrix `B n` for every `g n`
  choose B hB using fun n => exists_square_repr_of_mem_biaffineCone (hg n)
  -- the matrices `B n` are bounded, since the values of `g n` at the test points converge
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ n i j, |B n i j| ≤ R := by
    have hconv : Tendsto (fun n => 16 * ∑ k : BiaffineIdx n₁ n₂, g n (biaffineTestPt k)) atTop
        (𝓝 (16 * ∑ k : BiaffineIdx n₁ n₂, g' (biaffineTestPt k))) :=
      (tendsto_finset_sum _ fun k _ =>
        hpt (biaffineTestPt k) (biaffineTestPt_mem_ballK k)).const_mul 16
    obtain ⟨R, hR⟩ := hconv.bddAbove_range
    refine ⟨√R, fun n i j => Real.abs_le_sqrt ?_⟩
    calc B n i j ^ 2 ≤ 16 * ∑ k, biaffineVal (B n i) (biaffineTestCoords k) ^ 2 :=
          coeff_sq_le_sum_biaffineVal_testCoords (B n i) j
      _ ≤ 16 * ∑ k, g n (biaffineTestPt k) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
        rw [hB n (biaffineTestPt k) (biaffineTestPt_mem_ballK k)]
        exact Finset.single_le_sum (f := fun i => biaffineVal (B n i) (biaffineTestCoords k) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ R := hR (Set.mem_range_self n)
  -- a subsequence of the matrices converges
  have hcpt : IsCompact (Set.pi Set.univ fun _ : BiaffineIdx n₁ n₂ =>
      Set.pi Set.univ fun _ : BiaffineIdx n₁ n₂ => Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B', -, φ, hφ, hB'⟩ := hcpt.tendsto_subseq (x := B)
    (fun n i _ j _ => abs_le.mp (hR n i j))
  -- the limit matrix represents `g'` on `K`
  refine mem_biaffineCone_of_square_repr B' fun x hx => ?_
  have h1 : Tendsto (fun n => g (φ n) x) atTop (𝓝 (g' x)) :=
    (hpt x hx).comp hφ.tendsto_atTop
  have h2 : Tendsto (fun n => g (φ n) x) atTop
      (𝓝 (∑ i, biaffineVal (B' i) (realCoords x.1 x.2) ^ 2)) := by
    simp_rw [hB _ x hx]
    exact tendsto_finset_sum _ fun i _ =>
      (tendsto_biaffineVal ((tendsto_pi_nhds.mp hB') i) _).pow 2
  exact tendsto_nhds_unique h1 h2

end PPTBose
