import PPTBose.TraceNorm

/-!
# The Choi–Lam witness of Appendix C

Appendix C of the paper uses the witness

`W = ∑_j (2 |jj⟩⟨jj| + |j,j+1⟩⟨j,j+1|) - |Ω⟩⟨Ω|`,   `|Ω⟩ = ∑_j |jj⟩`

on `ℂ³ ⊗ ℂ³` (indices modulo `3`) and works in the Fourier basis `|f_k⟩`. This file contains

* `choiLam`, the operator `W` in the computational basis, with its quadratic form
  (`choiLam_quad`), its block-positivity (`choiLam_blockPositive`, by the argument of the paper:
  the arithmetic–geometric mean inequality and the Cauchy–Schwarz inequality, in a form without
  divisions) and the bounds `-2 ≤ W ≤ 2`;
* `choiLamF`, the matrix of `W` in the Fourier basis, `⟨f_K| W |f_L⟩`, obtained by conjugating
  with the Fourier matrix, with the entry formula of the paper (`choiLamF_apply`), its
  block-positivity and the bounds `-2 ≤ W ≤ 2`.

Block-positivity and operator bounds do not depend on the product basis; they are transported
from `choiLam` to `choiLamF` by the local unitary.
-/

open scoped ComplexOrder
open Matrix

noncomputable section

namespace PPTBose

/-! ### Cube roots of unity -/

/-- `ω = e^{2πi/3}`. -/
def omega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma omega_sq_add : omega ^ 2 + omega + 1 = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [omega, pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    nlinarith
  · simp only [omega, pow_two, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    ring

lemma omega_cube : omega ^ 3 = 1 := by linear_combination (omega - 1) * omega_sq_add

lemma star_omega : star omega = omega ^ 2 := by
  have h : omega ^ 2 = -omega - 1 := by linear_combination omega_sq_add
  rw [h]
  apply Complex.ext
  all_goals simp [omega]
  all_goals ring

/-- The character `k ↦ ω^k` of `ℤ/3`. -/
def e3 (k : Fin 3) : ℂ := omega ^ (k : ℕ)

@[simp] lemma e3_zero : e3 0 = 1 := by simp [e3]

lemma e3_one : e3 1 = omega := by simp [e3]

lemma e3_two : e3 2 = omega ^ 2 := by simp [e3]

lemma e3_add (k l : Fin 3) : e3 (k + l) = e3 k * e3 l := by
  unfold e3
  rw [← pow_add, Fin.val_add, ← pow_eq_pow_mod _ omega_cube]

lemma star_e3 (k : Fin 3) : star (e3 k) = e3 (-k) := by
  have h1 : (-1 : Fin 3) = 2 := by decide
  have h2 : (-2 : Fin 3) = 1 := by decide
  fin_cases k
  · simp
  · show star (e3 1) = e3 (-1)
    rw [h1, e3_one, e3_two, star_omega]
  · show star (e3 2) = e3 (-2)
    rw [h2, e3_one, e3_two, star_pow, star_omega]
    linear_combination omega * omega_cube

/-! Identities in `ℤ/3` used below; they are checked by enumeration. -/

lemma fin3_neg_mul_add : ∀ i a b : Fin 3, -(i * a + i * b) = i * (-(a + b)) := by decide

lemma fin3_mul_sub : ∀ p k l : Fin 3, p * l - p * k = p * (l - k) := by decide

lemma fin3_neg_add_add : ∀ x y x' y' : Fin 3, -(x + y) + (x' + y') = (x' - x) + (y' - y) := by
  decide

lemma fin3_conj (p₁ p₂ k₁ k₂ l₁ l₂ : Fin 3) :
    -(p₁ * k₁ + p₂ * k₂) + (p₁ * l₁ + p₂ * l₂) = p₁ * (l₁ - k₁) + p₂ * (l₂ - k₂) := by
  rw [fin3_neg_add_add, fin3_mul_sub, fin3_mul_sub]

lemma fin3_diag : ∀ j k₁ k₂ l₁ l₂ : Fin 3,
    -(j * k₁ + j * k₂) + (j * l₁ + j * l₂) = j * (l₁ + l₂ - (k₁ + k₂)) := by decide

lemma fin3_shift : ∀ j k₁ k₂ l₁ l₂ : Fin 3,
    -(j * k₁ + (j + 1) * k₂) + (j * l₁ + (j + 1) * l₂) =
      j * (l₁ + l₂ - (k₁ + k₂)) + (l₂ - k₂) := by decide

/-- Orthogonality of the characters of `ℤ/3`. -/
lemma sum_e3_mul (k : Fin 3) : ∑ j : Fin 3, e3 (j * k) = if k = 0 then 3 else 0 := by
  have h22 : (2 : Fin 3) * 2 = 1 := by decide
  fin_cases k
  · show ∑ j : Fin 3, e3 (j * 0) = if (0 : Fin 3) = 0 then 3 else 0
    simp
  · show ∑ j : Fin 3, e3 (j * 1) = if (1 : Fin 3) = 0 then 3 else 0
    rw [if_neg (by decide), Fin.sum_univ_three]
    simp only [mul_one, e3_zero, e3_one, e3_two]
    linear_combination omega_sq_add
  · show ∑ j : Fin 3, e3 (j * 2) = if (2 : Fin 3) = 0 then 3 else 0
    rw [if_neg (by decide), Fin.sum_univ_three]
    simp only [zero_mul, one_mul, h22, e3_zero, e3_one, e3_two]
    linear_combination omega_sq_add

lemma sum_e3_two (m n : Fin 3) :
    ∑ P : Fin 3 × Fin 3, e3 (P.1 * m + P.2 * n) = if m = 0 ∧ n = 0 then 9 else 0 := by
  simp only [Fintype.sum_prod_type, e3_add, ← Finset.sum_mul_sum, sum_e3_mul]
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]
  norm_num

/-! ### Rank-one operators -/

lemma conjTranspose_proj {n : Type*} (w : n → ℂ) : (proj w)ᴴ = proj w := by
  simp [proj, conjTranspose_vecMulVec]

/-- `⟨x|ψ⟩⟨ψ|x⟩ = |⟨ψ|x⟩|²`. -/
lemma star_dot_proj_mulVec {n : Type*} [Fintype n] (ψ x : n → ℂ) :
    star x ⬝ᵥ (proj ψ *ᵥ x) = ((Complex.normSq (star ψ ⬝ᵥ x) : ℝ) : ℂ) := by
  have h : star x ⬝ᵥ (proj ψ *ᵥ x) = (star ψ ⬝ᵥ x) * star (star ψ ⬝ᵥ x) := by
    simp only [proj, dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [h, Complex.star_def, Complex.mul_conj]

lemma star_single_dot {n : Type*} [Fintype n] [DecidableEq n] (p₀ : n) (x : n → ℂ) :
    star (Pi.single p₀ (1 : ℂ)) ⬝ᵥ x = x p₀ := by
  rw [← Pi.single_star, star_one, single_dotProduct, one_mul]

lemma star_dot_self {n : Type*} [Fintype n] (x : n → ℂ) :
    star x ⬝ᵥ x = ((∑ p, Complex.normSq (x p) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

/-- Conjugating a rank-one operator. -/
lemma conj_proj {n : Type*} [Fintype n] (U : Matrix n n ℂ) (ψ : n → ℂ) :
    Uᴴ * proj ψ * U = proj (Uᴴ *ᵥ ψ) := by
  rw [proj, proj, mul_vecMulVec, vecMulVec_mul, star_mulVec, conjTranspose_conjTranspose]

/-- The quadratic form of a conjugated operator. -/
lemma star_dot_conj_mulVec {n : Type*} [Fintype n] (U M : Matrix n n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((Uᴴ * M * U) *ᵥ x) = star (U *ᵥ x) ⬝ᵥ (M *ᵥ (U *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

/-! ### The inequality behind the block-positivity of the Choi–Lam witness -/

/-- The arithmetic–geometric mean inequality for `A₀²A₁`, `A₁²A₂`, `A₂²A₀`. -/
lemma amgm_cyclic (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * a * b * c ≤ a ^ 2 * b + b ^ 2 * c + c ^ 2 * a := by
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac
  all_goals first
    | nlinarith [mul_nonneg ha (sq_nonneg (b - c)),
        mul_nonneg ha (mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hac)),
        mul_nonneg (sq_nonneg (b - a)) (sub_nonneg.2 hac)]
    | nlinarith [mul_nonneg hb (sq_nonneg (c - a)),
        mul_nonneg hb (mul_nonneg (sub_nonneg.2 hbc) (sub_nonneg.2 hab)),
        mul_nonneg (sq_nonneg (c - b)) (sub_nonneg.2 hab)]
    | nlinarith [mul_nonneg hc (sq_nonneg (a - b)),
        mul_nonneg hc (mul_nonneg (sub_nonneg.2 hac) (sub_nonneg.2 hbc)),
        mul_nonneg (sq_nonneg (a - c)) (sub_nonneg.2 hbc)]

/-- The inequality `(∑ x_j y_j)² ≤ ∑ d_j y_j²` with `d_j = 2 x_j² + x_{j-1}²` of Appendix C.
With `D = d₀ d₁ d₂`, the Cauchy–Schwarz inequality and the arithmetic–geometric mean inequality
give `D · (∑ d_j y_j² - (∑ x_j y_j)²) ≥ 0`; the case `D = 0` is treated separately. -/
lemma choi_ineq (x0 x1 x2 y0 y1 y2 : ℝ) :
    (x0 * y0 + x1 * y1 + x2 * y2) ^ 2 ≤
      (2 * x0 ^ 2 + x2 ^ 2) * y0 ^ 2 + (2 * x1 ^ 2 + x0 ^ 2) * y1 ^ 2 +
        (2 * x2 ^ 2 + x1 ^ 2) * y2 ^ 2 := by
  have hd0 : 0 ≤ 2 * x0 ^ 2 + x2 ^ 2 := by positivity
  have hd1 : 0 ≤ 2 * x1 ^ 2 + x0 ^ 2 := by positivity
  have hd2 : 0 ≤ 2 * x2 ^ 2 + x1 ^ 2 := by positivity
  by_cases hD : 0 < (2 * x0 ^ 2 + x2 ^ 2) * (2 * x1 ^ 2 + x0 ^ 2) * (2 * x2 ^ 2 + x1 ^ 2)
  · have hag := amgm_cyclic (x0 ^ 2) (x1 ^ 2) (x2 ^ 2) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    have hsum : 0 ≤ (2 * x0 ^ 2 + x2 ^ 2) * y0 ^ 2 + (2 * x1 ^ 2 + x0 ^ 2) * y1 ^ 2 +
        (2 * x2 ^ 2 + x1 ^ 2) * y2 ^ 2 := by positivity
    have key : (2 * x0 ^ 2 + x2 ^ 2) * (2 * x1 ^ 2 + x0 ^ 2) * (2 * x2 ^ 2 + x1 ^ 2) *
        ((2 * x0 ^ 2 + x2 ^ 2) * y0 ^ 2 + (2 * x1 ^ 2 + x0 ^ 2) * y1 ^ 2 +
          (2 * x2 ^ 2 + x1 ^ 2) * y2 ^ 2 - (x0 * y0 + x1 * y1 + x2 * y2) ^ 2) =
        ((x0 ^ 2) ^ 2 * x1 ^ 2 + (x1 ^ 2) ^ 2 * x2 ^ 2 + (x2 ^ 2) ^ 2 * x0 ^ 2 -
            3 * x0 ^ 2 * x1 ^ 2 * x2 ^ 2) *
          ((2 * x0 ^ 2 + x2 ^ 2) * y0 ^ 2 + (2 * x1 ^ 2 + x0 ^ 2) * y1 ^ 2 +
            (2 * x2 ^ 2 + x1 ^ 2) * y2 ^ 2) +
        (2 * x2 ^ 2 + x1 ^ 2) *
          ((2 * x1 ^ 2 + x0 ^ 2) * x0 * y1 - (2 * x0 ^ 2 + x2 ^ 2) * x1 * y0) ^ 2 +
        (2 * x1 ^ 2 + x0 ^ 2) *
          ((2 * x2 ^ 2 + x1 ^ 2) * x0 * y2 - (2 * x0 ^ 2 + x2 ^ 2) * x2 * y0) ^ 2 +
        (2 * x0 ^ 2 + x2 ^ 2) *
          ((2 * x2 ^ 2 + x1 ^ 2) * x1 * y2 - (2 * x1 ^ 2 + x0 ^ 2) * x2 * y1) ^ 2 := by
      ring
    have hnn : 0 ≤ (2 * x0 ^ 2 + x2 ^ 2) * (2 * x1 ^ 2 + x0 ^ 2) * (2 * x2 ^ 2 + x1 ^ 2) *
        ((2 * x0 ^ 2 + x2 ^ 2) * y0 ^ 2 + (2 * x1 ^ 2 + x0 ^ 2) * y1 ^ 2 +
          (2 * x2 ^ 2 + x1 ^ 2) * y2 ^ 2 - (x0 * y0 + x1 * y1 + x2 * y2) ^ 2) := by
      rw [key]
      have t1 := mul_nonneg (sub_nonneg.2 hag) hsum
      have t2 := mul_nonneg hd2 (sq_nonneg
        ((2 * x1 ^ 2 + x0 ^ 2) * x0 * y1 - (2 * x0 ^ 2 + x2 ^ 2) * x1 * y0))
      have t3 := mul_nonneg hd1 (sq_nonneg
        ((2 * x2 ^ 2 + x1 ^ 2) * x0 * y2 - (2 * x0 ^ 2 + x2 ^ 2) * x2 * y0))
      have t4 := mul_nonneg hd0 (sq_nonneg
        ((2 * x2 ^ 2 + x1 ^ 2) * x1 * y2 - (2 * x1 ^ 2 + x0 ^ 2) * x2 * y1))
      linarith
    have := (mul_nonneg_iff_of_pos_left hD).mp hnn
    linarith
  · have hzero : (2 * x0 ^ 2 + x2 ^ 2) * (2 * x1 ^ 2 + x0 ^ 2) * (2 * x2 ^ 2 + x1 ^ 2) = 0 :=
      le_antisymm (not_lt.mp hD) (by positivity)
    have hsq : ∀ s t : ℝ, 2 * s ^ 2 + t ^ 2 = 0 → s = 0 ∧ t = 0 := by
      intro s t h
      have hs : s ^ 2 = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
      have ht : t ^ 2 = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
      exact ⟨by simpa using hs, by simpa using ht⟩
    rcases mul_eq_zero.mp hzero with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · obtain ⟨rfl, rfl⟩ := hsq x0 x2 h0
        nlinarith [sq_nonneg (x1 * y1), sq_nonneg (x1 * y2)]
      · obtain ⟨rfl, rfl⟩ := hsq x1 x0 h1
        nlinarith [sq_nonneg (x2 * y2), sq_nonneg (x2 * y0)]
    · obtain ⟨rfl, rfl⟩ := hsq x2 x1 h2
      nlinarith [sq_nonneg (x0 * y0), sq_nonneg (x0 * y1)]

/-! ### The Choi–Lam witness in the computational basis -/

/-- The vector `|Ω⟩ = ∑_j |jj⟩`. -/
def omegaVec : Fin 3 × Fin 3 → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-- The Choi–Lam witness `W = ∑_j (2 |jj⟩⟨jj| + |j,j+1⟩⟨j,j+1|) - |Ω⟩⟨Ω|` of Appendix C
(indices modulo `3`). -/
def choiLam : Op₁ 3 3 :=
  (∑ j : Fin 3, ((2 : ℂ) • proj (Pi.single (j, j) (1 : ℂ)) +
    proj (Pi.single (j, j + 1) (1 : ℂ)))) - proj omegaVec

lemma choiLam_isHermitian : choiLam.IsHermitian := by
  simp [IsHermitian, choiLam, conjTranspose_sub, conjTranspose_sum, conjTranspose_add,
    conjTranspose_smul, conjTranspose_proj]

lemma star_omegaVec_dot (x : Fin 3 × Fin 3 → ℂ) : star omegaVec ⬝ᵥ x = ∑ j, x (j, j) := by
  have h : ∀ i k : Fin 3, star (if i = k then (1 : ℂ) else 0) = if i = k then 1 else 0 := by
    intro i k
    split_ifs <;> simp
  simp [dotProduct, omegaVec, Fintype.sum_prod_type, h]

/-- The quadratic form of the Choi–Lam witness. -/
lemma choiLam_quad (x : Fin 3 × Fin 3 → ℂ) :
    star x ⬝ᵥ (choiLam *ᵥ x) =
      (((∑ j : Fin 3, (2 * Complex.normSq (x (j, j)) + Complex.normSq (x (j, j + 1)))) -
        Complex.normSq (∑ j : Fin 3, x (j, j)) : ℝ) : ℂ) := by
  simp only [choiLam, sub_mulVec, sum_mulVec, add_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_sum, dotProduct_add, dotProduct_smul, star_dot_proj_mulVec, star_single_dot,
    star_omegaVec_dot, smul_eq_mul]
  push_cast
  ring

/-- **Block-positivity of the Choi–Lam witness** (Appendix C). -/
theorem choiLam_blockPositive (u v : Fin 3 → ℂ) : 0 ≤ pW choiLam u v := by
  unfold pW
  rw [choiLam_quad, Complex.ofReal_re]
  simp only [Fin.sum_univ_three, tprod_apply, Complex.normSq_mul]
  have h20 : (2 : Fin 3) + 1 = 0 := by decide
  have h01 : (0 : Fin 3) + 1 = 1 := by decide
  have h12 : (1 : Fin 3) + 1 = 2 := by decide
  rw [h20, h01, h12]
  have hnorm : Complex.normSq (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ≤
      (‖u 0‖ * ‖v 0‖ + ‖u 1‖ * ‖v 1‖ + ‖u 2‖ * ‖v 2‖) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    have h1 : ‖u 0 * v 0 + u 1 * v 1 + u 2 * v 2‖ ≤
        ‖u 0‖ * ‖v 0‖ + ‖u 1‖ * ‖v 1‖ + ‖u 2‖ * ‖v 2‖ := by
      calc ‖u 0 * v 0 + u 1 * v 1 + u 2 * v 2‖
          ≤ ‖u 0 * v 0 + u 1 * v 1‖ + ‖u 2 * v 2‖ := norm_add_le _ _
        _ ≤ ‖u 0 * v 0‖ + ‖u 1 * v 1‖ + ‖u 2 * v 2‖ := by
            have := norm_add_le (u 0 * v 0) (u 1 * v 1)
            linarith
        _ = _ := by simp only [norm_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hchoi := choi_ineq ‖u 0‖ ‖u 1‖ ‖u 2‖ ‖v 0‖ ‖v 1‖ ‖v 2‖
  simp only [Complex.normSq_eq_norm_sq] at hnorm ⊢
  nlinarith [hnorm, hchoi]

lemma normSq_add_three_le (a b c : ℂ) :
    Complex.normSq (a + b + c) ≤
      3 * (Complex.normSq a + Complex.normSq b + Complex.normSq c) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.re - c.re), sq_nonneg (b.re - c.re),
    sq_nonneg (a.im - b.im), sq_nonneg (a.im - c.im), sq_nonneg (b.im - c.im)]

lemma quad_one_sub_half_choiLam (x : Fin 3 × Fin 3 → ℂ) :
    star x ⬝ᵥ ((1 - (2⁻¹ : ℂ) • choiLam) *ᵥ x) =
      (((∑ p, Complex.normSq (x p)) - 2⁻¹ *
        ((∑ j : Fin 3, (2 * Complex.normSq (x (j, j)) + Complex.normSq (x (j, j + 1)))) -
          Complex.normSq (∑ j : Fin 3, x (j, j))) : ℝ) : ℂ) := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, choiLam_quad,
    star_dot_self]
  push_cast
  simp [smul_eq_mul]

lemma quad_one_add_half_choiLam (x : Fin 3 × Fin 3 → ℂ) :
    star x ⬝ᵥ ((1 + (2⁻¹ : ℂ) • choiLam) *ᵥ x) =
      (((∑ p, Complex.normSq (x p)) + 2⁻¹ *
        ((∑ j : Fin 3, (2 * Complex.normSq (x (j, j)) + Complex.normSq (x (j, j + 1)))) -
          Complex.normSq (∑ j : Fin 3, x (j, j))) : ℝ) : ℂ) := by
  rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, choiLam_quad,
    star_dot_self]
  push_cast
  simp [smul_eq_mul]

/-- `W ≤ 2` for the Choi–Lam witness. -/
lemma one_sub_half_choiLam_posSemidef : (1 - (2⁻¹ : ℂ) • choiLam).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [IsHermitian, conjTranspose_sub, conjTranspose_smul, choiLam_isHermitian.eq]
  · rw [quad_one_sub_half_choiLam]
    refine Complex.zero_le_real.mpr ?_
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    have h20 : (2 : Fin 3) + 1 = 0 := by decide
    have h01 : (0 : Fin 3) + 1 = 1 := by decide
    have h12 : (1 : Fin 3) + 1 = 2 := by decide
    rw [h20, h01, h12]
    nlinarith [Complex.normSq_nonneg (x (0, 1)), Complex.normSq_nonneg (x (0, 2)),
      Complex.normSq_nonneg (x (1, 0)), Complex.normSq_nonneg (x (1, 2)),
      Complex.normSq_nonneg (x (2, 0)), Complex.normSq_nonneg (x (2, 1)),
      Complex.normSq_nonneg (x (0, 0) + x (1, 1) + x (2, 2))]

/-- `W ≥ -2` for the Choi–Lam witness. -/
lemma one_add_half_choiLam_posSemidef : (1 + (2⁻¹ : ℂ) • choiLam).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [IsHermitian, conjTranspose_add, conjTranspose_smul, choiLam_isHermitian.eq]
  · rw [quad_one_add_half_choiLam]
    refine Complex.zero_le_real.mpr ?_
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    have h20 : (2 : Fin 3) + 1 = 0 := by decide
    have h01 : (0 : Fin 3) + 1 = 1 := by decide
    have h12 : (1 : Fin 3) + 1 = 2 := by decide
    rw [h20, h01, h12]
    nlinarith [Complex.normSq_nonneg (x (0, 1)), Complex.normSq_nonneg (x (0, 2)),
      Complex.normSq_nonneg (x (1, 0)), Complex.normSq_nonneg (x (1, 2)),
      Complex.normSq_nonneg (x (2, 0)), Complex.normSq_nonneg (x (2, 1)),
      Complex.normSq_nonneg (x (0, 0)), Complex.normSq_nonneg (x (1, 1)),
      Complex.normSq_nonneg (x (2, 2)), normSq_add_three_le (x (0, 0)) (x (1, 1)) (x (2, 2))]

/-! ### The Fourier basis -/

/-- The Fourier matrix on `ℂ³ ⊗ ℂ³`, not normalised: `U_{(j₁,j₂),(k₁,k₂)} = ω^{j₁k₁ + j₂k₂}`.
Its columns are `3 |f_{k₁} f_{k₂}⟩`. -/
def fourierU : Op₁ 3 3 := Matrix.of fun p q => e3 (p.1 * q.1 + p.2 * q.2)

/-- The Fourier matrix on `ℂ³`, not normalised. -/
def fourier1 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun j k => e3 (j * k)

lemma fourierU_mulVec_tprod (u v : Fin 3 → ℂ) :
    fourierU *ᵥ tprod u v = tprod (fourier1 *ᵥ u) (fourier1 *ᵥ v) := by
  funext p
  simp only [mulVec, dotProduct, fourierU, fourier1, of_apply, tprod_apply,
    Fintype.sum_prod_type, e3_add, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma fourierU_conj_mul : fourierUᴴ * fourierU = (9 : ℂ) • (1 : Op₁ 3 3) := by
  ext K L
  have h : ∀ P : Fin 3 × Fin 3, star (e3 (P.1 * K.1 + P.2 * K.2)) * e3 (P.1 * L.1 + P.2 * L.2) =
      e3 (P.1 * (L.1 - K.1) + P.2 * (L.2 - K.2)) := by
    intro P
    rw [star_e3, ← e3_add, fin3_conj]
  simp only [Matrix.mul_apply, conjTranspose_apply, fourierU, of_apply, h, sum_e3_two,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sub_eq_zero]
  by_cases hKL : K = L
  · subst hKL
    simp
  · have : ¬(L.1 = K.1 ∧ L.2 = K.2) := fun h' => hKL (Prod.ext h'.1.symm h'.2.symm)
    simp [hKL, this]

/-- The matrix of the Choi–Lam witness in the Fourier basis: `⟨f_K| W |f_L⟩`. -/
def choiLamF : Op₁ 3 3 := (9⁻¹ : ℂ) • (fourierUᴴ * choiLam * fourierU)

lemma inv_nine_nonneg : (0 : ℂ) ≤ (9⁻¹ : ℂ) := by
  have : (9⁻¹ : ℂ) = ((9⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  exact Complex.zero_le_real.mpr (by norm_num)

/-- Block-positivity in the Fourier basis. -/
theorem choiLamF_blockPositive (u v : Fin 3 → ℂ) : 0 ≤ pW choiLamF u v := by
  unfold pW choiLamF
  rw [smul_mulVec, dotProduct_smul, star_dot_conj_mulVec, fourierU_mulVec_tprod]
  have h := choiLam_blockPositive (fourier1 *ᵥ u) (fourier1 *ᵥ v)
  unfold pW at h
  have h9 : (9⁻¹ : ℂ) = ((9⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h9, smul_eq_mul, Complex.re_ofReal_mul]
  positivity

lemma one_sub_half_choiLamF :
    1 - (2⁻¹ : ℂ) • choiLamF =
      (9⁻¹ : ℂ) • (fourierUᴴ * (1 - (2⁻¹ : ℂ) • choiLam) * fourierU) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, fourierU_conj_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_sub, smul_smul, choiLamF, smul_smul, smul_smul]
  norm_num

lemma one_add_half_choiLamF :
    1 + (2⁻¹ : ℂ) • choiLamF =
      (9⁻¹ : ℂ) • (fourierUᴴ * (1 + (2⁻¹ : ℂ) • choiLam) * fourierU) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, fourierU_conj_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_add, smul_smul, choiLamF, smul_smul, smul_smul]
  norm_num

/-- `W ≤ 2` in the Fourier basis. -/
lemma one_sub_half_choiLamF_posSemidef : (1 - (2⁻¹ : ℂ) • choiLamF).PosSemidef := by
  rw [one_sub_half_choiLamF]
  exact PosSemidef.smul (one_sub_half_choiLam_posSemidef.conjTranspose_mul_mul_same fourierU)
    inv_nine_nonneg

/-- `W ≥ -2` in the Fourier basis. -/
lemma one_add_half_choiLamF_posSemidef : (1 + (2⁻¹ : ℂ) • choiLamF).PosSemidef := by
  rw [one_add_half_choiLamF]
  exact PosSemidef.smul (one_add_half_choiLam_posSemidef.conjTranspose_mul_mul_same fourierU)
    inv_nine_nonneg

lemma fourierU_conj_mulVec_single (P K : Fin 3 × Fin 3) :
    (fourierUᴴ *ᵥ Pi.single P (1 : ℂ)) K = e3 (-(P.1 * K.1 + P.2 * K.2)) := by
  simp [mulVec, dotProduct, Pi.single_apply, conjTranspose_apply, fourierU, star_e3]

lemma fourierU_conj_mulVec_omegaVec (K : Fin 3 × Fin 3) :
    (fourierUᴴ *ᵥ omegaVec) K = if K.1 + K.2 = 0 then 3 else 0 := by
  have h : ∀ i : Fin 3, -(i * K.1 + i * K.2) = i * (-(K.1 + K.2)) := fun i =>
    fin3_neg_mul_add i K.1 K.2
  simp only [mulVec, dotProduct, conjTranspose_apply, fourierU, of_apply, omegaVec, star_e3,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, h, sum_e3_mul, neg_eq_zero]

/-- **The Choi–Lam witness in the Fourier basis** (Appendix C):
`⟨f_{k₁} f_{k₂}| W |f_{l₁} f_{l₂}⟩ = δ_{k₁+k₂, l₁+l₂} ((2 + ω^{-(k₂-l₂)})/3 - δ_{k₁+k₂, 0})`. -/
theorem choiLamF_apply (K L : Fin 3 × Fin 3) :
    choiLamF K L = (if K.1 + K.2 = L.1 + L.2 then (2 + e3 (L.2 - K.2)) / 3 else 0) -
      (if K.1 + K.2 = 0 ∧ L.1 + L.2 = 0 then 1 else 0) := by
  have hW : fourierUᴴ * choiLam * fourierU =
      (∑ j : Fin 3, ((2 : ℂ) • proj (fourierUᴴ *ᵥ Pi.single (j, j) (1 : ℂ)) +
        proj (fourierUᴴ *ᵥ Pi.single (j, j + 1) (1 : ℂ)))) - proj (fourierUᴴ *ᵥ omegaVec) := by
    simp only [choiLam, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, conj_proj]
  have h1 : ∀ j : Fin 3, e3 (-(j * K.1 + j * K.2)) * e3 (j * L.1 + j * L.2) =
      e3 (j * (L.1 + L.2 - (K.1 + K.2))) := by
    intro j
    rw [← e3_add, fin3_diag]
  have h2 : ∀ j : Fin 3, e3 (-(j * K.1 + (j + 1) * K.2)) * e3 (j * L.1 + (j + 1) * L.2) =
      e3 (j * (L.1 + L.2 - (K.1 + K.2))) * e3 (L.2 - K.2) := by
    intro j
    rw [← e3_add, ← e3_add, fin3_shift]
  have hstar : ∀ c : Prop, ∀ [Decidable c], star (if c then (3 : ℂ) else 0) =
      if c then 3 else 0 := by
    intro c _
    split_ifs <;> simp
  have hiff : (L.1 + L.2 - (K.1 + K.2) = 0) ↔ (K.1 + K.2 = L.1 + L.2) := by
    rw [sub_eq_zero]
    exact eq_comm
  simp only [choiLamF, hW, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.add_apply, proj, vecMulVec_apply, Pi.star_apply, fourierU_conj_mulVec_single,
    fourierU_conj_mulVec_omegaVec, star_e3, neg_neg, smul_eq_mul, h1, h2, hstar]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_e3_mul]
  simp only [hiff]
  generalize hA : K.1 + K.2 = A
  generalize hB : L.1 + L.2 = B
  by_cases hAB : A = B
  · subst hAB
    by_cases hA0 : A = 0
    · subst hA0
      simp only [if_true, and_self]
      ring
    · simp only [hA0, if_true, if_false, false_and]
      ring
  · by_cases hA0 : A = 0
    · subst hA0
      have hB0 : ¬B = 0 := fun h => hAB h.symm
      simp [hAB, hB0]
    · simp [hAB, hA0]

end PPTBose
