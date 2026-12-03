import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The Fejér kernel as a polynomial

Let `T_n` be the Chebyshev polynomial of the first kind. Since `T_n(1) = 1`, the polynomial
`T_n - 1` is divisible by `X - 1`. For `n ≥ 1` the polynomial

  `fejer n = (T_n - 1) / (n² (X - 1))`

has degree at most `n - 1` and satisfies `fejer n (x) · n² (1 - x) = 1 - T_n(x)`. Writing
`x = cos 2θ`, this reads `fejer n (cos 2θ) · n² · 2 sin² θ = 2 sin² (nθ)`, so `fejer n` is the
Fejér kernel `sin² (nθ) / (n² sin² θ)`. For `-1 ≤ x ≤ 1`:

* `fejer n (1) = 1` and `0 ≤ fejer n (x) ≤ 1` (`fejer_eval_one`, `fejer_nonneg`, `fejer_le_one`);
* `fejer n (x) · n² (1 - x) ≤ 2` (`fejer_mul_le_two`), since `|T_n| ≤ 1` on `[-1, 1]`;
* `fejer n (x) ≥ 4 / π²` if `n² (1 - x) ≤ 2` (`fejer_ge`).

The bound `fejer n ≤ 1` comes from `|sin (n t)| ≤ n |sin t|`, and the lower bound from
`(2/π) t ≤ sin t ≤ t` for `0 ≤ t ≤ π/2`.
-/

open Polynomial Real

noncomputable section

namespace PPTBose

/-- The quotient `(T_n - 1) / (X - 1)`. -/
def fejerQ (n : ℕ) : ℝ[X] := (Chebyshev.T ℝ n - 1) /ₘ (X - C 1)

/-- The Fejér kernel `(T_n - 1) / (n² (X - 1))` as a polynomial. -/
def fejer (n : ℕ) : ℝ[X] := C ((n : ℝ) ^ 2)⁻¹ * fejerQ n

/-- `(X - 1) · fejerQ n = T_n - 1`. -/
theorem X_sub_one_mul_fejerQ (n : ℕ) : (X - C 1) * fejerQ n = Chebyshev.T ℝ n - 1 := by
  rw [fejerQ, mul_divByMonic_eq_iff_isRoot, IsRoot, eval_sub, Chebyshev.T_eval_one, eval_one,
    sub_self]

theorem natDegree_fejerQ (n : ℕ) : (fejerQ n).natDegree ≤ n - 1 := by
  rw [fejerQ, natDegree_divByMonic _ (monic_X_sub_C 1), natDegree_X_sub_C]
  have h : (Chebyshev.T ℝ n - 1).natDegree ≤ n := by
    refine (natDegree_sub_le _ _).trans ?_
    simp [Chebyshev.natDegree_T]
  omega

/-- The Fejér kernel `fejer n` has degree at most `n - 1`. -/
theorem natDegree_fejer (n : ℕ) : (fejer n).natDegree ≤ n - 1 :=
  (natDegree_C_mul_le _ _).trans (natDegree_fejerQ n)

/-- `fejerQ n (1) = T_n'(1) = n²`. -/
theorem fejerQ_eval_one (n : ℕ) : (fejerQ n).eval 1 = (n : ℝ) ^ 2 := by
  have h := congrArg (fun p => (derivative p).eval 1) (X_sub_one_mul_fejerQ n)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    derivative_one, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
    add_zero] at h
  rw [h, Chebyshev.derivative_T_eval_one]
  push_cast
  ring

theorem fejer_eval (n : ℕ) (x : ℝ) : (fejer n).eval x = ((n : ℝ) ^ 2)⁻¹ * (fejerQ n).eval x := by
  simp [fejer]

theorem fejerQ_eval_mul (n : ℕ) (x : ℝ) :
    (fejerQ n).eval x * (1 - x) = 1 - (Chebyshev.T ℝ n).eval x := by
  have h := congrArg (eval x) (X_sub_one_mul_fejerQ n)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one] at h
  linear_combination -h

/-- The defining identity `fejer n (x) · n² (1 - x) = 1 - T_n(x)`. -/
theorem fejer_eval_mul (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    (fejer n).eval x * ((n : ℝ) ^ 2 * (1 - x)) = 1 - (Chebyshev.T ℝ n).eval x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2 : ((n : ℝ) ^ 2) ≠ 0 := (pow_pos hn0 2).ne'
  rw [fejer_eval, ← fejerQ_eval_mul]
  calc ((n : ℝ) ^ 2)⁻¹ * (fejerQ n).eval x * ((n : ℝ) ^ 2 * (1 - x))
      = (((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2) * ((fejerQ n).eval x * (1 - x)) := by ring
    _ = (fejerQ n).eval x * (1 - x) := by rw [inv_mul_cancel₀ hn2, one_mul]

/-- `fejer n (1) = 1`. -/
theorem fejer_eval_one (n : ℕ) (hn : 1 ≤ n) : (fejer n).eval 1 = 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [fejer_eval, fejerQ_eval_one]
  exact inv_mul_cancel₀ (pow_pos hn0 2).ne'

/-! ## Trigonometric form -/

theorem one_sub_cos_two_mul (t : ℝ) : 1 - cos (2 * t) = 2 * sin t ^ 2 := by
  rw [cos_two_mul', cos_sq']
  ring

/-- `|sin (n t)| ≤ n |sin t|`. -/
theorem abs_sin_nat_mul_le (n : ℕ) (t : ℝ) : |sin (n * t)| ≤ n * |sin t| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e : ((k + 1 : ℕ) : ℝ) * t = k * t + t := by push_cast; ring
    rw [e, sin_add]
    calc |sin (k * t) * cos t + cos (k * t) * sin t|
        ≤ |sin (k * t) * cos t| + |cos (k * t) * sin t| := abs_add_le _ _
      _ = |sin (k * t)| * |cos t| + |cos (k * t)| * |sin t| := by rw [abs_mul, abs_mul]
      _ ≤ |sin (k * t)| * 1 + 1 * |sin t| := by
          gcongr
          · exact abs_cos_le_one t
          · exact abs_cos_le_one _
      _ ≤ k * |sin t| + |sin t| := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * |sin t| := by push_cast; ring

/-- For `x = cos 2θ`: `fejer n (x) · n² · 2 sin² θ = 2 sin² (nθ)`. -/
theorem fejer_trig (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    (fejer n).eval (cos (2 * θ)) * ((n : ℝ) ^ 2 * (2 * sin θ ^ 2)) = 2 * sin (n * θ) ^ 2 := by
  rw [← one_sub_cos_two_mul θ, fejer_eval_mul n hn, Chebyshev.T_real_cos, ← one_sub_cos_two_mul]
  congr 2
  push_cast
  ring

/-- A point `x` of `[-1, 1)` is `cos 2θ` for some `0 < θ ≤ π/2`. -/
theorem exists_cos_two_mul {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x < 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ π / 2 ∧ cos (2 * θ) = x ∧ 0 < sin θ := by
  refine ⟨arccos x / 2, by linarith [arccos_nonneg x], by linarith [arccos_le_pi x], ?_, ?_⟩
  · rw [show 2 * (arccos x / 2) = arccos x by ring]
    exact cos_arccos hx1 hx2.le
  · have h : 2 * sin (arccos x / 2) ^ 2 = 1 - x := by
      rw [← one_sub_cos_two_mul, show 2 * (arccos x / 2) = arccos x by ring,
        cos_arccos hx1 hx2.le]
    have h0 : 0 ≤ sin (arccos x / 2) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [arccos_nonneg x])
        (by linarith [arccos_le_pi x, pi_pos])
    rcases h0.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0] at h
      linarith

/-! ## Bounds on `[-1, 1]` -/

/-- `fejer n ≥ 0` on `[-1, 1]`. -/
theorem fejer_nonneg (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    0 ≤ (fejer n).eval x := by
  rcases hx2.lt_or_eq with hlt | rfl
  · obtain ⟨θ, -, -, hcos, hsin⟩ := exists_cos_two_mul hx1 hlt
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hP : 0 < (n : ℝ) ^ 2 * (2 * sin θ ^ 2) := by positivity
    have h := fejer_trig n hn θ
    rw [hcos] at h
    refine le_of_mul_le_mul_right ?_ hP
    rw [h, zero_mul]
    positivity
  · rw [fejer_eval_one n hn]
    exact zero_le_one

/-- `fejer n ≤ 1` on `[-1, 1]`. -/
theorem fejer_le_one (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    (fejer n).eval x ≤ 1 := by
  rcases hx2.lt_or_eq with hlt | rfl
  · obtain ⟨θ, -, -, hcos, hsin⟩ := exists_cos_two_mul hx1 hlt
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hP : 0 < (n : ℝ) ^ 2 * (2 * sin θ ^ 2) := by positivity
    have h := fejer_trig n hn θ
    rw [hcos] at h
    have hs : sin (n * θ) ^ 2 ≤ (n : ℝ) ^ 2 * sin θ ^ 2 := by
      have h1 := abs_sin_nat_mul_le n θ
      calc sin (n * θ) ^ 2 = |sin (n * θ)| ^ 2 := (sq_abs _).symm
        _ ≤ ((n : ℝ) * |sin θ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (n : ℝ) ^ 2 * sin θ ^ 2 := by rw [mul_pow, sq_abs]
    refine le_of_mul_le_mul_right ?_ hP
    rw [h]
    linarith
  · rw [fejer_eval_one n hn]

/-- `fejer n (x) · n² (1 - x) ≤ 2` on `[-1, 1]`. -/
theorem fejer_mul_le_two (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    (fejer n).eval x * ((n : ℝ) ^ 2 * (1 - x)) ≤ 2 := by
  rw [fejer_eval_mul n hn]
  have h := Chebyshev.abs_eval_T_real_le_one (n : ℤ) (abs_le.mpr ⟨hx1, hx2⟩)
  linarith [(abs_le.mp h).1]

/-- `fejer n ≥ 4/π²` on `[-1, 1]` near `1`, namely where `n² (1 - x) ≤ 2`. -/
theorem fejer_ge (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1)
    (hnx : (n : ℝ) ^ 2 * (1 - x) ≤ 2) : 4 / π ^ 2 ≤ (fejer n).eval x := by
  have hpi2 : 4 ≤ π ^ 2 := by nlinarith [two_le_pi]
  rcases hx2.lt_or_eq with hlt | rfl
  · obtain ⟨θ, hθ0, hθ1, hcos, hsin⟩ := exists_cos_two_mul hx1 hlt
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hP : 0 < (n : ℝ) ^ 2 * (2 * sin θ ^ 2) := by positivity
    have h := fejer_trig n hn θ
    rw [hcos] at h
    -- `n sin θ ≤ 1`
    have h1x : 1 - x = 2 * sin θ ^ 2 := by rw [← hcos, one_sub_cos_two_mul]
    have hns : (n : ℝ) * sin θ ≤ 1 := by
      rw [h1x] at hnx
      nlinarith [sq_nonneg ((n : ℝ) * sin θ - 1)]
    -- `nθ ≤ π/2`
    have hj := mul_le_sin hθ0 hθ1
    have hnθ : (n : ℝ) * θ ≤ π / 2 := by
      have h2 : 2 / π * ((n : ℝ) * θ) ≤ 1 := by
        calc 2 / π * ((n : ℝ) * θ) = (n : ℝ) * (2 / π * θ) := by ring
          _ ≤ (n : ℝ) * sin θ := mul_le_mul_of_nonneg_left hj hn0.le
          _ ≤ 1 := hns
      rw [div_mul_eq_mul_div, div_le_one pi_pos] at h2
      linarith
    have hnθ0 : 0 ≤ (n : ℝ) * θ := by positivity
    have hj2 := mul_le_sin hnθ0 hnθ
    have hsθ := sin_le hθ0
    -- `sin (nθ) ≥ (2/π) n sin θ ≥ 0`
    have hlow : 2 / π * ((n : ℝ) * sin θ) ≤ sin (n * θ) := by
      calc 2 / π * ((n : ℝ) * sin θ) ≤ 2 / π * ((n : ℝ) * θ) := by gcongr
        _ ≤ sin (n * θ) := hj2
    have hlow0 : 0 ≤ 2 / π * ((n : ℝ) * sin θ) := by positivity
    have hsq : (2 / π * ((n : ℝ) * sin θ)) ^ 2 ≤ sin (n * θ) ^ 2 :=
      pow_le_pow_left₀ hlow0 hlow 2
    refine le_of_mul_le_mul_right ?_ hP
    rw [h]
    have e : 4 / π ^ 2 * ((n : ℝ) ^ 2 * (2 * sin θ ^ 2)) =
        2 * (2 / π * ((n : ℝ) * sin θ)) ^ 2 := by
      field_simp
      ring
    rw [e]
    linarith
  · rw [fejer_eval_one n hn, div_le_one (by positivity)]
    exact hpi2

end PPTBose
