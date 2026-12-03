import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import PPTBose.AppendixLowerDefs

/-!
# Lemma 15 (`lem:trig-bernstein`) and Bernstein's inequality

This file proves Lemma 15 of the paper, `PPTBose.trig_bernstein`, and Bernstein's inequality
with the sharp constant for trigonometric polynomials with values in a real normed space,
`PPTBose.trigPoly_deriv_norm_le`. A trigonometric polynomial of degree at most `n` is a function
`trigPoly n A B`, that is, `t ↦ ∑_{k ≤ n} (cos(kt) A_k + sin(kt) B_k)`.

## Bernstein's inequality

Let `m ≥ 1`, let `θ_k = (2k+1)π/(2m)` for `k = 0, …, 2m-1` (`rieszNode`) and let
`w_k = sin(m θ_k) / sin²(θ_k/2) = (-1)^k / sin²(θ_k/2)` (`rieszWeight`, `rieszWeight_eq`).
M. Riesz's interpolation formula (`riesz_interpolation`) states that every trigonometric
polynomial `G` of degree at most `m` satisfies

  `4m G'(t) = ∑_{k<2m} w_k G(t + θ_k)`.

Since `∑_k |w_k| = 4m²` (`sum_abs_rieszWeight`), the triangle inequality gives
`‖G'(t)‖ ≤ m S` whenever `‖G‖ ≤ S` everywhere. The formula is linear in `G`, so that it holds
for vector-valued `G` as soon as it holds for `cos(jt)` and `sin(jt)` with `0 ≤ j ≤ m`. By the
addition formulas this amounts to the two scalar identities

  `∑_k w_k cos(j θ_k) = 0` and `∑_k w_k sin(j θ_k) = 4mj` for `0 ≤ j ≤ m`

(`sum_rieszWeight_mul_cos`, `sum_rieszWeight_mul_sin`). In the first sum the terms for `k` and
`2m-1-k` cancel, because `θ_{2m-1-k} = 2π - θ_k`. For the second, write `S_j` for the left-hand
side. The identity `sin((j+2)θ) - 2 sin((j+1)θ) + sin(jθ) = -4 sin²(θ/2) sin((j+1)θ)` gives
`S_{j+2} - 2 S_{j+1} + S_j = -4 ∑_k sin(m θ_k) sin((j+1) θ_k)`. The sum on the right is `0` for
`j + 1 < m`, because `∑_k cos(p θ_k) = 0` for `0 < p < 2m` (a telescoping sum,
`sum_cos_rieszNode`), and it is `2m` for `j + 1 = m`. As `S_0 = 0`, this gives `S_j = j S_1` for
`j ≤ m`, and then `S_{m+1} = S_{m-1}` (which holds since `cos(m θ_k) = 0`) gives `S_1 = 4m`.

## Lemma 15

Let `G = trigPoly n A B` satisfy `G(t + π) = (-1)^n G(t)` and `‖G(t)‖ ≤ M(ϱ + |sin t|)` with
`0 < ϱ ≤ 1/n`, and put `h(t) = cos((n mod 2) t)`, so that `h = 1` for even `n` and `h = cos`
for odd `n`.

* *Division by `sin t`* (`exists_sin_smul_trigPoly`). The parity condition shows that only the
  frequencies `k ≡ n (mod 2)` contribute to `G`. For these, `cos(kt) - h(t)` and `sin(kt)` are
  `sin t` times a trigonometric polynomial of degree at most `n`, by induction on `k` in steps
  of two (`cos_sub_cos_mod_two_mem`). Hence `G(t) - h(t) G(0) = sin t · U(t)` for a
  trigonometric polynomial `U` of degree at most `n`.
* *The bound on `U`* (`norm_le_of_sin_smul`). We have `|sin t| ‖U(t)‖ ≤ M(2ϱ + |sin t|)`, so
  that `‖U(t₀)‖ ≤ (1 + 2π) M` at every point `t₀` with `|sin t₀| ≥ sin(1/(2n)) ≥ 1/(πn)`.
  Every `t` is within distance `1/(2n)` of such a point (`exists_near_abs_sin_ge`). With
  `S = sup ‖U‖`, Bernstein's inequality and the mean value inequality give
  `‖U(t)‖ ≤ (1 + 2π) M + S/2` for all `t`, hence `S ≤ 2(1 + 2π) M ≤ 15 M`.
* *Conclusion* (`trig_bernstein`). Differentiating at `0` gives `G'(0) = U(0)`, so that
  `G(t) - G(0) - sin t · G'(0) = (h(t) - 1) G(0) + sin t · (U(t) - U(0))`. The first term has
  norm at most `(t²/2) M ϱ`, and by Bernstein's inequality and the mean value inequality the
  second has norm at most `|t| · 15 n M |t|`.
-/

open Finset

noncomputable section

namespace PPTBose

/-! ## The nodes and weights of M. Riesz's interpolation formula -/

/-- The nodes `θ_k = (2k+1)π/(2m)` of M. Riesz's interpolation formula. -/
def rieszNode (m k : ℕ) : ℝ := (2 * (k : ℝ) + 1) * (Real.pi / (2 * (m : ℝ)))

/-- The weights `w_k = sin(m θ_k) / sin²(θ_k/2)` of M. Riesz's interpolation formula. For
`m ≥ 1` they are equal to `(-1)^k / sin²(θ_k/2)`, see `rieszWeight_eq`. -/
def rieszWeight (m k : ℕ) : ℝ :=
  Real.sin (m * rieszNode m k) / Real.sin (rieszNode m k / 2) ^ 2

theorem nat_mul_rieszNode {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (m : ℝ) * rieszNode m k = k * Real.pi + Real.pi / 2 := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rieszNode]
  field_simp

theorem cos_nat_mul_rieszNode {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    Real.cos (m * rieszNode m k) = 0 := by
  rw [nat_mul_rieszNode hm, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

theorem sin_nat_mul_rieszNode {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    Real.sin (m * rieszNode m k) = (-1) ^ k := by
  rw [nat_mul_rieszNode hm, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

theorem rieszWeight_eq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    rieszWeight m k = (-1) ^ k / Real.sin (rieszNode m k / 2) ^ 2 := by
  rw [rieszWeight, sin_nat_mul_rieszNode hm]

theorem sin_nat_mul_rieszNode_sq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    Real.sin (m * rieszNode m k) ^ 2 = 1 := by
  have h := Real.sin_sq_add_cos_sq (m * rieszNode m k)
  rw [cos_nat_mul_rieszNode hm] at h
  nlinarith

/-- `0 < θ_k/2 < π` for `k < 2m`, so that `sin(θ_k/2) > 0`. -/
theorem sin_half_rieszNode_pos {m k : ℕ} (hk : k < 2 * m) :
    0 < Real.sin (rieszNode m k / 2) := by
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (k : ℝ) + 1 ≤ 2 * m := by exact_mod_cast hk
  have e : rieszNode m k / 2 = Real.pi * ((2 * k + 1) / (4 * m)) := by
    rw [rieszNode]
    field_simp
    ring
  rw [e]
  have h1 : (2 * (k : ℝ) + 1) / (4 * m) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · nlinarith [Real.pi_pos]

/-- The nodes are symmetric about `π`: `θ_{2m-1-k} = 2π - θ_k`. -/
theorem rieszNode_reflect {m k : ℕ} (hk : k < 2 * m) :
    rieszNode m (2 * m - 1 - k) = 2 * Real.pi - rieszNode m k := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : ((2 * m - 1 - k : ℕ) : ℝ) = 2 * m - 1 - k := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [rieszNode, rieszNode, hc]
  field_simp
  ring

/-- `∑_k cos(p θ_k) = 0` for `0 < p < 2m`: with `a = π/(2m)` the sum telescopes, because
`2 sin(pa) cos(p θ_k) = sin(2pa(k+1)) - sin(2pak)`. -/
theorem sum_cos_rieszNode {m p : ℕ} (hp : 0 < p) (hp' : p < 2 * m) :
    ∑ k ∈ range (2 * m), Real.cos (p * rieszNode m k) = 0 := by
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hp2 : (p : ℝ) < 2 * m := by exact_mod_cast hp'
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.pi / (2 * m) := ⟨_, rfl⟩
  have ha_pos : 0 < a := by rw [ha]; positivity
  have h2ma : 2 * m * a = Real.pi := by rw [ha]; field_simp
  have hnode : ∀ k, rieszNode m k = (2 * k + 1) * a := fun k => by rw [rieszNode, ha]
  have hsin : Real.sin (p * a) ≠ 0 := by
    apply ne_of_gt
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    calc (p : ℝ) * a < 2 * m * a := by gcongr
      _ = Real.pi := h2ma
  have key : ∀ k : ℕ, 2 * Real.sin (p * a) * Real.cos (p * rieszNode m k) =
      Real.sin (2 * p * a * ((k + 1 : ℕ) : ℝ)) - Real.sin (2 * p * a * (k : ℝ)) := by
    intro k
    have h1 : 2 * (p : ℝ) * a * ((k + 1 : ℕ) : ℝ) = p * rieszNode m k + p * a := by
      rw [hnode]; push_cast; ring
    have h2 : 2 * (p : ℝ) * a * (k : ℝ) = p * rieszNode m k - p * a := by
      rw [hnode]; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have hsum : 2 * Real.sin (p * a) * ∑ k ∈ range (2 * m), Real.cos (p * rieszNode m k) = 0 := by
    rw [mul_sum, sum_congr rfl (fun k _ => key k),
      sum_range_sub (fun k : ℕ => Real.sin (2 * p * a * (k : ℝ)))]
    have e : 2 * (p : ℝ) * a * ((2 * m : ℕ) : ℝ) = ((2 * p : ℕ) : ℝ) * Real.pi := by
      push_cast; rw [← h2ma]; ring
    rw [e, Real.sin_nat_mul_pi]
    simp
  have h2 : (2 : ℝ) * Real.sin (p * a) ≠ 0 := mul_ne_zero two_ne_zero hsin
  exact (mul_eq_zero.mp hsum).resolve_left h2

/-- `∑_k sin(m θ_k) sin(q θ_k) = 0` for `0 < q < m`. -/
theorem sum_sin_mul_sin_rieszNode {m q : ℕ} (hq : 0 < q) (hq' : q < m) :
    ∑ k ∈ range (2 * m), Real.sin (m * rieszNode m k) * Real.sin (q * rieszNode m k) = 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, m = q + p := Nat.exists_eq_add_of_le hq'.le
  have hp : 0 < p := by omega
  have h1 := sum_cos_rieszNode (m := q + p) (p := p) hp (by omega)
  have h2 := sum_cos_rieszNode (m := q + p) (p := 2 * q + p) (by omega) (by omega)
  have key : ∀ k, Real.sin (((q + p : ℕ) : ℝ) * rieszNode (q + p) k) *
      Real.sin (q * rieszNode (q + p) k) =
      (Real.cos ((p : ℝ) * rieszNode (q + p) k) -
        Real.cos (((2 * q + p : ℕ) : ℝ) * rieszNode (q + p) k)) / 2 := by
    intro k
    have e1 : (p : ℝ) * rieszNode (q + p) k =
        ((q + p : ℕ) : ℝ) * rieszNode (q + p) k - q * rieszNode (q + p) k := by
      push_cast; ring
    have e2 : ((2 * q + p : ℕ) : ℝ) * rieszNode (q + p) k =
        ((q + p : ℕ) : ℝ) * rieszNode (q + p) k + q * rieszNode (q + p) k := by
      push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]; ring
  rw [sum_congr rfl (fun k _ => key k), ← sum_div, sum_sub_distrib, h1, h2]
  simp

/-- `∑_k sin²(m θ_k) = 2m`. -/
theorem sum_sin_sq_rieszNode {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ range (2 * m), Real.sin (m * rieszNode m k) * Real.sin (m * rieszNode m k) =
      2 * m := by
  rw [sum_congr rfl (fun k _ => by rw [← sq, sin_nat_mul_rieszNode_sq hm k])]
  simp

/-- `∑_k w_k cos(j θ_k) = 0`: the terms for `k` and `2m-1-k` cancel. -/
theorem sum_rieszWeight_mul_cos (m j : ℕ) :
    ∑ k ∈ range (2 * m), rieszWeight m k * Real.cos (j * rieszNode m k) = 0 := by
  have h := sum_range_reflect (fun k => rieszWeight m k * Real.cos (j * rieszNode m k)) (2 * m)
  have h2 : ∑ k ∈ range (2 * m), rieszWeight m (2 * m - 1 - k) *
      Real.cos (j * rieszNode m (2 * m - 1 - k)) =
      ∑ k ∈ range (2 * m), -(rieszWeight m k * Real.cos (j * rieszNode m k)) := by
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [rieszWeight, rieszWeight, rieszNode_reflect hk']
    have e1 : (m : ℝ) * (2 * Real.pi - rieszNode m k) =
        m * (2 * Real.pi) - m * rieszNode m k := by ring
    have e2 : (j : ℝ) * (2 * Real.pi - rieszNode m k) =
        j * (2 * Real.pi) - j * rieszNode m k := by ring
    have e3 : (2 * Real.pi - rieszNode m k) / 2 = Real.pi - rieszNode m k / 2 := by ring
    rw [e1, e2, e3, Real.sin_nat_mul_two_pi_sub, Real.cos_nat_mul_two_pi_sub, Real.sin_pi_sub]
    ring
  beta_reduce at h
  rw [h2, sum_neg_distrib] at h
  linarith

theorem sin_second_diff (j : ℕ) (θ : ℝ) :
    Real.sin (((j + 2 : ℕ) : ℝ) * θ) - 2 * Real.sin (((j + 1 : ℕ) : ℝ) * θ) +
        Real.sin ((j : ℝ) * θ) =
      -4 * Real.sin (θ / 2) ^ 2 * Real.sin (((j + 1 : ℕ) : ℝ) * θ) := by
  have e1 : ((j + 2 : ℕ) : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  have e2 : (j : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  have e3 : Real.sin (θ / 2) ^ 2 = 1 / 2 - Real.cos θ / 2 := by
    rw [Real.sin_sq_eq_half_sub, show (2 : ℝ) * (θ / 2) = θ by ring]
  rw [e1, e2, Real.sin_add, Real.sin_sub, e3]
  ring

theorem rieszWeight_mul_sin_step {m k : ℕ} (hk : k < 2 * m) (j : ℕ) :
    rieszWeight m k * Real.sin (((j + 2 : ℕ) : ℝ) * rieszNode m k) =
      2 * (rieszWeight m k * Real.sin (((j + 1 : ℕ) : ℝ) * rieszNode m k)) -
        rieszWeight m k * Real.sin ((j : ℝ) * rieszNode m k) -
        4 * (Real.sin (m * rieszNode m k) *
          Real.sin (((j + 1 : ℕ) : ℝ) * rieszNode m k)) := by
  have hs := (sin_half_rieszNode_pos hk).ne'
  have h := sin_second_diff j (rieszNode m k)
  have h' : Real.sin (((j + 2 : ℕ) : ℝ) * rieszNode m k) =
      2 * Real.sin (((j + 1 : ℕ) : ℝ) * rieszNode m k) - Real.sin ((j : ℝ) * rieszNode m k) -
        4 * Real.sin (rieszNode m k / 2) ^ 2 *
          Real.sin (((j + 1 : ℕ) : ℝ) * rieszNode m k) := by
    linarith
  rw [h', rieszWeight]
  field_simp

/-- `∑_k w_k sin(j θ_k) = 4mj` for `0 ≤ j ≤ m`. -/
theorem sum_rieszWeight_mul_sin {m : ℕ} (hm : 1 ≤ m) {j : ℕ} (hj : j ≤ m) :
    ∑ k ∈ range (2 * m), rieszWeight m k * Real.sin (j * rieszNode m k) = 4 * m * j := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ j : ℕ, S j =
      ∑ k ∈ range (2 * m), rieszWeight m k * Real.sin (j * rieszNode m k) := ⟨_, fun _ => rfl⟩
  -- the second difference of `S`
  have hrec : ∀ j, S (j + 2) = 2 * S (j + 1) - S j -
      4 * ∑ k ∈ range (2 * m), Real.sin (m * rieszNode m k) *
        Real.sin (((j + 1 : ℕ) : ℝ) * rieszNode m k) := by
    intro j
    rw [hS, hS, hS, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k hk => rieszWeight_mul_sin_step (mem_range.mp hk) j
  have hS0 : S 0 = 0 := by simp [hS]
  -- `S j = j * S 1` for `j ≤ m`
  have hlin : ∀ j, (j ≤ m → S j = j * S 1) ∧ (j + 1 ≤ m → S (j + 1) = (j + 1 : ℕ) * S 1) := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => by simp [hS0], fun _ => by simp⟩
    | succ j ih =>
      refine ⟨ih.2, fun h => ?_⟩
      rw [hrec j, sum_sin_mul_sin_rieszNode (by omega) (by omega), ih.1 (by omega),
        ih.2 (by omega)]
      push_cast
      ring
  -- the second difference at `j + 1 = m` and `S (m + 1) = S (m - 1)` give `S 1 = 4 * m`
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have htop := hrec m'
  rw [sum_sin_sq_rieszNode hm] at htop
  have hsymm : S (m' + 2) = S m' := by
    rw [hS, hS]
    refine sum_congr rfl fun k _ => ?_
    congr 1
    have e1 : ((m' + 2 : ℕ) : ℝ) * rieszNode (m' + 1) k =
        ((m' + 1 : ℕ) : ℝ) * rieszNode (m' + 1) k + rieszNode (m' + 1) k := by
      push_cast; ring
    have e2 : (m' : ℝ) * rieszNode (m' + 1) k =
        ((m' + 1 : ℕ) : ℝ) * rieszNode (m' + 1) k - rieszNode (m' + 1) k := by
      push_cast; ring
    rw [e1, e2, Real.sin_add, Real.sin_sub, cos_nat_mul_rieszNode hm]
    ring
  have h1 := (hlin m').1 (by omega)
  have h2 := (hlin m').2 le_rfl
  have hS1 : S 1 = 4 * ((m' + 1 : ℕ) : ℝ) := by
    rw [hsymm, h2, h1] at htop
    push_cast at htop ⊢
    linarith
  rw [← hS, (hlin j).1 hj, hS1]
  ring

theorem sum_rieszWeight_mul_cos_add {m : ℕ} (hm : 1 ≤ m) {j : ℕ} (hj : j ≤ m) (t : ℝ) :
    ∑ k ∈ range (2 * m), rieszWeight m k * Real.cos (j * (t + rieszNode m k)) =
      -(4 * m * j * Real.sin (j * t)) := by
  have h1 := sum_rieszWeight_mul_cos m j
  have h2 := sum_rieszWeight_mul_sin hm hj
  calc ∑ k ∈ range (2 * m), rieszWeight m k * Real.cos (j * (t + rieszNode m k))
      = Real.cos (j * t) * ∑ k ∈ range (2 * m), rieszWeight m k * Real.cos (j * rieszNode m k) -
        Real.sin (j * t) *
          ∑ k ∈ range (2 * m), rieszWeight m k * Real.sin (j * rieszNode m k) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_add, Real.cos_add]
        ring
    _ = -(4 * m * j * Real.sin (j * t)) := by rw [h1, h2]; ring

theorem sum_rieszWeight_mul_sin_add {m : ℕ} (hm : 1 ≤ m) {j : ℕ} (hj : j ≤ m) (t : ℝ) :
    ∑ k ∈ range (2 * m), rieszWeight m k * Real.sin (j * (t + rieszNode m k)) =
      4 * m * j * Real.cos (j * t) := by
  have h1 := sum_rieszWeight_mul_cos m j
  have h2 := sum_rieszWeight_mul_sin hm hj
  calc ∑ k ∈ range (2 * m), rieszWeight m k * Real.sin (j * (t + rieszNode m k))
      = Real.sin (j * t) * ∑ k ∈ range (2 * m), rieszWeight m k * Real.cos (j * rieszNode m k) +
        Real.cos (j * t) *
          ∑ k ∈ range (2 * m), rieszWeight m k * Real.sin (j * rieszNode m k) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_add, Real.sin_add]
        ring
    _ = 4 * m * j * Real.cos (j * t) := by rw [h1, h2]; ring

/-- `∑_k |w_k| = ∑_k 1/sin²(θ_k/2) = 4m²`. -/
theorem sum_abs_rieszWeight {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ range (2 * m), |rieszWeight m k| = 4 * m * m := by
  rw [← sum_rieszWeight_mul_sin hm le_rfl]
  refine sum_congr rfl fun k hk => ?_
  have hs := sin_half_rieszNode_pos (mem_range.mp hk)
  have h1 := sin_nat_mul_rieszNode_sq hm k
  have h2 : |Real.sin (m * rieszNode m k)| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp (by rw [sq_abs]; exact h1)
  rw [rieszWeight, abs_div, abs_of_pos (pow_pos hs 2), h2, div_mul_eq_mul_div, ← sq, h1]

/-! ## Bernstein's inequality -/

section Bernstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the trigonometric polynomial with coefficients `A_k`, `B_k` is the
trigonometric polynomial with coefficients `k B_k`, `-k A_k`. -/
theorem hasDerivAt_trigPoly (n : ℕ) (A B : ℕ → E) (t : ℝ) :
    HasDerivAt (trigPoly n A B)
      (trigPoly n (fun k => (k : ℝ) • B k) (fun k => -((k : ℝ) • A k)) t) t := by
  have h : ∀ k ∈ range (n + 1),
      HasDerivAt (fun t : ℝ => Real.cos (k * t) • A k + Real.sin (k * t) • B k)
        (Real.cos (k * t) • ((k : ℝ) • B k) + Real.sin (k * t) • (-((k : ℝ) • A k))) t := by
    intro k _
    have hk : HasDerivAt (fun t : ℝ => (k : ℝ) * t) k t := hasDerivAt_const_mul (k : ℝ)
    have h1 := (hk.cos).smul_const (A k)
    have h2 := (hk.sin).smul_const (B k)
    convert h1.fun_add h2 using 1
    rw [smul_smul, smul_neg, smul_smul, neg_mul, neg_smul, add_comm]
  exact HasDerivAt.fun_sum h

/-- **M. Riesz's interpolation formula.** For a trigonometric polynomial `G` of degree at most
`m ≥ 1` with values in a real normed space, `4m G'(t) = ∑_{k<2m} w_k G(t + θ_k)`, with the
nodes `θ_k = (2k+1)π/(2m)` and the weights `w_k = (-1)^k / sin²(θ_k/2)`. -/
theorem riesz_interpolation {m : ℕ} (hm : 1 ≤ m) (A B : ℕ → E) (t : ℝ) :
    (4 * (m : ℝ)) • deriv (trigPoly m A B) t =
      ∑ k ∈ range (2 * m), rieszWeight m k • trigPoly m A B (t + rieszNode m k) := by
  rw [(hasDerivAt_trigPoly m A B t).deriv]
  simp only [trigPoly, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := by have := mem_range.mp hj; omega
  have h1 := sum_rieszWeight_mul_cos_add hm hj' t
  have h2 := sum_rieszWeight_mul_sin_add hm hj' t
  symm
  calc ∑ k ∈ range (2 * m), rieszWeight m k •
        (Real.cos (j * (t + rieszNode m k)) • A j + Real.sin (j * (t + rieszNode m k)) • B j)
      = (∑ k ∈ range (2 * m), rieszWeight m k * Real.cos (j * (t + rieszNode m k))) • A j +
        (∑ k ∈ range (2 * m), rieszWeight m k * Real.sin (j * (t + rieszNode m k))) • B j := by
        rw [sum_smul, sum_smul, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [smul_add, smul_smul, smul_smul]
    _ = (4 * (m : ℝ)) • (Real.cos (j * t) • ((j : ℝ) • B j) +
          Real.sin (j * t) • (-((j : ℝ) • A j))) := by
        rw [h1, h2]
        module

/-- **Bernstein's inequality** with the sharp constant, for trigonometric polynomials with
values in a real normed space: if `G` has degree at most `m` and `‖G(t)‖ ≤ S` for all `t`, then
`‖G'(t)‖ ≤ m S` for all `t`. -/
theorem trigPoly_deriv_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (A B : ℕ → E) (S : ℝ) (hS : ∀ t, ‖trigPoly m A B t‖ ≤ S) (t : ℝ) :
    ‖deriv (trigPoly m A B) t‖ ≤ m * S := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [(hasDerivAt_trigPoly 0 A B t).deriv]
    simp [trigPoly]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hnorm : ‖(4 * (m : ℝ)) • deriv (trigPoly m A B) t‖ ≤ 4 * m * m * S := by
    rw [riesz_interpolation hm]
    calc ‖∑ k ∈ range (2 * m), rieszWeight m k • trigPoly m A B (t + rieszNode m k)‖
        ≤ ∑ k ∈ range (2 * m), ‖rieszWeight m k • trigPoly m A B (t + rieszNode m k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ range (2 * m), |rieszWeight m k| * S := by
          refine sum_le_sum fun k _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hS _) (abs_nonneg _)
      _ = 4 * m * m * S := by rw [← sum_mul, sum_abs_rieszWeight hm]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hnorm
  have h4 : (0 : ℝ) < 4 * m := by positivity
  exact le_of_mul_le_mul_left (by linarith) h4

/-- The mean value inequality for a trigonometric polynomial of degree at most `n` that is
bounded by `S`, with the bound of Bernstein's inequality for the derivative. -/
theorem trigPoly_sub_norm_le (n : ℕ) (A B : ℕ → E) (S : ℝ)
    (hS : ∀ t, ‖trigPoly n A B t‖ ≤ S) (x y : ℝ) :
    ‖trigPoly n A B y - trigPoly n A B x‖ ≤ n * S * |y - x| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := trigPoly n A B) (s := Set.univ)
    (C := n * S) (x := x) (y := y)
    (fun x _ => (hasDerivAt_trigPoly n A B x).differentiableAt)
    (fun x _ => trigPoly_deriv_norm_le n A B S hS x) convex_univ (Set.mem_univ x) (Set.mem_univ y)
  rwa [Real.norm_eq_abs] at h

theorem norm_trigPoly_le (n : ℕ) (A B : ℕ → E) (t : ℝ) :
    ‖trigPoly n A B t‖ ≤ ∑ k ∈ range (n + 1), (‖A k‖ + ‖B k‖) := by
  unfold trigPoly
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

end Bernstein

/-! ## Parity and division by `sin t` -/

section Division

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem trigPoly_add (n : ℕ) (A B A' B' : ℕ → E) (t : ℝ) :
    trigPoly n (A + A') (B + B') t = trigPoly n A B t + trigPoly n A' B' t := by
  simp only [trigPoly, Pi.add_apply, smul_add, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  abel

theorem trigPoly_smul (n : ℕ) (c : ℝ) (A B : ℕ → E) (t : ℝ) :
    trigPoly n (c • A) (c • B) t = c • trigPoly n A B t := by
  simp only [trigPoly, Pi.smul_apply, smul_sum, smul_add]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_comm c (Real.cos _), smul_comm c (Real.sin _)]

theorem trigPoly_single_cos {n j : ℕ} (hj : j ≤ n) (v : E) (t : ℝ) :
    trigPoly n (fun i => if i = j then v else 0) 0 t = Real.cos (j * t) • v := by
  have hj' : j < n + 1 := by omega
  simp [trigPoly, hj']

theorem trigPoly_single_sin {n j : ℕ} (hj : j ≤ n) (v : E) (t : ℝ) :
    trigPoly n 0 (fun i => if i = j then v else 0) t = Real.sin (j * t) • v := by
  have hj' : j < n + 1 := by omega
  simp [trigPoly, hj']

/-- The space of the functions `t ↦ sin t • U(t)`, where `U` is a trigonometric polynomial of
degree at most `n` with values in `E`. -/
def sinTrigSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    Submodule ℝ (ℝ → E) where
  carrier := {f | ∃ A B : ℕ → E, ∀ t, f t = Real.sin t • trigPoly n A B t}
  add_mem' := by
    rintro f g ⟨A, B, hf⟩ ⟨A', B', hg⟩
    exact ⟨A + A', B + B', fun t => by rw [Pi.add_apply, hf, hg, trigPoly_add, smul_add]⟩
  zero_mem' := ⟨0, 0, fun t => by simp [trigPoly]⟩
  smul_mem' := by
    rintro c f ⟨A, B, hf⟩
    exact ⟨c • A, c • B, fun t => by rw [Pi.smul_apply, hf, trigPoly_smul, smul_comm]⟩

theorem sin_mul_cos_mem {n j : ℕ} (hj : j ≤ n) (v : E) :
    (fun t : ℝ => (Real.sin t * Real.cos (j * t)) • v) ∈ sinTrigSpace E n :=
  ⟨fun i => if i = j then v else 0, 0, fun t => by rw [trigPoly_single_cos hj, smul_smul]⟩

theorem sin_mul_sin_mem {n j : ℕ} (hj : j ≤ n) (v : E) :
    (fun t : ℝ => (Real.sin t * Real.sin (j * t)) • v) ∈ sinTrigSpace E n :=
  ⟨0, fun i => if i = j then v else 0, fun t => by rw [trigPoly_single_sin hj, smul_smul]⟩

/-- For `k ≤ n` the functions `cos(kt) - cos((k mod 2) t)` and `sin(kt)` are `sin t` times a
trigonometric polynomial of degree at most `n`. The proof is by induction on `k` in steps of
two, with `cos((k+2)t) - cos(kt) = -2 sin t sin((k+1)t)` and
`sin((k+2)t) - sin(kt) = 2 sin t cos((k+1)t)`. -/
theorem cos_sub_cos_mod_two_mem (n : ℕ) (v : E) (k : ℕ) : k ≤ n →
    (fun t : ℝ => (Real.cos (k * t) - Real.cos ((k % 2 : ℕ) * t)) • v) ∈ sinTrigSpace E n ∧
      (fun t : ℝ => Real.sin (k * t) • v) ∈ sinTrigSpace E n := by
  induction k using Nat.twoStepInduction with
  | zero =>
    intro _
    constructor
    · convert (sinTrigSpace E n).zero_mem using 1
      funext t
      simp
    · convert (sinTrigSpace E n).zero_mem using 1
      funext t
      simp
  | one =>
    intro _
    constructor
    · convert (sinTrigSpace E n).zero_mem using 1
      funext t
      simp
    · convert sin_mul_cos_mem (n := n) (j := 0) (Nat.zero_le n) v using 1
      funext t
      simp
  | more k ih _ =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e1 : ∀ t : ℝ, ((k + 2 : ℕ) : ℝ) * t = ((k + 1 : ℕ) : ℝ) * t + t := fun t => by
      push_cast; ring
    have e2 : ∀ t : ℝ, (k : ℝ) * t = ((k + 1 : ℕ) : ℝ) * t - t := fun t => by
      push_cast; ring
    constructor
    · have h3 := (sinTrigSpace E n).add_mem h1
        ((sinTrigSpace E n).smul_mem (-2) (sin_mul_sin_mem (j := k + 1) (by omega) v))
      convert h3 using 1
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, Nat.add_mod_right]
      rw [smul_smul, ← add_smul]
      congr 1
      rw [e1, e2, Real.cos_add, Real.cos_sub]
      ring
    · have h3 := (sinTrigSpace E n).add_mem h2
        ((sinTrigSpace E n).smul_mem 2 (sin_mul_cos_mem (j := k + 1) (by omega) v))
      convert h3 using 1
      funext t
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [smul_smul, ← add_smul]
      congr 1
      rw [e1, e2, Real.sin_add, Real.sin_sub]
      ring

theorem trigPoly_add_pi (n : ℕ) (A B : ℕ → E) (t : ℝ) :
    trigPoly n A B (t + Real.pi) =
      ∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ k • (Real.cos (k * t) • A k + Real.sin (k * t) • B k) := by
  unfold trigPoly
  refine sum_congr rfl fun k _ => ?_
  rw [mul_add, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi, smul_add, smul_smul, smul_smul]

/-- Let `G` be a trigonometric polynomial of degree at most `n` with `G(t + π) = (-1)^n G(t)`
for all `t`. Then only the frequencies `k ≡ n (mod 2)` contribute to `G`, and
`G(t) - h(t) G(0) = sin t · U(t)` for a trigonometric polynomial `U` of degree at most `n`,
where `h(t) = cos((n mod 2) t)`, that is, `h = 1` for even `n` and `h = cos` for odd `n`. -/
theorem exists_sin_smul_trigPoly (n : ℕ) (A B : ℕ → E)
    (hpar : ∀ t, trigPoly n A B (t + Real.pi) = (-1 : ℝ) ^ n • trigPoly n A B t) :
    ∃ A' B' : ℕ → E, ∀ t,
      trigPoly n A B t - Real.cos ((n % 2 : ℕ) * t) • trigPoly n A B 0 =
        Real.sin t • trigPoly n A' B' t := by
  -- `G` is the sum of its terms of frequency `k ≡ n (mod 2)`:
  -- the factor `(1 + (-1)^(n+k))/2` is `1` for these `k` and `0` for the others
  have hproj : ∀ t, trigPoly n A B t = ∑ k ∈ range (n + 1),
      ((1 + (-1 : ℝ) ^ (n + k)) / 2) • (Real.cos (k * t) • A k + Real.sin (k * t) • B k) := by
    intro t
    have h1 := hpar t
    rw [trigPoly_add_pi] at h1
    have h2 : ∑ k ∈ range (n + 1),
        ((1 + (-1 : ℝ) ^ (n + k)) / 2) • (Real.cos (k * t) • A k + Real.sin (k * t) • B k) =
        (1 / 2 : ℝ) • trigPoly n A B t + ((1 / 2 : ℝ) * (-1) ^ n) • ∑ k ∈ range (n + 1),
          (-1 : ℝ) ^ k • (Real.cos (k * t) • A k + Real.sin (k * t) • B k) := by
      rw [trigPoly, smul_sum, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [smul_smul, ← add_smul, pow_add]
      congr 1
      ring
    have h3 : (1 / 2 : ℝ) + 1 / 2 * (-1) ^ n * (-1) ^ n = 1 := by
      have h4 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        simp
      linear_combination (1 / 2 : ℝ) * h4
    rw [h2, h1, smul_smul, ← add_smul, h3, one_smul]
  -- the terms of `G(t) - h(t) G(0)`
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ → E, ∀ k t, F k t = ((1 + (-1 : ℝ) ^ (n + k)) / 2) •
      ((Real.cos (k * t) - Real.cos ((n % 2 : ℕ) * t)) • A k + Real.sin (k * t) • B k) :=
    ⟨_, fun _ _ => rfl⟩
  have hmem : ∀ k ∈ range (n + 1), F k ∈ sinTrigSpace E n := by
    intro k hk
    have hk' : k ≤ n := by have := mem_range.mp hk; omega
    rcases Nat.even_or_odd (n + k) with he | ho
    · have hmod : k % 2 = n % 2 := by
        rcases he with ⟨c, hc⟩
        omega
      have h1 := (cos_sub_cos_mod_two_mem n (A k) k hk').1
      have h2 := (cos_sub_cos_mod_two_mem n (B k) k hk').2
      rw [hmod] at h1
      convert (sinTrigSpace E n).smul_mem ((1 + (-1 : ℝ) ^ (n + k)) / 2)
        ((sinTrigSpace E n).add_mem h1 h2) using 1
      funext t
      rw [hF]
      rfl
    · convert (sinTrigSpace E n).zero_mem using 1
      funext t
      rw [hF, ho.neg_one_pow]
      simp
  obtain ⟨A', B', h⟩ := (sinTrigSpace E n).sum_mem hmem
  refine ⟨A', B', fun t => ?_⟩
  rw [← h t, sum_apply, hproj t, hproj 0, smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [hF]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, zero_smul, add_zero, one_smul]
  rw [smul_comm, ← smul_sub, sub_smul]
  congr 1
  abel

end Division

/-! ## The bound on the quotient -/

/-- Every real `t` is within distance `δ` of a point `t₀` with `|sin t₀| ≥ sin δ`, for
`0 ≤ δ ≤ π/4`: one of the two points `t ± δ` has this property, because
`sin²(t+δ) + sin²(t-δ) = 2 sin²t cos²δ + 2 cos²t sin²δ ≥ 2 sin²δ`. -/
theorem exists_near_abs_sin_ge (t δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ Real.pi / 4) :
    ∃ t₀ : ℝ, |t - t₀| ≤ δ ∧ Real.sin δ ≤ |Real.sin t₀| := by
  have hs : 0 ≤ Real.sin δ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ (by linarith [Real.pi_pos])
  have hcs : Real.sin δ ≤ Real.cos δ := by
    rw [← Real.sin_pi_div_two_sub]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith [Real.pi_pos]
  by_contra hcon
  push_neg at hcon
  have h1 := hcon (t + δ) (by rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hδ])
  have h2 := hcon (t - δ) (by rw [sub_sub_cancel, abs_of_nonneg hδ])
  rw [Real.sin_add] at h1
  rw [Real.sin_sub] at h2
  have h1' := abs_lt.mp h1
  have h2' := abs_lt.mp h2
  have h3 := sq_lt_sq' h1'.1 h1'.2
  have h4 := sq_lt_sq' h2'.1 h2'.2
  have h5 : Real.sin δ ^ 2 ≤ Real.cos δ ^ 2 := pow_le_pow_left₀ hs hcs 2
  have h6 : 0 ≤ Real.sin t ^ 2 * (Real.cos δ ^ 2 - Real.sin δ ^ 2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h5)
  have h7 : Real.cos t ^ 2 * Real.sin δ ^ 2 = Real.sin δ ^ 2 - Real.sin t ^ 2 * Real.sin δ ^ 2 := by
    rw [Real.cos_sq' t]
    ring
  nlinarith [h3, h4, h6, h7]

/-- If `|s| ≥ sin(1/(2n))`, `0 < ϱ ≤ 1/n` and `|s| x ≤ M(2ϱ + |s|)`, then `x ≤ (1 + 2π) M`;
this uses `sin(1/(2n)) ≥ 1/(πn)`. -/
theorem le_of_abs_sin_ge {n : ℕ} (hn : 1 ≤ n) {M ϱ : ℝ} (hM : 0 < M) (hϱ : 0 < ϱ)
    (hϱn : ϱ ≤ 1 / (n : ℝ)) {x s : ℝ} (hs : Real.sin (1 / (2 * (n : ℝ))) ≤ |s|)
    (hx : |s| * x ≤ M * (2 * ϱ + |s|)) : x ≤ (1 + 2 * Real.pi) * M := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ0 : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
  have hδ1 : 1 / (2 * (n : ℝ)) ≤ Real.pi / 2 := by
    have h : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [Real.pi_gt_three]
  have h1 := Real.mul_le_sin hδ0 hδ1
  have h2 : 1 / (Real.pi * n) ≤ |s| := by
    have e : 2 / Real.pi * (1 / (2 * (n : ℝ))) = 1 / (Real.pi * n) := by
      field_simp
    linarith
  have hpn : 0 < Real.pi * n := by positivity
  have hspos : 0 < |s| := lt_of_lt_of_le (by positivity) h2
  have h3 : 1 ≤ |s| * (Real.pi * n) := by
    rwa [div_le_iff₀ hpn] at h2
  have h4 : ϱ * n ≤ 1 := by
    rwa [le_div_iff₀ hn'] at hϱn
  have h5 : 2 * ϱ ≤ 2 * Real.pi * |s| := by
    calc 2 * ϱ = 2 * ϱ * 1 := by ring
      _ ≤ 2 * ϱ * (|s| * (Real.pi * n)) := by gcongr
      _ = 2 * Real.pi * |s| * (ϱ * n) := by ring
      _ ≤ 2 * Real.pi * |s| * 1 := by gcongr
      _ = 2 * Real.pi * |s| := by ring
  have h6 : |s| * x ≤ |s| * ((1 + 2 * Real.pi) * M) := by
    calc |s| * x ≤ M * (2 * ϱ + |s|) := hx
      _ ≤ M * (2 * Real.pi * |s| + |s|) := by gcongr
      _ = |s| * ((1 + 2 * Real.pi) * M) := by ring
  exact le_of_mul_le_mul_left h6 hspos

/-- If `U` is a trigonometric polynomial of degree at most `n ≥ 1` with
`|sin t| ‖U(t)‖ ≤ M(2ϱ + |sin t|)` for all `t`, where `0 < ϱ ≤ 1/n`, then `‖U(t)‖ ≤ 15 M` for
all `t`. -/
theorem norm_le_of_sin_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) {M ϱ : ℝ} (hM : 0 < M) (hϱ : 0 < ϱ)
    (hϱn : ϱ ≤ 1 / (n : ℝ)) (A B : ℕ → E)
    (hU : ∀ t, |Real.sin t| * ‖trigPoly n A B t‖ ≤ M * (2 * ϱ + |Real.sin t|)) (t : ℝ) :
    ‖trigPoly n A B t‖ ≤ 15 * M := by
  -- `S` is the supremum of `‖U‖`
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ⨆ t, ‖trigPoly n A B t‖ := ⟨_, rfl⟩
  have hbdd : BddAbove (Set.range fun t => ‖trigPoly n A B t‖) :=
    ⟨_, by rintro _ ⟨t, rfl⟩; exact norm_trigPoly_le n A B t⟩
  have hle : ∀ t, ‖trigPoly n A B t‖ ≤ S := fun t => by
    rw [hS]
    exact le_ciSup hbdd t
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hle 0)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ0 : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
  have hδ1 : 1 / (2 * (n : ℝ)) ≤ Real.pi / 4 := by
    have h : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [Real.pi_gt_three]
  -- `‖U(t)‖ ≤ (1 + 2π) M + S/2` for all `t`
  have hstep : ∀ t, ‖trigPoly n A B t‖ ≤ (1 + 2 * Real.pi) * M + S / 2 := by
    intro t
    obtain ⟨t₀, ht₀, hsin⟩ := exists_near_abs_sin_ge t (1 / (2 * n)) hδ0 hδ1
    have h1 := le_of_abs_sin_ge hn hM hϱ hϱn hsin (hU t₀)
    have h2 := trigPoly_sub_norm_le n A B S hle t₀ t
    have h3 : n * S * |t - t₀| ≤ S / 2 := by
      calc n * S * |t - t₀| ≤ n * S * (1 / (2 * n)) := by gcongr
        _ = S / 2 := by field_simp
    calc ‖trigPoly n A B t‖
        = ‖trigPoly n A B t₀ + (trigPoly n A B t - trigPoly n A B t₀)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖trigPoly n A B t₀‖ + ‖trigPoly n A B t - trigPoly n A B t₀‖ := norm_add_le _ _
      _ ≤ (1 + 2 * Real.pi) * M + S / 2 := by linarith
  have hS2 : S ≤ (1 + 2 * Real.pi) * M + S / 2 := by
    have h := ciSup_le hstep
    rwa [← hS] at h
  have hpi := Real.pi_lt_d2
  have hS15 : S ≤ 15 * M := by nlinarith [mul_pos (sub_pos.mpr hpi) hM]
  exact (hle t).trans hS15

/-! ## Lemma 15 -/

/-- **Lemma 15** (`lem:trig-bernstein`). Let `n ≥ 1`, `M > 0` and `0 < ϱ ≤ 1/n`, and let `G` be
a trigonometric polynomial of degree at most `n` with values in a real Euclidean space such
that `G(t + π) = (-1)^n G(t)` and `‖G(t)‖ ≤ M(ϱ + |sin t|)` for all `t`. Then
`‖G(t) - G(0) - G'(0) sin t‖ ≤ 16 n M t²` for all `t`. -/
theorem trig_bernstein {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) (hn : 1 ≤ n) (M ϱ : ℝ) (hM : 0 < M) (hϱ : 0 < ϱ)
    (hϱn : ϱ ≤ 1 / (n : ℝ)) (A B : ℕ → E)
    (hpar : ∀ t, trigPoly n A B (t + Real.pi) = (-1 : ℝ) ^ n • trigPoly n A B t)
    (hbound : ∀ t, ‖trigPoly n A B t‖ ≤ M * (ϱ + |Real.sin t|)) (t : ℝ) :
    ‖trigPoly n A B t - trigPoly n A B 0 - Real.sin t • deriv (trigPoly n A B) 0‖ ≤
      16 * (n : ℝ) * M * t ^ 2 := by
  -- `G(t) - h(t) G(0) = sin t · U(t)` with `U = trigPoly n A' B'` and `h(t) = cos((n % 2) t)`
  obtain ⟨A', B', hdiv⟩ := exists_sin_smul_trigPoly n A B hpar
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hG0 : ‖trigPoly n A B 0‖ ≤ M * ϱ := by simpa using hbound 0
  -- `‖U‖ ≤ 15 M`
  have hU : ∀ t, |Real.sin t| * ‖trigPoly n A' B' t‖ ≤ M * (2 * ϱ + |Real.sin t|) := by
    intro t
    rw [← Real.norm_eq_abs, ← norm_smul, ← hdiv t]
    calc ‖trigPoly n A B t - Real.cos ((n % 2 : ℕ) * t) • trigPoly n A B 0‖
        ≤ ‖trigPoly n A B t‖ + ‖Real.cos ((n % 2 : ℕ) * t) • trigPoly n A B 0‖ :=
          norm_sub_le _ _
      _ ≤ M * (ϱ + |Real.sin t|) + M * ϱ := by
          refine add_le_add (hbound t) ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans hG0
      _ = M * (2 * ϱ + |Real.sin t|) := by ring
  have hU15 : ∀ t, ‖trigPoly n A' B' t‖ ≤ 15 * M := norm_le_of_sin_smul hn hM hϱ hϱn A' B' hU
  -- `G'(0) = U(0)`
  have hderiv : deriv (trigPoly n A B) 0 = trigPoly n A' B' 0 := by
    have hfun : trigPoly n A B = fun t =>
        Real.cos ((n % 2 : ℕ) * t) • trigPoly n A B 0 + Real.sin t • trigPoly n A' B' t := by
      funext t
      rw [← hdiv t]
      abel
    have h1 : HasDerivAt (fun t : ℝ => Real.cos ((n % 2 : ℕ) * t) • trigPoly n A B 0)
        ((-Real.sin (((n % 2 : ℕ) : ℝ) * 0) * ((n % 2 : ℕ) : ℝ)) • trigPoly n A B 0) 0 :=
      ((hasDerivAt_const_mul ((n % 2 : ℕ) : ℝ)).cos).smul_const _
    have h2 := (Real.hasDerivAt_sin 0).fun_smul (hasDerivAt_trigPoly n A' B' 0)
    have h3 : HasDerivAt (trigPoly n A B) (trigPoly n A' B' 0) 0 := by
      rw [hfun]
      convert h1.fun_add h2 using 1
      simp
    exact h3.deriv
  -- the decomposition of the remainder
  have hG : trigPoly n A B t - trigPoly n A B 0 - Real.sin t • trigPoly n A' B' 0 =
      (Real.cos ((n % 2 : ℕ) * t) - 1) • trigPoly n A B 0 +
        Real.sin t • (trigPoly n A' B' t - trigPoly n A' B' 0) := by
    rw [smul_sub, ← hdiv t, sub_smul, one_smul]
    abel
  have hcos : |Real.cos ((n % 2 : ℕ) * t) - 1| ≤ t ^ 2 / 2 := by
    have hr : ((n % 2 : ℕ) : ℝ) ^ 2 ≤ 1 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := ((n % 2 : ℕ) : ℝ) * t)
    have h2 := Real.cos_le_one (((n % 2 : ℕ) : ℝ) * t)
    have h3 : (((n % 2 : ℕ) : ℝ) * t) ^ 2 ≤ t ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg t) hr
    rw [abs_le]
    constructor <;> linarith
  have hmvt := trigPoly_sub_norm_le n A' B' (15 * M) hU15 0 t
  rw [sub_zero] at hmvt
  have hsin : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
  have hϱ1 : ϱ ≤ 1 := hϱn.trans (by rw [div_le_one hn']; exact hn1)
  rw [hderiv, hG]
  calc ‖(Real.cos ((n % 2 : ℕ) * t) - 1) • trigPoly n A B 0 +
        Real.sin t • (trigPoly n A' B' t - trigPoly n A' B' 0)‖
      ≤ |Real.cos ((n % 2 : ℕ) * t) - 1| * ‖trigPoly n A B 0‖ +
        |Real.sin t| * ‖trigPoly n A' B' t - trigPoly n A' B' 0‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ t ^ 2 / 2 * (M * ϱ) + |t| * (n * (15 * M) * |t|) := by gcongr
    _ ≤ 16 * n * M * t ^ 2 := by
        have e : |t| * (n * (15 * M) * |t|) = 15 * n * M * t ^ 2 := by
          rw [← sq_abs t]
          ring
        have h1 : M * ϱ ≤ M * n := by nlinarith
        have h2 : t ^ 2 / 2 * (M * ϱ) ≤ t ^ 2 / 2 * (M * n) := by gcongr
        have h3 : 0 ≤ t ^ 2 * (M * n) := by positivity
        rw [e]
        linarith

end PPTBose
