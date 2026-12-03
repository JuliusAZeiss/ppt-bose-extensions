import PPTBose.UpperShiftMulti

/-!
# Sums of squares and the remainder `T` for `m` parties

Let `L` be a linear functional on `UPoly d`, `kr` a kernel root, `λ` scaling factors in `[0,1]`
and `c` unit centres, and write `L_c(F) = Re L(kr² F(t))` with `t_i = λ_i (u_i - c_i)`. Assume
`L_c` is nonnegative on squares `|Q|²` with `deg_i Q ≤ m`, and that `L(kr² (‖u_i‖² - 1) g)`
vanishes for `deg_j g ≤ 2m - 2`. This file proves, following Appendix A of the paper:

* `Lc_pow_le`: `L_c(‖t‖^{2s}) ≤ (4m)^{s-2} L_c(‖t‖⁴)` for `2 ≤ s ≤ m`, from the identity
  `4m - ‖t‖² = ∑_i (4(1 - λ_i²) + λ_i² ‖u_i + c_i‖² + 2 λ_i² (1 - ‖u_i‖²))`;
* `Lc_Tt_ge`: `L_c(T) ≥ -M (4m)^{m-2} L_c(‖t‖⁴)` for the remainder `T` of degree at least `4`,
  by splitting every term into two factors of degrees `⌊n/2⌋`, `⌈n/2⌉` and the inequality
  `Re(κ F₁ F₂) ≥ -|κ|(|F₁|² + |F₂|²)/2`, which holds as an identity of sums of squares.
-/

open scoped ComplexOrder
open Matrix MvPolynomial

noncomputable section

namespace PPTBose

variable {m : ℕ} {d : Fin m → ℕ}

/-! ### Sums of squares -/

/-- `F` is a sum of squares `∑_j |q_j|²` of polynomials with the property `P`. -/
def SOSd (P : UPoly d → Prop) (F : UPoly d) : Prop :=
  ∃ (N : ℕ) (q : Fin N → UPoly d), (∀ j, P (q j)) ∧ F = ∑ j, conjPoly (q j) * q j

section SOSd

variable {P P' P'' : UPoly d → Prop}

lemma SOSd_zero : SOSd P (0 : UPoly d) := ⟨0, Fin.elim0, fun j => j.elim0, by simp⟩

lemma SOSd_sq {q : UPoly d} (hq : P q) : SOSd P (conjPoly q * q) :=
  ⟨1, fun _ => q, fun _ => hq, by simp⟩

lemma SOSd_add {F G : UPoly d} (hF : SOSd P F) (hG : SOSd P G) : SOSd P (F + G) := by
  obtain ⟨N, q, hq, rfl⟩ := hF
  obtain ⟨N', q', hq', rfl⟩ := hG
  refine ⟨N + N', Fin.append q q', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left]; exact hq j
    · rw [Fin.append_right]; exact hq' j
  · rw [Fin.sum_univ_add]
    simp

lemma SOSd_mono (h : ∀ q, P q → P' q) {F : UPoly d} (hF : SOSd P F) : SOSd P' F := by
  obtain ⟨N, q, hq, rfl⟩ := hF
  exact ⟨N, q, fun j => h _ (hq j), rfl⟩

lemma SOSd_mul (h : ∀ q r, P q → P' r → P'' (q * r)) {F G : UPoly d} (hF : SOSd P F)
    (hG : SOSd P' G) : SOSd P'' (F * G) := by
  obtain ⟨N, q, hq, rfl⟩ := hF
  obtain ⟨N', q', hq', rfl⟩ := hG
  refine ⟨N * N', fun j => q (finProdFinEquiv.symm j).1 * q' (finProdFinEquiv.symm j).2,
    fun j => h _ _ (hq _) (hq' _), ?_⟩
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  simp only [Equiv.symm_apply_apply, conjPoly_mul]
  ring

lemma SOSd_sum {ι : Type*} (s : Finset ι) (F : ι → UPoly d)
    (hF : ∀ i ∈ s, SOSd P (F i)) : SOSd P (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (SOSd_zero (P := P))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact SOSd_add (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

lemma SOSd_smul (h : ∀ q (r : ℝ), P q → P (C (r : ℂ) * q)) {r : ℝ} (hr : 0 ≤ r) {F : UPoly d}
    (hF : SOSd P F) : SOSd P (C (r : ℂ) * F) := by
  obtain ⟨N, q, hq, rfl⟩ := hF
  refine ⟨N, fun j => C (Real.sqrt r : ℂ) * q j, fun j => h _ _ (hq j), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjPoly_mul, conjPoly_C, star_ofReal]
  have hs : (C (Real.sqrt r : ℂ) : UPoly d) * C (Real.sqrt r : ℂ) = C (r : ℂ) := by
    rw [← C_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  linear_combination (conjPoly (q j) * q j) * hs.symm

end SOSd

/-- The property "total degree at most `n`". -/
def TDle (n : ℕ) (q : UPoly d) : Prop := q.totalDegree ≤ n

/-- The property "degree at most `n` in every party". -/
def PDle (n : ℕ) (q : UPoly d) : Prop := ∀ i, partyDegree i q ≤ n

lemma TDle_mul {n n' : ℕ} (q r : UPoly d) (hq : TDle n q) (hr : TDle n' r) : TDle (n + n') (q * r) :=
  (totalDegree_mul q r).trans (add_le_add hq hr)

lemma PDle_mul {n n' : ℕ} (q r : UPoly d) (hq : PDle n q) (hr : PDle n' r) :
    PDle (n + n') (q * r) := fun i => by
  rw [partyDegree_eq_wdeg] at *
  have h1 := hq i
  have h2 := hr i
  rw [partyDegree_eq_wdeg] at h1 h2
  exact (wdeg_mul_le _ _ _).trans (add_le_add h1 h2)

lemma TDle_C_mul {n : ℕ} (q : UPoly d) (r : ℝ) (hq : TDle n q) : TDle n (C (r : ℂ) * q) := by
  unfold TDle at *
  rw [totalDegree_eq_wdeg] at *
  exact (wdeg_C_mul_le _ _ _).trans hq

lemma PDle_C_mul {n : ℕ} (q : UPoly d) (r : ℝ) (hq : PDle n q) : PDle n (C (r : ℂ) * q) :=
  fun i => by
    have h := hq i
    rw [partyDegree_eq_wdeg] at h ⊢
    exact (wdeg_C_mul_le _ _ _).trans h

lemma TDle_mono {n n' : ℕ} (h : n ≤ n') (q : UPoly d) (hq : TDle n q) : TDle n' q :=
  le_trans hq h

lemma PDle_mono {n n' : ℕ} (h : n ≤ n') (q : UPoly d) (hq : PDle n q) : PDle n' q :=
  fun i => le_trans (hq i) h

lemma TDle_zero (n : ℕ) : TDle n (0 : UPoly d) := by simp [TDle]

lemma PDle_zero (n : ℕ) : PDle n (0 : UPoly d) := fun i => by
  rw [partyDegree_eq_wdeg]; simp

/-! ### The localised functional -/

/-- The polynomial `‖t‖² = ∑_i ‖t_i‖²` in the variables of `UPoly d` (read as `t`). -/
def tNorm (d : Fin m → ℕ) : UPoly d := ∑ i, normSqPoly i

lemma SOSd_normSqPoly (i : Fin m) : SOSd (TDle 1) (normSqPoly i : UPoly d) := by
  unfold normSqPoly
  refine SOSd_sum _ _ fun x _ => ?_
  rw [show (uX i x * ubarX i x : UPoly d) = conjPoly (ubarX i x) * ubarX i x by
    rw [conjPoly_ubarX]]
  exact SOSd_sq (by unfold TDle; rw [totalDegree_eq_wdeg]; exact wdeg_X_le _ _)

lemma SOSd_tNorm : SOSd (TDle 1) (tNorm d) :=
  SOSd_sum _ _ fun i _ => SOSd_normSqPoly i

lemma SOSd_tNorm_pow (n : ℕ) : SOSd (TDle n) (tNorm d ^ n) := by
  induction n with
  | zero => exact ⟨1, fun _ => 1, fun _ => by simp [TDle], by simp [conjPoly_one]⟩
  | succ n ih =>
    rw [pow_succ]
    exact SOSd_mul (fun q r hq hr => TDle_mul q r hq hr) ih SOSd_tNorm

/-- The setting of the localised estimates: the functional `L`, the kernel root `kr`, the
scalings `λ` and the centres `c`. -/
structure LocData (m : ℕ) (d : Fin m → ℕ) where
  L : UPoly d →ₗ[ℂ] ℂ
  kr : UPoly d
  lam : Fin m → ℝ
  c : ∀ i, Fin (d i) → ℂ

namespace LocData

variable (D : LocData m d)

/-- `L_c(F) = Re L(kr² F(t))` with `t_i = λ_i (u_i - c_i)`. -/
def Lc (F : UPoly d) : ℝ := (D.L (D.kr * D.kr * shiftM D.lam D.c F)).re

lemma Lc_add (F G : UPoly d) : D.Lc (F + G) = D.Lc F + D.Lc G := by
  simp only [Lc, map_add, mul_add, Complex.add_re]

lemma Lc_sub (F G : UPoly d) : D.Lc (F - G) = D.Lc F - D.Lc G := by
  simp only [Lc, map_sub, mul_sub, Complex.sub_re]

lemma Lc_sum {ι : Type*} (s : Finset ι) (F : ι → UPoly d) :
    D.Lc (∑ i ∈ s, F i) = ∑ i ∈ s, D.Lc (F i) := by
  simp only [Lc, map_sum, Finset.mul_sum, Complex.re_sum]

lemma Lc_C_mul (r : ℝ) (F : UPoly d) : D.Lc (C (r : ℂ) * F) = r * D.Lc F := by
  simp only [Lc, map_mul, shiftM_C]
  rw [show D.kr * D.kr * (C (r : ℂ) * shiftM D.lam D.c F) =
      C (r : ℂ) * (D.kr * D.kr * shiftM D.lam D.c F) by ring, ← smul_eq_C_mul, map_smul,
    smul_eq_mul, Complex.re_ofReal_mul]

/-- The hypotheses: positivity on squares of degree at most `m` in every party, and the
vanishing on multiples of `‖u_i‖² - 1`. -/
structure Good : Prop where
  pos : ∀ Q : UPoly d, PDle m Q → 0 ≤ (D.L (D.kr * D.kr * (conjPoly Q * Q))).re
  norm : ∀ (i : Fin m) (g : UPoly d), PDle (2 * m - 2) g →
    D.L (D.kr * D.kr * ((normSqPoly i - 1) * g)) = 0
  lam : ∀ i, 0 ≤ D.lam i ∧ D.lam i ≤ 1
  unit : ∀ i, ∑ x, D.c i x * star (D.c i x) = 1

variable {D}

lemma pos_SOSd_PDle (hD : D.Good) {F : UPoly d} (hF : SOSd (PDle m) F) :
    0 ≤ (D.L (D.kr * D.kr * F)).re := by
  obtain ⟨N, q, hq, rfl⟩ := hF
  rw [Finset.mul_sum, map_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun j _ => hD.pos _ (hq j)

lemma shift_SOSd {n : ℕ} {F : UPoly d} (hF : SOSd (TDle n) F) :
    SOSd (PDle n) (shiftM D.lam D.c F) := by
  obtain ⟨N, q, hq, rfl⟩ := hF
  refine ⟨N, fun j => shiftM D.lam D.c (q j), fun j i => ?_, ?_⟩
  · exact (partyDegree_shiftM_le _ _ i _).trans (hq j)
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, conjPoly_shiftM]

lemma Lc_nonneg (hD : D.Good) {F : UPoly d} (hF : SOSd (TDle m) F) : 0 ≤ D.Lc F :=
  pos_SOSd_PDle hD (shift_SOSd hF)

/-- Monotonicity: if `G - F` is a sum of squares of degree at most `m`, then
`L_c(F) ≤ L_c(G)`. -/
lemma Lc_le (hD : D.Good) {F G : UPoly d} (h : SOSd (TDle m) (G - F)) : D.Lc F ≤ D.Lc G := by
  have := Lc_nonneg hD h
  rw [Lc_sub] at this
  linarith

end LocData

/-! ### The polynomials `‖u_i - c_i‖²` and `‖u_i + c_i‖²` -/

/-- The polynomial `‖u_i - c‖² = ∑_x (u_{i,x} - c_x)(ū_{i,x} - c̄_x)`. -/
def ndM (i : Fin m) (c : Fin (d i) → ℂ) : UPoly d :=
  ∑ x, (uX i x - C (c x)) * (ubarX i x - C (star (c x)))

/-- The polynomial `‖u_i + c‖² = ∑_x (u_{i,x} + c_x)(ū_{i,x} + c̄_x)`. -/
def npM (i : Fin m) (c : Fin (d i) → ℂ) : UPoly d :=
  ∑ x, (uX i x + C (c x)) * (ubarX i x + C (star (c x)))

lemma shiftM_normSqPoly (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) (i : Fin m) :
    shiftM lam c (normSqPoly i : UPoly d) = C ((lam i : ℂ) ^ 2) * ndM i (c i) := by
  simp only [normSqPoly, ndM, map_sum, map_mul, shiftM_uX, shiftM_ubarX, Finset.mul_sum, C_pow]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma ndM_add_npM (i : Fin m) (c : Fin (d i) → ℂ) :
    ndM i c + npM i c = 2 * normSqPoly i + C (2 * ∑ x, c x * star (c x)) := by
  simp only [ndM, npM, normSqPoly, ← Finset.sum_add_distrib, Finset.mul_sum, C_mul,
    map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : (C (2 : ℂ) : UPoly d) = 2 := map_ofNat C 2
  rw [h2]
  ring

lemma SOSd_npM (i : Fin m) (c : Fin (d i) → ℂ) : SOSd (PDle 1) (npM i c : UPoly d) := by
  unfold npM
  refine SOSd_sum _ _ fun x _ => ?_
  have h : (uX i x + C (c x)) * (ubarX i x + C (star (c x))) =
      conjPoly (ubarX i x + C (star (c x))) * (ubarX i x + C (star (c x)) : UPoly d) := by
    rw [conjPoly_add, conjPoly_ubarX, conjPoly_C, star_star]
  rw [h]
  refine SOSd_sq fun j => ?_
  rw [partyDegree_eq_wdeg]
  exact wdeg_add_le_of _ (wdeg_wtP_X_le_one j _) (by simp)

lemma SOSd_C_one {r : ℝ} (hr : 0 ≤ r) : SOSd (PDle 0) (C (r : ℂ) : UPoly d) := by
  have h := SOSd_smul (P := PDle 0) (fun q r hq => PDle_C_mul q r hq) hr
    (SOSd_sq (q := (1 : UPoly d)) fun j => by rw [partyDegree_eq_wdeg]; simp)
  simpa [conjPoly_one] using h

lemma totalDegree_tNorm_pow_le (n : ℕ) : (tNorm d ^ n).totalDegree ≤ 2 * n := by
  rw [totalDegree_eq_wdeg]
  refine (wdeg_pow_le _ _ _).trans ?_
  have : wdeg (fun _ => 1) (tNorm d) ≤ 2 :=
    wdeg_sum_le _ _ _ _ fun i _ => wdeg_sum_le _ _ _ _ fun x _ =>
      wdeg_mul_le_of _ (wdeg_X_le _ _) (wdeg_X_le _ _)
  nlinarith

namespace LocData

variable {D : LocData m d}

lemma re_L_C_real_mul (r : ℝ) (G : UPoly d) : (D.L (C (r : ℂ) * G)).re = r * (D.L G).re := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma C_two_eq : (C ((2 : ℝ) : ℂ) : UPoly d) = 2 := by
  rw [Complex.ofReal_ofNat]; exact map_ofNat C 2

/-- One step of the induction: `L_c(‖t‖^{2n+2}) ≤ 4m L_c(‖t‖^{2n})` for `n + 1 ≤ m`. -/
lemma Lc_pow_succ_le (hD : D.Good) {n : ℕ} (hn : n + 1 ≤ m) :
    D.Lc (tNorm d ^ (n + 1)) ≤ 4 * m * D.Lc (tNorm d ^ n) := by
  set F : UPoly d := shiftM D.lam D.c (tNorm d ^ n) with hF
  have hFs : SOSd (PDle n) F := shift_SOSd (SOSd_tNorm_pow n)
  have hFdeg : PDle (2 * m - 2) F := fun i =>
    (partyDegree_shiftM_le _ _ i _).trans ((totalDegree_tNorm_pow_le n).trans (by omega))
  set E : ℝ := (D.L (D.kr * D.kr * F)).re with hE
  have hE0 : 0 ≤ E := pos_SOSd_PDle hD (SOSd_mono (fun q hq => PDle_mono (by omega) q hq) hFs)
  have hLc : D.Lc (tNorm d ^ n) = E := rfl
  -- `L(kr² F ‖u_i - c_i‖²) ≤ 4 L(kr² F)`
  have hstep : ∀ i, (D.L (D.kr * D.kr * (F * ndM i (D.c i)))).re ≤ 4 * E := by
    intro i
    have hnd : ndM i (D.c i) = 2 * normSqPoly i + 2 - npM i (D.c i) := by
      have h := ndM_add_npM (d := d) i (D.c i)
      rw [hD.unit i, mul_one, show (C (2 : ℂ) : UPoly d) = 2 from map_ofNat C 2] at h
      linear_combination h
    have hnorm : D.L (D.kr * D.kr * (F * normSqPoly i)) = D.L (D.kr * D.kr * F) := by
      have h := hD.norm i F hFdeg
      rw [show D.kr * D.kr * ((normSqPoly i - 1) * F) =
        D.kr * D.kr * (F * normSqPoly i) - D.kr * D.kr * F by ring, map_sub] at h
      exact sub_eq_zero.mp h
    have hnp : 0 ≤ (D.L (D.kr * D.kr * (F * npM i (D.c i)))).re :=
      pos_SOSd_PDle hD (SOSd_mono (fun q hq => PDle_mono hn q hq)
        (SOSd_mul (fun q r hq hr => PDle_mul q r hq hr) hFs (SOSd_npM i (D.c i))))
    have e : D.kr * D.kr * (F * ndM i (D.c i)) =
        C ((2 : ℝ) : ℂ) * (D.kr * D.kr * (F * normSqPoly i)) +
          C ((2 : ℝ) : ℂ) * (D.kr * D.kr * F) - D.kr * D.kr * (F * npM i (D.c i)) := by
      rw [hnd, C_two_eq]
      ring
    rw [e, map_sub, map_add, Complex.sub_re, Complex.add_re, re_L_C_real_mul, re_L_C_real_mul,
      hnorm]
    linarith
  -- `L_c(‖t‖^{2n+2}) = ∑_i λ_i² L(kr² F ‖u_i - c_i‖²)`
  have hsplit : D.Lc (tNorm d ^ (n + 1)) =
      ∑ i, D.lam i ^ 2 * (D.L (D.kr * D.kr * (F * ndM i (D.c i)))).re := by
    have e : D.kr * D.kr * shiftM D.lam D.c (tNorm d ^ (n + 1)) =
        ∑ i, C ((D.lam i ^ 2 : ℝ) : ℂ) * (D.kr * D.kr * (F * ndM i (D.c i))) := by
      rw [pow_succ, map_mul, ← hF, tNorm, map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [shiftM_normSqPoly]
      push_cast
      ring
    rw [Lc, e, map_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => re_L_C_real_mul _ _
  rw [hsplit, hLc]
  calc ∑ i, D.lam i ^ 2 * (D.L (D.kr * D.kr * (F * ndM i (D.c i)))).re
      ≤ ∑ _i : Fin m, 4 * E := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hl := hD.lam i
        have hl2 : D.lam i ^ 2 ≤ 1 := by nlinarith
        have h := hstep i
        calc D.lam i ^ 2 * (D.L (D.kr * D.kr * (F * ndM i (D.c i)))).re
            ≤ D.lam i ^ 2 * (4 * E) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
          _ ≤ 1 * (4 * E) := mul_le_mul_of_nonneg_right hl2 (by positivity)
          _ = 4 * E := one_mul _
    _ = 4 * m * E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `L_c(‖t‖^{2s}) ≤ (4m)^{s-2} L_c(‖t‖⁴)` for `2 ≤ s ≤ m`. -/
lemma Lc_pow_le (hD : D.Good) {s : ℕ} (hs2 : 2 ≤ s) (hsm : s ≤ m) :
    D.Lc (tNorm d ^ s) ≤ (4 * m) ^ (s - 2) * D.Lc (tNorm d ^ 2) := by
  induction s, hs2 using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h1 := Lc_pow_succ_le hD (n := n) hsm
    have h2 := ih (by omega)
    calc D.Lc (tNorm d ^ (n + 1)) ≤ 4 * m * D.Lc (tNorm d ^ n) := h1
      _ ≤ 4 * m * ((4 * m) ^ (n - 2) * D.Lc (tNorm d ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (4 * m) ^ (n + 1 - 2) * D.Lc (tNorm d ^ 2) := by
          rw [show n + 1 - 2 = n - 2 + 1 by omega, pow_succ]; ring

end LocData

/-! ### The remainder `T` -/

lemma totalDegree_conjPoly_le (f : UPoly d) : (conjPoly f).totalDegree ≤ f.totalDegree :=
  (totalDegree_rename_le _ _).trans (totalDegree_le_of_support_subset (support_map_subset _ _))

lemma totalDegree_prod_X_le {ι : Type*} (H : Finset ι) (v : ι → UVar d) :
    (∏ x ∈ H, (X (v x) : UPoly d)).totalDegree ≤ H.card := by
  rw [totalDegree_eq_wdeg]
  exact (wdeg_prod_le _ _ _).trans ((Finset.sum_le_sum fun x _ => wdeg_X_le _ _).trans (by simp))

/-- `‖t‖² - |t_{i,x}|²` is a sum of squares of degree `1`. -/
lemma SOSd_tNorm_sub_term (w : (i : Fin m) × Fin (d i)) :
    SOSd (TDle 1) (tNorm d - uX w.1 w.2 * ubarX w.1 w.2) := by
  have ht : tNorm d = ∑ z : (i : Fin m) × Fin (d i), (uX z.1 z.2 * ubarX z.1 z.2 : UPoly d) := by
    rw [tNorm, Fintype.sum_sigma]
    rfl
  rw [ht, ← Finset.add_sum_erase _ _ (Finset.mem_univ w), add_sub_cancel_left]
  refine SOSd_sum _ _ fun z _ => ?_
  rw [show (uX z.1 z.2 * ubarX z.1 z.2 : UPoly d) = conjPoly (ubarX z.1 z.2) * ubarX z.1 z.2 by
    rw [conjPoly_ubarX]]
  exact SOSd_sq (by unfold TDle; rw [totalDegree_eq_wdeg]; exact wdeg_X_le _ _)

/-- `‖t‖² - |t_v|²` is a sum of squares of degree `1`. -/
lemma SOSd_tNorm_sub_sq (v : UVar d) : SOSd (TDle 1) (tNorm d - conjPoly (X v) * X v) := by
  obtain ⟨i, x | x⟩ := v
  · have h : conjPoly (X ⟨i, Sum.inl x⟩ : UPoly d) * X ⟨i, Sum.inl x⟩ =
        uX (⟨i, x⟩ : (i : Fin m) × Fin (d i)).1 (⟨i, x⟩ : (i : Fin m) × Fin (d i)).2 *
          ubarX (⟨i, x⟩ : (i : Fin m) × Fin (d i)).1 (⟨i, x⟩ : (i : Fin m) × Fin (d i)).2 := by
      rw [conjPoly_X]
      simp only [swapVar, Sum.swap_inl, uX, ubarX]
      ring
    rw [h]
    exact SOSd_tNorm_sub_term _
  · have h : conjPoly (X ⟨i, Sum.inr x⟩ : UPoly d) * X ⟨i, Sum.inr x⟩ =
        uX (⟨i, x⟩ : (i : Fin m) × Fin (d i)).1 (⟨i, x⟩ : (i : Fin m) × Fin (d i)).2 *
          ubarX (⟨i, x⟩ : (i : Fin m) × Fin (d i)).1 (⟨i, x⟩ : (i : Fin m) × Fin (d i)).2 := by
      rw [conjPoly_X]
      simp only [swapVar, Sum.swap_inr, uX, ubarX]
    rw [h]
    exact SOSd_tNorm_sub_term _

/-- `‖t‖^{2|H|} - ∏_{x ∈ H} |t_{v x}|²` is a sum of squares of degree `|H|`. -/
lemma SOSd_tNorm_pow_sub_prod {ι : Type*} [DecidableEq ι] (H : Finset ι) (v : ι → UVar d) :
    SOSd (TDle H.card) (tNorm d ^ H.card - ∏ x ∈ H, (conjPoly (X (v x)) * X (v x))) := by
  induction H using Finset.induction_on with
  | empty => simpa using (SOSd_zero (P := TDle 0))
  | insert y H hy ih =>
    rw [Finset.card_insert_of_notMem hy, Finset.prod_insert hy]
    have e : tNorm d ^ (H.card + 1) - conjPoly (X (v y)) * X (v y) *
        ∏ x ∈ H, (conjPoly (X (v x)) * X (v x)) =
        tNorm d * (tNorm d ^ H.card - ∏ x ∈ H, (conjPoly (X (v x)) * X (v x))) +
          (tNorm d - conjPoly (X (v y)) * X (v y)) * ∏ x ∈ H, (conjPoly (X (v x)) * X (v x)) := by
      ring
    rw [e]
    have hprod : SOSd (TDle H.card) (∏ x ∈ H, (conjPoly (X (v x)) * (X (v x) : UPoly d))) := by
      rw [show ∏ x ∈ H, (conjPoly (X (v x)) * (X (v x) : UPoly d)) =
          conjPoly (∏ x ∈ H, (X (v x) : UPoly d)) * ∏ x ∈ H, (X (v x) : UPoly d) by
        rw [conjPoly_prod, Finset.prod_mul_distrib]]
      exact SOSd_sq (totalDegree_prod_X_le H v)
    refine SOSd_add ?_ ?_
    · exact SOSd_mono (fun q hq => TDle_mono (by omega) q hq)
        (SOSd_mul (fun q r hq hr => TDle_mul q r hq hr) SOSd_tNorm ih)
    · exact SOSd_mono (fun q hq => TDle_mono (by omega) q hq)
        (SOSd_mul (fun q r hq hr => TDle_mul q r hq hr) (SOSd_tNorm_sub_sq (v y)) hprod)

namespace LocData

variable {D : LocData m d}

/-- **The bound for one term.** For `|κ| ≤ 1`, a set `Sl` of variables split as `H ⊆ Sl`:
`L_c(g + ḡ) ≥ -(L_c(‖t‖^{2|H|}) + L_c(‖t‖^{2|Sl \ H|}))` for `g = κ ∏_{x ∈ Sl} t_{v x}`. -/
lemma Lc_pair_ge (hD : D.Good) {κ : ℂ} (hκ : ‖κ‖ ≤ 1) {ι : Type*} [DecidableEq ι]
    (Sl H : Finset ι) (hH : H ⊆ Sl) (v : ι → UVar d) (ha : H.card ≤ m) (hb : (Sl \ H).card ≤ m) :
    -(D.Lc (tNorm d ^ H.card) + D.Lc (tNorm d ^ (Sl \ H).card)) ≤
      D.Lc (C κ * ∏ x ∈ Sl, (X (v x) : UPoly d) + conjPoly (C κ * ∏ x ∈ Sl, (X (v x) : UPoly d))) := by
  set F₁ : UPoly d := ∏ x ∈ H, X (v x) with hF₁
  set F₂ : UPoly d := ∏ x ∈ Sl \ H, X (v x) with hF₂
  have hprod : ∏ x ∈ Sl, (X (v x) : UPoly d) = F₂ * F₁ := (Finset.prod_sdiff hH).symm
  -- the phase `ω` of `κ`
  obtain ⟨ω, hω1, hω2, hω3⟩ : ∃ ω : ℂ, (‖κ‖ : ℂ) * ω = κ ∧ star ω * ω = 1 ∧
      (‖κ‖ : ℂ) * star ω = star κ := by
    by_cases hκ0 : κ = 0
    · exact ⟨1, by simp [hκ0], by simp, by simp [hκ0]⟩
    · have hn : (‖κ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hκ0
      have hω : ‖κ / (‖κ‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          div_self (norm_ne_zero_iff.mpr hκ0)]
      refine ⟨κ / ‖κ‖, by field_simp, ?_, ?_⟩
      · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]
        norm_num
      · rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
        field_simp
  set G : UPoly d := conjPoly F₁ + C ω * F₂ with hG
  have e1 : (C (‖κ‖ : ℂ) : UPoly d) * C ω = C κ := by rw [← C_mul, hω1]
  have e2 : (C (‖κ‖ : ℂ) : UPoly d) * C (star ω) = C (star κ) := by rw [← C_mul, hω3]
  have e3 : (C (star ω) : UPoly d) * C ω = 1 := by rw [← C_mul, hω2, C_1]
  have hid : C κ * ∏ x ∈ Sl, (X (v x) : UPoly d) + conjPoly (C κ * ∏ x ∈ Sl, (X (v x) : UPoly d)) =
      C (‖κ‖ : ℂ) * (conjPoly G * G) -
        C (‖κ‖ : ℂ) * (conjPoly F₁ * F₁ + conjPoly F₂ * F₂) := by
    rw [hprod, hG, conjPoly_add, conjPoly_mul, conjPoly_mul, conjPoly_mul, conjPoly_C, conjPoly_C,
      conjPoly_conjPoly]
    linear_combination (-(F₁ * F₂)) * e1 + (-(conjPoly F₂ * conjPoly F₁)) * e2 +
      (-(C (‖κ‖ : ℂ) * conjPoly F₂ * F₂)) * e3
  have hGdeg : TDle m G := by
    unfold TDle
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_conjPoly_le _).trans ((totalDegree_prod_X_le H v).trans ha)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_prod_X_le _ v).trans hb
  have hG0 : 0 ≤ D.Lc (conjPoly G * G) := Lc_nonneg hD (SOSd_sq hGdeg)
  have hsq : ∀ (K : Finset ι), K.card ≤ m →
      0 ≤ D.Lc (conjPoly (∏ x ∈ K, (X (v x) : UPoly d)) * ∏ x ∈ K, (X (v x) : UPoly d)) ∧
      D.Lc (conjPoly (∏ x ∈ K, (X (v x) : UPoly d)) * ∏ x ∈ K, (X (v x) : UPoly d)) ≤
        D.Lc (tNorm d ^ K.card) := by
    intro K hK
    have e : conjPoly (∏ x ∈ K, (X (v x) : UPoly d)) * ∏ x ∈ K, (X (v x) : UPoly d) =
        ∏ x ∈ K, (conjPoly (X (v x)) * X (v x)) := by
      rw [conjPoly_prod, Finset.prod_mul_distrib]
    refine ⟨Lc_nonneg hD (SOSd_mono (fun q hq => TDle_mono hK q hq)
      (SOSd_sq (totalDegree_prod_X_le K v))), ?_⟩
    rw [e]
    exact Lc_le hD (SOSd_mono (fun q hq => TDle_mono hK q hq) (SOSd_tNorm_pow_sub_prod K v))
  obtain ⟨h1a, h1b⟩ := hsq H ha
  obtain ⟨h2a, h2b⟩ := hsq (Sl \ H) hb
  rw [hid, Lc_sub, Lc_C_mul, Lc_C_mul, Lc_add]
  have hκ0 : 0 ≤ ‖κ‖ := norm_nonneg _
  nlinarith

end LocData

/-! ### The terms as products of variables -/

/-- The coefficient of the term `τ`. -/
def kappaM (W : MOp₁ d) (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) (τ : TermIdx d) : ℂ :=
  W τ.1 τ.2.1 * (∏ i ∈ τ.2.2.1ᶜ, ((lam i : ℂ) * star (c i (τ.1 i)))) *
    ∏ i ∈ τ.2.2.2ᶜ, ((lam i : ℂ) * c i (τ.2.1 i))

/-- The variables of the term `τ`: `t̄_{i,p_i}` for `i ∈ S'` and `t_{i,q_i}` for `i ∈ S`. -/
def slotVar (τ : TermIdx d) : Fin m ⊕ Fin m → UVar d :=
  Sum.elim (fun i => ⟨i, Sum.inr (τ.1 i)⟩) (fun i => ⟨i, Sum.inl (τ.2.1 i)⟩)

/-- The slots of the term `τ`. -/
def slots (τ : TermIdx d) : Finset (Fin m ⊕ Fin m) := τ.2.2.1.disjSum τ.2.2.2

lemma card_slots (τ : TermIdx d) : (slots τ).card = nDeg τ := Finset.card_disjSum _ _

lemma gM_eq_slots (W : MOp₁ d) (lam : Fin m → ℝ) (c : ∀ i, Fin (d i) → ℂ) (τ : TermIdx d) :
    gM W lam c τ = C (kappaM W lam c τ) * ∏ x ∈ slots τ, (X (slotVar τ x) : UPoly d) := by
  rw [slots, Finset.prod_disjSum]
  simp only [gM, kappaM, slotVar, Sum.elim_inl, Sum.elim_inr, C_mul, map_prod, uX, ubarX]
  ring

lemma norm_kappaM_le {W : MOp₁ d} (hWle : ∀ p q, ‖W p q‖ ≤ 1) {lam : Fin m → ℝ}
    (hlam : ∀ i, |lam i| ≤ 1) {c : ∀ i, Fin (d i) → ℂ} (hc : ∀ i x, ‖c i x‖ ≤ 1)
    (τ : TermIdx d) : ‖kappaM W lam c τ‖ ≤ 1 := by
  have hlc : ∀ i (z : ℂ), ‖z‖ ≤ 1 → ‖(lam i : ℂ) * z‖ ≤ 1 := fun i z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_one₀ (hlam i) (norm_nonneg _) hz
  rw [kappaM, norm_mul, norm_mul, norm_prod, norm_prod]
  have p3 : ∏ i ∈ τ.2.2.1ᶜ, ‖(lam i : ℂ) * star (c i (τ.1 i))‖ ≤ 1 :=
    Finset.prod_le_one (fun i _ => norm_nonneg _)
      (fun i _ => hlc i _ (by rw [norm_star]; exact hc i _))
  have p4 : ∏ i ∈ τ.2.2.2ᶜ, ‖(lam i : ℂ) * c i (τ.2.1 i)‖ ≤ 1 :=
    Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hlc i _ (hc i _))
  have hW1 := hWle τ.1 τ.2.1
  exact mul_le_one₀ (mul_le_one₀ hW1 (Finset.prod_nonneg fun i _ => norm_nonneg _) p3)
    (Finset.prod_nonneg fun i _ => norm_nonneg _) p4

namespace LocData

variable {D : LocData m d}

/-- **The bound for the remainder.** `L_c(T) ≥ -M (4m)^{m-2} L_c(‖t‖⁴)`, where `M` is the number
of terms of the expansion. -/
theorem Lc_Tt_ge (hD : D.Good) (hm : 2 ≤ m) {W : MOp₁ d} (hW : W.IsHermitian)
    (hWle : ∀ p q, ‖W p q‖ ≤ 1) (hc : ∀ i x, ‖D.c i x‖ ≤ 1) :
    -((Fintype.card (TermIdx d) : ℝ) * (4 * m) ^ (m - 2) * D.Lc (tNorm d ^ 2)) ≤
      D.Lc (Tt W D.lam D.c) := by
  set K : ℝ := (4 * m) ^ (m - 2) with hK
  have hm' : (1 : ℝ) ≤ 4 * m := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hK0 : 0 ≤ K := by positivity
  have hlam : ∀ i, |D.lam i| ≤ 1 := fun i => by
    rw [abs_le]; constructor <;> linarith [(hD.lam i).1, (hD.lam i).2]
  have hL2 : 0 ≤ D.Lc (tNorm d ^ 2) :=
    Lc_nonneg hD (SOSd_mono (fun q hq => TDle_mono hm q hq) (SOSd_tNorm_pow 2))
  set F := Finset.univ.filter (fun τ : TermIdx d => ¬ nDeg τ ≤ 3) with hF
  have hterm : ∀ τ ∈ F, -(2 * K * D.Lc (tNorm d ^ 2)) ≤
      D.Lc (gM W D.lam D.c τ + conjPoly (gM W D.lam D.c τ)) := by
    intro τ hτ
    have h4 : 4 ≤ nDeg τ := by have := (Finset.mem_filter.mp hτ).2; omega
    have h2m : nDeg τ ≤ 2 * m := by
      unfold nDeg
      have h1 := Finset.card_le_univ τ.2.2.1
      have h2 := Finset.card_le_univ τ.2.2.2
      simp only [Fintype.card_fin] at h1 h2
      omega
    obtain ⟨H, hHsub, hHcard⟩ :=
      Finset.exists_subset_card_eq (s := slots τ) (n := nDeg τ / 2) (by rw [card_slots]; omega)
    have hb : (slots τ \ H).card = nDeg τ - nDeg τ / 2 := by
      rw [Finset.card_sdiff_of_subset hHsub, card_slots, hHcard]
    have hpair := Lc_pair_ge hD (norm_kappaM_le hWle hlam hc τ) (slots τ) H hHsub (slotVar τ)
      (by omega) (by omega)
    rw [← gM_eq_slots] at hpair
    have hA := Lc_pow_le hD (s := H.card) (by omega) (by omega)
    have hB := Lc_pow_le hD (s := (slots τ \ H).card) (by omega) (by omega)
    have hKa : (4 * (m : ℝ)) ^ (H.card - 2) ≤ K := pow_le_pow_right₀ hm' (by omega)
    have hKb : (4 * (m : ℝ)) ^ ((slots τ \ H).card - 2) ≤ K := pow_le_pow_right₀ hm' (by omega)
    have hA' : D.Lc (tNorm d ^ H.card) ≤ K * D.Lc (tNorm d ^ 2) :=
      hA.trans (mul_le_mul_of_nonneg_right hKa hL2)
    have hB' : D.Lc (tNorm d ^ (slots τ \ H).card) ≤ K * D.Lc (tNorm d ^ 2) :=
      hB.trans (mul_le_mul_of_nonneg_right hKb hL2)
    linarith
  have h2 : C ((2 : ℝ) : ℂ) * Tt W D.lam D.c =
      ∑ τ ∈ F, (gM W D.lam D.c τ + conjPoly (gM W D.lam D.c τ)) := by
    rw [C_two_eq, two_mul]
    nth_rewrite 2 [← conjPoly_Tt hW D.lam D.c]
    rw [Tt, conjPoly_sum, ← Finset.sum_add_distrib]
  have h3 := congrArg D.Lc h2
  rw [Lc_C_mul, Lc_sum] at h3
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul, ← h3] at hsum
  have hcard : (F.card : ℝ) ≤ Fintype.card (TermIdx d) := by exact_mod_cast F.card_le_univ
  have hprod : (F.card : ℝ) * (2 * K * D.Lc (tNorm d ^ 2)) ≤
      (Fintype.card (TermIdx d) : ℝ) * (2 * K * D.Lc (tNorm d ^ 2)) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  nlinarith

end LocData

end PPTBose
