import PPTBose.FejerKernel
import PPTBose.SphereZonal

/-!
# Localisation kernels on the sphere (Lemma 10)

Let `E` be a real inner product space of dimension `p + 1 ≥ 2` with uniform probability
measure `σ` on its unit sphere, let `e` be a unit vector, and let `n ≥ 1`. We use the kernel
`g₀ = F_n^{p+1}`, where `F_n = fejer n` is the Fejér kernel of `PPTBose/FejerKernel.lean`, so
that `deg g₀ ≤ (p + 1)(n - 1)`. For `c` on the sphere write `x = ⟪e, c⟫` and `ρ = ‖c - e‖`;
then `1 - x = ρ²/2`.

* *Lower bound for the mass.* On the cap `ρ ≤ 1/n` we have `n² (1 - x) ≤ 2`, so `F_n(x) ≥ 4/π²`,
  and the cap has measure at least `(1/8) (1/(8n))^p`. Hence
  `Z = ∫ g₀(⟪e, c⟫)² dσ ≥ (4/π²)^{2(p+1)} (1/8) (1/(8n))^p` (`fejer_mass_ge`).
* *Upper bound for the fourth moment.* With `t = nρ` we have `0 ≤ F_n ≤ 1` and `F_n t² ≤ 4`.
  Splitting into the shells `2^k < t ≤ 2^{k+1}` (and `t ≤ 2` for `k = 0`), `k ≤ n`, gives the
  pointwise bound
  `g₀(x)² ρ⁴ ≤ ∑_{k ≤ n} 16^{p+2} 16^{-kp} n^{-4} 1[ρ ≤ 2^{k+1}/n]`,
  and with `σ(ρ ≤ r) ≤ 4 (2r)^p`:
  `N = ∫ g₀(⟪e, c⟫)² ‖e - c‖⁴ dσ ≤ 8 · 16^{p+2} 4^p n^{-(p+4)}` (`fejer_fourth_le`).
* *The kernel.* For `D = p + 1` and a degree `l`, take `n = 1 + ⌊l/D⌋` and `g = Z^{-1/2} g₀`.
  Then `deg g ≤ l`, `∫ g(⟪u, c⟫)² dσ = 1` and `∫ g(⟪u, c⟫)² ‖u - c‖⁴ dσ = β = N/Z` for unit `u`,
  and `β ≤ K_D n^{-4}` with `K_D` depending only on `D`. Since `D n ≥ l + 1`, this gives
  `β ≤ C_D (l + 1)^{-4}` with `C_D = K_D D⁴` (`kernelConst`). The polynomial identities for all
  `u` come from `PPTBose/SphereZonal.lean`. This is `kernels_exist`.
-/

open MeasureTheory Metric Polynomial Real

noncomputable section

namespace PPTBose

/-! ## Geometry of the sphere -/

section geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `1 - ⟪e, c⟫ = ‖c - e‖² / 2` for unit vectors `e`, `c`. -/
theorem one_sub_inner_eq (e : E) (he : ‖e‖ = 1) (c : sphere (0 : E) 1) :
    1 - inner ℝ e (c : E) = ‖(c : E) - e‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere c, he, real_inner_comm]
  ring

/-- `-1 ≤ ⟪e, c⟫ ≤ 1` for unit vectors `e`, `c`. -/
theorem inner_mem_Icc (e : E) (he : ‖e‖ = 1) (c : sphere (0 : E) 1) :
    -1 ≤ inner ℝ e (c : E) ∧ inner ℝ e (c : E) ≤ 1 := by
  have h := abs_real_inner_le_norm e (c : E)
  rw [he, norm_eq_of_mem_sphere c, one_mul] at h
  exact abs_le.mp h

omit [InnerProductSpace ℝ E] in
/-- The chordal distance of two unit vectors is at most `2`. -/
theorem norm_sub_le_two (e : E) (he : ‖e‖ = 1) (c : sphere (0 : E) 1) : ‖(c : E) - e‖ ≤ 2 := by
  calc ‖(c : E) - e‖ ≤ ‖(c : E)‖ + ‖e‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_eq_of_mem_sphere c, he]; norm_num

end geometry

/-! ## Two real inequalities -/

/-- The bound on one dyadic shell: if `0 ≤ F ≤ 1`, `F t² ≤ 4`, `0 ≤ t ≤ 2^{k+1}` and either
`k = 0` or `t > 2^k`, then `F^{2(p+1)} t⁴ ≤ 16^{p+2} 16^{-kp}`. -/
theorem shell_bound {F t : ℝ} (p k : ℕ) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hFt : F * t ^ 2 ≤ 4)
    (ht0 : 0 ≤ t) (ht : t ≤ 2 ^ (k + 1)) (hk : k = 0 ∨ 2 ^ k < t) :
    F ^ (2 * (p + 1)) * t ^ 4 ≤ 16 ^ (p + 2) * (1 / 16) ^ (k * p) := by
  rcases hk with rfl | hk
  · simp only [zero_add, pow_one, zero_mul, pow_zero, mul_one] at ht ⊢
    have h1 : F ^ (2 * (p + 1)) ≤ 1 := pow_le_one₀ hF0 hF1
    have h2 : t ^ 4 ≤ 16 := by
      calc t ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ ht0 ht 4
        _ = 16 := by norm_num
    have h3 : (16 : ℝ) ≤ 16 ^ (p + 2) := le_self_pow₀ (by norm_num) (by omega)
    calc F ^ (2 * (p + 1)) * t ^ 4 ≤ 1 * 16 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ ≤ 16 ^ (p + 2) := by linarith
  · have hFt2 : 0 ≤ F * t ^ 2 := by positivity
    have key1 : (F * t ^ 2) ^ (2 * (p + 1)) ≤ 4 ^ (2 * (p + 1)) := pow_le_pow_left₀ hFt2 hFt _
    have key2 : (16 : ℝ) ^ (k * p) ≤ t ^ (4 * p) := by
      rw [pow_mul, pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ p
      calc (16 : ℝ) ^ k = (2 ^ k) ^ 4 := by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
        _ ≤ t ^ 4 := pow_le_pow_left₀ (by positivity) hk.le 4
    have key3 : F ^ (2 * (p + 1)) * t ^ 4 * 16 ^ (k * p) ≤ 16 ^ (p + 1) := by
      calc F ^ (2 * (p + 1)) * t ^ 4 * 16 ^ (k * p)
          ≤ F ^ (2 * (p + 1)) * t ^ 4 * t ^ (4 * p) := by gcongr
        _ = (F * t ^ 2) ^ (2 * (p + 1)) := by ring
        _ ≤ 4 ^ (2 * (p + 1)) := key1
        _ = 16 ^ (p + 1) := by rw [pow_mul]; norm_num
    have h16 : (16 : ℝ) ^ (k * p) * (1 / 16) ^ (k * p) = 1 := by
      rw [← mul_pow]
      norm_num
    calc F ^ (2 * (p + 1)) * t ^ 4
        = F ^ (2 * (p + 1)) * t ^ 4 * 16 ^ (k * p) * (1 / 16) ^ (k * p) := by
          rw [mul_assoc _ ((16 : ℝ) ^ (k * p)), h16, mul_one]
      _ ≤ 16 ^ (p + 1) * (1 / 16) ^ (k * p) := by gcongr
      _ ≤ 16 ^ (p + 2) * (1 / 16) ^ (k * p) := by
          gcongr
          · norm_num
          · omega

/-- Every `0 ≤ t ≤ 2n` lies in a dyadic shell: there is `k ≤ n` with `t ≤ 2^{k+1}` and either
`k = 0` or `2^k < t`. -/
theorem exists_shell {t : ℝ} (n : ℕ) (htn : t ≤ 2 * n) :
    ∃ k, k ≤ n ∧ t ≤ 2 ^ (k + 1) ∧ (k = 0 ∨ 2 ^ k < t) := by
  classical
  have hn : t ≤ 2 ^ (n + 1) := by
    have h : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    rw [pow_succ]
    linarith
  have hex : ∃ k : ℕ, t ≤ 2 ^ (k + 1) := ⟨n, hn⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hn, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · exact Or.inl h
  · right
    have h' := Nat.find_min hex (Nat.sub_lt h one_pos)
    push_neg at h'
    have hk : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rwa [hk] at h'

/-! ## The mass and the fourth moment of the Fejér kernel -/

section estimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Lower bound for the mass: `∫ F_n(⟪e, c⟫)^{2q} dσ ≥ (4/π²)^{2q} (1/8) (1/(8n))^p`. -/
theorem fejer_mass_ge {p : ℕ} (hp : Module.finrank ℝ E = p + 1) (e : E) (he : ‖e‖ = 1) (q : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (4 / π ^ 2) ^ (2 * q) * (1 / 8 * (1 / (8 * (n : ℝ))) ^ p) ≤
      ∫ c : sphere (0 : E) 1, ((fejer n ^ q).eval (inner ℝ e (c : E))) ^ 2 ∂sphereUnif E := by
  set A : ℝ := (4 / π ^ 2) ^ (2 * q) with hA_def
  have hA : 0 ≤ A := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcap := sphereUnif_cap_ge hp e he hn
  have hmeas := measurableSet_sphereCap e (1 / (n : ℝ))
  have hint : Integrable (fun c : sphere (0 : E) 1 =>
      ((fejer n ^ q).eval (inner ℝ e (c : E))) ^ 2) (sphereUnif E) :=
    integrable_sphereUnif_of_continuous
      (((fejer n ^ q).continuous.comp (continuous_inner_sphere e)).pow 2)
  calc A * (1 / 8 * (1 / (8 * (n : ℝ))) ^ p)
      ≤ A * (sphereUnif E).real (sphereCap e (1 / n)) := mul_le_mul_of_nonneg_left hcap hA
    _ = ∫ c, (sphereCap e (1 / (n : ℝ))).indicator (fun _ => A) c ∂sphereUnif E := by
        rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_comm]
    _ ≤ ∫ c : sphere (0 : E) 1, ((fejer n ^ q).eval (inner ℝ e (c : E))) ^ 2 ∂sphereUnif E := by
        refine integral_mono ((integrable_const A).indicator hmeas) hint ?_
        refine Set.indicator_le' (fun c hc => ?_) (fun c _ => sq_nonneg _)
        have hc' : ‖(c : E) - e‖ ≤ 1 / n := hc
        obtain ⟨hx1, hx2⟩ := inner_mem_Icc e he c
        have hρn : ‖(c : E) - e‖ * n ≤ 1 := (le_div_iff₀ hn0).mp hc'
        have hρn2 : (‖(c : E) - e‖ * n) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hρn
        have hnx : (n : ℝ) ^ 2 * (1 - inner ℝ e (c : E)) ≤ 2 := by
          rw [one_sub_inner_eq e he c]
          nlinarith
        have hF := fejer_ge n hn hx1 hx2 hnx
        rw [eval_pow, ← pow_mul, mul_comm q 2, hA_def]
        exact pow_le_pow_left₀ (by positivity) hF _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- The pointwise dyadic bound for the fourth moment of `F_n^{p+1}`. -/
theorem fejer_fourth_pointwise (p : ℕ) (e : E) (he : ‖e‖ = 1) {n : ℕ} (hn : 1 ≤ n)
    (c : sphere (0 : E) 1) :
    ((fejer n ^ (p + 1)).eval (inner ℝ e (c : E))) ^ 2 * ‖e - (c : E)‖ ^ 4 ≤
      ∑ k ∈ Finset.range (n + 1), (sphereCap e (2 ^ (k + 1) / n)).indicator
        (fun _ => 16 ^ (p + 2) * (1 / 16) ^ (k * p) / (n : ℝ) ^ 4) c := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hx1, hx2⟩ := inner_mem_Icc e he c
  set x := inner ℝ e (c : E) with hx
  set ρ := ‖(c : E) - e‖ with hρ
  set F := (fejer n).eval x with hF
  have hF0 : 0 ≤ F := fejer_nonneg n hn hx1 hx2
  have hF1 : F ≤ 1 := fejer_le_one n hn hx1 hx2
  have hF2 := fejer_mul_le_two n hn hx1 hx2
  have h1x : 1 - x = ρ ^ 2 / 2 := one_sub_inner_eq e he c
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ2 : ρ ≤ 2 := norm_sub_le_two e he c
  have ht0 : 0 ≤ (n : ℝ) * ρ := by positivity
  have hFt : F * ((n : ℝ) * ρ) ^ 2 ≤ 4 := by
    rw [h1x] at hF2
    nlinarith
  have htn : (n : ℝ) * ρ ≤ 2 * n := by nlinarith
  obtain ⟨k, hkn, htk, hk⟩ := exists_shell n htn
  have hshell := shell_bound p k hF0 hF1 hFt ht0 htk hk
  have hlhs : ((fejer n ^ (p + 1)).eval x) ^ 2 * ‖e - (c : E)‖ ^ 4 =
      F ^ (2 * (p + 1)) * ((n : ℝ) * ρ) ^ 4 / (n : ℝ) ^ 4 := by
    rw [eval_pow, norm_sub_rev, ← pow_mul, mul_comm (p + 1) 2, ← hρ, ← hF]
    field_simp
  have hmem : c ∈ sphereCap e (2 ^ (k + 1) / n) := by
    show ρ ≤ 2 ^ (k + 1) / n
    rw [le_div_iff₀ hn0]
    linarith
  rw [hlhs]
  calc F ^ (2 * (p + 1)) * ((n : ℝ) * ρ) ^ 4 / (n : ℝ) ^ 4
      ≤ 16 ^ (p + 2) * (1 / 16) ^ (k * p) / (n : ℝ) ^ 4 := by gcongr
    _ = (sphereCap e (2 ^ (k + 1) / n)).indicator
          (fun _ => 16 ^ (p + 2) * (1 / 16) ^ (k * p) / (n : ℝ) ^ 4) c :=
        (Set.indicator_of_mem hmem
          (fun _ => (16 : ℝ) ^ (p + 2) * (1 / 16) ^ (k * p) / (n : ℝ) ^ 4)).symm
    _ ≤ ∑ j ∈ Finset.range (n + 1), (sphereCap e (2 ^ (j + 1) / n)).indicator
          (fun _ => 16 ^ (p + 2) * (1 / 16) ^ (j * p) / (n : ℝ) ^ 4) c := by
        refine Finset.single_le_sum (f := fun j => (sphereCap e (2 ^ (j + 1) / n)).indicator
          (fun _ => 16 ^ (p + 2) * (1 / 16) ^ (j * p) / (n : ℝ) ^ 4) c)
          (fun j _ => Set.indicator_nonneg (fun _ _ => by positivity) _) ?_
        exact Finset.mem_range.mpr (by omega)

/-- The contribution of one shell: `4 (2 r_k)^p 16^{p+2} 16^{-kp} n^{-4} ≤ 4 · 16^{p+2} 4^p
n^{-(p+4)} 2^{-k}` for `r_k = 2^{k+1}/n` and `p ≥ 1`. -/
theorem shell_term_le (p k n : ℕ) (hp : 1 ≤ p) (hn : 1 ≤ n) :
    4 * (2 * (2 ^ (k + 1) / (n : ℝ))) ^ p * (16 ^ (p + 2) * (1 / 16) ^ (k * p) / (n : ℝ) ^ 4) ≤
      4 * 16 ^ (p + 2) * 4 ^ p / (n : ℝ) ^ (p + 4) * (1 / 2) ^ k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e0 : 2 * (2 ^ (k + 1) / (n : ℝ)) * (1 / 16) ^ k = 4 * (1 / 8) ^ k / n := by
    have h8 : (1 / 8 : ℝ) ^ k = 2 ^ k * (1 / 16) ^ k := by
      rw [← mul_pow]
      norm_num
    rw [h8, pow_succ]
    ring
  have e1 : (2 * (2 ^ (k + 1) / (n : ℝ))) ^ p * (1 / 16) ^ (k * p) =
      4 ^ p * ((1 / 8) ^ k) ^ p / (n : ℝ) ^ p := by
    calc (2 * (2 ^ (k + 1) / (n : ℝ))) ^ p * (1 / 16) ^ (k * p)
        = (2 * (2 ^ (k + 1) / (n : ℝ)) * (1 / 16) ^ k) ^ p := by rw [pow_mul, ← mul_pow]
      _ = (4 * (1 / 8) ^ k / n) ^ p := by rw [e0]
      _ = 4 ^ p * ((1 / 8) ^ k) ^ p / (n : ℝ) ^ p := by rw [div_pow, mul_pow]
  have e2 : ((1 / 8 : ℝ) ^ k) ^ p ≤ (1 / 2) ^ k := by
    calc ((1 / 8 : ℝ) ^ k) ^ p ≤ (1 / 8) ^ k :=
          pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by omega)
      _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have key : (2 * (2 ^ (k + 1) / (n : ℝ))) ^ p * (1 / 16) ^ (k * p) ≤
      4 ^ p * (1 / 2) ^ k / (n : ℝ) ^ p := by
    rw [e1]
    gcongr
  calc 4 * (2 * (2 ^ (k + 1) / (n : ℝ))) ^ p * (16 ^ (p + 2) * (1 / 16) ^ (k * p) / (n : ℝ) ^ 4)
      = 4 * 16 ^ (p + 2) / (n : ℝ) ^ 4 *
          ((2 * (2 ^ (k + 1) / (n : ℝ))) ^ p * (1 / 16) ^ (k * p)) := by ring
    _ ≤ 4 * 16 ^ (p + 2) / (n : ℝ) ^ 4 * (4 ^ p * (1 / 2) ^ k / (n : ℝ) ^ p) := by gcongr
    _ = 4 * 16 ^ (p + 2) * 4 ^ p / (n : ℝ) ^ (p + 4) * (1 / 2) ^ k := by
        rw [pow_add (n : ℝ) p 4]
        field_simp

/-- Upper bound for the fourth moment:
`∫ F_n(⟪e, c⟫)^{2(p+1)} ‖e - c‖⁴ dσ ≤ 8 · 16^{p+2} 4^p n^{-(p+4)}`. -/
theorem fejer_fourth_le {p : ℕ} (hp : Module.finrank ℝ E = p + 1) (hp1 : 1 ≤ p) (e : E)
    (he : ‖e‖ = 1) {n : ℕ} (hn : 1 ≤ n) :
    ∫ c : sphere (0 : E) 1,
        ((fejer n ^ (p + 1)).eval (inner ℝ e (c : E))) ^ 2 * ‖e - (c : E)‖ ^ 4 ∂sphereUnif E ≤
      8 * 16 ^ (p + 2) * 4 ^ p / (n : ℝ) ^ (p + 4) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set b : ℕ → ℝ := fun k => 16 ^ (p + 2) * (1 / 16) ^ (k * p) / (n : ℝ) ^ 4 with hb
  set r : ℕ → ℝ := fun k => 2 ^ (k + 1) / n with hr
  have hb0 : ∀ k, 0 ≤ b k := fun k => by positivity
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hmeas : ∀ k, MeasurableSet (sphereCap e (r k)) := fun k => measurableSet_sphereCap e _
  have hint : ∀ k ∈ Finset.range (n + 1), Integrable
      (fun c => (sphereCap e (r k)).indicator (fun _ => b k) c) (sphereUnif E) :=
    fun k _ => (integrable_const (b k)).indicator (hmeas k)
  have hf : Integrable (fun c : sphere (0 : E) 1 =>
      ((fejer n ^ (p + 1)).eval (inner ℝ e (c : E))) ^ 2 * ‖e - (c : E)‖ ^ 4) (sphereUnif E) :=
    integrable_sphereUnif_of_continuous
      ((((fejer n ^ (p + 1)).continuous.comp (continuous_inner_sphere e)).pow 2).mul
        ((continuous_const.sub continuous_subtype_val).norm.pow 4))
  calc ∫ c : sphere (0 : E) 1,
        ((fejer n ^ (p + 1)).eval (inner ℝ e (c : E))) ^ 2 * ‖e - (c : E)‖ ^ 4 ∂sphereUnif E
      ≤ ∫ c, ∑ k ∈ Finset.range (n + 1), (sphereCap e (r k)).indicator (fun _ => b k) c
          ∂sphereUnif E :=
        integral_mono hf (integrable_finset_sum _ hint)
          (fun c => fejer_fourth_pointwise p e he hn c)
    _ = ∑ k ∈ Finset.range (n + 1), (sphereUnif E).real (sphereCap e (r k)) * b k := by
        rw [integral_finset_sum _ hint]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_indicator_const _ (hmeas k), smul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range (n + 1), 4 * (2 * r k) ^ p * b k :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (sphereUnif_cap_le hp e he (hr0 k)) (hb0 k)
    _ ≤ ∑ k ∈ Finset.range (n + 1), 4 * 16 ^ (p + 2) * 4 ^ p / (n : ℝ) ^ (p + 4) * (1 / 2) ^ k :=
        Finset.sum_le_sum fun k _ => shell_term_le p k n hp1 hn
    _ = 4 * 16 ^ (p + 2) * 4 ^ p / (n : ℝ) ^ (p + 4) *
          ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
    _ ≤ 4 * 16 ^ (p + 2) * 4 ^ p / (n : ℝ) ^ (p + 4) * 2 := by
        gcongr
        exact sum_geometric_two_le _
    _ = 8 * 16 ^ (p + 2) * 4 ^ p / (n : ℝ) ^ (p + 4) := by ring

end estimates

/-! ## The constant -/

/-- The constant `C_D` of Lemma 10 for `D = p + 1`. -/
def kernelConst (p : ℕ) : ℝ :=
  8 ^ (p + 2) * 16 ^ (p + 2) * 4 ^ p / (4 / π ^ 2) ^ (2 * (p + 1)) * ((p : ℝ) + 1) ^ 4

/-- The arithmetic of the final bound: from the lower bound for `Z` and the upper bound for `N`,
`N / Z ≤ C_D (l + 1)^{-4}` whenever `l + 1 ≤ (p + 1) n`. -/
theorem beta_bound_arith {p l n : ℕ} {Z N : ℝ} (hn : 1 ≤ n)
    (hnl : (l : ℝ) + 1 ≤ ((p : ℝ) + 1) * n)
    (hZ : (4 / π ^ 2) ^ (2 * (p + 1)) * (1 / 8 * (1 / (8 * (n : ℝ))) ^ p) ≤ Z)
    (hN : N ≤ 8 * 16 ^ (p + 2) * 4 ^ p / (n : ℝ) ^ (p + 4)) :
    Z⁻¹ * N ≤ kernelConst p * ((l : ℝ) + 1) ^ (-4 : ℤ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set A : ℝ := (4 / π ^ 2) ^ (2 * (p + 1)) with hA
  have hA0 : 0 < A := by positivity
  set L : ℝ := 8 * 16 ^ (p + 2) * 4 ^ p / (n : ℝ) ^ (p + 4) with hL
  set zl : ℝ := A * (1 / 8 * (1 / (8 * (n : ℝ))) ^ p) with hzl
  have hzl0 : 0 < zl := by positivity
  have hZ0 : 0 < Z := lt_of_lt_of_le hzl0 hZ
  have hL0 : 0 ≤ L := by positivity
  have step1 : Z⁻¹ * N ≤ zl⁻¹ * L :=
    calc Z⁻¹ * N ≤ Z⁻¹ * L := mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hZ0.le)
      _ ≤ zl⁻¹ * L := mul_le_mul_of_nonneg_right ((inv_le_inv₀ hZ0 hzl0).mpr hZ) hL0
  have step2 : zl⁻¹ * L = 8 ^ (p + 2) * 16 ^ (p + 2) * 4 ^ p / A * (1 / (n : ℝ) ^ 4) := by
    rw [hzl, hL, div_pow, one_pow, mul_pow, pow_add (n : ℝ) p 4]
    have h8 : (0 : ℝ) < 8 ^ p := by positivity
    have hnp : (0 : ℝ) < (n : ℝ) ^ p := by positivity
    field_simp
    ring
  have step3 : 1 / (n : ℝ) ^ 4 ≤ ((p : ℝ) + 1) ^ 4 * ((l : ℝ) + 1) ^ (-4 : ℤ) := by
    rw [zpow_neg, show ((4 : ℤ)) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
    have hl : 0 < ((l : ℝ) + 1) ^ 4 := by positivity
    have h1 : ((l : ℝ) + 1) ^ 4 ≤ (((p : ℝ) + 1) * n) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hnl 4
    rw [mul_pow] at h1
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = ((l : ℝ) + 1) ^ 4 * (((l : ℝ) + 1) ^ 4)⁻¹ := (mul_inv_cancel₀ hl.ne').symm
      _ ≤ ((p : ℝ) + 1) ^ 4 * (n : ℝ) ^ 4 * (((l : ℝ) + 1) ^ 4)⁻¹ := by gcongr
      _ = ((p : ℝ) + 1) ^ 4 * (((l : ℝ) + 1) ^ 4)⁻¹ * (n : ℝ) ^ 4 := by ring
  have hK : 0 ≤ 8 ^ (p + 2) * 16 ^ (p + 2) * 4 ^ p / A := by positivity
  calc Z⁻¹ * N ≤ zl⁻¹ * L := step1
    _ = 8 ^ (p + 2) * 16 ^ (p + 2) * 4 ^ p / A * (1 / (n : ℝ) ^ 4) := step2
    _ ≤ 8 ^ (p + 2) * 16 ^ (p + 2) * 4 ^ p / A *
          (((p : ℝ) + 1) ^ 4 * ((l : ℝ) + 1) ^ (-4 : ℤ)) :=
        mul_le_mul_of_nonneg_left step3 hK
    _ = kernelConst p * ((l : ℝ) + 1) ^ (-4 : ℤ) := by
        rw [kernelConst, hA]
        ring

/-! ## Lemma 10 -/

/-- Lemma 10 for `D = p + 1` and a fixed degree `l`, with the explicit constant `kernelConst p`. -/
theorem kernels_exist_aux (p : ℕ) (hp : 1 ≤ p) (l : ℕ) :
    ∃ (g : Polynomial ℝ) (β : ℝ) (h₀ h₄ : MvPolynomial (Fin (p + 1)) ℝ),
      g.natDegree ≤ l ∧
      (∀ u : EuclideanSpace ℝ (Fin (p + 1)), ‖u‖ = 1 → kernelMass (p + 1) g u = 1) ∧
      (∀ u : EuclideanSpace ℝ (Fin (p + 1)), ‖u‖ = 1 → kernelFourthMoment (p + 1) g u = β) ∧
      β ≤ kernelConst p * ((l : ℝ) + 1) ^ (-4 : ℤ) ∧
      h₀.totalDegree ≤ 2 * l - 2 ∧ (l = 0 → h₀ = 0) ∧ h₄.totalDegree ≤ 2 * l + 2 ∧
      (∀ u : EuclideanSpace ℝ (Fin (p + 1)),
        kernelMass (p + 1) g u - 1 = (‖u‖ ^ 2 - 1) * MvPolynomial.eval (fun i => u i) h₀) ∧
      (∀ u : EuclideanSpace ℝ (Fin (p + 1)),
        kernelFourthMoment (p + 1) g u - β =
          (‖u‖ ^ 2 - 1) * MvPolynomial.eval (fun i => u i) h₄) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1 :=
    finrank_euclideanSpace_fin
  set e : EuclideanSpace ℝ (Fin (p + 1)) := EuclideanSpace.single 0 1 with he_def
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨m, hm⟩ : ∃ m, m = l / (p + 1) := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n, n = m + 1 := ⟨_, rfl⟩
  have hn : 1 ≤ n := by omega
  set g₀ : ℝ[X] := fejer n ^ (p + 1) with hg₀
  set Z : ℝ := ∫ c : sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1,
    (g₀.eval (inner ℝ e (c : EuclideanSpace ℝ (Fin (p + 1))))) ^ 2
      ∂sphereUnif (EuclideanSpace ℝ (Fin (p + 1))) with hZ_def
  set N : ℝ := ∫ c : sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1,
    (g₀.eval (inner ℝ e (c : EuclideanSpace ℝ (Fin (p + 1))))) ^ 2 *
      ‖e - (c : EuclideanSpace ℝ (Fin (p + 1)))‖ ^ 4
      ∂sphereUnif (EuclideanSpace ℝ (Fin (p + 1))) with hN_def
  have hZ : (4 / π ^ 2) ^ (2 * (p + 1)) * (1 / 8 * (1 / (8 * (n : ℝ))) ^ p) ≤ Z :=
    fejer_mass_ge hfin e he (p + 1) hn
  have hN : N ≤ 8 * 16 ^ (p + 2) * 4 ^ p / (n : ℝ) ^ (p + 4) := fejer_fourth_le hfin hp e he hn
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  set g : ℝ[X] := C (√Z)⁻¹ * g₀ with hg
  have hsq : ((√Z)⁻¹) ^ 2 = Z⁻¹ := by rw [inv_pow, Real.sq_sqrt hZ0.le]
  have hmass_e : kernelMass (p + 1) g e = 1 := by
    simp only [kernelMass, hg, eval_mul, eval_C, mul_pow, hsq]
    rw [sphereProb_eq_sphereUnif, integral_const_mul, ← hZ_def]
    exact inv_mul_cancel₀ hZ0.ne'
  have hfourth_e : kernelFourthMoment (p + 1) g e = Z⁻¹ * N := by
    simp only [kernelFourthMoment, hg, eval_mul, eval_C, mul_pow, hsq, mul_assoc]
    rw [sphereProb_eq_sphereUnif, integral_const_mul, ← hN_def]
  obtain ⟨G, hGdeg, hG⟩ := exists_mass e he g
  obtain ⟨G₄, hG₄deg, hG₄⟩ := exists_fourth e he g
  have hmass : ∀ u, kernelMass (p + 1) g u = G.eval (‖u‖ ^ 2) := fun u => hG u
  have hfourth : ∀ u, kernelFourthMoment (p + 1) g u = G₄.eval (‖u‖ ^ 2) := fun u => hG₄ u
  have hG1 : G.eval 1 = 1 := by
    have h := hmass e
    rw [he, one_pow, hmass_e] at h
    exact h.symm
  obtain ⟨H₀, hH₀deg, hH₀zero, hH₀⟩ := exists_quotient G 1 hG1
  obtain ⟨H₄, hH₄deg, -, hH₄⟩ := exists_quotient G₄ (G₄.eval 1) rfl
  have hgdeg : g.natDegree ≤ l := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_pow_le.trans ?_
    have h1 := natDegree_fejer n
    have h2 : (p + 1) * m ≤ l := hm ▸ Nat.mul_div_le l (p + 1)
    calc (p + 1) * (fejer n).natDegree ≤ (p + 1) * m := Nat.mul_le_mul_left _ (by omega)
      _ ≤ l := h2
  refine ⟨g, G₄.eval 1, radialPoly (p + 1) H₀, radialPoly (p + 1) H₄, hgdeg, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro u hu
    rw [hmass, hu, one_pow, hG1]
  · intro u hu
    rw [hfourth, hu, one_pow]
  · have hβ : G₄.eval 1 = Z⁻¹ * N := by rw [← hfourth_e, hfourth, he, one_pow]
    rw [hβ]
    have hnl : (l : ℝ) + 1 ≤ ((p : ℝ) + 1) * n := by
      have h := Nat.lt_mul_div_succ l (Nat.succ_pos p)
      rw [← hm, ← hn_def] at h
      have h' : l + 1 ≤ (p + 1) * n := h
      exact_mod_cast h'
    exact beta_bound_arith hn hnl hZ hN
  · refine (totalDegree_radialPoly _ _).trans ?_
    have := hGdeg.trans hgdeg
    omega
  · intro hl
    have hG0 : G.natDegree = 0 := by
      have := hGdeg.trans hgdeg
      omega
    rw [hH₀zero hG0]
    simp [radialPoly]
  · refine (totalDegree_radialPoly _ _).trans ?_
    omega
  · intro u
    rw [hmass, hH₀, eval_radialPoly]
  · intro u
    rw [hfourth, hH₄, eval_radialPoly]

/-- Localisation kernels on the sphere (Lemma 10 of the paper). -/
theorem kernels_exist (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℝ, ∀ l : ℕ, ∃ (g : Polynomial ℝ) (β : ℝ) (h₀ h₄ : MvPolynomial (Fin D) ℝ),
      g.natDegree ≤ l ∧
      (∀ u : EuclideanSpace ℝ (Fin D), ‖u‖ = 1 → kernelMass D g u = 1) ∧
      (∀ u : EuclideanSpace ℝ (Fin D), ‖u‖ = 1 → kernelFourthMoment D g u = β) ∧
      β ≤ C * ((l : ℝ) + 1) ^ (-4 : ℤ) ∧
      h₀.totalDegree ≤ 2 * l - 2 ∧ (l = 0 → h₀ = 0) ∧ h₄.totalDegree ≤ 2 * l + 2 ∧
      (∀ u : EuclideanSpace ℝ (Fin D),
        kernelMass D g u - 1 = (‖u‖ ^ 2 - 1) * MvPolynomial.eval (fun i => u i) h₀) ∧
      (∀ u : EuclideanSpace ℝ (Fin D),
        kernelFourthMoment D g u - β = (‖u‖ ^ 2 - 1) * MvPolynomial.eval (fun i => u i) h₄) := by
  obtain ⟨p, rfl⟩ : ∃ p, D = p + 1 := ⟨D - 1, by omega⟩
  exact ⟨kernelConst p, fun l => kernels_exist_aux p (by omega) l⟩

end PPTBose
