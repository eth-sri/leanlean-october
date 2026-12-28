module

public import Erdos408.OneSided.Major.Sparse

/-!
# The isolated energy

`blueprint/one_sided_type_ii.md` §6.3 step 7, PD `maj:isolated-energy`. Let
`P_s(t) = P⁻¹ ∑_{p ∈ PS} χ(p) p^{i(t + ξ)}` be the polynomial of one dyad `[P, 2P)` of
primes, and let `M` be continuous with `|M| ≤ ε` on `[-T, T]`, `T ≤ 2 X L^B`. Then
`∫_{-T}^T |P_s M N_β|² ≤ L^{-2A_s} ∫_{-T}^T |M N_β|² + 4 ε² C₀ L^{2C + 1}`:

* where `|P_s(t)| ≤ L^{-A_s}`, bound `|P_s|² ≤ L^{-2A_s}`;
* elsewhere `t` lies in a unit interval `[m, m + 1]` of the sparse family `𝓘`, and there
  `|P_s M N_β|² ≤ 4 ε² sup_{[m, m + 1]} |N_β|²`. By (G) these suprema sum to at most
  `C₀ L^{2C + 1}` (`sum_norm_sq_le_of_sparse`).

The function `M` is generic. In `Major/Energy.lean` it is `M_α`, with `ε = c₄ L^{-A}` from P4,
and the mean square of `M_α N_β` comes from `maj:product-mean`.
-/

public section

namespace Erdos408.OneSided

open Filter Finset Real MeasureTheory

variable {K : ℕ}

/-! ### Continuity and size of the polynomials -/

/-- `t ↦ n^{it}` is continuous for `n ≠ 0`. -/
theorem continuous_natCast_cpow_mul_I {n : ℕ} (hn : n ≠ 0) :
    Continuous fun t : ℝ => (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
  simp_rw [natCast_cpow_mul_I hn]
  fun_prop

/-- `N_β` is continuous. -/
theorem continuous_unmarkedPoly {d : Data K} (hHn : 0 < d.Hn) {k : ℕ}
    (ψ : DirichletCharacter ℂ k) : Continuous (unmarkedPoly d ψ) := by
  unfold unmarkedPoly
  refine continuous_const.mul (continuous_finsetSum _ fun n hn => ?_)
  exact continuous_const.mul (continuous_natCast_cpow_mul_I (lt_of_lt_of_le (Nat.ceil_pos.2 hHn) (mem_Icc.1 hn).1).ne')

/-- `(ξ, t) ↦ P_s(t)` with shift `ξ` is continuous. -/
theorem continuous_primePoly {P : ℝ} {PS : Finset ℕ} (hPS : ∀ p ∈ PS, p ≠ 0) {k : ℕ}
    (χ : DirichletCharacter ℂ k) :
    Continuous fun z : ℝ × ℝ => primePoly P PS χ z.1 z.2 := by
  unfold primePoly
  refine continuous_const.mul (continuous_finsetSum _ fun p hp => ?_)
  exact continuous_const.mul
    ((continuous_natCast_cpow_mul_I (hPS p hp)).comp (continuous_snd.add continuous_fst))

/-- `|P_s(t)| ≤ 2` for a set of primes in `[P, 2P)` with `P ≥ 1`: there are at most `P + 1`
integers in `[P, 2P)`. -/
theorem norm_primePoly_le_two {P : ℝ} (hP : 1 ≤ P) {PS : Finset ℕ}
    (hPS : ∀ p ∈ PS, p.Prime ∧ P ≤ p ∧ (p : ℝ) < 2 * P) {k : ℕ} (χ : DirichletCharacter ℂ k)
    (ξ t) : ‖primePoly P PS χ ξ t‖ ≤ 2 := by
  have hP0 : 0 < P := by linarith
  -- `|PS| ≤ P + 1`
  have hcard : #PS ≤ P + 1 := by
    have h := card_le_card (fun p hp => by
          obtain ⟨-, h₁, h₂⟩ := hPS p hp
          exact mem_Ico.2 ⟨Nat.ceil_le.2 h₁, Nat.lt_ceil.2 h₂⟩)
    rw [Nat.card_Ico] at h
    have h₁ : ⌈2 * P⌉₊ < 2 * P + 1 := Nat.ceil_lt_add_one (by linarith)
    have h₂ : P ≤ ⌈P⌉₊ := Nat.le_ceil P
    have h₃ : ((⌈2 * P⌉₊ - ⌈P⌉₊ : ℕ) : ℝ) = ⌈2 * P⌉₊ - ⌈P⌉₊ :=
      Nat.cast_sub (Nat.ceil_mono (by linarith))
    have h₄ : #PS ≤ ((⌈2 * P⌉₊ - ⌈P⌉₊ : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  unfold primePoly
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP0.le]
  calc _
      ≤ P⁻¹ * ∑ p ∈ PS, 1 := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos (hPS p hp).1.pos]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, mul_one]
        exact DirichletCharacter.norm_le_one χ _
    _ ≤ P⁻¹ * (P + 1) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        gcongr
    _ ≤ 2 := by
        rw [mul_add, inv_mul_cancel₀ hP0.ne']
        linarith [inv_le_one_of_one_le₀ hP]

/-- `∫_{-T}^T 1_{[m, m + 1]} c ≤ c` for `c ≥ 0`. -/
theorem integral_indicator_Icc_le {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (m) :
    ∫ τ in (-T)..T, Set.indicator (Set.Icc m (m + 1)) (fun _ => c) τ ≤ c := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_indicator_const _ measurableSet_Icc,
    measureReal_restrict_apply measurableSet_Icc, smul_eq_mul]
  have h : volume.real (Set.Icc m (m + 1) ∩ Set.Ioc (-T) T) ≤ 1 := by
    calc _ ≤ _ :=
          measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne
      _ = 1 := by simp
  nlinarith
