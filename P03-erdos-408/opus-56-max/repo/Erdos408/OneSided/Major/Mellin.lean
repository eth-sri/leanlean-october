module

public import Erdos408.OneSided.Cauchy
public import Erdos408.OneSided.Major.Mellin.Kernel
public import Erdos408.OneSided.Major.Mellin.Plane

/-!
# Mellin separation of the major-arc kernel

The analytic inputs of `blueprint/one_sided_type_ii.md` §6.4.

* `exists_plateauTwist_separation`: for `|λ| ≤ Λ` and `X ≥ 2`, the kernel
  `ψ_λ(X(w - w'))`, `ψ_λ(y) = ψ(y) e(λy)`, separates as
  `∫∫ K(τ, σ) w^{iτ} w'^{iσ}` for `w, w' ∈ [1, 16]`, with
  `|K(τ, σ)| ≤ C₀ Λ⁴ X⁻¹ (1 + |τ|/X)^{-2} (1 + |τ + σ|)^{-2}`. This is 2-D Fourier inversion
  of `Φ(ζ, z) = ψ_λ(X e^z (e^{ζ/X} - 1)) ρ(z) χ(ζ)` with fixed cutoffs: `ρ = 1` on
  `[0, log 16]` and `χ = 1` on `[-5, 5]`. Where `ψ_λ ≠ 0` and `w, w' ∈ [1, 16]`,
  `|ζ| = X |log(w/w')| ≤ 5`. With `y = X e^z (e^{ζ/X} - 1)`, `∂_z y = y` and
  `∂_ζ y = e^z e^{ζ/X}`, so the mixed partials `∂_ζ^a ∂_z^b Φ` with `a, b ≤ 2` are
  `O(Λ⁴)` uniformly in `X ≥ 2`. Integration by parts gives
  `|Φ̂(v, s)| ≪ Λ⁴ (1 + |v|)^{-2} (1 + |s|)^{-2}`. Then substitute `ζ = X log(w/w')`,
  `z = log w'`, `τ = 2πXv`, `σ = 2πs - τ`.
* `exists_bumpTwist_mellin`: `η(y) e(-λy) = ∫ g(ξ) y^{iξ} dξ` for `y > 0`, with
  `∫ |g| ≤ C₀ (1 + |λ|)²`. This is `ft_inversion` applied to `z ↦ η(e^z) e(-λ e^z)`.
-/

@[expose] public section

namespace Erdos408.OneSided

open MeasureTheory Real ContDiff Mellin

/-- `ψ_λ(y) = ψ(y) e(λ y)`. -/
noncomputable def plateauTwist (lam y)  :=
  plateau y * Complex.exp (2 * π * Complex.I * (lam * y : ℝ))

/-! ### The twisted plateau -/

private theorem contDiff_plateauTwist (lam) : ContDiff ℝ ∞ (plateauTwist lam) :=
  (Complex.ofRealCLM.contDiff.comp contDiff_plateau).mul
    (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id))))

/-- The substitution `y = a x`: `∫ g(y) dy = a ∫ g(a x) dx` for `a > 0`. -/
private theorem integral_eq_mul_integral_comp_mul (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    ∫ y, g y = a * ∫ x, g (a * x) := by
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 ha), Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

/-- `((1 + a/(2π))²)⁻¹ ≤ (2π)² ((1 + a)²)⁻¹` for `a ≥ 0`. -/
private theorem inv_one_add_div_two_pi_sq_le {a } (ha : 0 ≤ a) :
    ((1 + a / (2 * π)) ^ 2)⁻¹ ≤ (2 * π) ^ 2 * ((1 + a) ^ 2)⁻¹ := by
  have hpi : 1 ≤ 2 * π := by linarith [two_le_pi]
  have h : 1 + a ≤ 2 * π * (1 + a / (2 * π)) := by
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one]
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (by positivity),
    ← mul_pow]
  gcongr

/-- The separation of `ψ_λ(X(w - w'))` into `w^{iτ} w'^{iσ}`, with order-2 decay. -/
theorem exists_plateauTwist_separation : ∃ C₀ : ℝ, ∀ Λ X lam : ℝ, 1 ≤ Λ → 2 ≤ X → |lam| ≤ Λ →
    ∃ Kf : ℝ × ℝ → ℂ, Integrable Kf ∧
      (∀ τ σ : ℝ, ‖Kf (τ, σ)‖ ≤
        C₀ * Λ ^ 4 / X * ((1 + |τ| / X) ^ 2)⁻¹ * ((1 + |τ + σ|) ^ 2)⁻¹) ∧
      ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
        plateauTwist lam (X * (w - w')) =
          ∫ q : ℝ × ℝ, Kf q * w ^ (q.1 * Complex.I) *
            w' ^ (q.2 * Complex.I) := by
  obtain ⟨C, hC0, hC⟩ := show ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ lam : ℝ, 1 ≤ Λ → |lam| ≤ Λ → ∀ i ≤ 4, ∀ y, ‖iteratedFDeriv ℝ i (plateauTwist lam) y‖ ≤ C * Λ ^ 4 by
      obtain ⟨P, hP⟩ := exists_norm_iteratedFDeriv_le
        (Complex.ofRealCLM.contDiff.comp contDiff_plateau) (show HasCompactSupport fun t => (plateau t : ℂ) by
            refine hasCompactSupport_of_lt_abs (R := 5) fun t ht => ?_
            rw [plateau_eq_zero ht.le, Complex.ofReal_zero]) 4
      have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0 (Nat.zero_le _) 0)
      refine ⟨16 * P * (4 * π) ^ 4, by positivity, fun Λ lam hΛ hlam i hi y => ?_⟩
      refine (norm_iteratedFDeriv_twist_le (Complex.ofRealCLM.contDiff.comp contDiff_plateau)
        (fun j hj => hP j (hj.trans hi)) lam y).trans ?_
      have h1 : 1 ≤ 2 * π * (1 + |lam|) := by nlinarith [two_le_pi, abs_nonneg lam]
      have h2 : 2 * π * (1 + |lam|) ≤ 4 * π * Λ := by nlinarith [pi_pos]
      calc _ ≤ 2 ^ 4 * P * (2 * π * (1 + |lam|)) ^ 4 := by
            gcongr
            norm_num
        _ ≤ 2 ^ 4 * P * (4 * π * Λ) ^ 4 := by gcongr
        _ = 16 * P * (4 * π) ^ 4 * Λ ^ 4 := by ring
  obtain ⟨B, hB0, hB⟩ := show ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : ℝ → ℂ) (X K : ℝ), ContDiff ℝ ∞ φ → 2 ≤ X → (∀ i ≤ 4, ∀ y, ‖iteratedFDeriv ℝ i φ y‖ ≤ K) → ∀ n ≤ 4, ∀ p, ‖iteratedFDeriv ℝ n (gapKernel φ X) p‖ ≤ B * K by
      set c : ℝ × ℝ → ℂ := fun p => (plateau (p.1 / 4) * plateau (p.2 / 4) : ℝ) with hc
      have hcd : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp
        ((contDiff_plateau.comp (contDiff_fst.div_const 4)).mul
          (contDiff_plateau.comp (contDiff_snd.div_const 4)))
      obtain ⟨Q, hQ⟩ := exists_norm_iteratedFDeriv_le hcd (by
          refine HasCompactSupport.intro (isCompact_closedBall 0 20) fun p hp => ?_
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hp
          have h := gapKernel_eq_zero (fun _ => 1) 0 hp
          simp only [gapKernel, one_mul] at h
          exact h) 4
      have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0 (Nat.zero_le _) 0)
      set A : ℝ := 16 * Real.exp 20 * (20 * Real.exp 10) with hA
      have hA1 : 1 ≤ A := by
        nlinarith [add_one_le_exp 20, add_one_le_exp 10]
      refine ⟨16 * (24 * A ^ 4) * Q, by positivity, fun φ X K hφ hX hK n hn p => ?_⟩
      have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le _) 0)
      rcases le_or_gt ‖p‖ 20 with hp | hp
      · -- Faà di Bruno for `φ ∘ y`
        rw [show gapKernel φ X = fun p => (φ ∘ logGap X) p * c p from rfl]
        refine (norm_iteratedFDeriv_mul_le (hφ.comp (contDiff_logGap X))
          hcd p (by exact_mod_cast le_top)).trans ?_
        refine (Finset.sum_le_sum (show ∀ j ∈ Finset.range (n + 1), n.choose j * ‖iteratedFDeriv ℝ j (φ ∘ logGap X) p‖ * ‖iteratedFDeriv ℝ (n - j) c p‖ ≤ n.choose j * (24 * A ^ 4 * K * Q) by
            intro j hj
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul ((show ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (φ ∘ logGap X) p‖ ≤ 24 * A ^ 4 * K by
                intro j hj
                refine (norm_iteratedFDeriv_comp_le hφ (contDiff_logGap X)
                  (by exact_mod_cast le_top) p (fun i hi => hK i (hi.trans hj) _)
                  fun i hi1 hi => (show ‖iteratedFDeriv ℝ i (logGap X) p‖ ≤ 16 * Real.exp 20 * (20 * Real.exp 10) by
                      have hg : ContDiff ℝ ∞ fun ζ => X * (Real.exp (ζ / X) - 1) :=
                        by fun_prop
                      have hy : logGap X = fun p => (Real.exp ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) p *
                          ((fun ζ => X * (Real.exp (ζ / X) - 1)) ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) p := rfl
                      rw [hy]
                      refine (norm_iteratedFDeriv_mul_le (contDiff_exp.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff)
                        (hg.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff) p (by exact_mod_cast le_top)).trans ?_
                      refine (Finset.sum_le_sum (show ∀ j ∈ Finset.range (i + 1), i.choose j * ‖iteratedFDeriv ℝ j (Real.exp ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) p‖ * ‖iteratedFDeriv ℝ (i - j) ((fun ζ => X * (Real.exp (ζ / X) - 1)) ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) p‖ ≤ i.choose j * (Real.exp 20 * (20 * Real.exp 10)) by
                          intro j _
                          rw [mul_assoc]
                          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (exp_pos _).le)
                            (Nat.cast_nonneg _)
                          · refine (norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
                              contDiff_exp j p).trans ?_
                            rw [iteratedDeriv_eq_iterate, iter_deriv_exp, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
                            exact exp_le_exp.2 ((le_abs_self _).trans ((le_max_right _ _).trans hp))
                          · exact (norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hg _ p).trans
                              (norm_iteratedDeriv_gap_le hX _ ((le_max_left _ _).trans hp)))).trans ?_
                      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
                      have h16 : (2 : ℝ) ^ i ≤ 16 := by
                        calc (2 : ℝ) ^ i ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) (hi.trans hj)
                          _ = 16 := by norm_num
                      push_cast
                      rw [mul_assoc 16]
                      gcongr).trans
                    (le_self_pow₀ hA1 (by omega))).trans ?_
                have hf : (j.factorial : ℝ) ≤ 24 := by
                  have : j.factorial ≤ (4 : ℕ).factorial := Nat.factorial_le hj
                  exact_mod_cast this
                have hAj : A ^ j ≤ A ^ 4 := pow_le_pow_right₀ hA1 hj
                calc (j.factorial : ℝ) * K * A ^ j ≤ 24 * K * A ^ 4 := by gcongr
                  _ = 24 * A ^ 4 * K := by ring) j ((show j ≤ n by grind).trans hn))
              (hQ _ ((Nat.sub_le n j).trans hn) p) (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _))).trans ?_
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        calc _ ≤ _ :=
              mul_le_mul_of_nonneg_right (by
                  calc (2 : ℝ) ^ n ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hn
                    _ = 16 := by norm_num) (by positivity)
          _ = _ := by ring
      · -- outside the ball `Φ` vanishes near `p`
        have h : gapKernel φ X =ᶠ[nhds p] fun _ => 0 :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hp)
            fun q hq => gapKernel_eq_zero φ X hq
        rw [(h.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
        positivity
  refine ⟨64 * 20 ^ 2 * (B * C) * (2 * π) ^ 2, fun Λ X lam hΛ hX hlam => ?_⟩
  have hX0 : 0 < X := by linarith
  have hpi : (0 : ℝ) < 2 * π := by positivity
  -- the cut-off kernel `Φ` and its transform
  set Φ := gapKernel (plateauTwist lam) X with hΦ
  have hΦc : ContDiff ℝ ∞ Φ := ((contDiff_plateauTwist lam).comp (contDiff_logGap X)).mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_plateau.comp (contDiff_fst.div_const 4)).mul
        (contDiff_plateau.comp (contDiff_snd.div_const 4))))
  have hΦs : ∀ p : ℝ × ℝ, 20 < ‖p‖ → Φ p = 0 := fun p hp => gapKernel_eq_zero _ X hp
  have hΦM : ∀ n ≤ 4, ∀ p, ‖iteratedFDeriv ℝ n Φ p‖ ≤ B * C * Λ ^ 4 := fun n hn p => by
    rw [mul_assoc]
    grind [contDiff_plateauTwist]
  set M : ℝ := 64 * 20 ^ 2 * (B * C * Λ ^ 4) with hM
  have hdec : ∀ v s, ‖ft2 Φ v s‖ ≤ M * ((1 + |v|) ^ 2)⁻¹ * ((1 + |s|) ^ 2)⁻¹ := fun v s => by
    have h := norm_ft2_mul_le hΦc (by norm_num) hΦs hΦM v s
    rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h
  -- `K(τ, σ) = ft2 Φ (τ/(2πX), (τ + σ)/(2π)) / ((2π)² X)`
  set c : ℝ := (2 * π) ^ 2 * X with hc
  have hc0 : 0 < c := by positivity
  set Kf : ℝ × ℝ → ℂ := fun q =>
    ft2 Φ (q.1 / (2 * π * X)) ((q.1 + q.2) / (2 * π)) / (c : ℂ) with hKf
  set D : ℝ × ℝ → ℝ := fun q => 64 * 20 ^ 2 * (B * C) * (2 * π) ^ 2 * Λ ^ 4 / X *
    ((1 + |q.1| / X) ^ 2)⁻¹ * ((1 + |q.1 + q.2|) ^ 2)⁻¹ with hD
  have hbound : ∀ τ σ : ℝ, ‖Kf (τ, σ)‖ ≤ D (τ, σ) := by
    intro τ σ
    have h1 : |τ / (2 * π * X)| = |τ| / X / (2 * π) := by
      rw [abs_div, abs_of_pos (mul_pos hpi hX0)]
      ring
    have h2 : |(τ + σ) / (2 * π)| = |τ + σ| / (2 * π) := by
      grind
    have hb1 := inv_one_add_div_two_pi_sq_le (by positivity : 0 ≤ |τ| / X)
    have hb2 := inv_one_add_div_two_pi_sq_le (abs_nonneg (τ + σ))
    have hM0 : 0 ≤ M := by positivity
    simp only [hKf, hD, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
    have h : ‖ft2 Φ (τ / (2 * π * X)) ((τ + σ) / (2 * π))‖ ≤
        M * ((2 * π) ^ 2 * ((1 + |τ| / X) ^ 2)⁻¹) * ((2 * π) ^ 2 * ((1 + |τ + σ|) ^ 2)⁻¹) := by
      refine (hdec _ _).trans ?_
      rw [h1, h2]
      gcongr
    refine (div_le_div_of_nonneg_right h hc0.le).trans (le_of_eq ?_)
    rw [hM, hc]
    field_simp
  -- continuity and integrability of `K`
  have hKc : Continuous Kf :=
    ((continuous_ft2 hΦc.continuous hΦs).comp ((continuous_fst.div_const _).prodMk
      ((continuous_fst.add continuous_snd).div_const _))).div_const _
  have hDi : Integrable D (volume.prod volume) := by
    have hf : Integrable fun τ : ℝ => 64 * 20 ^ 2 * (B * C) * (2 * π) ^ 2 * Λ ^ 4 / X *
        ((1 + |τ| / X) ^ 2)⁻¹ := by
      refine Integrable.const_mul ?_ _
      refine (integrable_inv_one_add_sq.comp_div hX0.ne').mono' ?_
        (Filter.Eventually.of_forall fun τ => ?_)
      · fun_prop
      · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        refine inv_anti₀ (by positivity) ?_
        rw [div_pow, ← sq_abs τ]
        nlinarith [div_nonneg (abs_nonneg τ) hX0.le, show (|τ| / X) ^ 2 = |τ| ^ 2 / X ^ 2 from div_pow _ _ _]
    have hP := hf.mul_prod (show Integrable fun u : ℝ => ((1 + |u|) ^ 2)⁻¹ by
        refine integrable_inv_one_add_sq.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
        · fun_prop
        · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
          exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg u, sq_abs u]))
    have hPc : Continuous fun q : ℝ × ℝ => 64 * 20 ^ 2 * (B * C) * (2 * π) ^ 2 * Λ ^ 4 / X *
        ((1 + |q.1| / X) ^ 2)⁻¹ * ((1 + |q.2|) ^ 2)⁻¹ :=
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) fun q => by positivity)).mul
        (Continuous.inv₀ (by fun_prop) fun q => by positivity))
    exact ((measurePreserving_prod_add volume volume).integrable_comp
      hPc.aestronglyMeasurable).2 hP
  have hKi : Integrable Kf :=
    hDi.mono' hKc.aestronglyMeasurable (Filter.Eventually.of_forall fun q => hbound q.1 q.2)
  refine ⟨Kf, hKi, hbound, fun w w' hw hw16 hw' hw'16 => ?_⟩
  -- the kernel is `Φ` at `ζ = X log(w/w')`, `z = log w'`; invert there
  have hψ : ∀ y, 5 ≤ |y| → plateauTwist lam y = 0 := fun y hy => by
    simp [plateauTwist, plateau_eq_zero hy]
  rw [← show gapKernel (Erdos408.OneSided.plateauTwist lam) X (X * (Real.log w - Real.log w'), Real.log w') = (Erdos408.OneSided.plateauTwist lam) (X * (w - w')) by
      rw [gapKernel, show logGap X (X * (Real.log w - Real.log w'), Real.log w') = X * (w - w') by
          simp only [logGap]
          rw [mul_div_cancel_left₀ _ hX0.ne', exp_sub, exp_log (by positivity),
            exp_log (by positivity)]
          field_simp, show plateau (Real.log w' / 4) = 1 by
          refine plateau_eq_one ?_
          have h0 : 0 ≤ Real.log w' := log_nonneg hw'
          have h1 : Real.log w' ≤ w' - 1 := log_le_sub_one_of_pos (by positivity)
          grind, mul_one]
      by_cases h : (Erdos408.OneSided.plateauTwist lam) (X * (w - w')) = 0
      · grind
      · -- `|ζ| ≤ X |w - w'| < 5`
        have h5 : |X * (w - w')| < 5 := by
          grind
        rw [show plateau (X * (Real.log w - Real.log w') / 4) = 1 by
            refine plateau_eq_one ?_
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_of_pos hX0]
            rw [abs_mul, abs_of_pos hX0] at h5
            have := mul_le_mul_of_nonneg_left (show |Real.log w - Real.log w'| ≤ |w - w'| by
                have h : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → Real.log a - Real.log b ≤ |a - b| := fun a b ha hb => by
                  rw [← log_div (by positivity) (by positivity)]
                  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
                  rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
                  rcases le_total 0 (a - b) with hab | hab
                  · rw [abs_of_nonneg hab]
                    nlinarith
                  · nlinarith [abs_nonneg (a - b)]
                grind) hX0.le
            linarith, Complex.ofReal_one, mul_one], ← hΦ, ← ft2_inversion hΦc (by norm_num) hΦs hΦM]
  set a := log w
  set b := log w'
  -- write `w^{iτ} w'^{iσ} = e^{i(τ a + σ b)}`
  set E : ℝ × ℝ → ℂ := fun q => Complex.exp (((q.1 * a + q.2 * b : ℝ) : ℂ) * Complex.I)
    with hE
  have hwE : ∀ q : ℝ × ℝ, Kf q * (w : ℂ) ^ ((q.1 : ℂ) * Complex.I) *
      (w' : ℂ) ^ ((q.2 : ℂ) * Complex.I) = Kf q * E q := fun q => by
    have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (by linarith : w ≠ 0)
    have hw0' : (w' : ℂ) ≠ 0 := by exact_mod_cast (by linarith : w' ≠ 0)
    rw [Complex.cpow_def_of_ne_zero hw0, Complex.cpow_def_of_ne_zero hw0',
      ← Complex.ofReal_log (by linarith), ← Complex.ofReal_log (by linarith), mul_assoc,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [hwE]
  have hEc : Continuous E := by fun_prop
  have hKE : Integrable (fun q => Kf q * E q) (volume.prod volume) := by
    refine hKi.norm.mono' (hKc.mul hEc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [norm_mul, hE]
    simp only [Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  rw [Measure.volume_eq_prod, integral_prod _ hKE]
  -- substitute `σ = 2πs - τ`, then `τ = 2πXv`
  have hinner : ∀ τ : ℝ, ∫ σ, Kf (τ, σ) * E (τ, σ) =
      (2 * π : ℝ) * ∫ s, Kf (τ, 2 * π * s - τ) * E (τ, 2 * π * s - τ) := fun τ => by
    rw [← integral_sub_right_eq_self (fun σ => Kf (τ, σ) * E (τ, σ)) τ,
      integral_eq_mul_integral_comp_mul _ hpi]
  simp only [hinner]
  conv_rhs => rw [integral_eq_mul_integral_comp_mul _ (mul_pos hpi hX0)]
  rw [← integral_const_mul]
  congr 1 with v
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1 with s
  have h1 : 2 * π * X * v / (2 * π * X) = v := by field_simp
  have h2 : (2 * π * X * v + (2 * π * s - 2 * π * X * v)) / (2 * π) = s := by field_simp; ring
  have he : Complex.exp (((2 * π * X * v * a + (2 * π * s - 2 * π * X * v) * b : ℝ) : ℂ) *
      Complex.I) = Complex.exp (2 * π * Complex.I * ((X * (a - b) : ℝ) : ℂ) * (v : ℂ)) *
        Complex.exp (2 * π * Complex.I * (b : ℂ) * (s : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hKf, hE, h1, h2, he]
  have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  rw [hc]
  push_cast
  field_simp

/-- The Mellin form of `η(y) e(-λ y)`. -/
theorem exists_bumpTwist_mellin : ∃ C₀ : ℝ, ∀ lam : ℝ, ∃ g : ℝ → ℂ, Integrable g ∧
    ∫ ξ, ‖g ξ‖ ≤ C₀ * (1 + |lam|) ^ 2 ∧
    ∀ y : ℝ, 0 < y →
      dyadicBump y * Complex.exp (-(2 * π * Complex.I * (lam * y : ℝ))) =
        ∫ ξ, g ξ * y ^ (ξ * Complex.I) := by
  -- the derivatives of `η` are bounded
  have hηd : ContDiff ℝ ∞ dyadicBump :=
    (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).sub
      (smoothTransition.contDiff.comp ((contDiff_id.div_const 2).sub contDiff_const))
  obtain ⟨P, hP⟩ := exists_norm_iteratedFDeriv_le (Complex.ofRealCLM.contDiff.comp hηd) (show HasCompactSupport fun u => (dyadicBump u : ℂ) by
      refine hasCompactSupport_of_lt_abs (R := 4) fun u hu => ?_
      by_contra h
      have h' := lt_of_dyadicBump_ne_zero fun h0 => h (by rw [h0, Complex.ofReal_zero])
      grind) 2
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0 (Nat.zero_le _) 0)
  refine ⟨16 * (1 + 2 * (4 * P * (2 * π) ^ 2) * exp 4 ^ 2), fun lam => ?_⟩
  -- `φ(u) = η(u) e(-λu)` has `‖D^i φ‖ ≤ K = 4 P (2π)² (1 + |λ|)²` for `i ≤ 2`
  set K : ℝ := 4 * P * (2 * π) ^ 2 * (1 + |lam|) ^ 2 with hK
  set φ : ℝ → ℂ := fun u => dyadicBump u *
    Complex.exp (2 * π * Complex.I * (-lam * u : ℝ)) with hφ
  have hφd : ContDiff ℝ ∞ φ :=
    (Complex.ofRealCLM.contDiff.comp hηd).mul (Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))))
  have hφM : ∀ i ≤ 2, ∀ u, ‖iteratedFDeriv ℝ i φ u‖ ≤ K := by
    intro i hi u
    refine (norm_iteratedFDeriv_twist_le (Complex.ofRealCLM.contDiff.comp hηd)
      (fun j hj => hP j (hj.trans hi)) (-lam) u).trans ?_
    have h1 : 1 ≤ 2 * π * (1 + |lam|) := by nlinarith [two_le_pi, abs_nonneg lam]
    rw [abs_neg]
    calc _ ≤ 2 ^ 2 * P * (2 * π * (1 + |lam|)) ^ 2 := by
          gcongr
          norm_num
      _ = K := by ring
  set F : ℝ → ℂ := φ ∘ exp with hF
  have hFd : ContDiff ℝ ∞ F := hφd.comp contDiff_exp
  have hFs : ∀ z, 4 < |z| → F z = 0 := by
    intro z hz
    simp [hF, hφ, show dyadicBump (exp z) = 0 by
        by_contra h
        have h' := lt_of_dyadicBump_ne_zero h
        rcases lt_abs.1 hz with hz | hz
        · linarith [add_one_le_exp z]
        · have : exp z < 1 := Real.exp_lt_one_iff.2 (by linarith)
          grind]
  have hF2 : ∀ z, ‖iteratedDeriv 2 F z‖ ≤ 2 * K * exp 4 ^ 2 := by
    intro z
    rcases lt_or_ge 4 |z| with hz | hz
    · rw [iteratedDeriv_eq_zero_of_lt_abs hFs 2 z hz, norm_zero]
      positivity
    · rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have h := norm_iteratedFDeriv_comp_le hφd contDiff_exp (by simp) z
        (fun i hi => hφM i hi _) (by
            intro i hi1 _
            rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_exp,
              Real.norm_eq_abs, abs_of_pos (exp_pos _)]
            exact (exp_le_exp.2 ((le_abs_self z).trans hz)).trans
              (le_self_pow₀ (one_le_exp (by norm_num)) (by omega)))
      rwa [Nat.factorial_two, Nat.cast_ofNat] at h
  obtain ⟨hint, hI⟩ := integral_norm_ft_le (hFd.of_le (by simp)) (by norm_num) hFs (by
      intro z
      simp only [hF, hφ, Function.comp_apply, norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_eq_abs]
      rw [abs_of_nonneg (dyadicBump_nonneg _)]
      simpa using dyadicBump_le_one (exp z)) hF2
  -- rescale: `g(ξ) = ft F (ξ/(2π)) / (2π)`
  have hpi : 0 < 2 * π := by positivity
  refine ⟨fun ξ => ft F (ξ / (2 * π)) / (2 * π : ℝ), (hint.comp_div hpi.ne').div_const _,
    ?_, fun y hy => ?_⟩
  · rw [show ∫ ξ, ‖ft F (ξ / (2 * π)) / ((2 * π : ℝ) : ℂ)‖ = ∫ ξ, ‖ft F ξ‖ by
        simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
        rw [integral_div, Measure.integral_comp_div (fun ξ => ‖ft F ξ‖), smul_eq_mul, abs_of_pos hpi,
          mul_div_cancel_left₀ _ hpi.ne']]
    refine hI.trans ?_
    have h1 : 1 ≤ (1 + |lam|) ^ 2 := by nlinarith [abs_nonneg lam]
    linarith
  · -- `η(y) e(-λy) = F(log y)`, then invert and substitute `ξ = 2π t`
    rw [show (dyadicBump y : ℂ) * Complex.exp (-(2 * π * Complex.I * ((lam * y : ℝ) : ℂ))) = F (log y) by
        simp only [hF, hφ, Function.comp_apply, exp_log hy]
        simp, ← ft_inversion (hFd.of_le (by simp)) hFs (log y)]
    conv_rhs => rw [integral_eq_mul_integral_comp_mul _ hpi]
    rw [← integral_const_mul]
    congr 1 with t
    dsimp only
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), ← Complex.ofReal_log hy.le,
      mul_div_cancel_left₀ _ hpi.ne']
    field_simp
    push_cast
    ring_nf
