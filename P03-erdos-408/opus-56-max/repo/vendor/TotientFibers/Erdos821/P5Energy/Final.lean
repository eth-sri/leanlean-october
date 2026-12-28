module

public import Erdos821.P5Energy.ErrorStep
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Assembly of the local additive-to-Mellin energy bound `Erdos821.P5Core.LocalMellinEnergyTask`. -/

public section

open MeasureTheory

namespace Erdos821.P5Energy

theorem norm_sq_le_two (x y : ℂ) : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
  have h : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    calc _ = _ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have h0 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖y‖ - ‖x - y‖)]

theorem logCutoff_hasCompactSupport : HasCompactSupport logCutoff :=
  logCutoffBump.hasCompactSupport

end Erdos821.P5Energy

namespace Erdos821.P5Core

/-- The frozen §4 local Fourier-to-Mellin energy task. -/
theorem LocalMellinEnergyTask_proof : LocalMellinEnergyTask :=
  by
      intro j hj
      obtain ⟨C, hC, hW⟩ := Erdos821.P5Energy.weighted_energy_bound j hj
      obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport Erdos821.P5Energy.localKernel_hasCompactSupport Erdos821.P5Energy.localKernel_contDiff
          (by simp)
      refine ⟨2 * C / Real.pi ^ 2 + 48 * (L : ℝ) ^ 2 + 1, by positivity, ?_⟩
      intro Y H s a hY10 hH1 hHY hs
      have hY : 0 < Y := by linarith
      have hH : 0 < H := by linarith
      have hns : ∀ n ∈ s, 0 < (n : ℝ) := by grind
      have hab : Y / 2 ≤ 5 * Y / 2 := by linarith
      set X := ∫ t : ℝ, (1 + |H / Y * t|) ^ (-(j : ℤ)) * ‖Erdos821.Blueprint.Analytic.dp s a t‖ ^ 2 with hX
      have hA := Erdos821.P5Energy.localConvolution_energy_bound s a H hH
      have hsupp : ∫ v : ℝ, ‖Erdos821.P5Energy.localConvolution s a H v‖ ^ 2 =
          ∫ v in (Y / 2).. 5 * Y / 2, ‖Erdos821.P5Energy.localConvolution s a H v‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
          setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro v hv
        rw [show Erdos821.P5Energy.localConvolution s a H v = 0 by
            unfold Erdos821.P5Energy.localConvolution
            apply Finset.sum_eq_zero
            intro n hn
            obtain ⟨hn1, hn2⟩ := hs n hn
            unfold Erdos821.P5Energy.localConvolutionTerm
            rw [Erdos821.P5Energy.localKernel_eq_zero_of_far, Complex.ofReal_zero, mul_zero]
            rw [abs_div, abs_of_pos hH, le_div_iff₀ hH]
            grind]
        simp
      have hsubset : Set.uIcc (Y / 2) (5 * Y / 2) ⊆ Set.Ioi 0 := by
        rw [Set.uIcc_of_le hab]; grind
      have c1 : ContinuousOn (fun v => ‖Erdos821.P5Energy.localConvolution s a H v‖ ^ 2) (Set.uIcc (Y / 2) (5 * Y / 2)) :=
        ((Erdos821.P5Energy.localConvolution_contDiff s a H).continuous.norm.pow 2).continuousOn
      have c2 : ContinuousOn (fun v => ‖Erdos821.P5Energy.localLogConvolution s a H v‖ ^ 2)
          (Set.uIcc (Y / 2) (5 * Y / 2)) :=
        ((Erdos821.P5Energy.localLogConvolution_continuousOn s a H).mono hsubset).norm.pow 2
      have c3 : ContinuousOn
          (fun v => ‖Erdos821.P5Energy.localConvolution s a H v - Erdos821.P5Energy.localLogConvolution s a H v‖ ^ 2)
          (Set.uIcc (Y / 2) (5 * Y / 2)) :=
        (((Erdos821.P5Energy.localConvolution_contDiff s a H).continuous.continuousOn.sub
          ((Erdos821.P5Energy.localLogConvolution_continuousOn s a H).mono hsubset)).norm).pow 2
      have hsplit : ∫ v in (Y / 2).. 5 * Y / 2, ‖Erdos821.P5Energy.localConvolution s a H v‖ ^ 2 ≤
          2 * (∫ v in (Y / 2).. 5 * Y / 2, ‖Erdos821.P5Energy.localLogConvolution s a H v‖ ^ 2) +
          2 * ∫ v in (Y / 2).. 5 * Y / 2,
            ‖Erdos821.P5Energy.localConvolution s a H v - Erdos821.P5Energy.localLogConvolution s a H v‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (c2.intervalIntegrable.const_mul 2)
            (c3.intervalIntegrable.const_mul 2)]
        exact intervalIntegral.integral_mono_on hab c1.intervalIntegrable
          ((c2.intervalIntegrable.const_mul 2).add (c3.intervalIntegrable.const_mul 2))
          (fun v _ => Erdos821.P5Energy.norm_sq_le_two _ _)
      have hlog := show ∫ v in (Y / 2).. 5 * Y / 2, ‖Erdos821.P5Energy.localLogConvolution s a H v‖ ^ 2 ≤ H ^ 2 / (4 * Real.pi ^ 2 * Y) * ∫ u : ℝ, Erdos821.P5Energy.logCutoff u * Real.exp (-u) * ‖∫ t : ℝ, Erdos821.P5Energy.ampE (H / Y) t u * (Erdos821.P5Energy.phase (-(t * Real.log Y)) * Erdos821.Blueprint.Analytic.dp s a t)‖ ^ 2 by
          set g : ℝ → ℝ := fun v => ‖Erdos821.P5Energy.localLogConvolution s a H v‖ ^ 2 with hg
          set f : ℝ → ℝ := fun u => Y * Real.exp u with hf
          have hcov := intervalIntegral.integral_comp_mul_deriv' (a := Real.log (1 / 2))
            (b := Real.log (5 / 2)) (f := f) (f' := f) (g := g)
            (fun x _ => by simpa [hf] using (Real.hasDerivAt_exp x).const_mul Y)
            (show Continuous f by fun_prop).continuousOn
            (by
              apply ContinuousOn.pow
              apply ContinuousOn.norm
              apply (Erdos821.P5Energy.localLogConvolution_continuousOn s a H).mono
              rintro _ ⟨x, -, rfl⟩
              exact mul_pos hY (Real.exp_pos x))
          rw [show f _ = Y / 2 by
              simp only [hf]
              rw [Real.exp_log (by norm_num)]
              ring, show f _ = 5 * Y / 2 by
              simp only [hf]
              rw [Real.exp_log (by norm_num)]
              ring] at hcov
          rw [← hcov]
          set Φ : ℝ → ℝ := fun u => Erdos821.P5Energy.logCutoff u * (g _ * f u) with hΦ
          have hΦcont : Continuous Φ := by
            exact Erdos821.P5Energy.logCutoff_contDiff.continuous.mul ((show Continuous (fun u => g (f u)) by
                apply Continuous.pow
                apply Continuous.norm
                apply (Erdos821.P5Energy.localLogConvolution_continuousOn s a H).comp_continuous (by fun_prop)
                intro x
                exact mul_pos hY (Real.exp_pos x)).mul (by fun_prop))
          rw [show ∫ x in Real.log (1 / 2)..Real.log (5 / 2), (g ∘ f) x * f x = ∫ x in Real.log (1 / 2)..Real.log (5 / 2), Φ x by
              apply intervalIntegral.integral_congr
              intro u hu
              simp only [Function.comp, hΦ, show Erdos821.P5Energy.logCutoff u = 1 by
                  apply Erdos821.P5Energy.logCutoffBump.one_of_mem_closedBall
                  simpa [Erdos821.P5Energy.logCutoff, Erdos821.P5Energy.logCutoffBump, Metric.mem_closedBall, Real.dist_eq] using by
                      have hlo : -1 ≤ Real.log (1 / 2) := by
                        rw [one_div, Real.log_inv]
                        have := Real.log_two_lt_d9
                        linarith
                      have hhi : Real.log (5 / 2) ≤ 1 := by
                        rw [Real.log_le_iff_le_exp (by norm_num)]
                        have := Real.exp_one_gt_d9
                        linarith
                      rw [Set.uIcc_of_le (Real.log_le_log (by norm_num) (by norm_num))] at hu
                      grind, one_mul], intervalIntegral.integral_of_le (Real.log_le_log (by norm_num) (by norm_num))]
          refine (setIntegral_le_integral (hΦcont.integrable_of_hasCompactSupport Erdos821.P5Energy.logCutoff_hasCompactSupport.mul_right) (Filter.Eventually.of_forall (fun u => by
                exact mul_nonneg Erdos821.P5Energy.logCutoffBump.nonneg (mul_nonneg (sq_nonneg _) (by positivity))))).trans_eq ?_
          rw [← integral_const_mul]
          congr 1
          funext u
          simp only [hΦ, hg, hf]
          rw [show Erdos821.P5Energy.localLogConvolution s a H (Y * Real.exp u) = ((H / (2 * Real.pi * (Y * Real.exp u)) : ℝ) : ℂ) * ∫ t : ℝ, Erdos821.P5Energy.ampE (H / Y) t u * (Erdos821.P5Energy.phase (-(t * Real.log Y)) * Erdos821.Blueprint.Analytic.dp s a t) by
              rw [Erdos821.P5Energy.localLogConvolution_fourier s a H (Y * Real.exp u) hH (by positivity) hns]
              congr 1
              apply integral_congr_ae
              filter_upwards with t
              rw [show H / (2 * Real.pi * (Y * Real.exp u)) * t = H / Y * t / (2 * Real.pi) * Real.exp (-u) by
                  rw [Real.exp_neg]
                  field_simp, show Blueprint.Analytic.mellin (Y * Real.exp u) (-t) = Erdos821.P5Energy.phase (-(t * u)) * Erdos821.P5Energy.phase (-(t * Real.log Y)) by
                  unfold Blueprint.Analytic.mellin Erdos821.P5Energy.phase
                  rw [← Complex.exp_add, Real.log_mul hY.ne' (Real.exp_pos u).ne', Real.log_exp]
                  congr 1
                  push_cast
                  ring]
              unfold Erdos821.P5Energy.ampE Erdos821.P5Energy.amp
              ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          generalize ‖∫ (t : ℝ), Erdos821.P5Energy.ampE (H / Y) t u * (Erdos821.P5Energy.phase (-(t * Real.log Y)) * Erdos821.Blueprint.Analytic.dp s a t)‖ = X
          rw [Real.exp_neg]
          field_simp
          ring
      have hJ := hW (H / Y) (div_pos hH hY) (fun t => Erdos821.P5Energy.phase (-(t * Real.log Y)) * Erdos821.Blueprint.Analytic.dp s a t)
        (∑ n ∈ s, ‖a n‖) ((Erdos821.P5Energy.continuous_phase.comp (by fun_prop)).mul (by
            unfold Erdos821.Blueprint.Analytic.dp Blueprint.Analytic.mellin
            fun_prop))
        (fun t => by rw [norm_mul, Erdos821.P5Energy.norm_phase, one_mul]; exact Erdos821.P5Energy.norm_dp_le s a t)
      rw [show ∫ t, Erdos821.P5Energy.omega (H / Y) j t * ‖Erdos821.P5Energy.phase (-(t * Real.log Y)) * Erdos821.Blueprint.Analytic.dp s a t‖ ^ 2 = X by
          rw [hX]
          congr 1
          funext t
          rw [norm_mul, Erdos821.P5Energy.norm_phase, one_mul, Erdos821.P5Energy.omega, zpow_neg, zpow_natCast]] at hJ
      have herr := show ∫ v in (Y / 2).. 5 * Y / 2, ‖Erdos821.P5Energy.localConvolution s a H v - Erdos821.P5Energy.localLogConvolution s a H v‖ ^ 2 ≤ 6 * (L : ℝ) ^ 2 * (H / Y) ^ 2 * H ^ 2 * Erdos821.Blueprint.Analytic.sqNorm s a by
          have hab : Y / 2 ≤ 5 * Y / 2 := by linarith
          have hsq0 : 0 ≤ Erdos821.Blueprint.Analytic.sqNorm s a := Finset.sum_nonneg (fun n _ => sq_nonneg _)
          calc _ ≤
              _ :=
                intervalIntegral.integral_mono_on hab ((((Erdos821.P5Energy.localConvolution_contDiff s a H).continuous.continuousOn.sub
                      ((Erdos821.P5Energy.localLogConvolution_continuousOn s a H).mono (show Set.uIcc (Y / 2) (5 * Y / 2) ⊆ Set.Ioi 0 by
                          rw [Set.uIcc_of_le hab]
                          grind))).norm).pow 2).intervalIntegrable ((integrable_finsetSum s (fun n _ => (Erdos821.P5Energy.integrable_chi H n).mul_const _)).const_mul _).intervalIntegrable
                  (fun v hv => show ‖Erdos821.P5Energy.localConvolution s a H v - Erdos821.P5Energy.localLogConvolution s a H v‖ ^ 2 ≤ (2 * H + 1) * ((L : ℝ) * (H / Y)) ^ 2 * ∑ n ∈ s, Erdos821.P5Energy.chi H n v * ‖a n‖ ^ 2 by
                      have hv1 := hv.1
                      set δ : ℝ := (L : ℝ) * (H / Y) with hδ
                      have hH : 0 < H := by linarith
                      have e1 : ∑ n ∈ s, Erdos821.P5Energy.chi H n v ^ 2 = ∑ n ∈ s, Erdos821.P5Energy.chi H n v :=
                        Finset.sum_congr rfl (fun n _ => Erdos821.P5Energy.chi_sq H n v)
                      have e2 : ∑ n ∈ s, (Erdos821.P5Energy.chi H n v * (‖a n‖ * δ)) ^ 2 = δ ^ 2 * ∑ n ∈ s, Erdos821.P5Energy.chi H n v * ‖a n‖ ^ 2 := by
                        rw [Finset.mul_sum]
                        exact Finset.sum_congr rfl (fun n _ => by rw [mul_pow, Erdos821.P5Energy.chi_sq]; ring)
                      have hsum0 : 0 ≤ ∑ n ∈ s, Erdos821.P5Energy.chi H n v * ‖a n‖ ^ 2 :=
                        Finset.sum_nonneg (fun n _ => mul_nonneg (Erdos821.P5Energy.chi_nonneg H n v) (sq_nonneg _))
                      calc _ ≤
                          _ :=
                            pow_le_pow_left₀ (norm_nonneg _) (by
                                rw [show Erdos821.P5Energy.localConvolution s a H v - Erdos821.P5Energy.localLogConvolution s a H v = ∑ n ∈ s, a n * (Erdos821.P5Energy.localKernel ((n - v) / H) - Erdos821.P5Energy.localKernel (v * Real.log (n / v) / H)) by
                                    unfold Erdos821.P5Energy.localConvolution Erdos821.P5Energy.localLogConvolution Erdos821.P5Energy.localConvolutionTerm Erdos821.P5Energy.localLogConvolutionTerm
                                    rw [← Finset.sum_sub_distrib]
                                    grind]
                                exact (norm_sum_le _ _).trans (Finset.sum_le_sum (by
                        intro n hn
                        obtain ⟨hn1, hn2⟩ := hs n hn
                        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Erdos821.P5Energy.chi_apply]
                        split_ifs with hnear
                        · rw [one_mul, one_mul]
                          exact mul_le_mul_of_nonneg_left (Erdos821.P5Energy.kernel_diff_le hL hY hH hHY hv1 hn1 hn2) (norm_nonneg _)
                        · obtain ⟨h1, h2⟩ := Erdos821.P5Energy.kernels_vanish_far hY hH hHY hv1 hn1 hn2 (lt_of_not_ge hnear)
                          rw [h1, h2]; simp))) 2
                        _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq s (fun n => Erdos821.P5Energy.chi H n v)
                              (fun n => Erdos821.P5Energy.chi H n v * (‖a n‖ * δ))
                        _ = (∑ n ∈ s, Erdos821.P5Energy.chi H n v) * (δ ^ 2 * ∑ n ∈ s, Erdos821.P5Energy.chi H n v * ‖a n‖ ^ 2) := by grind
                        _ ≤ (2 * H + 1) * (δ ^ 2 * ∑ n ∈ s, Erdos821.P5Energy.chi H n v * ‖a n‖ ^ 2) :=
                            mul_le_mul_of_nonneg_right (by
                                simp_rw [Erdos821.P5Energy.chi_apply]
                                rw [Finset.sum_boole]
                                have hcard := Finset.card_le_card (show s.filter (fun n : ℕ => |(n : ℝ) - v| ≤ H) ⊆ Finset.Icc ⌈v - H⌉₊ ⌊v + H⌋₊ by
                                    intro n hn
                                    rw [Finset.mem_filter] at hn
                                    obtain ⟨-, hn⟩ := hn
                                    rw [abs_le] at hn
                                    rw [Finset.mem_Icc]
                                    constructor
                                    · exact Nat.ceil_le.mpr (by linarith)
                                    · exact Nat.le_floor (by linarith))
                                rw [Nat.card_Icc] at hcard
                                refine (show ((s.filter (fun n : ℕ => |(n : ℝ) - v| ≤ H)).card : ℝ) ≤ ((⌊v + H⌋₊ + 1 - ⌈v - H⌉₊ : ℕ) : ℝ) by exact_mod_cast hcard).trans ?_
                                have hfl : ⌊v + H⌋₊ ≤ v + H := Nat.floor_le (by linarith)
                                have hce : v - H ≤ ⌈v - H⌉₊ := Nat.le_ceil _
                                by_cases hle : ⌈v - H⌉₊ ≤ ⌊v + H⌋₊ + 1
                                · rw [Nat.cast_sub hle]
                                  push_cast
                                  linarith
                                · rw [Nat.sub_eq_zero_of_le (le_of_lt (lt_of_not_ge hle))]
                                  simp
                                  linarith) (by positivity)
                        _ = _ := by ring)
            _ = (2 * H + 1) * (L * (H / Y)) ^ 2 *
                ∑ n ∈ s, (∫ v in (Y / 2).. 5 * Y / 2, Erdos821.P5Energy.chi H n v) * ‖a n‖ ^ 2 := by
                rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
                  (fun n _ => ((Erdos821.P5Energy.integrable_chi H n).mul_const _).intervalIntegrable)]
                simp
            _ ≤ _ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
                  mul_le_mul_of_nonneg_right (show ∫ v in (Y / 2).. 5 * Y / 2, Erdos821.P5Energy.chi H n v ≤ 2 * H by
                      rw [intervalIntegral.integral_of_le hab]
                      refine (setIntegral_le_integral (Erdos821.P5Energy.integrable_chi H n)
                        (Filter.Eventually.of_forall (Erdos821.P5Energy.chi_nonneg H n))).trans ?_
                      unfold Erdos821.P5Energy.chi
                      rw [integral_indicator_one measurableSet_Icc]
                      simp only [Measure.real, Real.volume_Icc]
                      rw [ENNReal.toReal_ofReal (by linarith)]
                      linarith) (sq_nonneg _)) (by positivity)
            _ = (2 * H + 1) * (2 * H) * (L ^ 2 * (H / Y) ^ 2) * Erdos821.Blueprint.Analytic.sqNorm s a := by
                rw [Erdos821.Blueprint.Analytic.sqNorm, ← Finset.mul_sum]; ring
            _ ≤ 6 * H ^ 2 * (L ^ 2 * (H / Y) ^ 2) * Erdos821.Blueprint.Analytic.sqNorm s a := by
                apply mul_le_mul_of_nonneg_right _ hsq0
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                nlinarith
            _ = _ := by ring
      have hsq0 : 0 ≤ Erdos821.Blueprint.Analytic.sqNorm s a := Finset.sum_nonneg (fun n _ => sq_nonneg _)
      have hlogJ : ∫ v in (Y / 2).. 5 * Y / 2, ‖Erdos821.P5Energy.localLogConvolution s a H v‖ ^ 2 ≤
          H ^ 2 / (4 * Real.pi ^ 2 * Y) * (C * X) :=
        hlog.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
      have hK2 : 48 * L ^ 2 ≤ 2 * C / Real.pi ^ 2 + 48 * L ^ 2 + 1 := by
        have : 0 ≤ 2 * C / Real.pi ^ 2 := by positivity
        linarith
      calc _
          ≤ _ := hA
        _ ≤ _ :=
            mul_le_mul_of_nonneg_left (show ∫ v : ℝ, ‖Erdos821.P5Energy.localConvolution s a H v‖ ^ 2 ≤ 2 * (H ^ 2 / (4 * Real.pi ^ 2 * Y) * (C * X)) + 2 * (6 * (L : ℝ) ^ 2 * (H / Y) ^ 2 * H ^ 2 * Erdos821.Blueprint.Analytic.sqNorm s a) by grind) (by positivity)
        _ = 2 * C / Real.pi ^ 2 / Y * X + 48 * (L : ℝ) ^ 2 * (H / Y) ^ 2 * Erdos821.Blueprint.Analytic.sqNorm s a := by
            field_simp
            ring
        _ ≤ (2 * C / Real.pi ^ 2 + 48 * (L : ℝ) ^ 2 + 1) / Y * X +
            (2 * C / Real.pi ^ 2 + 48 * (L : ℝ) ^ 2 + 1) * (H / Y) ^ 2 * Erdos821.Blueprint.Analytic.sqNorm s a := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by
                have : 0 ≤ 48 * (L : ℝ) ^ 2 := by positivity
                linarith) hY.le) (by positivity)
            gcongr
