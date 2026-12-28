module

public import OAI.NumberTheory.DirichletL.Mellin.InverseContour

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal NumberField Set

open scoped FourierTransform Classical ContDiff

namespace CubicReflectionKernel

theorem compact_family_mul_fourier_power_source_bound (F)
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (K) (hK : IsCompact K)
    (hsupp : ∀ σ, Function.support (F σ) ⊆ K) (J : Set ℝ) (hJ : IsCompact J)
    (j) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : SchwartzMap ℝ ℂ, ∀ σ ∈ J, ∀ w : ℝ,
      |w| ^ j * ‖𝓕 (fun u => F σ u * W u) w‖ ≤
        C * (Finset.Iic (0, j)).sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
  obtain ⟨C, hC, hb⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ W : SchwartzMap ℝ ℂ, ∀ σ ∈ J, ∫ u : ℝ, ‖iteratedDeriv j (fun u => F σ u * W u) u‖ ≤ C * (Finset.Iic (0, j)).sup (schwartzSeminormFamily ℝ ℝ ℂ) W by
      choose c hc hcb using fun i : Fin (j + 1) => show ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ J, ∀ u : ℝ, ‖iteratedFDeriv ℝ i.val (F σ) u‖ ≤ C by
          obtain ⟨M, hM⟩ := (hJ.prod hK).bddAbove_image ((section_iteratedDeriv_smooth F hF i.val).continuous.norm).continuousOn
          refine ⟨|M| + 1, by positivity, ?_⟩
          intro σ hσ u
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          by_cases hu : u ∈ K
          · exact (hM (Set.mem_image_of_mem _ (show (σ, u) ∈ J ×ˢ K from ⟨hσ, hu⟩))).trans
              (by grind)
          · simp only [show iteratedDeriv i.val (F σ) u = 0 by
                by_contra hn
                exact hu (((subset_tsupport _).trans ((tsupport_iteratedDeriv_subset (F σ) i.val).trans
                      (closure_minimal (hsupp σ) hK.isClosed))) hn), norm_zero]
            positivity
      let D := ∑ i : Fin (j + 1), c i + 1
      have hD : 0 < D := by
        have : 0 ≤ ∑ i : Fin (j + 1), c i := Finset.sum_nonneg (fun i _ => (hc i).le)
        positivity
      have hder (i : ℕ) (hi : i ≤ j) (σ : ℝ) (hσ : σ ∈ J) (u : ℝ) :
          ‖iteratedFDeriv ℝ i (F σ) u‖ ≤ D := by
        let k : Fin (j + 1) := ⟨i, by omega⟩
        have hsum : c k ≤ ∑ l : Fin (j + 1), c l :=
          Finset.single_le_sum (fun l _ => (hc l).le) (Finset.mem_univ k)
        grind
      let B : ℝ := ∑ i ∈ Finset.range (j + 1), j.choose i * D
      have hB : 0 ≤ B := by positivity
      refine ⟨(B + 1) * (volume.real K + 1), by positivity, ?_⟩
      intro W σ hσ
      let S : ℝ := (Finset.Iic (0, j)).sup (schwartzSeminormFamily ℝ ℝ ℂ) W
      have hS : 0 ≤ S := by positivity
      have hWder (k : ℕ) (hk : k ≤ j) (u : ℝ) : ‖iteratedFDeriv ℝ k W u‖ ≤ S := (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ W k u).trans (Seminorm.le_def.mp (show schwartzSeminormFamily ℝ ℝ ℂ (0, k) ≤ (Finset.Iic (0, j)).sup (schwartzSeminormFamily ℝ ℝ ℂ) from Finset.le_sup (f := schwartzSeminormFamily ℝ ℝ ℂ) (by simp [hk])) W)
      have hb (u : ℝ) : ‖iteratedDeriv j (fun u => F σ u * W u) u‖ ≤ (B + 1) * S := by
        rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        apply (norm_iteratedFDeriv_mul_le (by fun_prop) (W.smooth ⊤) u (n := j) (by simp)).trans
        calc
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hder i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) σ hσ u) (by positivity))
              (hWder _ (Nat.sub_le _ _) u) (norm_nonneg _) (by positivity)
          _ = B * S := by rw [← Finset.sum_mul]
          _ ≤ (B + 1) * S := mul_le_mul_of_nonneg_right (by linarith) hS
      have hmul : Function.support (fun u => F σ u * W u) ⊆ K := by
        intro u hu
        exact hsupp σ (mul_ne_zero_iff.mp hu).1
      have hi := norm_setIntegral_le_of_norm_le_const («μ» := volume)
        (f := fun u => ‖iteratedDeriv j (fun u => F σ u * W u) u‖) hK.measure_lt_top
        (C := (B + 1) * S) (fun u _ => by simpa using hb u)
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
          intro u hu
          simp [show iteratedDeriv j (fun u => F σ u * W u) u = 0 by
              by_contra hn
              exact hu (((subset_tsupport _).trans ((tsupport_iteratedDeriv_subset _ j).trans
                    (closure_minimal hmul hK.isClosed))) hn)]),
        Real.norm_of_nonneg (integral_nonneg (fun u => norm_nonneg _))] at hi
      nlinarith
  refine ⟨C / (2 * Real.pi) ^ j, by positivity, ?_⟩
  intro W σ hσ w
  have hFW : ContDiff ℝ ∞ (Function.uncurry (fun σ u => F σ u * W u)) :=
    by fun_prop
  have hs : ContDiff ℝ ∞ (fun u => F σ u * W u) :=
    by fun_prop
  have hid : (2 * Real.pi) ^ j * (|w| ^ j * ‖𝓕 (fun u => F σ u * W u) w‖) =
      ‖𝓕 (iteratedDeriv j (fun u => F σ u * W u)) w‖ := by
    rw [Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) hs
          (fun k _ => compact_family_deriv_integrable (fun σ u => F σ u * W u) hFW K hK (by
              intro σ u hu
              exact hsupp σ (mul_ne_zero_iff.mp hu).1) σ k)
          (by simp : (j : ℕ∞) ≤ ⊤)]
    norm_num
    ring
  have hn : ‖𝓕 (iteratedDeriv j (fun u => F σ u * W u)) w‖ ≤
      C * (Finset.Iic (0, j)).sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
    apply (VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ ℝ) (iteratedDeriv j (fun u => F σ u * W u)) w).trans
    grind
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

theorem compact_family_mul_fourier_weighted_source_bound (F)
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (K) (hK : IsCompact K)
    (hsupp : ∀ σ, Function.support (F σ) ⊆ K) (J : Set ℝ) (hJ : IsCompact J)
    (j) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : SchwartzMap ℝ ℂ, ∀ σ ∈ J, ∀ w : ℝ,
      (1 + |w|) ^ j * ‖𝓕 (fun u => F σ u * W u) w‖ ≤
        C * (Finset.Iic (0, j)).sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
  obtain ⟨C₀, hC₀, h0⟩ := compact_family_mul_fourier_power_source_bound F hF K hK hsupp J hJ 0
  obtain ⟨Cj, hCj, hj⟩ := compact_family_mul_fourier_power_source_bound F hF K hK hsupp J hJ j
  refine ⟨2 ^ j * (C₀ + Cj), by positivity, ?_⟩
  intro W σ hσ w
  let S := (Finset.Iic (0, j)).sup (schwartzSeminormFamily ℝ ℝ ℂ) W
  have hseminorm : (Finset.Iic (0, 0)).sup (schwartzSeminormFamily ℝ ℝ ℂ) W ≤ S :=
    Seminorm.le_def.mp (Finset.sup_mono (by simp)) W
  by_cases hw : |w| ≤ 1
  · calc
      _ ≤ 2 ^ j * ‖𝓕 (fun u => F σ u * W u) w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) j) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (show ‖𝓕 (fun u => F σ u * W u) w‖ ≤ C₀ * S by
          have hh : ‖𝓕 (fun u => F σ u * W u) w‖ ≤ C₀ * (Finset.Iic (0, 0)).sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
            grind
          nlinarith) (by positivity)
      _ ≤ 2 ^ j * ((C₀ + Cj) * S) := by gcongr; linarith
      _ = _ := by ring
  · have hw' : 1 ≤ |w| := by linarith
    calc
      _ ≤ (2 * |w|) ^ j * ‖𝓕 (fun u => F σ u * W u) w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) j) (norm_nonneg _)
      _ = 2 ^ j * (|w| ^ j * ‖𝓕 (fun u => F σ u * W u) w‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (show |w| ^ j * ‖𝓕 (fun u => F σ u * W u) w‖ ≤ Cj * S by grind) (by positivity)
      _ ≤ 2 ^ j * ((C₀ + Cj) * S) := by gcongr; linarith
      _ = _ := by ring

section
variable (a b : ℝ)

def negativeLogPullbackCLM : SchwartzMap ℝ ℂ →L[ℝ] SchwartzMap ℝ ℂ :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv).comp (logPullbackCLM a b)

theorem negativeLogPullbackCLM_eq_actual (ha : 0 < a) (W : SchwartzMap ℝ ℂ)
    (hsupp : Function.support W ⊆ Set.Icc a b) (u) :
    negativeLogPullbackCLM a b W u = W (Real.exp (-u)) := by
  exact logPullbackCLM_eq_actual a b ha W hsupp (-u)

def logWeight (σ u : ℝ) : ℂ := (Real.exp (-σ * u) * logCutoff a b (-u) : ℝ)

theorem logWeight_support (σ) :
    Function.support (logWeight a b σ) ⊆ Metric.closedBall 0 (logRadius a b + 1) := by
  intro u hu
  have hc : logCutoff a b (-u) ≠ 0 := by
    intro hc
    exact hu (by simp [logWeight, hc])
  have hm : -u ∈ Function.support (logCutoff a b) := hc
  rw [(logCutoff a b).support_eq] at hm
  change dist (-u) 0 < logRadius a b + 1 at hm
  change dist u 0 ≤ logRadius a b + 1
  simpa  using hm.le

theorem logWeight_mul_pullback (ha : 0 < a) (W : SchwartzMap ℝ ℂ)
    (hsupp : Function.support W ⊆ Set.Icc a b) (σ u) :
    logWeight a b σ u * negativeLogPullbackCLM a b W u = mellinLogFamily W σ u := by
  rw [negativeLogPullbackCLM_eq_actual a b ha W hsupp]
  by_cases hW : W (Real.exp (-u)) = 0
  · simp [logWeight, mellinLogFamily, hW]
  · simp [logWeight, mellinLogFamily, logCutoff_eq_one_of_source a b ha (-u) (hsupp hW)]

end

theorem mellin_strip_source_bound (a b) (ha : 0 < a) (lo hi : ℝ) (j) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ W : SchwartzMap ℝ ℂ, Function.support (W : ℝ → ℂ) ⊆ Set.Icc a b →
      ∀ σ ∈ Set.Icc lo hi, ∀ t : ℝ,
        (1 + |t|) ^ j * ‖mellin W ((σ : ℂ) + t * Complex.I)‖ ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
  obtain ⟨C, hC, hb⟩ := compact_family_mul_fourier_weighted_source_bound
    _ (show ContDiff ℝ ∞ (Function.uncurry (logWeight a b)) by
        exact Complex.ofRealCLM.contDiff.comp
          ((Real.contDiff_exp.comp (contDiff_fst.neg.mul contDiff_snd)).mul
            ((logCutoff a b).contDiff.comp contDiff_snd.neg))) (Metric.closedBall 0 (logRadius a b + 1))
    (isCompact_closedBall _ _) (logWeight_support a b) _ isCompact_Icc j
  obtain ⟨s, D, hD, hDbd⟩ := EisensteinSchwartzPoisson.schwartzCLM_finite_seminorm_control
    (negativeLogPullbackCLM a b) (Finset.Iic (0, j))
  refine ⟨s, (1 + 2 * Real.pi) ^ j * C * D, by positivity, ?_⟩
  intro W hsupp σ hσ t
  have hfour := hb (negativeLogPullbackCLM a b W) σ hσ (t / (2 * Real.pi))
  rw [funext (logWeight_mul_pullback a b ha W hsupp σ)] at hfour
  rw [mellin_eq_logFamily_fourier]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show 1 + |t| ≤ (1 + 2 * Real.pi) * (1 + |t / (2 * Real.pi)|) by
          rw [show |t| = 2 * Real.pi * |t / (2 * Real.pi)| by
              rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
              field_simp]
          nlinarith [Real.pi_pos, abs_nonneg (t / (2 * Real.pi))]) j) (norm_nonneg _)
    _ = (1 + 2 * Real.pi) ^ j * ((1 + |t / (2 * Real.pi)|) ^ j *
        ‖𝓕 (mellinLogFamily W σ) (t / (2 * Real.pi))‖) := by rw [mul_pow, mul_assoc]
    _ ≤ (1 + 2 * Real.pi) ^ j * (C *
        (D * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)) :=
      mul_le_mul_of_nonneg_left (hfour.trans (mul_le_mul_of_nonneg_left (hDbd W) hC.le)) (by positivity)
    _ = _ := by ring

theorem mellinData_strip_source_bound (a b) (ha : 0 < a) (A j : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ W : SchwartzMap ℝ ℂ, Function.support W ⊆ Set.Icc a b →
      ∀ σ ∈ Set.Icc (-(1 / 4)) (A : ℝ), ∀ t : ℝ,
        (1 + |t|) ^ j * ‖mellinData W (σ + t * Complex.I)‖ ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
  let g : ℕ := 4 * A + 4
  obtain ⟨Cγ, hCγ, hγ⟩ := gammaMultiplier_strip_bound A
  obtain ⟨s, CV, hCV, hVb⟩ := mellin_strip_source_bound a b ha (-(A : ℝ)) (1 / 4) _
  refine ⟨s, Cγ * CV, mul_pos hCγ hCV, ?_⟩
  intro W hsupp σ hσ t
  have hσ' : -σ ∈ Set.Icc (-(A : ℝ)) (1 / 4) := by grind
  have hmb := hVb W hsupp _ hσ' (-t)
  rw [show (-σ : ℝ) + (-t : ℝ) * Complex.I = -(σ + t * Complex.I) by
      push_cast
      ring, abs_neg] at hmb
  rw [mellinData, norm_mul]
  calc
    _ = (1 + |t|) ^ j * ‖mellin W (-(σ + t * Complex.I))‖ *
        ‖gammaMultiplier (σ + t * Complex.I)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hγ σ hσ t) (by positivity)
    _ = Cγ * ((1 + |t|) ^ (g + j) * ‖mellin W (-(σ + t * Complex.I))‖) := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmb hCγ.le
    _ = _ := by ring

theorem paperKernel_euler_source_power_decay (a b) (ha : 0 < a) (A j : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ W : SchwartzMap ℝ ℂ, Function.support (W : ℝ → ℂ) ⊆ Set.Icc a b →
      ∀ x : ℝ, 0 < x →
        ‖LocalLogFourier.eulerDeriv (paperKernel W) j x‖ ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W * x ^ (1 / 4 : ℝ) ∧
        ‖LocalLogFourier.eulerDeriv (paperKernel W) j x‖ ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W * x ^ (-(A : ℝ)) := by
  obtain ⟨s, C, hC, hb⟩ := show ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧ ∀ W : SchwartzMap ℝ ℂ, Function.support (W : ℝ → ℂ) ⊆ Set.Icc a b → ∀ σ ∈ Set.Icc (-(1 / 4 : ℝ)) (A : ℝ), ∀ y : ℝ, 0 < y → ‖mellinInv σ (mellinEulerData W j) y‖ ≤ C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W * y ^ (-σ) by
      obtain ⟨s, C, hC, hb⟩ := show ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧ ∀ W : SchwartzMap ℝ ℂ, Function.support (W : ℝ → ℂ) ⊆ Set.Icc a b → ∀ σ ∈ Set.Icc (-(1 / 4 : ℝ)) (A : ℝ), ∀ t : ℝ, ‖mellinEulerData W j ((σ : ℂ) + t * Complex.I)‖ ≤ C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W / (1 + t ^ 2) by
          obtain ⟨s, C, hC, hb⟩ := mellinData_strip_source_bound a b ha A _
          refine ⟨s, (A + 2) ^ j * C, by positivity, ?_⟩
          intro W hsupp σ hσ t
          apply weighted_two_to_cauchy (norm_nonneg _) t
          have hσabs : |σ| ≤ A + 1 := by
            grind
          have hz : ‖σ + t * Complex.I‖ ≤ (A + 2) * (1 + |t|) := by
            have hnorm := norm_add_le (σ : ℂ) ((t : ℂ) * Complex.I)
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at hnorm
            nlinarith [abs_nonneg t]
          rw [mellinEulerData, norm_mul, norm_pow, norm_neg]
          calc
            _ ≤ (1 + |t|) ^ 2 * (((A + 2) * (1 + |t|)) ^ j *
                ‖mellinData W ((σ : ℂ) + t * Complex.I)‖) := by gcongr
            _ = (A + 2) ^ j * ((1 + |t|) ^ (j + 2) *
                ‖mellinData W ((σ : ℂ) + t * Complex.I)‖) := by rw [mul_pow, pow_add]; ring
            _ ≤ (A + 2) ^ j * (C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W) :=
              mul_le_mul_of_nonneg_left (hb W hsupp σ hσ t) (by positivity)
            _ = _ := by ring
      refine ⟨s, C / 2, by positivity, ?_⟩
      intro W hsupp σ hσ y hy
      let Q := s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W
      rw [mellinInv, norm_smul, Real.norm_of_nonneg (by positivity)]
      simp only [smul_eq_mul]
      calc
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (by
              calc
                _ ≤ ∫ t : ℝ, y ^ (-σ) * (C * Q) * (1 + t ^ 2)⁻¹ := by
                  apply norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
                  filter_upwards [] with t
                  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
                  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                    Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
                  simpa only [div_eq_mul_inv, mul_assoc] using
                    mul_le_mul_of_nonneg_left (hb W hsupp σ hσ t) (Real.rpow_nonneg hy.le (-σ))
                _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]) (by positivity)
        _ = _ := by dsimp [Q]; field_simp
  let B := max (paperScale ^ (1 / 4 : ℝ)) (paperScale ^ (-(A : ℝ)))
  refine ⟨s, C * B, mul_pos hC (lt_of_lt_of_le (Real.rpow_pos_of_pos paperScale_pos _) (le_max_left _ _)), ?_⟩
  intro W hsupp x hx
  let Q := s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W
  have hQ : 0 ≤ Q := by positivity
  have hline (σ : ℝ) (hσ : σ ∈ Set.Icc (-(1 / 4 : ℝ)) A) :
      ‖LocalLogFourier.eulerDeriv (paperKernel W) j x‖ ≤
        C * Q * (paperScale * x) ^ (-σ) := by
    rw [← paperEulerKernel_eq_euler W (logPullbackCLM a b W)
      (logPullbackCLM_eq_actual a b ha W hsupp) j x hx]
    unfold paperEulerKernel
    rw [mellinInv_euler_shift W a b ha hsupp (W.smooth ⊤) A j σ hσ _ (mul_pos paperScale_pos hx)]
    exact hb W hsupp σ hσ _ (mul_pos paperScale_pos hx)
  constructor
  · have hh := hline _ (show -(1 / 4 : ℝ) ∈ Set.Icc (-(1 / 4 : ℝ)) (A : ℝ) by grind)
    rw [neg_neg, Real.mul_rpow paperScale_pos.le hx.le] at hh
    calc
      _ ≤ _ := hh
      _ = C * paperScale ^ (1 / 4 : ℝ) * Q * x ^ (1 / 4 : ℝ) := by ring
      _ ≤ C * B * Q * x ^ (1 / 4 : ℝ) := by
        gcongr
        grind
  · have hh := hline _ (show (A : ℝ) ∈ Set.Icc (-(1 / 4 : ℝ)) (A : ℝ) by grind)
    rw [Real.mul_rpow paperScale_pos.le hx.le] at hh
    calc
      _ ≤ _ := hh
      _ = C * paperScale ^ (-(A : ℝ)) * Q * x ^ (-(A : ℝ)) := by ring
      _ ≤ C * B * Q * x ^ (-(A : ℝ)) := by
        gcongr
        grind

end CubicReflectionKernel

namespace FirstPassCubeLabels

open MixedCrossSeparation (crossSymbol columnPrimeCoprime)

open FiniteGaussPhase (canonicalProductGauss canonicalProductGauss_cross_factors)

open MixedGaussConversion (localGauss)

section
variable {ι : Type*}

section
variable [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]

def gaussBlock
    (hg : ∀ i, lambda ∉ Ideal.span {p i}) (S) (e : ι → ℕ)  :=
  ∏ i ∈ S, (∏ k ∈ S.erase i, crossSymbol p hg i k ^ e i) *
    localGauss (p i) (hp i) (hg i) (e i)

theorem canonicalProductGauss_eq_gaussBlock
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i, lambda ∉ Ideal.span {p i}) (S : Finset ι) (e : ι → ℕ)
    (he : ∀ i ∈ S, e i ≠ 0) :
    canonicalProductGauss (fun i : S => p i.val) (fun i => hp i.val)
      (columnPrimeCoprime p hcop S) (fun i => hg i.val) (fun i => e i.val) =
      gaussBlock p hp hg S e := by
  let : DecidableEq S := fun a b => Classical.propDecidable (a = b)
  rw [canonicalProductGauss_cross_factors, ← Finset.prod_mul_distrib]
  have hin (i : S) :
      ∏ k ∈ Finset.univ.erase i,
        (canonicalSextic (Ideal.span {p i.val}) (hg i.val) ^ e i.val)
          (Ideal.Quotient.mk (Ideal.span {p i.val}) (p k.val)) =
      ∏ k ∈ S.erase i.val, crossSymbol p hg i.val k ^ e i.val := by
    apply Finset.prod_bij (fun k _ => k.val)
    · simp
    · simp
    · intro k hk
      refine ⟨⟨k, (Finset.mem_erase.mp hk).2⟩, ?_, rfl⟩
      grind
    · intro k hk
      exact MulChar.pow_apply' _ (he i.val i.property) _
  calc
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hin i]
      rfl
    _ = _ := Finset.prod_coe_sort S (fun i =>
      (∏ k ∈ S.erase i, crossSymbol p hg i k ^ e i) * localGauss (p i) (hp i) (hg i) (e i))

end

def blockCross
    (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hg : ∀ i, lambda ∉ Ideal.span {p i}) (S T) (e : ι → ℕ)  :=
  ∏ i ∈ S, ∏ k ∈ T,
    crossSymbol p hg i k ^ e i * crossSymbol p hg k i ^ e k

section
variable [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal] (hg : ∀ i, lambda ∉ Ideal.span {p i}) (S : Finset ι)

theorem gaussBlock_union (T) (hd : Disjoint S T)
    (e) :
    gaussBlock p hp hg (S ∪ T) e =
      gaussBlock p hp hg S e * gaussBlock p hp hg T e * blockCross p hg S T e := by
  have hS (i : ι) (hi : i ∈ S) :
      ∏ k ∈ (S ∪ T).erase i, crossSymbol p hg i k ^ e i =
      (∏ k ∈ S.erase i, crossSymbol p hg i k ^ e i) *
        ∏ k ∈ T, crossSymbol p hg i k ^ e i := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hd hi),
      Finset.prod_union (hd.mono_left (Finset.erase_subset _ _))]
  have hT (i : ι) (hi : i ∈ T) :
      ∏ k ∈ (S ∪ T).erase i, crossSymbol p hg i k ^ e i =
      (∏ k ∈ T.erase i, crossSymbol p hg i k ^ e i) *
        ∏ k ∈ S, crossSymbol p hg i k ^ e i := by
    rw [Finset.union_comm S T, Finset.erase_union_distrib, Finset.erase_eq_of_notMem (fun h => Finset.disjoint_left.mp hd h hi),
      Finset.prod_union (hd.symm.mono_left (Finset.erase_subset _ _))]
  rw [gaussBlock, Finset.prod_union hd, show ∏ i ∈ S, (∏ k ∈ (S ∪ T).erase i, crossSymbol p hg i k ^ e i) * localGauss (p i) (hp i) (hg i) (e i) = gaussBlock p hp hg S e * ∏ i ∈ S, ∏ k ∈ T, crossSymbol p hg i k ^ e i by
      rw [gaussBlock, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      grind, show ∏ i ∈ T, (∏ k ∈ (S ∪ T).erase i, crossSymbol p hg i k ^ e i) * localGauss (p i) (hp i) (hg i) (e i) = gaussBlock p hp hg T e * ∏ i ∈ T, ∏ k ∈ S, crossSymbol p hg i k ^ e i by
      rw [gaussBlock, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      grind,
    Finset.prod_comm (s := T) (t := S)]
  simp only [blockCross, Finset.prod_mul_distrib]
  ring

theorem gaussBlock_congr (e f)
    (he : ∀ i ∈ S, e i = f i) : gaussBlock p hp hg S e = gaussBlock p hp hg S f := by
  apply Finset.prod_congr rfl
  grind

end

def cubeActiveSupport (B : Finset ι) (v : ι → ℕ) (ε₁ ε₂ : ι → Bool)  :=
  B.filter (fun k => conductorExponent (parity (v k)) (ε₁ k) (ε₂ k) ≠ 0)

end

theorem columnCoefficient_eq_gaussBlock {ι } [DecidableEq ι]
    (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i, lambda ∉ Ideal.span {p i}) (S : Finset ι) :
    MixedCrossSeparation.columnCoefficient p hp hcop hg S =
      star (FiniteGaussPhase.angularFactor (∏ i ∈ S, p i)) *
        gaussBlock p hp hg S (fun _ => 2) := by
  unfold MixedCrossSeparation.columnCoefficient FiniteGaussPhase.canonicalProductCoefficient
  rw [Finset.prod_coe_sort, canonicalProductGauss_eq_gaussBlock p hp hcop hg S (fun _ => 2) (fun _ _ => by decide)]

variable {ι : Type*} [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal] (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i}))) (hg : ∀ i, lambda ∉ Ideal.span {p i})
include hcop

theorem columnCoefficient_union_row_four
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1) (S T) (hd : Disjoint S T) :
    MixedCrossSeparation.columnCoefficient p hp hcop hg (S ∪ T) =
      MixedCrossSeparation.columnCoefficient p hp hcop hg S *
        MixedCrossSeparation.columnCoefficient p hp hcop hg T *
        finiteSquarefreeRow (fun i => Ideal.span {p i}) hg S (∏ k ∈ T, p k) ^ 4 := by
  rw [columnCoefficient_eq_gaussBlock, columnCoefficient_eq_gaussBlock,
    columnCoefficient_eq_gaussBlock, show FiniteGaussPhase.angularFactor (∏ i ∈ S ∪ T, p i) = FiniteGaussPhase.angularFactor (∏ i ∈ S, p i) * FiniteGaussPhase.angularFactor (∏ i ∈ T, p i) by
        rw [Finset.prod_union hd]
        simp only [FiniteGaussPhase.angularFactor, map_mul, norm_mul, Complex.ofReal_mul,
          div_eq_mul_inv, mul_inv_rev]
        ring, star_mul, gaussBlock_union p hp hg S T hd,
    show blockCross p hg S T (fun _ => 2) = finiteSquarefreeRow (fun i => Ideal.span {p i}) hg S (∏ k ∈ T, p k) ^ 4 by
        simp only [blockCross, finiteSquarefreeRow, map_prod, ← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro i hi
        apply Finset.prod_congr rfl
        intro k hk
        have hr : crossSymbol p hg i k ^ 2 = crossSymbol p hg k i ^ 2 :=
          canonicalSextic_sq_reciprocity_primary (Ideal.span {p i}) (Ideal.span {p k})
            (hg i) (hg k) (p i) (p k) rfl rfl (hpr i) (hpr k)
        change crossSymbol p hg i k ^ 2 * crossSymbol p hg k i ^ 2 = crossSymbol p hg i k ^ 4
        grind]
  ring

theorem gaussBlock_norm_one
    (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (S) (e) (he : ∀ i ∈ S, e i ≠ 0) (he6 : ∀ i ∈ S, e i < 6) :
    ‖gaussBlock p hp hg S e‖ = 1 := by
  rw [← canonicalProductGauss_eq_gaussBlock p hp hcop hg S e he]
  exact FiniteGaussPhase.norm_canonicalProductGauss
    (fun i : S => p i.val) (fun i => hp i.val) (columnPrimeCoprime p hcop S)
    (fun i => hg i.val) (fun i => hc i.val) (fun i => e i.val)
    (fun i => he i.val i.property) (fun i => he6 i.val i.property)
