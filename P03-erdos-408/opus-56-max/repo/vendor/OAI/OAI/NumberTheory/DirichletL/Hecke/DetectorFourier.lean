module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorProfilesUniform

public section

namespace OAI.SevenEighths.HeckeDetectorFourier

open MeasureTheory HeckeDetectorProfiles

open scoped ContDiff FourierTransform

noncomputable section

theorem uniform_fourier_moment (Ω : ℝ → ℂ) (V T : SchwartzMap ℝ ℂ)
    (hΩc : HasCompactSupport Ω) (hΩ : ContDiff ℝ ∞ Ω)
    (L) (hL : 0 ≤ L) (hwindow : tsupport Ω ⊆ Set.Icc (-L) L) (J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B D : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ D →
      ∫ t : ℝ, (1+‖t‖)^J *
        ‖(𝓕 (logSource Ω V T hΩc hΩ (V.smooth ⊤) (T.smooth ⊤) A B D)) t‖ ≤ C := by
  let p := (volume : Measure ℝ).integrablePower
  obtain ⟨C,hC,hb⟩ := show ∃ C : ℝ, 0 ≤ C ∧ ∀ A B D : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ D → ∀ k j : ℕ, j ≤ J+p → SchwartzMap.seminorm ℝ k j (logSource Ω V T hΩc hΩ (V.smooth ⊤) (T.smooth ⊤) A B D) ≤ L^k*C by
      obtain ⟨C,hC,hb⟩ := show ∃ C : ℝ, 0 ≤ C ∧ ∀ A B D : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ D → ∀ j ≤ J+p, ∀ y : ℝ, |y| ≤ L → ‖iteratedFDeriv ℝ j (logSourceFun Ω V T A B D) y‖ ≤ C by
          obtain ⟨CΩ,hCΩ,hbΩ⟩ := hΩc.exists_bound_iteratedFDeriv hΩ (J+p)
          obtain ⟨CV,hCV,hbV⟩ := scaled_schwartz_derivatives V L hL (J+p)
          obtain ⟨CT,hCT,hbT⟩ := scaled_schwartz_derivatives T L hL (J+p)
          obtain ⟨CE,hCE,hbE⟩ := by
              apply scaled_derivatives_of_decay expNeg expNeg_smooth L hL (J+p)
                ((J+p).factorial*Real.exp 1) (by positivity)
              intro i hi u hu
              rw [expNeg_derivative_norm]
              calc
                _ ≤ _ :=
                  mul_le_mul_of_nonneg_right ((div_le_iff₀ (by exact_mod_cast Nat.factorial_pos (J+p))).mp (Real.pow_div_factorial_le_exp (1+u) (by linarith) (J+p))) (Real.exp_pos _).le
                _ = _ := by
                  rw [mul_right_comm, ← Real.exp_add, show 1+u + -u = 1 by ring]
                  ring
          let P := (2 : ℝ)^(J+p)
          refine ⟨P*(P*(P*CΩ*(1+CV))*CE)*CT,by positivity,?_⟩
          intro A B D hA hB hD j hj y hy
          let v : ℝ → ℂ := fun z => V (A*Real.exp z)
          let e : ℝ → ℂ := fun z => expNeg (B*Real.exp z)
          let t : ℝ → ℂ := fun z => T (D*Real.exp z)
          have hv : ContDiff ℝ ∞ v := by fun_prop
          have he : ContDiff ℝ ∞ e := expNeg_smooth.comp (by fun_prop)
          have hcv : ContDiff ℝ ∞ (fun z => 1-v z) := contDiff_const.sub hv
          have hcomp (i : ℕ) (hi : i ≤ J+p) : ‖iteratedFDeriv ℝ i (fun z => 1-v z) y‖ ≤ 1+CV :=
            by
                change ‖iteratedFDeriv ℝ i ((fun _ => 1) - v) y‖ ≤ _
                rw [iteratedFDeriv_sub contDiff_const (hv.of_le (by simp))]
                exact (norm_sub_le _ _).trans (add_le_add (by
                    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const]
                    split_ifs <;> simp) (hbV A hA i hi y hy))
          have hfirst (i : ℕ) (hi : i ≤ J+p) :
              ‖iteratedFDeriv ℝ i (fun z => Ω z*(1-v z)) y‖ ≤ P*CΩ*(1+CV) :=
            product_derivative_bound Ω _ hΩ hcv CΩ (1+CV) hCΩ (by positivity) (J+p) i hi y
              (fun q hq => hbΩ q hq y) hcomp
          have hsecond (i : ℕ) (hi : i ≤ J+p) :
              ‖iteratedFDeriv ℝ i (fun z => Ω z*(1-v z)*e z) y‖ ≤ P*(P*CΩ*(1+CV))*CE :=
            product_derivative_bound _ e (hΩ.mul hcv) he _ CE (by positivity) hCE
              (J+p) i hi y hfirst (fun q hq => hbE B hB q hq y hy)
          exact product_derivative_bound _ t ((hΩ.mul hcv).mul he) (by fun_prop) _ CT
            (by positivity) hCT (J+p) j hj y hsecond (fun q hq => hbT D hD q hq y hy)
      refine ⟨C,hC,?_⟩
      intro A B D hA hB hD k j hj
      apply SchwartzMap.seminorm_le_bound' ℝ k j _ (by positivity)
      intro y
      change ‖y‖^k*‖iteratedDeriv j (logSourceFun Ω V T A B D) y‖ ≤ L^k*C
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      by_cases hz : ‖iteratedFDeriv ℝ j (logSourceFun Ω V T A B D) y‖ = 0
      · rw [hz, mul_zero]; positivity
      have hy := abs_le.mpr (hwindow (logSource_support Ω V T A B D
            ((support_iteratedFDeriv_subset j) (by simpa [Function.mem_support] using hz))))
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy k)
        (hb A B D hA hB hD j hj y hy) (norm_nonneg _) (pow_nonneg hL k)
  let C' := (1+L^p)*C
  have hC' : 0 ≤ C' := by positivity
  refine ⟨2^J*(FourierBridge.coefficientMomentBound 0 C'+
    FourierBridge.coefficientMomentBound J C'),?_,?_⟩
  · exact mul_nonneg (by positivity) (add_nonneg
      (FourierBridge.coefficientMomentBound_nonneg 0 C' hC')
      (FourierBridge.coefficientMomentBound_nonneg J C' hC'))
  intro A B D hA hB hD
  have hh := FourierBridge.uniform_fourier_one_plus_moment
    (logSource Ω V T hΩc hΩ (V.smooth ⊤) (T.smooth ⊤) A B D) J 1 C'
    (by norm_num) hC' (by
      intro i hi
      have h0 := hb A B D hA hB hD 0 i hi
      linarith [hb A B D hA hB hD p i hi])
  linarith

theorem schwartz_weighted_tail (g : SchwartzMap ℝ ℂ) (J N)
    (R) (hR : 0 < R) :
    R^N* ∫ t : ℝ in {t | R < ‖t‖}, (1+‖t‖)^J*‖(𝓕 g) t‖ ≤
      ∫ t : ℝ, (1+‖t‖)^(J+N)*‖(𝓕 g) t‖ := by
  have hiN := AnalyticBridge.schwartz_fourier_one_plus_integrable g (J+N)
  rw [← integral_const_mul]
  apply (setIntegral_mono_on ((AnalyticBridge.schwartz_fourier_one_plus_integrable g J).const_mul _).integrableOn hiN.integrableOn (measurableSet_lt measurable_const continuous_norm.measurable) ?_).trans
    (setIntegral_le_integral hiN (Filter.Eventually.of_forall (by intro t; positivity)))
  intro t ht
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (show R^N ≤ (1+‖t‖)^N from pow_le_pow_left₀ hR.le (by grind) N) (by positivity)
    _ = _ := by ring
