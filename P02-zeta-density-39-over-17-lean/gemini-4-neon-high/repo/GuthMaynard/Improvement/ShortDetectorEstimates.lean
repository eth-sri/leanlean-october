module
public import GuthMaynard.Improvement.ShortDetectorGamma
public import GuthMaynard.Improvement.ShortDetectorMellin
public import MathCollab.Density.DetectorEstimates

@[expose] public section
set_option autoImplicit false
noncomputable section
open Complex MeasureTheory Set Filter MathCollab.Density
open scoped Topology
namespace GuthMaynard.Improvement

theorem short_continuous_Gamma_detector_strip {a : ℝ} (ha : -(1/2 : ℝ) ≤ a) (ha' : a < 0) :
    Continuous (fun t : ℝ => Complex.Gamma ((a : ℂ)+(t : ℂ)*Complex.I)) := by
  refine continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_Gamma _ fun m he => ?_).comp (by fun_prop)
  have hre := congrArg Complex.re he
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero,
    Complex.neg_re, Complex.natCast_re] at hre
  by_cases hm : m = 0
  · subst m; norm_num at hre; linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    linarith

theorem short_uniform_detector_gamma_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 9/13 ≤ β → β ≤ 1 →
      Integrable (fun t : ℝ => Complex.Gamma (((1/2-β : ℝ) : ℂ)+(t : ℂ)*Complex.I)) ∧
      Integrable (fun t : ℝ => (1+|t|)*
        ‖Complex.Gamma (((1/2-β : ℝ) : ℂ)+(t : ℂ)*Complex.I)‖) ∧
      (∫ t : ℝ, (1+|t|)*
        ‖Complex.Gamma (((1/2-β : ℝ) : ℂ)+(t : ℂ)*Complex.I)‖) ≤ C := by
  have hmajor : Integrable (fun t => 2*detectorGammaMajorant t) :=
    integrable_detectorGammaMajorant.const_mul 2
  have hnonneg : 0 ≤ ∫ t : ℝ, 2*detectorGammaMajorant t :=
    integral_nonneg (fun t => by dsimp [detectorGammaMajorant]; positivity)
  refine ⟨(∫ t : ℝ, 2*detectorGammaMajorant t)+1, by linarith, fun β hβ hβ' => ?_⟩
  let g := fun t : ℝ => Complex.Gamma (((1/2-β : ℝ) : ℂ)+(t : ℂ)*Complex.I)
  have hg : Continuous g := short_continuous_Gamma_detector_strip (by linarith) (by linarith)
  have hbound : ∀ t : ℝ, (1+|t|)*‖g t‖ ≤ 2*detectorGammaMajorant t := fun t => by
    have ha : 0 < β-1/2 := by linarith
    have h := short_detector_gamma_bound ha (show β-1/2 ≤ 1/2 by linarith) t
    rw [show -(β-1/2)=1/2-β by ring] at h
    have hc : 12/(β-1/2) ≤ 96 := (div_le_iff₀ ha).mpr (by linarith)
    have hh : ‖g t‖ ≤ 96*(1+|t|)*Real.exp (-|t|) :=
      h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
    dsimp [detectorGammaMajorant]
    convert mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+|t| by positivity) using 1; ring
  have hw : Integrable (fun t : ℝ => (1+|t|)*‖g t‖) :=
    hmajor.mono' (by fun_prop : Continuous fun t => (1+|t|)*‖g t‖).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hbound t)
  exact ⟨hw.mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by nlinarith [abs_nonneg t, norm_nonneg (g t)]),
    hw, (integral_mono hw hmajor hbound).trans (by linarith)⟩

theorem short_integrable_detectorKernel_right {ρ : ℂ} {X Y : ℝ}
    (hY : 0 < Y) (hρ : 9/13 ≤ ρ.re) :
    Integrable (fun t : ℝ => detectorKernel ρ X Y (((1/2 : ℝ) : ℂ)+(t : ℂ)*I)) :=
  integrable_detectorKernel_right_of hY (by linarith)

theorem short_integrable_detectorKernel_left {ρ : ℂ} {X Y : ℝ}
    (hY : 0 < Y) (hβ : 9/13 ≤ ρ.re) (hβ' : ρ.re ≤ 1) :
    Integrable (fun t : ℝ => detectorKernel ρ X Y (((1/2-ρ.re : ℝ) : ℂ)+(t : ℂ)*I)) :=
  integrable_detectorKernel_left_of hY
    (short_continuous_Gamma_detector_strip (by linarith) (by linarith))
    (short_uniform_detector_gamma_mass.choose_spec.2 ρ.re hβ hβ').2.1

theorem short_tendsto_detector_horizontal_integral {ρ : ℂ} {X Y ε : ℝ}
    (hY : 1 ≤ Y) (hβ : 9/13 ≤ ρ.re) (hβ' : ρ.re ≤ 1) (hε : |ε| = 1) :
    Tendsto (fun R : ℝ => ∫ u in (1/2-ρ.re)..(1/2 : ℝ),
      detectorKernel ρ X Y ((u : ℂ)+((ε*R : ℝ) : ℂ)*I)) atTop (𝓝 0) :=
  tendsto_detector_horizontal_integral_of hY (by linarith) hβ' hε

end GuthMaynard.Improvement
