module
public import GuthMaynard.Improvement.RadialDecay
public import GuthMaynard.Improvement.CubicTimeMeasure

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped FourierTransform ContDiff
namespace GuthMaynard.Improvement

def radialKernel (a : ℝ → ℂ) (L : ℝ) (m : ℤ × (ℤ × ℤ)) (p : ℝ × ℝ) : ℂ :=
  ∫ r, radialAmplitude a p.1 p.2 r*phase (-L*((m.1:ℝ)*p.1+(m.2.1:ℝ)*p.2+(m.2.2:ℝ))*r)
def ratioFourierProductF (F : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  F (-mellinFrequency p.1)*F (mellinFrequency p.1-mellinFrequency p.2)*F (mellinFrequency p.2)
def ratioFourierProduct (μ : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ratioFourierProductF (𝓕 (fun t => (μ t:ℂ))) p
def radialDiscard (a : ℝ → ℂ) (μ : ℝ → ℝ) (L H : ℝ) (m : ℤ × (ℤ × ℤ)) (p : ℝ × ℝ) : ℂ :=
  if H < |L*((m.1:ℝ)*p.1+(m.2.1:ℝ)*p.2+(m.2.2:ℝ))| then radialKernel a L m p*ratioFourierProduct μ p else 0

theorem radialKernel_measurable {a : ℝ → ℂ} (ha : Measurable a) (L : ℝ) (m : ℤ × (ℤ × ℤ)) :
    Measurable (radialKernel a L m) := by
  have hp := phase_measurable
  have hh : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      radialAmplitude a z.1.1 z.1.2 z.2*phase (-L*((m.1:ℝ)*z.1.1+(m.2.1:ℝ)*z.1.2+(m.2.2:ℝ))*z.2)) := by
    unfold radialAmplitude
    fun_prop
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem ratioFourierProductF_measurable {F : ℝ → ℂ} (hF : Continuous F) : Measurable (ratioFourierProductF F) := by
  unfold ratioFourierProductF mellinFrequency
  fun_prop

theorem ratioFourierProductF_bound {F : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ ξ, ‖F ξ‖ ≤ M) (p : ℝ × ℝ) : ‖ratioFourierProductF F p‖ ≤ M^3 := by
  unfold ratioFourierProductF
  simp only [norm_mul]
  calc _ ≤ M*M*M := by gcongr <;> exact hb _
    _ = _ := by ring

theorem time_fourier_continuous {μ : ℝ → ℝ} (hi : Integrable μ) :
    Continuous (𝓕 (fun t => (μ t:ℂ))) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
    (Complex.ofRealCLM.integrable_comp hi)

theorem ratioFourierProduct_measurable {μ : ℝ → ℝ} (hi : Integrable μ) : Measurable (ratioFourierProduct μ) :=
  ratioFourierProductF_measurable (time_fourier_continuous hi)

theorem ratioFourierProduct_bound {μ : ℝ → ℝ} (hm : Measurable μ) (h0 : ∀ t, 0 ≤ μ t)
    (hi : Integrable μ) (p : ℝ × ℝ) : ‖ratioFourierProduct μ p‖ ≤ (∫ t, μ t)^3 :=
  ratioFourierProductF_bound (integral_nonneg h0) (time_fourier_norm_le_mass hm h0 hi) p

end GuthMaynard.Improvement
