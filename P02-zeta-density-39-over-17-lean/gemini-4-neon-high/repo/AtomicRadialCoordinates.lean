module
public import FiniteCubicBasics
public import GuthMaynard.Improvement.RetainedRadialAssembly

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped FourierTransform ContDiff
namespace GuthMaynard.Improvement.AtomicCubic

abbrev ratioFourierProduct := ratioFourierProductF
abbrev spatialCubicMode := spatialCubicModeF

theorem ratio_fourier_measurable {F : ℝ → ℂ} (hF : Continuous F) : Measurable (ratioFourierProduct F) :=
  ratioFourierProductF_measurable hF

theorem ratio_fourier_bound {F : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ ξ, ‖F ξ‖ ≤ M) (p : ℝ × ℝ) : ‖ratioFourierProduct F p‖ ≤ M^3 :=
  ratioFourierProductF_bound hM hb p

theorem spatialCubicMode_radial {a : ℝ → ℂ} (ha : ∀ x, x ≤ 0 → a x = 0)
    (F : ℝ → ℂ) (L : ℝ) (m : ℤ × (ℤ × ℤ)) (r v y : ℝ) :
    (r:ℂ)^2*spatialCubicMode a F L m (r*v) (r*y) r =
      radialAmplitude a v y r*phase (-L*((m.1:ℝ)*v+(m.2.1:ℝ)*y+(m.2.2:ℝ))*r)*ratioFourierProduct F (v,y) :=
  spatialCubicModeF_radial ha F L m r v y

theorem spatialCubicMode_radial_integrals {a : ℝ → ℂ} (ha : ∀ x, x ≤ 0 → a x = 0)
    (F : ℝ → ℂ) (L : ℝ) (m : ℤ × (ℤ × ℤ)) :
    (∫ r, ∫ x₁, ∫ x₂, spatialCubicMode a F L m x₁ x₂ r) =
      ∫ r, ∫ v, ∫ y, radialAmplitude a v y r*
        phase (-L*((m.1:ℝ)*v+(m.2.1:ℝ)*y+(m.2.2:ℝ))*r)*ratioFourierProduct F (v,y) :=
  spatialCubicModeF_radial_integrals ha F L m

end GuthMaynard.Improvement.AtomicCubic
