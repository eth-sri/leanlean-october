module

public import DOZZ.Correlations.Tails.TranslatedRadialProjection
public import DOZZ.Brownian.Lateral.ReflectionJointLaw
public import DOZZ.Brownian.Lateral.AnnularMeasureLaw
public import DOZZ.Brownian.Lateral.LocalIntensity
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Correlations.Tails.TranslatedField
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Complex.ComplexPolydisc

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DOZZ.Proofs

/-- The translated projection has stationarity, reflection, intensity and a genuine source
witness, with the literal off-center radial circle process. -/
theorem translated_lateral_isLateralGMCOf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2)) (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) {z : ℂ} {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {N : Ω → Measure ℂ} (hN : IsGMCOf P (translatedField X Xc z) γ N) :
    IsLateralGMCOf P γ (fun ω => lateralProjectedGMC γ
      (originRadialPath (fun ω x r => Xc ω (z+x) r - Xc ω z 0) ω) (N ω)) := by
  let Uc ω x r := Xc ω (z+x) r - Xc ω z 0
  have hU := translated_field_isEquatorGFF hX hc z
  have hcU := translated_field_circleAverage hX hc z
  have hmU := translated_circle_jointMeasurable hm z
  have hcontU := translated_circle_continuous hcont z
  refine ⟨hγ, hγ2, hX.1, lateralProjectedGMC_aemeasurable (γ := γ) (originRadialPath_aemeasurable hcU hcontU) (equatorGFF_GMC_aemeasurable hU hγ hγ2 hN) hN.1, ae_lateralProjectedGMC_interval_ne_top   _ hN.1,
     lateralProjectedGMC_translation_law P _ Uc hU hcU hmU hcontU
γ hγ hγ2 N hN , ?_, ?_, ⟨translatedField X Xc z, N, (translated_radial_sourceProjection hm hcont z hX hc hγ hγ2 hN).1⟩⟩
  · apply lateralProjectedGMC_reflection_law <;> assumption
  grind [lateralProjectedGMC_interval_intensity]

end DOZZ.Proofs
