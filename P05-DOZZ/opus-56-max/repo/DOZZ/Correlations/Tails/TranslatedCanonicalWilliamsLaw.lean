module

public import DOZZ.Correlations.Tails.OriginPolarMass
public import DOZZ.Correlations.Tails.TranslatedLateralLaw
public import DOZZ.Correlations.Tails.WilliamsPolarMassLaw
import DOZZ.Correlations.Tails.TranslatedField
import DOZZ.Correlations.Tails.TranslatedPolar
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Correlations.Tails.TranslatedRadialProjection
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The genuine translated equator chaos has the exact `exp(γ M) J_M` law. The reference
functional is measurable on all inputs and equals the literal last-cut mass
`DOZZ.twoSidedReflectionCutMass` on locally finite lateral measures. The exponential level,
conditioned copies and lateral law are independent. -/
theorem translated_canonical_williams_mass_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2)) (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) {z : ℂ} {γ α : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hα : α < Q γ) {N : Ω → Measure ℂ} (hN : IsGMCOf P (translatedField X Xc z) γ N) {Qν : Measure BrownianPath} (hQν : IsNegativeConditionedBrownianLaw (Q γ - α) Qν) :
    let Uc := fun ω x r => Xc ω (z+x) r - Xc ω z 0
    let Z := fun ω => lateralProjectedGMC γ (originRadialPath Uc ω) (N ω)
    P.map (localSingularMass N (fun _ => 1) 0 γ α) =
      (((((brownianMaximumReferenceLaw (Q γ - α)).prod Qν).map
        (fun v => (v.1, negativeConditionedLastExitSegment v.1 v.2))).prod Qν).prod
          (P.map Z)).map (williamsMassFunctional γ) := by
  let Uc ω x r := Xc ω (z+x) r - Xc ω z 0
  let A := originRadialPath Uc
  let D ω := radialPositiveHalf (A ω)
  let Z ω := lateralProjectedGMC γ (A ω) (N ω)
  have hU := translated_field_isEquatorGFF hX hc z
  have hcU := translated_field_circleAverage hX hc z
  have hcontU := translated_circle_continuous hcont z
  have hA := originRadialPath_aemeasurable hcU hcontU
  have hD  := continuous_radialPositiveHalf.measurable.comp_aemeasurable hA
  have hZ := translated_lateral_isLateralGMCOf hX hc hm hcont hγ hγ2 hN
  have hmass :  localSingularMass N (fun _ => 1) 0 γ α  =ᵐ[P]
       fun ω => ∫⁻ t,  if 0 < t then ENNReal.ofReal
        (Real.exp (γ * (D ω (Real.toNNReal t) - (Q γ - α) * t))) else 0  ∂Z ω  := by
    filter_upwards [ show ∀ᵐ ω ∂P, localSingularMass N _ 0 γ α ω = ∫⁻ t,  if 0 < t then ENNReal.ofReal _ else 0  ∂lateralProjectedGMC γ (A ω) _ by
        filter_upwards [gmc_singleton_mass_eq_zero_ae P _
          (translated_field_isEquatorGFF hX hc z) γ hγ hγ2 N hN 0] with ω hω
        exact origin_singular_mass_polar hω ] with ω hω
    rw [hω]
    apply lintegral_congr
    intro t
    by_cases ht : 0 < t
    · rw [ite_eq_left ht, ite_eq_left ht]
      have he : D ω (Real.toNNReal t) = A ω t := by
        change A ω ((_ : ℝ≥0) : ℝ) = _
        rw [Real.coe_toNNReal t ht.le]
      grind
    grind
  rw [Measure.map_congr hmass]
  exact williams_polar_mass_law γ hD (radialPositiveHalf_map_isBrownian hA (originRadialPath_isBrownian hU hcU hcontU).1) hZ ((lateralProjectedGMC_indep hU hcU γ (by fun_prop) hcontU hγ hγ2 hN).comp continuous_radialPositiveHalf.measurable measurable_id) (sub_pos.mpr hα) hQν

end DOZZ.Proofs
