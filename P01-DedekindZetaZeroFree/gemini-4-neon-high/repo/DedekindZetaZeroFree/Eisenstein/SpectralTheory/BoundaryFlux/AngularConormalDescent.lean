module

public import DedekindZetaZeroFree.Adeles.Quotients.CuspFrames.CoveredLifts
public import DedekindZetaZeroFree.Adeles.Quotients.CuspFrames.Definitions
public import DedekindZetaZeroFree.Eisenstein.ConstantTerms.FiniteLevelFlowJets
public import DedekindZetaZeroFree.HarmonicAnalysis.Haar.AdelicQuotients.CompactCoreAndFiniteVolume
public import DedekindZetaZeroFree.HarmonicAnalysis.Haar.QuotientFlows.WeakDivergence

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming finite_projection → finite_projection
open _root_.DedekindZetaZeroFree.KPBoundedCuspFrames renaming rationalHom_product → rationalHom_product
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming projective_action_mk → projective_action_mk
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming projective_action_mul → projective_action_mul
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames renaming insertion_commutes → insertion_commutes
namespace DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

 theorem normalRadial_finite_right
    (c g : Cover F ζ hζ) (b : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    NormalCoefficient.normalRadial c (g * b.val) =
      NormalCoefficient.normalRadial c g := by
  simp only [NormalCoefficient.normalRadial, mul_assoc, map_mul, finite_projection, mul_one]

 theorem continuous_core_integrable
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (f : X F ζ hζ → ℂ) (hc : Continuous f) :
    IntegrableOn f (quotientCore A P Y) R.quotientHaar := by
  let : BorelSpace (X F ζ hζ) := ⟨rfl⟩
  obtain ⟨hk,hm,hfin⟩ := TruncatedL2Geometry.quotientCore_compact_measurable_finite A R P Y hY
  let : IsFiniteMeasure (R.quotientHaar.restrict (quotientCore A P Y)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  obtain ⟨C,hC⟩ := hk.bddAbove_image hc.norm.continuousOn
  apply memLp_one_iff_integrable.mp
  apply MemLp.of_bound hc.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hm] with x hx
  exact hC ⟨x,hx,rfl⟩

end DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes

end
