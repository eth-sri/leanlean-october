module

public import DOZZ.Correlations.Symmetry.InversionSwap
public import DOZZ.GMC.Construction.GMCVertexTiltInputs
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Correlations.Tails.ParameterIntegralLimit
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.FieldChaosNegativePower
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import DOZZ.Correlations.SeparatedTail.SingularLimit
import DOZZ.Correlations.SeparatedTail.MixedMoment
public import DOZZ.GMC.SharpMoments.WeightedLocalRange
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Joint variance is the quadratic form of the full raw covariance matrix. -/
theorem vertex_variance_expansion {I : Type*} [Fintype I] {L : I → Ω → ℝ} (hL : ∀ i, MemLp (L i) 2 P) (a : I → ℝ) :
    gaussianVariance P (fun ω => ∑ i, a i * L i ω) =
      ∑ i, ∑ j, a i * a j * gaussianCovariance P (L i) (L j) := by
  classical
  let Z i ω := a i * L i ω
  have hm i : MemLp (Z i) 2 P := (hL i).const_mul _
  change gaussianCovariance P (fun ω => ∑ i, Z ..) (fun ω => ∑ i, Z ..) = _
  rw [gaussianCovariance_finset_sum_right Z Finset.univ (memLp_finsetSum Finset.univ fun i _ => hm i) fun i _ => hm i]
  apply Finset.sum_congr rfl
  intro i _
  rw [DOZZ.Assembly.gaussianCovariance_comm,
    gaussianCovariance_finset_sum_right Z Finset.univ (hm i) fun j _ => hm j]
  apply Finset.sum_congr rfl
  intro j _
  unfold gaussianCovariance
  grind [integral_const_mul]

/-- Sharp marginal moments make the singular masses finite almost surely. -/
theorem separatedTail_weighted_mass_ae_finite {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {α a : ℝ} (hα : α < Q γ) (ha : 0 < a) (hrange : a < min (4/γ^2) (reflectionExponent γ α)) (z : ℂ) :
    ∀ᵐ ω ∂P, weightedGmcBallMass γ (M ω) α z 1 ≠ ⊤ := (ae_lt_top' ((gmc_weighted_mass_aemeasurable hX hγ hγ2 hM α z 1).pow_const a) ((equatorGFF_GMC_weighted_local_moment_range hX hγ hγ2 hM hα ha z 1 (by norm_num)).mpr (by
                                                                             grind [reflectionExponent])).ne).mono fun ω hω => (ENNReal.rpow_eq_top_iff_of_pos ha).not.mp hω.ne

end DOZZ.Proofs
