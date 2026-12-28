module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.Moments.InversionCircleFamily
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.Moments.ExactScaleLimit
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.Moments.RegularizedScale
public import DOZZ.GMC.Assembly.AdmissibleGMC

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

/-- Every measurable-set evaluation of an arbitrary `IsGMCOf` version is a.e. measurable.
The measurable modification is supplied by the weak-limit measurable-version theorem. -/
theorem gmc_set_mass_aemeasurable_of_isGMCOf
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (A : Set ℂ) (hA : MeasurableSet A) :
    AEMeasurable (fun ω => M ω A) P := by
  obtain ⟨N, hNmeas, _hNfinite, hMN⟩ :=
    equatorGFF_GMC_measurable_version hX hγ hγ2 hM
  apply ((Measure.measurable_coe hA).comp hNmeas).aemeasurable.congr
  filter_upwards [hMN] with ω hω
  grind

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Admissibility depends on measurability, centered Gaussian laws and the covariance kernel. -/
theorem isAdmissibleLogRegularization_of_covariance_eq {U : Set ℂ} {dens : ℂ → ℝ} {ε₀ : ℝ} {Y Z : Ω → ℝ → ℂ → ℝ} (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hm : ∀ ε, Measurable (fun q : Ω × ℂ => Z q.1 ε q.2)) (hg : ∀ n (q : Fin n → ℝ × ℂ), (∀ i, 0 < (q i).1 ∧ (q i).1 ≤ ε₀) →
      IsCenteredJointlyGaussian P (fun ω i => Z ω (q i).1 (q i).2)) (hc : ∀ ε δ x y, gaussianCovariance P (fun ω => Z ω ε x) (fun ω => Z ω δ y) =
      gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω δ y)) :
    IsAdmissibleLogRegularization P U dens ε₀ Z := by
  refine
    { measurableAtScale := hm
      openChart := hY.openChart
      densityContinuous := hY.densityContinuous
      densityPositive := hY.densityPositive
      cutoffPositive := hY.cutoffPositive
      gaussian := hg
      covarianceBound := ?_
      coarseVarianceBound := ?_
      coarseMixedBound := ?_
      offDiagonalLimit := ?_
      fixedCoarseLimit := ?_ }
  · simpa only [hc] using hY.covarianceBound
  · simpa only [gaussianVariance, hc] using hY.coarseVarianceBound
  · simpa only [hc] using hY.coarseMixedBound
  · simpa only [hc] using hY.offDiagonalLimit
  · simpa only [hc] using hY.fixedCoarseLimit

theorem gmc_test_integral_aemeasurable_of_support {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {K : Set ℂ} (hK : MeasurableSet K) (hKunit : ∀ x ∈ K, ‖x‖ ≤ 1) {f : BoundedContinuousFunction ℂ ℝ} (hfzero : ∀ x, x ∉ K → f x = 0) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  obtain ⟨Xc, hXc, hMlim⟩ := hM.2
  have hcut (n : ℕ)  :=
    regularizedGMC_test_integral_aemeasurable hX hXc γ n hK f.continuous.measurable hKunit hfzero
  exact ((hMlim f).comp
tendsto_natCast_atTop_atTop).aemeasurable hcut

end DOZZ.Proofs
