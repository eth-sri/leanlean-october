module

public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp
import DOZZ.GMC.WeightedCutoff.Bound
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.Brownian.Lateral.ReflectionJointLaw
public import DOZZ.Statements.GMC.GmcRootedMeasure
import DOZZ.GFFStructure.CircleCovariance
import DOZZ.GMC.Assembly.AdmissibleGMC
import DOZZ.GFFStructure.CircleVersion
import DOZZ.GMC.Construction.GMCGeneralTiltLimit
import DOZZ.GMC.SharpMoments.ReverseJensen
import DOZZ.GMC.Construction.RootedIdentity
import DOZZ.GMC.Construction.GMCIntensityAdapter
import DOZZ.Brownian.TwoSided.TwoSidedReflectionMassMomentRange
import DOZZ.Brownian.Reflection.MomentAssembly
import DOZZ.GMC.Moments.RhoMoment
import DOZZ.GMC.Moments.InversionKernelLaw
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.Roots.ChargeGeometry

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal Distributions

namespace DOZZ

/-- A class of measurable real weights with common open-neighborhood regularity, positivity at the
center, and uniform global/local bounds. The derivative bound is on a smaller closed ball whose
points lie inside the `ContDiffOn` domain, so `fderiv` cannot use its zero junk at a boundary. -/
def UniformPositiveC1Family (K : Set ℂ) (Family : ℂ → Set (ℂ → ℝ))
    (radius supBound derivBound lowerBound : ℝ) : Prop :=
  0 < radius ∧ 0 ≤ supBound ∧ 0 ≤ derivBound ∧ 0 < lowerBound ∧
    ∀ z ∈ K, ∀ F ∈ Family z, Measurable F ∧
      (∀ x, 0 ≤ F x ∧ |F x| ≤ supBound) ∧ lowerBound ≤ F z ∧
        ContDiffOn ℝ 1 F (Metric.ball z (2 * radius)) ∧
        ∀ w ∈ Metric.closedBall z radius, ‖fderiv ℝ F w‖ ≤ derivBound

/-- The local singular mass at a center. The open unit ball is the source's insertion domain.
The extended-real power retains the source's infinite singularity at the center for `γα > 0`. -/
def localSingularMass {Ω : Type*} (M : Ω → Measure ℂ)
    (F : ℂ → ℝ) (z : ℂ) (γ α : ℝ) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact ∫⁻ x, (if x ∈ Metric.ball z 1 then
    ENNReal.ofReal (F x) *
      ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * α) else 0) ∂M ω

/-- The tail exponent of [KRV, Lemma 7.1] used below is `reflectionExponent`. -/
def oneInsertionMomentCeiling (γ α : ℝ) : ℝ :=
  min (reflectionExponent γ α + 2 / γ ^ 2) (4 / γ ^ 2)

def oneInsertionErrorCeiling (γ α : ℝ) : ℝ :=
  (oneInsertionMomentCeiling γ α - reflectionExponent γ α) /
    (1 + oneInsertionMomentCeiling γ α)

/-- The exact coefficient in the one-insertion tail of [KRV, Lemma 7.1] (erratum K17, see
docs/ERRATA-AND-DEVIATIONS.md): the domain has `‖z‖ ≥ 2`, so the background factor is `‖z‖`, not
`normPlus z`. -/
def oneInsertionTailCoefficient (γ α : ℝ) (z : ℂ)
    (Fz Rbar : ℝ) : ℝ :=
  Real.rpow ‖z‖ (-4 * α * (Q γ - α)) *
    Real.rpow Fz (reflectionExponent γ α) * Rbar

/-- The loss in the one-point tail error used by the two-insertion sum estimate. -/
def twoInsertionPointLoss (γ α αother : ℝ) : ℝ :=
  min (oneInsertionErrorCeiling γ α)
    (min ((Q γ - αother) / γ) (1 / 2 : ℝ))

/-- The improved exponent available to the two-insertion sum tail. -/
def twoInsertionTailCeiling (γ α2 α3 : ℝ) : ℝ :=
  min (reflectionExponent γ α2 + twoInsertionPointLoss γ α2 α3)
    (reflectionExponent γ α3 + twoInsertionPointLoss γ α3 α2)

def bridgeMultiplicity (α2 α3 : ℝ) : ℝ :=
  if α2 = α3 then 4 else 2

/-- With strict weighted-moment slack, cutoff weighted masses obey the local scaling bound
uniformly over compact center sets and compact parameter sets. See [KRV, §7.2] and
[KRV, (annulus)]. -/
theorem equatorGFF_GMC_weighted_cutoff_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {T : Set (ℝ × ℝ)} (hT : IsCompact T) (hTadm : ∀ t ∈ T, t.1 < Q γ ∧ 0 < t.2 ∧
      t.2 < min (4 / γ ^ 2) (2 / γ * (Q γ - t.1))) {K : Set ℂ} (hK : IsCompact K) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ C , 0 < C ∧ ∀ t ∈ T, ∀ z ∈ K, ∀ δ R ,
      0 < δ → δ ≤ R → R ≤ r₀ →
       ∫⁻ ω,
        ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω) t.2 ∂P  ≤
        ENNReal.ofReal (C * Real.rpow R
          (γ * (Q γ - t.1) * t.2 - γ ^ 2 * t.2 ^ 2 / 2)) := by apply DOZZ.Proofs.equatorGFF_GMC_weighted_cutoff_bound <;> assumption

end DOZZ
