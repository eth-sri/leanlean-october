module

public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.GFFStructure.OffCenterDecomposition
public import DOZZ.Brownian.Williams.Disintegration
public import DOZZ.Brownian.BrownianFirstHitReversalLaw
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Brownian.Williams.MaximumGeometry

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν γ : ℝ} (z : ℂ) {M : Ω → Measure ℂ}

/-- The full moment formula is exactly Gamma times the unit-volume moment, including the
normalization. This algebra does not divide by Gamma at a totalized pole. -/
theorem residue_structureConstant_eq_unitVolume (μ a b c : ℝ) :
    structureConstant P M γ μ a b c =
      μ ^ (-sExp γ a b c) * Real.Gamma (sExp γ a b c) *
        unitVolumeStructureConstant P M γ a b c := by
  unfold structureConstant unitVolumeStructureConstant
  ring

theorem localSingularMass_aemeasurable {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (hM : IsGMCOf P X γ M) {F : ℂ → ℝ} (hF : Measurable F) (α : ℝ) :
    AEMeasurable (localSingularMass M F z γ α) P := by
  classical
  exact (Measure.measurable_lintegral (by
      apply Measurable.ite Metric.isOpen_ball.measurableSet
      · measurability
      fun_prop)).comp_aemeasurable
    (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM)

/-- The pin variance is strictly positive throughout the compact-center geometry of the
one-insertion tail estimate. -/
theorem offCenter_pin_variance_pos (hz : 2 ≤ ‖z‖) :
    0 < 2 * Real.log ‖z‖ := by
  bound

/-- Reverse a stopped prefix and recenter it at its marked maximum. -/
def reverseMarkedSegment (z : ℝ × StoppedBrownianPath) :
    ℝ × StoppedBrownianPath :=
  (z.1, z.2.1, ⟨fun t => z.2.2 (z.2.1 - min t z.2.1) - z.1, by fun_prop⟩)

theorem measurable_reverseMarkedSegment : Measurable reverseMarkedSegment := measurable_fst.prodMk (measurable_snd.fst.prodMk
                                                                         (continuous_brownianPath_reverse_recenter.measurable.comp
                                                                           ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd)))

theorem reverse_firstHitSegment (m : ℝ) (p : BrownianPath) :
    reverseMarkedSegment (m, positiveDriftFirstHitSegment ν m p) =
      (m, reversedPositiveFirstHitSegment ν m p) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply ContinuousMap.ext
  intro t
  change (driftedBrownianPath ..)
      (min (firstPassageTime .. -
        min t (firstPassageTime ..))
        _) - m = _
  rw [min_eq_left  tsub_le_self ]
  rfl

theorem measurable_lastExitSegment_joint :
    Measurable  fun z : ℝ × BrownianPath => negativeConditionedLastExitSegment z.1 z.2  := measurable_negativeLastExitTime_joint.prodMk
                                                                                       (continuous_stopBrownianPath.measurable.comp
                                                                                         (measurable_negativeLastExitTime_joint.prodMk measurable_snd))

/-- The maximum, reversed lifetime-marked prefix and conditioned future of one Brownian path. -/
def williamsReversedMark (ν : ℝ) (p : BrownianPath) :
    (ℝ × StoppedBrownianPath) × BrownianPath :=
  (reverseMarkedSegment
    (driftedBrownianMaximum ν p, brownianPreMaximumSegment ν p),
      brownianPostMaximumPath ν p)

theorem williamsReversedMark_aemeasurable {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) (hν : 0 < ν) : AEMeasurable (williamsReversedMark ν) P :=
  (measurable_reverseMarkedSegment.comp_aemeasurable
    ((aemeasurable_driftedBrownianMaximum hν hB).prodMk
      (aemeasurable_brownianPreMaximumSegment hν hB))).prodMk
        (aemeasurable_brownianPostMaximumPath hν hB)

end DOZZ.Proofs
