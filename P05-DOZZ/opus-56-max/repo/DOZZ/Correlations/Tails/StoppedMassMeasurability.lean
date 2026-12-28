module

public import DOZZ.Correlations.Tails.WilliamsPolarSplit
public import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

def stoppedReflectionIntegrand (γ : ℝ)
    (z : (ℝ≥0 × (BrownianPath × BrownianPath)) × ℝ) : ℝ≥0∞ :=
  if -(z.1.1 : ℝ) ≤ z.2 then
    ENNReal.ofReal (Real.exp (γ * reflectionPairValue z.1.2 z.2)) else 0

/-- Sum finite restrictions to disjoint shells, so the code is measurable on all input measures. -/
def stoppedReflectionMassCode (γ : ℝ)
    (z : (ℝ≥0 × (BrownianPath × BrownianPath)) × Measure ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ∫⁻ s, stoppedReflectionIntegrand γ (z.1,s)
    ∂(finiteRestrictionOnSet (translationShell n) z.2 : Measure ℝ)

variable (γ : ℝ)

theorem measurable_stoppedReflectionMassCode :
    Measurable (stoppedReflectionMassCode γ) := by
  apply Measurable.tsum
  intro n
  exact (measurable_lintegral_finiteMeasure_parameter
(show Measurable _ by
  exact Measurable.ite (measurableSet_le measurable_fst.fst.coe_nnreal_real.neg measurable_snd)
     ((measurable_uncurry_reflectionPairValue.comp
(measurable_fst.snd.prodMk measurable_snd : Measurable
_)).const_mul γ).exp.ennreal_ofReal  measurable_const)).comp (measurable_fst.prodMk
    ((measurable_finiteRestrictionOnSet (measurableSet_translationShell n)).comp measurable_snd))

/-- On locally finite measures the measurable code is the literal stopped reflection integral. -/
theorem stoppedReflectionMassCode_eq {τ : ℝ≥0} {B : BrownianPath × BrownianPath} {Z : Measure ℝ} (hfin : ∀ a b , Z (Icc a b) < ⊤) :
    stoppedReflectionMassCode γ ((τ,B),Z) = stoppedReflectionMass γ τ B Z := by
  have hshell n  :=
    lt_of_le_of_lt (measure_mono (translationShell_subset_window n)) (hfin ..)
  exact (lintegral_eq_tsum_finiteRestrictionOnSet_translationShell _ hshell).symm

end DOZZ.Proofs
