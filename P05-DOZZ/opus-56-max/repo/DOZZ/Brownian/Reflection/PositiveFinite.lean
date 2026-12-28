module

public import DOZZ.Brownian.LastExitShiftLaw
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.LateralTranslation
public import DOZZ.Statements.Correlations.ComplexifyNCharges
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Brownian.ReflectionExponentBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
public import DOZZ.Brownian.Reflection.Moments
import DOZZ.Brownian.Coupling.GridIdentification
import DOZZ.Brownian.LateralUnitBlock.LateralInverse
import DOZZ.Brownian.Reflection.Entrance
import DOZZ.Brownian.Reflection.MassBlocks
import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The mass discarded by cutting the two-sided integral at the negative-side last exit. -/
def twoSidedReflectionTailMass {Ω : Type*}
    (γ c : ℝ) (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Iio (-((negativeLastExitTime (B ω).2 c : ℝ))),
    ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s)) ∂Z ω

/-- Reflect and shift the lateral measure so positive times measure distance past the cut. -/
def lastExitReflectedMeasure {Ω : Type*}
    (c : ℝ) (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) : Measure ℝ :=
  (Z ω).map (fun s => -s - (negativeLastExitTime (B ω).2 c : ℝ))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → BrownianPath × BrownianPath}
  {Z : Ω → Measure ℝ}

/-- Random translation by the last-exit time, followed by reflection, preserves the lateral law
and remains independent of the negative-side path. -/
theorem lastExitReflectedMeasure_law_independent {γ : ℝ} (c : ℝ) (hB : AEMeasurable (fun ω => (B ω).2) P) (hZ : IsLateralGMCOf P γ Z) (hInd : IndepFun (fun ω => (B ω).2) Z P) :
    AEMeasurable (fun ω => lastExitReflectedMeasure c B Z ω) P ∧
      P.map (fun ω => lastExitReflectedMeasure c B Z ω) = P.map Z ∧
      IndepFun (fun ω => (B ω).2) (fun ω => lastExitReflectedMeasure c B Z ω) P := by
  let D (ω : Ω) := (B ω).2
  let T (p : BrownianPath) := (negativeLastExitTime p c : ℝ)
  let Y (ω : Ω) := (Z ω).map fun s => s + T (D ω)
  let R (μ : Measure ℝ) := μ.map fun s : ℝ => -s
  let M (ω : Ω) := R (Y ω)
  have hτ : Measurable  fun p : BrownianPath => negativeLastExitTime p c  :=
    measurable_negativeLastExitTime_joint.comp (measurable_const.prodMk measurable_id)
  have hY := lateralGMC_random_translation γ hZ hB hInd T (by fun_prop)
  have hR : Measurable R := Measure.measurable_map _ (by fun_prop)
  have hcomp ω : M ω = lastExitReflectedMeasure c B Z ω := by
    dsimp [M, R, Y, D, T, lastExitReflectedMeasure]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    grind
  exact ⟨(hR.comp_aemeasurable hY.1).congr (Filter.Eventually.of_forall hcomp), (Measure.map_congr (Filter.Eventually.of_forall fun ω => (hcomp ω).symm)).trans (((AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hY.1).symm.trans (by grind)).trans ((AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hZ.2.2.2.1).trans  hZ.2.2.2.2.2.2.1 )), (hY.2.2.comp measurable_id hR).congr (by simp)
                                                                                 (Filter.Eventually.of_forall hcomp)⟩

/-- The subunit-power increment is controlled by the derivative at the left endpoint. This is
the pointwise estimate used with the inverse moment of the retained cut mass. -/
theorem real_rpow_add_increment_le_subunit {x d p : ℝ} (hx : 0 < x) (hd : 0 ≤ d) (hp : 0 < p) (hp1 : p ≤ 1) :
    (x + d) ^ p - x ^ p ≤ p * d * x ^ (p - 1) := by
  let t := d / x
  have ht : 0 ≤ t := div_nonneg hd hx.le
  have hbern := rpow_one_add_le_one_add_mul_self (p := p) (by linarith) hp.le hp1
  calc
    _ ≤ x ^ p * (1 + p * t) - x ^ p := by
      rw [show (x + d) ^ p = x ^ p * (1 + t) ^ p by rw [show x + d = x * (1 + t) by grind, Real.mul_rpow hx.le (by positivity)]]
      gcongr
    _ = _ := by
      rw [Real.rpow_sub hx ..]
      dsimp [t]
      field_simp
      simp

/-- On the physical interval, the defining reflection moment is strictly positive and finite.
The exponent is below the lateral-chaos threshold because `α > γ/2`. -/
theorem reflectionBarR_positive_finite {γ α : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hα : γ / 2 < α ∧ α < Q γ) (hData : IsReflectionData P γ α B Z) :
    0 < reflectionBarR P γ α B Z ∧
       ∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω)
        (reflectionExponent γ α) ∂P  < ⊤ := by
  have hrange := reflectionExponent_in_subcritical_range hγ hα
  have hMoment := (show (∫⁻ ω, ENNReal.rpow _ _ ∂P) < ⊤ by
      have hq0 := hrange.2.1
      set r : ℝ := 5 / 4 with hr
      have hr0 : 0 < r := by positivity
      obtain ⟨K, c, hK, hc, C, hC, henv⟩ :=
        negativeConditioned_blockEnvelope_le_exp (r := r) _ (mul_pos hq0 hγ) hrange.1 (by grind)
      let g (n : ℕ) := ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) * C ^ ((r - 1) / r)
      let L  := ∫⁻ ω, (Z ω (Ioc 0 1)) ^ (reflectionExponent γ α) ∂P
      have hS : halfLineBlockBound (reflectionExponent γ α) L g < ⊤ := by
        refine halfLineBlockBound_lt_top hq0 (lateralGMC_interval_nonnegative_moment_finite 0 1 hData.2.1 hq0.le hrange.2.2) (fun _ => (ennreal_tsum_exp_envelope_lt_top C hK hc hC hr0 (by positivity))) fun _ => ?_
        · simp_rw [g, exp_envelope_rpow_eq  C K c hr0 hq0]
          exact ennreal_tsum_exp_envelope_lt_top C hK hc hC (mul_pos hr0 hq0) (div_nonneg (by positivity) hq0.le)
      refine lt_of_le_of_lt (twoSidedReflectionMass_rpow_lintegral_le_blockBound  γ hγ.le hq0 (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1 (lateralGMC_singleton_ae 0 hData.2.1) hData.2.2 (lateralGMC_Icc_unit_moment_le P γ _ Z hData.2.1) (by
                  intro n
                  rw [lintegral_positiveBlockEnvelope_comp hData.1.1.1]
                  exact henv (Q γ - α) le_rfl le_rfl _ hData.1.1.2 n) (by
                  intro n
                  rw [lintegral_positiveBlockEnvelope_comp hData.1.2.1.1]
                  exact henv (Q γ - α) le_rfl le_rfl _ hData.1.2.1.2 n)) (ENNReal.mul_lt_top ?_ (ENNReal.add_lt_top.mpr ⟨hS, hS⟩))
      exact ENNReal.rpow_lt_top_of_nonneg hq0.le (by norm_num))
  rcases hData with ⟨hBrownian, hLateral, _hIndependent⟩
  rcases hBrownian with ⟨⟨hB₁, _hLaw₁⟩, ⟨hB₂, _hLaw₂⟩, _hIndependentSides⟩
  rcases hLateral with ⟨_hγpos, _hγlt, _hP, hZ, hZlocal, _hTranslation,
    _hReflection, hIntensity, _hSource⟩
  have hPair  := (hB₁.prodMk hB₂).prodMk hZ
  have hLocal : ∀ᵐ ω ∂P, LocallyFiniteOnTranslationWindows (Z ω) := by
    filter_upwards [hZlocal] with ω hω
    intro n
    bound
  have hMassInput  :=
    aemeasurable_reflectionMassInput_map_of_locallyFinite γ hPair hLocal
  have hMass : AEMeasurable (twoSidedReflectionMass γ B Z) P := by
    change AEMeasurable (fun ω => twoSidedReflectionMassInput γ (_, _)) P
    fun_prop
  have htoRealPos  :=
    ENNReal.toReal_pos (ne_of_gt (by
      have hIntensity : 0 < ∫⁻ ω, Z ω _ ∂P := (by
                     rw [hIntensity 0 1 (by norm_num)]
                     positivity)
      have hp : 0 < (reflectionExponent γ α) := (reflectionExponent_in_subcritical_range hγ hα).2.1
      let V (ω : Ω) := Z ω (Set.Ioc 0 1)
      have hV : AEMeasurable V P :=
        (Measure.measurable_coe measurableSet_Ioc).comp_aemeasurable hZ
      let Vm  := hV.mk V
      have hVtoVm : V =ᵐ[P] Vm := hV.ae_eq_mk
      let S  := {ω | 0 < Vm ω}
      have hSpos : 0 < P S := by
        rw [← show Function.support Vm = S by
            ext ω
            simp [S]]
        exact (lintegral_pos_iff_support hV.measurable_mk).mp (by
            grind [lintegral_congr_ae])
      let F (ω : Ω) := ENNReal.rpow (twoSidedReflectionMass γ B Z ω) ((reflectionExponent γ α) : ℝ)
      have hF : AEMeasurable F P := ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hMass
      let Fm  := hF.mk F
      exact ((lintegral_pos_iff_support hF.measurable_mk).2 (lt_of_lt_of_le hSpos (measure_mono_ae (by
                                                               filter_upwards [hVtoVm, hF.ae_eq_mk] with ω hVω hFω
                                                               intro hSω
                                                               have hVpositive : 0 < V ω := by grind
                                                               have hFpositive : 0 < F ω :=
                                                                 ENNReal.rpow_pos_of_nonneg (by
                                                                   let I : Set ℝ := Set.Ioc 0 1
                                                                   let f (s : ℝ) := ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s))
                                                                   let g (t : ℝ≥0) := γ * (B ω).1 t
                                                                   obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
                                                                     (nonempty_Icc.mpr (by norm_num : (0 : ℝ≥0) ≤ 1)) (show Continuous g by fun_prop).continuousOn
                                                                   let c₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (g s₀))
                                                                   have hlower : ∀ s ∈ I, c₀ ≤ f s := by
                                                                     intro s hs
                                                                     have hs0  := hs.1
                                                                     let t : ℝ≥0 := ⟨s, hs0.le⟩
                                                                     have hExp : _ ≤ _ :=
                                                                       Real.exp_le_exp.mpr (hmin (by
                                                                         refine ⟨t.property, ?_⟩
                                                                         exact_mod_cast hs.2))
                                                                     change ENNReal.ofReal _ ≤
                                                                       ENNReal.ofReal _
                                                                     rw [show twoSidedConditionedValue B ω s = (B ω).1 t by grind [twoSidedConditionedValue]]
                                                                     gcongr
                                                                   have hIpos  :=
                                                                     lt_of_lt_of_le (ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))) (ne_of_gt hVpositive)) (by
                                                                       calc
                                                                         c₀ * Z ω I = ∫⁻ s in I, c₀ ∂Z ω := by simp
                                                                         _ ≤ ∫⁻ s in I, f s ∂Z ω := by
                                                                           apply setLIntegral_mono' measurableSet_Ioc
                                                                           assumption)
                                                                   have hfull : twoSidedReflectionMass γ B Z ω = ∫⁻ s, f s ∂_ := rfl
                                                                   have hle :  ∫⁻ s in I, f s ∂Z ω  ≤ ∫⁻ s, f s ∂Z ω := by
                                                                     rw [← lintegral_indicator measurableSet_Ioc]
                                                                     apply lintegral_mono
                                                                     intro s
                                                                     by_cases hs : s ∈ I
                                                                     · simp [I, hs]
                                                                     simp [I, hs]
                                                                   grind) (le_of_lt hp)
                                                               change Fm ω ≠ 0
                                                               grind)))).trans_eq (lintegral_congr_ae hF.ae_eq_mk).symm)) hMoment.ne
  tauto

end DOZZ.Proofs
