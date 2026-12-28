module

public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.ReflectionExponentBounds
public import Mathlib.Probability.Kernel.Composition.CompMap
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Brownian.Coupling.VectorMarkov
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Brownian.LastExitReferenceKernel
public import DOZZ.Brownian.Williams.MaximumGeometry
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GMC.SharpMoments.InverseLimit
import DOZZ.Brownian.ReflectionRLimit
import DOZZ.GMC.Construction.RootedMarkedL1Limit
import DOZZ.GMC.Construction.GMCIntensityAdapter
import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
import DOZZ.GMC.SharpMoments.InverseKahane
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Complex.ComplexPolydisc
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped NNReal ENNReal

namespace DOZZ.Proofs

/-- A rational future-coordinate constraint, vacuous at nonpositive relative times. -/
def conditionedPositiveFutureAvoidanceCoordinate (t c : ℝ≥0) (q : ℚ) : Set BrownianPath :=
  if _hq : 0 < (q : ℝ) then
    {p | c < conditionedPositiveFutureRationalEvals t p q}
  else Set.univ

/-- Strict avoidance on every positive rational future offset. -/
def conditionedPositiveFutureRationalAvoidance (t c : ℝ≥0) : Set BrownianPath :=
  ⋂ q : ℚ, conditionedPositiveFutureAvoidanceCoordinate t c q

theorem measurableSet_conditionedPositiveFutureAvoidanceCoordinate
    (t c : ℝ≥0) (q : ℚ) :
    MeasurableSet (conditionedPositiveFutureAvoidanceCoordinate t c q) := by
  by_cases hq : 0 < (q : ℝ)
  · simp only [conditionedPositiveFutureAvoidanceCoordinate, hq]
    exact measurableSet_lt measurable_const
      ((measurable_pi_apply q).comp (measurable_conditionedPositiveFutureRationalEvals t))
  simp [conditionedPositiveFutureAvoidanceCoordinate, hq]

/-- Sequence-space version of the rational future avoidance event, used in endpoint-kernel
integrals. -/
def conditionedPositiveFutureAvoidanceSequence (c : ℝ≥0) : Set (ℚ → ℝ) :=
  {y | ∀ q : ℚ, 0 < (q : ℝ) → c < y q}

variable {Ω : Type*} {t : ℝ} [MeasurableSpace Ω] {P : Measure Ω} (z ν : ℝ) (ht : 0 < t) {a : ℝ}

theorem measurable_lastExitAvoidanceFactor (c : ℝ) : Measurable (lastExitAvoidanceFactor ν c) := by
  apply Measurable.ite (by measurability)
  · have hH : Measurable  (conditionedH ν)  := by
      by_cases hzero : ν = 0
      · fun_prop
      · fun_prop
    exact (hH.comp (measurable_id.sub measurable_const)).div hH
  fun_prop

/-- Strict upper survival at positive rational times. -/
def brownianPositiveRationalBelow (a : ℝ) : Set BrownianPath :=
  ⋂ r : ℚ, if hr : 0 < (r : ℝ) then
    {q | q ⟨(r : ℝ), hr.le⟩ < a} else Set.univ

/-- Evaluation of a continuous path at rational times, with nonpositive coordinates set to time
zero. -/
def brownianPathRationalEvals (q : BrownianPath) : ℚ → ℝ :=
  fun r => q ⟨max (r : ℝ) 0, le_max_right _ _⟩

theorem measurable_brownianPathRationalEvals :
    Measurable brownianPathRationalEvals := by
  apply measurable_pi_iff.mpr
  intro r
  exact ContinuousMap.measurable_eval
    _

/-- The standard heat-kernel upper tail, expressed by its finite-interval primitive. -/
def brownianStandardHeatTail (z : ℝ) : ℝ :=
  (∫ y in Ioi (0 : ℝ), brownianHeatDensity 1 y) - ∫ y in (0 : ℝ)..z, brownianHeatDensity 1 y

/-- The upper heat-kernel tail at variance `t`. -/
def brownianHeatTail (t z : ℝ) : ℝ :=
  brownianStandardHeatTail (z / Real.sqrt t)

include ht in
theorem continuous_brownianHeatDensity :
    Continuous (brownianHeatDensity t) := by
  change Continuous fun x => if 0 < t then
   Real.exp (_ / (2 * t)) / Real.sqrt (2 * Real.pi * t) else 0
  simp only [ite_eq_left ht]
  fun_prop

/-- The spatial derivative of the standard Gaussian upper tail. -/
theorem hasDerivAt_brownianStandardHeatTail :
    HasDerivAt brownianStandardHeatTail (-brownianHeatDensity 1 z) z := by
  convert (hasDerivAt_const z (∫ y in Ioi (0 : ℝ), brownianHeatDensity 1 y)).sub
    ((continuous_brownianHeatDensity (by norm_num : (0 : ℝ) < 1)).integral_hasStrictDerivAt 0 z).hasDerivAt using 1
  · rfl
  simp

include ht

/-- Scaling the Gaussian density by its standard deviation. -/
theorem brownianHeatDensity_standard_scale :
    brownianHeatDensity 1 (z / Real.sqrt t) / Real.sqrt t = brownianHeatDensity t z := by
  simp only [brownianHeatDensity, ite_eq_left (by norm_num : (0 : ℝ) < 1), ite_eq_left ht]
  rw [show -(z / Real.sqrt t)^2 / (2 * 1) = -z^2 / (2*t) by grind, show 2 * Real.pi * t =  2 * Real.pi  * t by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  field_simp
  grind [Real.sqrt_mul]

/-- A translated heat density is integrable on the full real line. -/
theorem integrable_brownianHeatDensity_sub_const :
    Integrable (fun y  => brownianHeatDensity t (y-a)) volume := by
  have he : MeasurableEmbedding  fun y : ℝ => y + -a  :=
    (Homeomorph.addRight _).isClosedEmbedding.measurableEmbedding
  simpa only [sub_eq_add_neg, Function.comp_def] using he.integrable_map_iff.mp (by
      rw [Measure.IsAddRightInvariant.map_add_right_eq_self _]
      exact integrable_brownianHeatDensity ht)

/-- Time differentiation of a Gaussian tail with an affine moving boundary. -/
theorem hasDerivAt_brownianHeatTail_affine (b : ℝ) :
    HasDerivAt (fun u => brownianHeatTail u (a + b*u))
      (brownianHeatDensity t (a+b*t) * (a/(2*t)-b/2)) t := by
  convert  (hasDerivAt_brownianStandardHeatTail ((a+b*t)/Real.sqrt t)).comp t ((show HasDerivAt (fun u  => a+b*u) b t by convert (hasDerivAt_id t).const_mul b |>.const_add a using 1 <;> simp).div (Real.hasDerivAt_sqrt ht.ne') (by positivity))  using 1
  · rfl
  grind [brownianHeatDensity_standard_scale]

omit ht

/-- The negative-path form of the two drift inequalities: `F b t ≤ F a t ≤ F b t + (b - a) t`
for `0 ≤ a ≤ b`. -/
def NegativeEntranceFamilyOrder (F : ℝ → BrownianPath) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ t : ℝ≥0,
    F b t ≤ F a t ∧ F a t ≤ F b t + (b - a) * (t : ℝ)

/-- Every compact time set admits one finite time bound. -/
theorem compact_nonnegative_times_bounded {K : Set ℝ≥0} (hK : IsCompact K) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ K, t ≤ T := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image continuous_subtype_val.continuousOn
  refine ⟨max M 0 + 1, by positivity, ?_⟩
  intro t ht
  exact (hM (mem_image_of_mem _ ht)).trans
    (by grind)

/-- Compact-time convergence is convergence in the continuous-path carrier `BrownianPath`. -/
theorem negativeEntranceFamilyOrder_tendsto {ι : Type*} {l : Filter ι} {F : ℝ → BrownianPath} (hF : NegativeEntranceFamilyOrder F) {v : ι → ℝ} (ha : 0 ≤ a) (hv : ∀ᶠ i in l, 0 ≤ v i) (hva : Tendsto v l (𝓝 a)) :
    Tendsto (fun i => F (v i)) l (𝓝 (F a)) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  obtain ⟨T, hTpos, hT⟩ := compact_nonnegative_times_bounded hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hv, (show Tendsto (fun i => |a - v i| * T) l _ by simpa using  ((tendsto_const_nhds (x := a)).sub hva).abs.mul_const T ).eventually (gt_mem_nhds hε)] with i hi hεi
  intro t ht
  exact ((show ∀ t ∈ K, dist _ _ ≤ |a - (v i)| * T by
      intro t ht
      rw [Real.dist_eq]
      exact (show |F a t - F _ t| ≤ |a - (v i)| * t by
          rcases le_total a _ with hab | hba
          · have h := hF a _ ha hab t
            rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonpos (sub_nonpos.mpr hab)]
            linarith
          · have h := hF _ a hi hba t
            rw [abs_of_nonpos (sub_nonpos.mpr h.1), abs_of_nonneg (sub_nonneg.mpr hba)]
            linarith).trans
        (mul_le_mul_of_nonneg_left (hT t ht) (abs_nonneg _))) t ht).trans_lt hεi

/-- The canonical two-copy map on the product sample space. -/
def independentEntranceCopies {Ω : Type*} (F : ℝ → Ω → BrownianPath)
    (a : ℝ) (ω : Ω × Ω) : BrownianPath × BrownianPath :=
  (F a ω.1, F a ω.2)

/-- Transporting a characterized entrance process preserves its exact path law. -/
theorem negativeConditionedBrownianProcess_comp_measurePreserving {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} {G : Ξ → Ω} (hG : MeasurePreserving G Q P) {F : Ω → BrownianPath} (hF : IsNegativeConditionedBrownianProcess P F a) :
    IsNegativeConditionedBrownianProcess Q (fun ω => F (G ω)) a := by
  refine ⟨hF.1.comp_quasiMeasurePreserving hG.quasiMeasurePreserving, ?_⟩
  rw [show Q.map _ = P.map F by
      rw [← hG.map_eq]
      exact (AEMeasurable.map_map_of_aemeasurable
        (by simpa only [hG.map_eq] using hF.1) hG.measurable.aemeasurable).symm]
  exact hF.2

/-- The two-sided process characterization `DOZZ.IsTwoSidedConditionedBrownianProcess` from the
actual product construction. -/
theorem independentEntranceCopies_twoSided [IsProbabilityMeasure P] {F : ℝ → Ω → BrownianPath} (hF : IsNegativeConditionedBrownianProcess P (F a) a) :
    IsTwoSidedConditionedBrownianProcess (P.prod P) (independentEntranceCopies F a) a :=
  ⟨negativeConditionedBrownianProcess_comp_measurePreserving measurePreserving_fst hF,
    negativeConditionedBrownianProcess_comp_measurePreserving measurePreserving_snd hF, indepFun_prod₀ hF.1 hF.1⟩

/-- The closed constraint set on a countable family of path coordinates. The drift carrier
may be rational; every time is retained in the closed constraints. -/
def negativeEntranceOrderSet {J : Type*} (v : J → ℝ) : Set (J → BrownianPath) :=
  {F | ∀ i j, 0 ≤ v i → v i ≤ v j → ∀ t : ℝ≥0,
    F j t ≤ F i t ∧ F i t ≤ F j t + (v j - v i) * (t : ℝ)}

/-- The all-time constraints persist under joint weak limits because their support set is
closed in the product of compact-open path spaces. -/
theorem isClosed_negativeEntranceOrderSet {J : Type*} (v : J → ℝ) :
    IsClosed (negativeEntranceOrderSet v) := by
  classical
  simp only [negativeEntranceOrderSet, ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro t
  have hi : Continuous  fun F : J → BrownianPath => F i t  :=
    (continuous_eval_const t).comp (continuous_apply i)
  have hj : Continuous  fun F : J → BrownianPath => F j t  :=
    (continuous_eval_const t).comp (continuous_apply j)
  exact (isClosed_le hj hi).inter (isClosed_le hi (hj.add continuous_const))

/-- Every inverse order of the closed lateral unit interval is finite for any source
lateral GMC. The planar inverse estimate and the radial comparison are supplied by the
proved lateral unit-block transfer, with the charge domain obtained from the lateral
predicate itself. -/
theorem lateralGMC_unit_inverse_moment_lt_top {γ : ℝ} {Z : Ω → Measure ℝ} (hZ : IsLateralGMCOf P γ Z) (v : ℝ) (hv : 0 < v) :
     ∫⁻ ω, ENNReal.rpow (Z ω (Icc 0 1)) (-v) ∂P  < ⊤ :=
  by
  apply  show ∀ (hReference : ∀ (X : Ω → Distr) (M : Ω → Measure ℂ), IsEquatorGFF .. → IsGMCOf .. → gmcMassMoment P M (Metric.ball 0 (1 / 8)) (-v) < ⊤),  ∫⁻ ω,  Z ω (Icc 0 1)  ^ (-v) ∂P  < ⊤ by
      intro hReference
      obtain ⟨X, M, hS⟩ := hZ.2.2.2.2.2.2.2.2
      rw [lateralGMC_Icc_moment_eq_Ioc 0 1 _ hZ (by norm_num)]
      exact sourceLateral_interval_moment_finite_of_annular γ 0 1 _ hZ.2.2.2.1 hS (by
          apply lt_of_le_of_lt _ ((gmc_local_ball_moment_finite_iff hS.1 γ hZ.1 hZ.2.1 hS.2.1 (3 / 4 : ℝ) _ (by positivity) (by positivity) le_rfl (by linarith) (by norm_num) _).mpr (hReference X M hS.1 hS.2.1))
          apply lintegral_mono
          intro ω
          change  _  ^ _ ≤
             M ω _  ^ (-v)
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow
            (measure_mono lateralUnitBlock_retained_disk_subset_annulus) hv.le)) 
  intro X M hX hM
  obtain ⟨Xc, hXc, -⟩ := hM.2
  obtain ⟨K, hK⟩ := regularizedGMC_reference_inverse_moment_uniform Xc v γ hX hXc hZ.1 hZ.2.1 hv
  exact (gmcMassMoment_le_of_cutoff_uniform hX hZ.1 hZ.2.1 hM hXc Metric.isOpen_ball.measurableSet _ Metric.ball_subset_closedBall hK).trans_lt ENNReal.ofReal_lt_top

/-- Two independent conditioned path pairs with the same drift parameter have the same pair law.
The one-path marginals agree by FDD uniqueness; independence then determines the pair law. -/
theorem twoSidedConditionedPathPair_law_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B : Ω → BrownianPath × BrownianPath} {B' : Ω' → BrownianPath × BrownianPath} (hB : IsTwoSidedConditionedBrownianProcess P B ν) (hB' : IsTwoSidedConditionedBrownianProcess P' B' ν) :
    P.map B = P'.map B' := by
  rcases hB with ⟨hB₁, hB₂, hBInd⟩
  rcases hB' with ⟨hB₁', hB₂', hB'Ind⟩
  rcases hB₁ with ⟨hB₁m, hB₁law⟩
  rcases hB₂ with ⟨hB₂m, hB₂law⟩
  rcases hB₁' with ⟨hB₁'m, hB₁'law⟩
  rcases hB₂' with ⟨hB₂'m, hB₂'law⟩
  let  :=
    (Measure.isProbabilityMeasure_map_iff hB₁m).1 hB₁law.2.1
  let  :=
    (Measure.isProbabilityMeasure_map_iff hB₁'m).1 hB₁'law.2.1
  have hMarg₁  :=
    isNegativeConditionedBrownianLaw_eq ν hB₁law hB₁'law
  have hMarg₂  :=
    isNegativeConditionedBrownianLaw_eq ν hB₂law hB₂'law
  have hPair : P.map B =
      _ := (indepFun_iff_map_prod_eq_prod_map_map hB₁m hB₂m).1 hBInd
  have hPair' : P'.map B' =
      _ := (indepFun_iff_map_prod_eq_prod_map_map hB₁'m hB₂'m).1 hB'Ind
  grind

end DOZZ.Proofs
