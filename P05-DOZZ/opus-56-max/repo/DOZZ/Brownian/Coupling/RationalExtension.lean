module

public import DOZZ.Brownian.Coupling.CountableLimit
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import DOZZ.Brownian.ConditionedFDDUniqueness
import DOZZ.Brownian.ReflectionJointInputLaw
import DOZZ.Statements.GFFStructure.DiskGreenKernel
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal Uniformity Classical

namespace DOZZ.Proofs

/-- A monotone rational approximation from below, at mesh `1/(n+1)`. -/
def couplingRationalApprox (n : ℕ) (a : ℝ) : ℚ :=
  (⌊((n : ℝ) + 1) * a⌋ : ℚ) / ((n : ℚ) + 1)

variable {F : ℚ → BrownianPath} (n : ℕ) (a : ℝ) (hF : F ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ))

theorem couplingRationalApprox_cast :
     couplingRationalApprox n a  =
      (⌊(n + 1) * a⌋ : ℝ) / (n + 1) := by
  simp [couplingRationalApprox]

/-- The deterministic mesh error is bounded independently of the drift. -/
theorem couplingRationalApprox_error :
    0 ≤ a -  couplingRationalApprox n a  ∧
      a -  couplingRationalApprox n a  < 1 / (n + 1) := by
  rw [couplingRationalApprox_cast]
  have hlo := Int.floor_le (((n : ℝ) + 1) * a)
  have hhi := Int.lt_floor_add_one (((n : ℝ) + 1) * a)
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  · apply (lt_div_iff₀ (by positivity)).mpr
    have he : (a -  ⌊(n + 1) * a⌋  / (n + 1)) *
        (n + 1) = (n + 1) * a -  ⌊(n + 1) * a⌋  := by
      field_simp
    linarith

theorem couplingRationalApprox_mono : Monotone (couplingRationalApprox n) := by
  intro a b hab
  unfold couplingRationalApprox
  gcongr

/-- The floor approximation converges at every real drift. -/
theorem couplingRationalApprox_tendsto :
    Tendsto (fun n => (couplingRationalApprox n a : ℝ)) atTop (𝓝 a) := by
  have h := (tendsto_const_nhds (x := a)).sub (squeeze_zero (fun n => (couplingRationalApprox_error n a).1)
                                                 (fun n => (couplingRationalApprox_error ..).2.le)
                                                 tendsto_one_div_add_atTop_nhds_zero_nat)
  grind

/-- Compact-time pointwise Lipschitz bounds suffice for uniform continuity into paths. -/
theorem uniformContinuous_rationalPaths_of_drift_bound (hF : ∀ q r , ∀ t ,
      |F q t - F r t| ≤ |q - (r : ℝ)| * t) : UniformContinuous F := by
  intro U hU
  obtain ⟨K, V, hK, hV, hVU⟩ :=
    (ContinuousMap.mem_compactConvergence_entourage_iff U).mp hU
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
  obtain ⟨T, hTpos, hT⟩ := compact_nonnegative_times_bounded hK
  change {p  | _ ∈ U} ∈ 𝓤 ℚ
  filter_upwards [Metric.dist_mem_uniformity (div_pos hε hTpos)] with p hp
  apply hVU
  intro t ht
  apply hεV
  rw [Real.dist_eq]
  exact ((hF p.1 p.2 t).trans
(mul_le_mul_of_nonneg_left (hT t ht) (abs_nonneg _))).trans_lt ((lt_div_iff₀ hTpos).mp (by assumption))

/-- The uniform extension through the dense rational embedding. -/
def rationalPathExtension (F : ℚ → BrownianPath) : ℝ → BrownianPath :=
  Rat.isDenseEmbedding_coe_real.isDenseInducing.extend F

/-- The extension is the compact-time limit along the explicit monotone mesh selectors. -/
theorem rationalPathExtension_approx_tendsto (hF : UniformContinuous F) :
    Tendsto (fun n => F (couplingRationalApprox n a)) atTop
      (𝓝 (rationalPathExtension F a)) := by
  simpa only [Function.comp_def, show ∀ (q : ℚ), rationalPathExtension F q = F q from fun q => uniformly_extend_of_ind Rat.isUniformEmbedding_coe_real.isUniformInducing
                                   Rat.denseRange_cast hF q] using  (show UniformContinuous (rationalPathExtension F) from uniformContinuous_uniformly_extend Rat.isUniformEmbedding_coe_real.isUniformInducing
                                                                         Rat.denseRange_cast hF).continuous.continuousAt.tendsto.comp
                                                              (couplingRationalApprox_tendsto a)

/-- Global rational order and drift-gap estimates persist under the extension. -/
theorem rationalPathExtension_order (hF : UniformContinuous F) (horder : ∀ q r , q ≤ r → ∀ t ,
      F r t ≤ F q t ∧ F q t ≤ F r t + (r - q) * t) :
    ∀ a b , a ≤ b → ∀ t ,
      rationalPathExtension F b t ≤ rationalPathExtension F a t ∧
        rationalPathExtension F a t ≤
          rationalPathExtension F b t + (b - a) * t := by
  intro a b hab t
  have ha := (continuous_eval_const t).continuousAt.tendsto.comp
    (rationalPathExtension_approx_tendsto a hF)
  have hb := (continuous_eval_const t).continuousAt.tendsto.comp
    (rationalPathExtension_approx_tendsto b hF)
  exact ⟨le_of_tendsto_of_tendsto hb ha (Eventually.of_forall fun n =>
     (horder _ _ (couplingRationalApprox_mono n hab) t).1), le_of_tendsto_of_tendsto ha (hb.add (((couplingRationalApprox_tendsto b).sub
                                     (couplingRationalApprox_tendsto a)).mul_const _)) (Eventually.of_forall fun n =>
     (horder _ _ (couplingRationalApprox_mono n hab) t).2)⟩

/-- Extend a rational family constantly below zero before extending its parameter carrier. -/
def clippedRationalPathFamily (F : ℚ → BrownianPath) (q : ℚ) : BrownianPath := F (max q 0)

include hF

/-- The constant negative-drift part satisfies the same global drift-gap bounds. -/
theorem clippedRationalPathFamily_order :
    ∀ q r , q ≤ r → ∀ t ,
      clippedRationalPathFamily F r t ≤ clippedRationalPathFamily F q t ∧
        clippedRationalPathFamily F q t ≤ clippedRationalPathFamily F r t +
          (r - q) * t := by
  intro q r hqr t
  have hqrR : q ≤ (r : ℝ) := by gcongr
  have htn : 0 ≤ (t : ℝ) := t.2
  by_cases hr : r ≤ 0
  · grind [clippedRationalPathFamily, le_add_of_nonneg_right, mul_nonneg]
  · have hr0 : 0 ≤ r := (lt_of_not_ge hr).le
    by_cases hq : q ≤ 0
    · have hqR : (q : ℝ) ≤ 0 := by exact_mod_cast hq
      have h := hF 0 r (by norm_num) (by gcongr) t
      simp only [clippedRationalPathFamily, max_eq_left hr0, max_eq_right hq]
      constructor
      · linarith
      · have hgap := h.2
        simp at hgap
        nlinarith
    · have hq0 : 0 ≤ q := (lt_of_not_ge hq).le
      have hqR : 0 ≤ (q : ℝ) := by positivity
      simpa only [clippedRationalPathFamily, max_eq_left hr0, max_eq_left hq0]
        using hF q r hqR hqrR t

theorem uniformContinuous_clippedRationalPathFamily :
    UniformContinuous (clippedRationalPathFamily F) :=
  uniformContinuous_rationalPaths_of_drift_bound (by
      intro q r t
      rcases le_total q r with hqr | hrq
      · have h := clippedRationalPathFamily_order hF q r hqr t
        have hqrR : q ≤ (r : ℝ) := by gcongr
        rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonpos (sub_nonpos.mpr hqrR)]
        linarith
      · have h := clippedRationalPathFamily_order hF r q hrq t
        have hrqR : r ≤ (q : ℝ) := by gcongr
        rw [abs_of_nonpos (sub_nonpos.mpr h.1), abs_of_nonneg (sub_nonneg.mpr hrqR)]
        linarith)

omit hF

/-- A real-parameter family defined on every sample. Off the closed order set use the zero path;
this choice permits a measurable extension without assuming order on exceptional samples. -/
def orderedRationalPathExtension (F : ℚ → BrownianPath) (a : ℝ) : BrownianPath :=
  if F ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ) then
    rationalPathExtension (clippedRationalPathFamily F) a else 0

/-- Both all-real order bounds hold samplewise in the completed family. -/
theorem orderedRationalPathExtension_order :
    NegativeEntranceFamilyOrder (orderedRationalPathExtension F) := by
  classical
  by_cases hF : F ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ)
  · intro a b _ hab t
    simpa only [orderedRationalPathExtension, ite_eq_left hF] using
      rationalPathExtension_order (uniformContinuous_clippedRationalPathFamily hF)
        (clippedRationalPathFamily_order hF) a b hab t
  · intro a b _ hab t
    simp only [orderedRationalPathExtension, ite_eq_right hF, ContinuousMap.zero_apply, zero_add]
    exact ⟨le_rfl, by positivity⟩

/-- The explicit selector sequence converges for all samples, including exceptional ones. -/
theorem orderedRationalPathExtension_approx_tendsto :
    Tendsto (fun n => if F ∈ negativeEntranceOrderSet  (↑)  then
      clippedRationalPathFamily F (couplingRationalApprox n a) else 0) atTop
      (𝓝 (orderedRationalPathExtension F a)) := by
  classical
  by_cases hF : F ∈ negativeEntranceOrderSet  (↑) 
  · simpa only [orderedRationalPathExtension, ite_eq_left hF] using
      rationalPathExtension_approx_tendsto a (uniformContinuous_clippedRationalPathFamily hF)
  simp [orderedRationalPathExtension, ite_eq_right hF]

/-- Joint measurability of one clipped mesh selector. Countability of the rational parameter
allows arbitrary dependence among the path coordinates. -/
theorem measurable_clipped_rational_selector :
    Measurable  fun p : ℝ × (ℚ → BrownianPath) =>
      clippedRationalPathFamily p.2 (couplingRationalApprox n p.1)  := by
  have hm : Measurable  fun p : ℚ × (ℚ → BrownianPath) => p.2 (max p.1 0)  :=
    measurable_from_prod_countable_right  fun q => measurable_pi_apply (max ..) 
  exact hm.comp ((((measurable_of_countable fun k : ℤ => (k : ℚ) / ((n : ℚ) + 1)).comp (Int.measurable_floor.comp (measurable_const.mul measurable_id))).comp measurable_fst).prodMk measurable_snd)

/-- The completed family is jointly measurable in drift and sample, not only separately
measurable at fixed drifts. -/
theorem measurable_orderedRationalPathExtension :
    Measurable  fun p : ℝ × (ℚ → BrownianPath) => orderedRationalPathExtension p.2 p.1  := by
  classical
  apply measurable_of_tendsto_metrizable
    (f := fun n p => if p.2 ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ) then
      clippedRationalPathFamily p.2 (couplingRationalApprox n p.1) else 0)
  · intro n
    exact (measurable_clipped_rational_selector n).ite ((isClosed_negativeEntranceOrderSet _).measurableSet.preimage measurable_snd) measurable_const
  · apply tendsto_pi_nhds.mpr
    intro p
    exact orderedRationalPathExtension_approx_tendsto p.1

/-- Every fixed-drift evaluation is a measurable whole random path. -/
theorem measurable_orderedRationalPathExtension_at :
    Measurable  fun F  => orderedRationalPathExtension F a  :=
  measurable_orderedRationalPathExtension.comp
    ((measurable_const).prodMk measurable_id)

/-- The completed family has the exact compact-time zero-drift limit for every sample. -/
theorem orderedRationalPathExtension_tendsto_zero :
    Tendsto (orderedRationalPathExtension F) (𝓝[>] 0)
      (𝓝 (orderedRationalPathExtension F 0)) :=
  by
  apply negativeEntranceFamilyOrder_tendsto  orderedRationalPathExtension_order  le_rfl
  · have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioi _ := self_mem_nhdsWithin
    apply hpos.mono <;> grind
  · exact tendsto_id.mono_left nhdsWithin_le_nhds

/-- The real-drift family on two independent copies of the rational-path carrier. -/
def realDriftCouplingOfRationalPaths
    (a : ℝ) (F : (ℚ → BrownianPath) × (ℚ → BrownianPath)) :
    BrownianPath × BrownianPath :=
  (orderedRationalPathExtension F.1 a, orderedRationalPathExtension F.2 a)

/-- The quantitative order and zero-drift limit hold samplewise for the completed pair. -/
theorem realDriftCouplingOfRationalPaths_order_and_limit
    (F : (ℚ → BrownianPath) × (ℚ → BrownianPath)) :
    (∀ a b , 0 ≤ a → a ≤ b → ∀ t ,
      (realDriftCouplingOfRationalPaths b F).1 t ≤
        (realDriftCouplingOfRationalPaths a F).1 t ∧
      (realDriftCouplingOfRationalPaths a F).1 t ≤
        (realDriftCouplingOfRationalPaths b F).1 t + (b - a) * t ∧
      (realDriftCouplingOfRationalPaths b F).2 t ≤
        (realDriftCouplingOfRationalPaths a F).2 t ∧
      (realDriftCouplingOfRationalPaths a F).2 t ≤
        (realDriftCouplingOfRationalPaths b F).2 t + (b - a) * t) ∧
      Tendsto (fun a => realDriftCouplingOfRationalPaths a F) (𝓝[>] 0)
        (𝓝 (realDriftCouplingOfRationalPaths 0 F)) := by
  refine ⟨?_, (orderedRationalPathExtension_tendsto_zero (F := F.1)).prodMk_nhds
    (orderedRationalPathExtension_tendsto_zero (F := F.2))⟩
  intro a b ha hab t
  have hfirst := orderedRationalPathExtension_order (F := F.1) a b ha hab t
  have hsecond := orderedRationalPathExtension_order (F := F.2) a b ha hab t
  tauto

/-- Fix an enumeration of all rational drifts for the countable-product compactness argument. -/
def couplingRationalEnumeration : ℚ ≃ ℕ := Denumerable.eqv ℚ

/-- Reindex the extracted countable path family by actual rational drifts. -/
def couplingRationalReindex (x : ℕ → BrownianPath) : ℚ → BrownianPath :=
  fun q => x (couplingRationalEnumeration q)

theorem measurable_couplingRationalReindex : Measurable couplingRationalReindex :=
  measurable_pi_iff.mpr fun q => measurable_pi_apply _

/-- Clipping negative drifts before enumeration provides nonnegative entrance marginals. -/
def couplingEnumeratedDrift (n : ℕ) : ℝ :=
  max (couplingRationalEnumeration.symm n : ℝ) 0

/-- Almost-sure convergence of measurable random paths gives convergence of their full path laws. -/
theorem coupling_probabilityMap_tendsto_of_ae {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] (Q : ProbabilityMeasure Ω) {f : ℕ → Ω → E} {g : Ω → E} (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (hlim : ∀ᵐ ω ∂(Q : Measure Ω), Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => Q.map (f n)) atTop (𝓝 (Q.map g)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro test
  have hmap n :  ∫ x, _ ∂(Q.map (f n) : Measure E)  =
      ∫ ω, test _ ∂_ := integral_map (by fun_prop) test.continuous.measurable.aestronglyMeasurable
  have hmapg :  ∫ x, _ ∂(Q.map g : Measure E)  =
      ∫ ω, test _ ∂_ := integral_map hg.aemeasurable test.continuous.measurable.aestronglyMeasurable
  simp_rw [hmap, hmapg]
  apply tendsto_integral_of_dominated_convergence fun _ => ‖test‖
  · intro n
    exact (test.continuous.measurable.comp (hf n)).aestronglyMeasurable
  · fun_prop
  · intro n
    exact ae_of_all _ fun ω => test.norm_coe_le_norm _
  · exact hlim.mono fun ω => test.continuous.continuousAt.tendsto.comp

/-- A probability-measure version of the unconditional negative radial path candidate. -/
def negativeRogersPitmanWienerProbability (a : ℝ) :
    ProbabilityMeasure BrownianPath :=
  ProbabilityMeasure.map
    (⟨wienerTripleMeasure, inferInstance⟩ : ProbabilityMeasure BrownianTriple)
    (negativeRogersPitmanPath a)

/-- Uniqueness of weak limits identifies the real-drift extension from its rational path marginals.
The norm candidate supplies parameter continuity, so no density limit interchange is required. -/
theorem orderedRationalPathExtension_map_eq_radial {Q : ProbabilityMeasure (ℚ → BrownianPath)} (hgood : ∀ᵐ F ∂(Q : Measure (ℚ → BrownianPath)),
      F ∈ negativeEntranceOrderSet  (↑) ) (hrational : ∀ q , 0 ≤ q →
      Q.map (fun F => F q) = negativeRogersPitmanWienerProbability q) (ha : 0 ≤ a) :
    Q.map (fun F => orderedRationalPathExtension F a) =
      negativeRogersPitmanWienerProbability a := by
  have hmap n : Q.map (fun F =>
      if F ∈ _ then
        clippedRationalPathFamily .. else 0) =
      negativeRogersPitmanWienerProbability (max (couplingRationalApprox n a) 0 : ℚ) := Eq.trans (by
                                                                                          apply Subtype.ext
                                                                                          apply Measure.map_congr
                                                                                          exact hgood.mono fun F hF => by
                                                                                            dsimp only
                                                                                            rw [ite_eq_left hF]
                                                                                            rfl) (hrational _ (by positivity))
  have hradial : Tendsto (fun n => negativeRogersPitmanWienerProbability ((fun n => ↑(max (couplingRationalApprox n a) 0)) n)) atTop (𝓝 (negativeRogersPitmanWienerProbability a)) := by
      apply coupling_probabilityMap_tendsto_of_ae
      · intro n
        exact measurable_negativeRogersPitmanPath _
      · exact measurable_negativeRogersPitmanPath a
      · exact ae_of_all _ fun V =>
          ((show Continuous (fun a  => rogersPitmanPath a V) by
            apply ContinuousMap.continuous_of_continuous_uncurry
            change Continuous fun p : ℝ × _ => ‖rogersPitmanVectorAt p.1 V p.2‖
            apply Continuous.norm
            apply (PiLp.continuous_toLp ..).comp
            apply continuous_pi
            intro i
            split_ifs <;> fun_prop).neg).continuousAt.tendsto.comp (by
            simp
            simpa only [max_eq_left ha] using
              (couplingRationalApprox_tendsto a).max (tendsto_const_nhds (x := (0 : ℝ))))
  simp_rw [← hmap] at hradial
  exact tendsto_nhds_unique (by
      apply coupling_probabilityMap_tendsto_of_ae
      · intro n
        exact ((measurable_clipped_rational_selector n).comp
          (measurable_const.prodMk measurable_id)).ite
            (isClosed_negativeEntranceOrderSet _).measurableSet measurable_const
      · exact measurable_orderedRationalPathExtension_at a
      grind [ae_of_all, orderedRationalPathExtension_approx_tendsto]) hradial

end DOZZ.Proofs
