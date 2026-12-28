module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import HypoellipticAleksandrov.Bellman.BellmanLogRadialHaar
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import HypoellipticAleksandrov.Foundation.BellmanMeasureTriangleSwap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped NNReal Topology ENNReal Interval

namespace KineticAleksandrovChallenge

open Measure in
/-- The actual ds/s measure is invariant under every positive radial scaling. -/
theorem map_bellmanRadialHaar_radialScale (r : ℝ) (hr : 0 < r) :
    Measure.map (bellmanRadialScale r hr) bellmanRadialHaar = bellmanRadialHaar := by
  have hf : Measurable (fun s : BellmanPositiveTime => ENNReal.ofReal s.val⁻¹) := by
    fun_prop
  rw [bellmanRadialHaar, bellman_map_withDensity _ _ _ hf,
    map_bellmanPositiveTimeVolume_radialScale, withDensity_smul_measure]
  have he : (fun s =>
      ENNReal.ofReal ((bellmanRadialScale r hr).symm s).val⁻¹) =
      ENNReal.ofReal r • (fun s => ENNReal.ofReal s.val⁻¹) := by
    funext s
    change ENNReal.ofReal (r⁻¹ * s.val)⁻¹ = ENNReal.ofReal r * ENNReal.ofReal s.val⁻¹
    rw [mul_inv_rev, inv_inv, ← ENNReal.ofReal_mul hr.le, mul_comm]
  rw [he, withDensity_smul _ hf, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  simp [inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]

open Measure in
/-- Positive radial scaling gives actual translation invariance in log radius. -/
instance bellmanLogRadialHaar_addInvariant : IsAddLeftInvariant bellmanLogRadialHaar := by
  constructor
  intro a
  rw [bellmanLogRadialHaar,
    Measure.map_map (by fun_prop) bellmanLogRadiusHomeomorph.measurable]
  have he : (fun x => a + x) ∘ bellmanLogRadiusHomeomorph =
      bellmanLogRadiusHomeomorph ∘ bellmanRadialScale (Real.exp a) (Real.exp_pos a) := by
    funext s
    change a + Real.log s.val = Real.log (Real.exp a * s.val)
    rw [Real.log_mul (Real.exp_ne_zero a) s.property.ne', Real.log_exp]
  rw [he, ← Measure.map_map bellmanLogRadiusHomeomorph.measurable
    (bellmanRadialScale (Real.exp a) (Real.exp_pos a)).measurable,
    map_bellmanRadialHaar_radialScale]

open Measure in
/-- The finite Haar normalization factor of the literal log-radius reference measure. -/
def bellmanRadialHaarFactor : ℝ≥0 :=
  addHaarScalarFactor bellmanLogRadialHaar volume

/-- The normalized unit-log-radius section of the actual reweighted homogeneous measure. -/
def bellmanAngularMeasure (β : ℝ) (μ : Measure BellmanPuncturedPlane) : Measure ℝ :=
  bellmanRadialHaarFactor⁻¹ • bellmanUnitSection (bellmanLogAngularMeasure β μ)

open Measure in
/-- The unit section evaluates the unit-radius rectangle of the original measure. -/
theorem bellmanUnitSection_apply (ρ : Measure (ℝ × ℝ)) {B : Set ℝ}
    (hB : MeasurableSet B) :
    bellmanUnitSection ρ B = ρ (Ioc 0 1 ×ˢ B) := by
  rw [bellmanUnitSection, Measure.map_apply measurable_snd hB,
    Measure.restrict_apply (measurable_snd hB)]
  congr 1
  grind

open Measure in
/-- The unit-radius angular section is locally finite. -/
theorem bellmanUnitSection_finiteOnCompacts (ρ : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts ρ] : IsFiniteMeasureOnCompacts (bellmanUnitSection ρ) where
  lt_top_of_isCompact B hB := by
    rw [bellmanUnitSection_apply ρ hB.measurableSet]
    exact lt_of_le_of_lt (measure_mono (prod_mono Ioc_subset_Icc_self Subset.rfl))
      (isCompact_Icc.prod hB).measure_lt_top

/-- The positive-position half-plane embeds in the actual punctured plane. -/
def bellmanPositivePositionInclusion (q : BellmanPositivePositionPlane) :
    BellmanPuncturedPlane := ⟨q.val, by
  intro h
  have hx := congrArg Prod.fst h
  exact q.property.ne' hx⟩

/-- The literal coordinate point is the positive-position inclusion after the homeomorphism. -/
theorem bellmanAngularPoint_eq_comp :
    bellmanAngularPoint = bellmanPositivePositionInclusion ∘ bellmanAngularHomeomorph := rfl

/-- The positive-position inclusion is an open embedding. -/
theorem isOpenEmbedding_bellmanPositivePositionInclusion :
    Topology.IsOpenEmbedding bellmanPositivePositionInclusion := by
  have hpunct : Topology.IsOpenEmbedding (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  apply Topology.IsOpenEmbedding.of_comp bellmanPositivePositionInclusion hpunct
  change Topology.IsOpenEmbedding (Subtype.val : BellmanPositivePositionPlane → ℝ × ℝ)
  exact (isOpen_lt continuous_const continuous_fst).isOpenEmbedding_subtypeVal

/-- The source coordinates form an open embedding into the punctured plane. -/
theorem isOpenEmbedding_bellmanAngularPoint : Topology.IsOpenEmbedding bellmanAngularPoint := by
  rw [bellmanAngularPoint_eq_comp]
  exact isOpenEmbedding_bellmanPositivePositionInclusion.comp
    bellmanAngularHomeomorph.isOpenEmbedding

/-- The actual reweighted log-coordinate measure remains finite on compact sets. -/
theorem bellmanLogAngularMeasure_finiteOnCompacts (β : ℝ)
    (μ : Measure BellmanPuncturedPlane) (hμ : IsFiniteMeasureOnCompacts μ) :
    IsFiniteMeasureOnCompacts (bellmanLogAngularMeasure β μ) := by
  -- Pulling back a locally finite measure gives a locally finite coordinate measure.
  let : IsFiniteMeasureOnCompacts (bellmanAngularPullback μ) :=
    by
      let : IsFiniteMeasureOnCompacts μ := hμ
      exact IsFiniteMeasureOnCompacts.comap' μ continuous_bellmanAngularPoint
        isOpenEmbedding_bellmanAngularPoint.measurableEmbedding
  have hw : Continuous (fun w : BellmanPositiveTime × ℝ => w.1.val ^ (β - 4)) := by
    apply Continuous.rpow_const
    · fun_prop
    · intro w
      exact Or.inl w.1.property.ne'
  let : IsFiniteMeasureOnCompacts
      ((bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β)) :=
    bellman_withDensity_finiteOnCompacts (bellmanAngularPullback μ) _ hw
  exact bellman_map_homeomorph_finiteOnCompacts bellmanLogAngularHomeomorph _

/-- The actual angular measure is finite on compact angular sets. -/
theorem bellmanAngularMeasure_finiteOnCompacts (β : ℝ)
    (μ : Measure BellmanPuncturedPlane) (hμ : IsFiniteMeasureOnCompacts μ) :
    IsFiniteMeasureOnCompacts (bellmanAngularMeasure β μ) := by
  let : IsFiniteMeasureOnCompacts (bellmanLogAngularMeasure β μ) :=
    bellmanLogAngularMeasure_finiteOnCompacts β μ hμ
  let : IsFiniteMeasureOnCompacts (bellmanUnitSection (bellmanLogAngularMeasure β μ)) :=
    bellmanUnitSection_finiteOnCompacts _
  unfold bellmanAngularMeasure
  exact IsFiniteMeasureOnCompacts.smul _ ENNReal.coe_ne_top

/-- The actual angular measure is inner regular. -/
theorem bellmanAngularMeasure_innerRegular (β : ℝ)
    (μ : Measure BellmanPuncturedPlane) (hμ : IsFiniteMeasureOnCompacts μ) :
    Measure.InnerRegular (bellmanAngularMeasure β μ) := by
  let : IsFiniteMeasureOnCompacts (bellmanAngularMeasure β μ) :=
    bellmanAngularMeasure_finiteOnCompacts β μ hμ
  infer_instance

/-- The angular coordinate image is exactly the positive-position portion of the carrier. -/
theorem range_bellmanAngularPoint :
    range bellmanAngularPoint = {q : BellmanPuncturedPlane | 0 < q.val.1} := by
  ext q
  constructor
  · rintro ⟨w, rfl⟩
    exact pow_pos w.1.property 3
  · intro hq
    let z : BellmanPositivePositionPlane := ⟨q.val, hq⟩
    refine ⟨bellmanAngularHomeomorph.symm z, ?_⟩
    rw [bellmanAngularPoint_eq_comp, Function.comp_apply,
      bellmanAngularHomeomorph.apply_symm_apply]
    apply Subtype.ext
    rfl

/-- Mapping the coordinate pullback recovers precisely restriction to positive position. -/
theorem map_bellmanAngularPullback (μ : Measure BellmanPuncturedPlane) :
    Measure.map bellmanAngularPoint (bellmanAngularPullback μ) =
      μ.restrict {q | 0 < q.val.1} := by
  rw [bellmanAngularPullback,
    isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.map_comap,
    range_bellmanAngularPoint]

/-- The degree-removing radial weight is measurable. -/
theorem measurable_bellmanRadialDegreeWeight (β : ℝ) :
    Measurable (bellmanRadialDegreeWeight β) := by
  unfold bellmanRadialDegreeWeight
  fun_prop

open Measure in
/-- The actual log-radius reference measure is its finite Haar factor times volume. -/
theorem bellmanLogRadialHaar_eq_smul_volume :
    bellmanLogRadialHaar = bellmanRadialHaarFactor • volume :=
  isAddLeftInvariant_eq_smul bellmanLogRadialHaar volume

/-- Kinetic dilation preserves the positive-position part of the punctured carrier. -/
theorem bellmanDilation_preimage_positive (r : ℝ) (hr : 0 < r) :
    bellmanDilation r hr ⁻¹' {q | 0 < q.val.1} =
      {q | 0 < q.val.1} := by
  ext q
  exact mul_pos_iff_of_pos_left (pow_pos hr 3)

/-- Density degree also gives the exact pushforward factor on the positive-position
restriction. -/
theorem HasBellmanDensityDegree.map_positive_restrict {β : ℝ}
    {μ : Measure BellmanPuncturedPlane} (hμ : HasBellmanDensityDegree β μ)
    (r : ℝ) (hr : 0 < r) :
    Measure.map (bellmanDilation r hr) (μ.restrict {q | 0 < q.val.1}) =
      ENNReal.ofReal (r ^ (β - 4)) • μ.restrict {q | 0 < q.val.1} := by
  have hm : MeasurableSet {q : BellmanPuncturedPlane | 0 < q.val.1} :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).measurableSet
  rw [← bellmanDilation_preimage_positive r hr,
    ← Measure.restrict_map (measurable_bellmanDilation r hr) hm,
    hμ.map_dilation r hr, Measure.restrict_smul, bellmanDilation_preimage_positive r hr]

/-- The source coordinate pullback has the same degree, acting only on its radial coordinate. -/
theorem HasBellmanDensityDegree.map_angularPullback {β : ℝ}
    {μ : Measure BellmanPuncturedPlane} (hμ : HasBellmanDensityDegree β μ)
    (r : ℝ) (hr : 0 < r) :
    Measure.map ((bellmanRadialScale r hr).prodCongr (Homeomorph.refl ℝ))
      (bellmanAngularPullback μ) =
      ENNReal.ofReal (r ^ (β - 4)) • bellmanAngularPullback μ := by
  let S := (bellmanRadialScale r hr).prodCongr (Homeomorph.refl ℝ)
  have he := isOpenEmbedding_bellmanAngularPoint.measurableEmbedding
  apply he.map_injective
  rw [Measure.map_map he.measurable S.measurable,
    Measure.map_smul _ he.measurable.aemeasurable, map_bellmanAngularPullback]
  have hc : bellmanAngularPoint ∘ S = bellmanDilation r hr ∘ bellmanAngularPoint := by
    funext w
    -- Positive radial scaling acts as the kinetic dilation in the source coordinates.
    have bellmanAngularPoint_dilation : bellmanDilation r hr (bellmanAngularPoint w) =
          bellmanAngularPoint (⟨r * w.1.val, mul_pos hr w.1.property⟩, w.2) := by
      apply Subtype.ext
      change (r ^ 3 * w.1.val ^ 3, r * (w.1.val * w.2)) =
        ((r * w.1.val) ^ 3, (r * w.1.val) * w.2)
      ext <;> ring
    exact (bellmanAngularPoint_dilation).symm
  rw [hc, ← Measure.map_map (measurable_bellmanDilation r hr) he.measurable,
    map_bellmanAngularPullback, hμ.map_positive_restrict r hr]

/-- Reweighting the actual homogeneous coordinate measure makes radial scaling invariant. -/
theorem HasBellmanDensityDegree.map_reweighted_angularPullback {β : ℝ}
    {μ : Measure BellmanPuncturedPlane} (hμ : HasBellmanDensityDegree β μ)
    (r : ℝ) (hr : 0 < r) :
    Measure.map ((bellmanRadialScale r hr).prodCongr (Homeomorph.refl ℝ))
      ((bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β)) =
      (bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β) := by
  rw [bellman_map_withDensity _ _ _ (measurable_bellmanRadialDegreeWeight β),
    hμ.map_angularPullback r hr, withDensity_smul_measure]
  have he : (fun w => bellmanRadialDegreeWeight β
      (((bellmanRadialScale r hr).prodCongr (Homeomorph.refl ℝ)).symm w)) =
      ENNReal.ofReal (r ^ (4 - β)) • bellmanRadialDegreeWeight β := by
    funext w
    -- The exact degree weight at the inverse radial scaling.
    show bellmanRadialDegreeWeight β
        (((bellmanRadialScale r hr).prodCongr (Homeomorph.refl ℝ)).symm w) =
        ENNReal.ofReal (r ^ (4 - β)) * bellmanRadialDegreeWeight β w
    change ENNReal.ofReal ((r⁻¹ * w.1.val) ^ (β - 4)) = _
    rw [Real.mul_rpow (inv_nonneg.mpr hr.le) w.1.property.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _),
      bellmanRadialDegreeWeight]
    have hp : (r⁻¹) ^ (β - 4) = r ^ (4 - β) := by
      rw [← Real.rpow_neg_eq_inv_rpow]
      congr 1
      ring
    grind
  rw [he, withDensity_smul _ (measurable_bellmanRadialDegreeWeight β), smul_smul,
    bellmanRadial_degreeFactors_cancel β r hr, one_smul]

/-- Homogeneity gives first-coordinate translation invariance of the actual log-radius
measure. -/
theorem HasBellmanDensityDegree.logAngularMeasure_invariant {β : ℝ}
    {μ : Measure BellmanPuncturedPlane} (hμ : HasBellmanDensityDegree β μ) (a : ℝ) :
    Measure.map (fun q => (a + q.1, q.2))
      (bellmanLogAngularMeasure β μ) = bellmanLogAngularMeasure β μ := by
  let S := (bellmanRadialScale (Real.exp a) (Real.exp_pos a)).prodCongr (Homeomorph.refl ℝ)
  rw [bellmanLogAngularMeasure,
    Measure.map_map (by fun_prop) bellmanLogAngularHomeomorph.measurable]
  have he : (fun q => (a + q.1, q.2)) ∘ bellmanLogAngularHomeomorph =
      bellmanLogAngularHomeomorph ∘ S := by
    funext w
    change (a + Real.log w.1.val, w.2) = (Real.log (Real.exp a * w.1.val), w.2)
    rw [Real.log_mul (Real.exp_ne_zero a) w.1.property.ne', Real.log_exp]
  rw [he, ← Measure.map_map bellmanLogAngularHomeomorph.measurable S.measurable,
    hμ.map_reweighted_angularPullback (Real.exp a) (Real.exp_pos a)]

open Measure in
/-- The first-coordinate marginal with the second coordinate restricted to B. -/
def bellmanFirstSlice (ρ : Measure (ℝ × ℝ)) (B : Set ℝ) : Measure ℝ :=
  Measure.map Prod.fst (ρ.restrict (univ ×ˢ B))

open Measure in
/-- The first slice evaluates a rectangle of the original measure. -/
theorem bellmanFirstSlice_apply (ρ : Measure (ℝ × ℝ)) {A B : Set ℝ}
    (hA : MeasurableSet A) :
    bellmanFirstSlice ρ B A = ρ (A ×ˢ B) := by
  rw [bellmanFirstSlice, Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA)]
  congr 1
  ext q
  simp

open Measure in
/-- A compact angular slice has finite mass on compact radial sets. -/
theorem bellmanFirstSlice_finiteOnCompacts (ρ : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts ρ] {B : Set ℝ} (hB : IsCompact B) :
    IsFiniteMeasureOnCompacts (bellmanFirstSlice ρ B) where
  lt_top_of_isCompact A hA := by
    rw [bellmanFirstSlice_apply ρ hA.measurableSet]
    exact (hA.prod hB).measure_lt_top

open Measure in
/-- Haar uniqueness determines every rectangle with compact angular side. -/
theorem bellman_translation_rectangle (ρ : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts ρ]
    (hρ : ∀ a , Measure.map (fun q => (a + q.1, q.2)) ρ = ρ)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : IsCompact B) :
    ρ (A ×ˢ B) = volume A * bellmanUnitSection ρ B := by
  let ν := bellmanFirstSlice ρ B
  let := bellmanFirstSlice_finiteOnCompacts ρ hB
  have bellmanFirstSlice_invariant : IsAddLeftInvariant (bellmanFirstSlice ρ B) := by
    constructor
    intro a
    let τ : ℝ × ℝ → ℝ × ℝ := fun q => (a + q.1, q.2)
    have ht : Measurable τ := by fun_prop
    have hpre : τ ⁻¹' (univ ×ˢ B) = univ ×ˢ B := by
      rfl
    have hm : Measure.map τ (ρ.restrict (univ ×ˢ B)) = ρ.restrict (univ ×ˢ B) := by
      calc
        _ = (Measure.map τ ρ).restrict (univ ×ˢ B) := by
          rw [Measure.restrict_map ht (MeasurableSet.univ.prod hB.measurableSet), hpre]
        _ = _ := by aesop
    change Measure.map (fun x => a + x)
      (Measure.map Prod.fst (ρ.restrict (univ ×ˢ B))) = _
    rw [Measure.map_map (by fun_prop) measurable_fst]
    calc
      _ = Measure.map Prod.fst (Measure.map τ (ρ.restrict (univ ×ˢ B))) := by
        rw [Measure.map_map measurable_fst ht]
        rfl
      _ = _ := by aesop
  let := bellmanFirstSlice_invariant
  have he :=
    isAddLeftInvariant_eq_smul ν volume
  have hc : addHaarScalarFactor ν volume = bellmanUnitSection ρ B := by
    have h := congrArg (fun m => m (Ioc 0 1)) he
    rw [Measure.smul_apply, Real.volume_Ioc] at h
    norm_num at h
    rw [bellmanUnitSection_apply ρ hB.measurableSet]
    exact (bellmanFirstSlice_apply ρ measurableSet_Ioc).symm.trans h
      |>.symm
  rw [← bellmanFirstSlice_apply ρ hA]
  change ν A = _
  rw [he, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hc, mul_comm]

/-- Closed bounded intervals form finite spanning sets for a locally finite real measure. -/
theorem bellman_finiteSpanning_closedIntervals (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] :
    Nonempty (μ.FiniteSpanningSetsIn {S | ∃ a b : ℝ, a ≤ b ∧ Icc a b = S}) := by
  refine ⟨{
    set := fun n => Icc (-(n : ℝ)) (n : ℝ)
    set_mem := fun n => ⟨_, _, neg_le_self (Nat.cast_nonneg n), rfl⟩
    finite := fun _ => isCompact_Icc.measure_lt_top
    spanning := ?_ }⟩
  ext x
  simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact ⟨n, by linarith only [neg_abs_le x, hn], by linarith only [le_abs_self x, hn]⟩

open Measure in
/-- The log-radius reference measure is nonzero. -/
theorem bellmanLogRadialHaar_ne_zero : bellmanLogRadialHaar ≠ 0 :=
  (Measure.map_ne_zero_iff bellmanLogRadiusHomeomorph.measurable.aemeasurable).mpr
    (by
        intro h
        have hac : bellmanPositiveTimeVolume ≪ bellmanRadialHaar :=
          withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun s =>
            (ENNReal.ofReal_pos.mpr (inv_pos.mpr s.property)).ne')
        have hu := bellmanPositiveTimeVolume_univ
        simp_all)

/-- Undoing the degree weight on ds/s gives exactly s^(3-β) ds. -/
theorem bellmanRadialHaar_reweight (β : ℝ) :
    bellmanRadialHaar.withDensity
      (fun s => ENNReal.ofReal (s.val ^ (4 - β))) =
      bellmanRadialWeight β := by
  have h1 : Measurable (fun s : BellmanPositiveTime => ENNReal.ofReal s.val⁻¹) := by
    fun_prop
  rw [bellmanRadialHaar, ← withDensity_mul _ h1 (by fun_prop)]
  congr 1
  funext s
  change ENNReal.ofReal s.val⁻¹ * ENNReal.ofReal (s.val ^ (4 - β)) = _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr s.property.le),
    ← Real.rpow_neg_one, ← Real.rpow_add s.property]
  ring

/-- The inverse degree-removing weight is the reciprocal real-power weight. -/
theorem bellmanRadialDegreeWeight_inv (β : ℝ) (w : BellmanPositiveTime × ℝ) :
    (bellmanRadialDegreeWeight β w)⁻¹ = ENNReal.ofReal (w.1.val ^ (4 - β)) := by
  rw [bellmanRadialDegreeWeight,
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos w.1.property _),
    ← Real.rpow_neg w.1.property.le]
  simp

/-- Mapping the proved product representation yields the exact positive-position restriction. -/
theorem bellmanAngularMeasure_representation (β : ℝ)
    (μ : Measure BellmanPuncturedPlane) (hμ : IsFiniteMeasureOnCompacts μ)
    (hd : HasBellmanDensityDegree β μ) :
    μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β (bellmanAngularMeasure β μ) := by
  -- The actual homogeneous coordinate measure is s^(3-β) ds times its actual angular measure.
  have bellmanAngularPullback_factorization : bellmanAngularPullback μ =
        (bellmanRadialWeight β).prod (bellmanAngularMeasure β μ) := by
    let :=
      bellmanAngularMeasure_finiteOnCompacts β μ hμ
    -- The actual coordinate measure after degree removal factors as ds/s times its angular
    -- measure.
    have bellmanAngularPullback_reweighted_factorization : (bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β) =
          bellmanRadialHaar.prod (bellmanAngularMeasure β μ) := by
      let : IsFiniteMeasureOnCompacts (bellmanAngularMeasure β μ) :=
        bellmanAngularMeasure_finiteOnCompacts β μ hμ
      apply bellmanLogAngularHomeomorph.measurableEmbedding.map_injective
      change bellmanLogAngularMeasure β μ = _
      change bellmanLogAngularMeasure β μ =
        Measure.map (Prod.map bellmanLogRadiusHomeomorph id)
          (bellmanRadialHaar.prod (bellmanAngularMeasure β μ))
      rw [← Measure.map_prod_map _ _ bellmanLogRadiusHomeomorph.measurable measurable_id,
        Measure.map_id]
      -- The weighted log-coordinate factorization uses the actual radial reference measure.
      show bellmanLogAngularMeasure β μ =
          bellmanLogRadialHaar.prod (bellmanAngularMeasure β μ)
      let : IsFiniteMeasureOnCompacts (bellmanLogAngularMeasure β μ) :=
        bellmanLogAngularMeasure_finiteOnCompacts β μ hμ
      let : IsFiniteMeasureOnCompacts (bellmanUnitSection (bellmanLogAngularMeasure β μ)) :=
        bellmanUnitSection_finiteOnCompacts _
      have bellmanRadialHaarFactor_ne_zero : bellmanRadialHaarFactor ≠ 0 := by
        intro h
        have he := bellmanLogRadialHaar_eq_smul_volume
        rw [h, zero_smul] at he
        exact bellmanLogRadialHaar_ne_zero he
      rw [bellmanLogRadialHaar_eq_smul_volume, bellmanAngularMeasure,
        Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        mul_inv_cancel₀ bellmanRadialHaarFactor_ne_zero, one_smul]
      -- Homogeneity alone produces a literal angular measure after passing to log radius.
      let : IsFiniteMeasureOnCompacts (bellmanLogAngularMeasure β μ) :=
        bellmanLogAngularMeasure_finiteOnCompacts β μ hμ
      -- Radial translation invariance forces a product with the unit-radius angular section.
      let F := bellmanUnitSection (bellmanLogAngularMeasure β μ)
      let : IsFiniteMeasureOnCompacts F := bellmanUnitSection_finiteOnCompacts (bellmanLogAngularMeasure β μ)
      let C : Set (Set ℝ) := {S | ∃ a b : ℝ, a ≤ b ∧ Icc a b = S}
      have hgen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace ℝ) :=
        (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Icc ℝ)).symm
      have hpi : IsPiSystem C := isPiSystem_Icc id id
      obtain ⟨hvol⟩ := bellman_finiteSpanning_closedIntervals (volume : Measure ℝ)
      obtain ⟨hF⟩ := bellman_finiteSpanning_closedIntervals F
      apply Eq.symm
      apply Measure.prod_eq_generateFrom hgen hgen hpi hpi hvol hF
      rintro A ⟨a, b, hab, rfl⟩ B ⟨c, d, hcd, rfl⟩
      exact bellman_translation_rectangle (bellmanLogAngularMeasure β μ) hd.logAngularMeasure_invariant measurableSet_Icc isCompact_Icc
    have he := congrArg (fun ρ =>
      ρ.withDensity (fun w => (bellmanRadialDegreeWeight β w)⁻¹))
        (bellmanAngularPullback_reweighted_factorization)
    rw [withDensity_inv_same (measurable_bellmanRadialDegreeWeight β) (ae_of_all _ fun w => (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos w.1.property _)).ne') (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)] at he
    rw [funext (bellmanRadialDegreeWeight_inv β)] at he
    have hm : Measurable (fun s : BellmanPositiveTime =>
        ENNReal.ofReal (s.val ^ (4 - β))) := by fun_prop
    rwa [← prod_withDensity_left
       hm, bellmanRadialHaar_reweight] at he
  rw [← map_bellmanAngularPullback μ, bellmanAngularPullback_factorization]
  rfl

/-- The canonical angular section preserves comparison of the original measures. -/
theorem bellmanAngularMeasure_mono (β : ℝ)
    {μ η : Measure BellmanPuncturedPlane} (h : μ ≤ η) :
    bellmanAngularMeasure β μ ≤ bellmanAngularMeasure β η := by
  -- Weighting both compared measures by the same nonnegative density preserves comparison.
  have bellman_withDensity_mono_measure : (bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β) ≤ (bellmanAngularPullback η).withDensity (bellmanRadialDegreeWeight β) := by
    apply Measure.le_iff.mpr
    intro E hE
    rw [withDensity_apply _ hE, withDensity_apply _ hE]
    -- Pulling back through the angular embedding preserves measure comparison.
    exact lintegral_mono' (Measure.restrict_mono Subset.rfl (by
        apply Measure.le_iff.mpr
        intro E hE
        rw [bellmanAngularPullback, bellmanAngularPullback,
          isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.comap_apply μ E,
          isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.comap_apply η E]
        exact h _)) le_rfl
  have hp := bellman_withDensity_mono_measure
  have hl := Measure.map_mono hp bellmanLogAngularHomeomorph.measurable
  have hs := Measure.map_mono
    (Measure.restrict_mono (s := Ioc (0 : ℝ) 1 ×ˢ univ) Subset.rfl hl) measurable_snd
  unfold bellmanAngularMeasure bellmanUnitSection bellmanLogAngularMeasure
  exact smul_le_smul_left _ hs

/-- Angular extraction commutes with multiplying the original measure by a scalar. -/
theorem bellmanAngularMeasure_smul (β : ℝ) (c : ENNReal)
    (μ : Measure BellmanPuncturedPlane) :
    bellmanAngularMeasure β (c • μ) = c • bellmanAngularMeasure β μ := by
  unfold bellmanAngularMeasure bellmanUnitSection bellmanLogAngularMeasure
    bellmanAngularPullback
  rw [Measure.comap_smul, withDensity_smul_measure, Measure.map_smul,
    Measure.restrict_smul, Measure.map_smul, smul_comm]
  all_goals fun_prop

/-- On positive position, the zero extension agrees locally with the separated expression. -/
theorem bellmanAngularTest_eventuallyEq_positive (ζ φ : ℝ → ℝ)
    (q : ℝ × ℝ) (hq : 0 < q.1) :
    bellmanAngularTest ζ φ =ᶠ[𝓝 q] bellmanSeparatedExpression ζ φ := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hq] with z hz
  exact ite_eq_left hz

/-- A test supported in positive position integrates against precisely that restriction. -/
theorem bellman_integral_positive_restrict (μ : Measure BellmanPuncturedPlane)
    (f : ℝ × ℝ → ℝ) (hs : tsupport f ⊆ {q : ℝ × ℝ | 0 < q.1}) :
    (∫ q, f q.val ∂μ.restrict {q | 0 < q.val.1}) = ∫ q, f q.val ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hq (hs h)

/-- A compact positive-radius test has compact support on the positive radial subtype. -/
theorem bellmanRadialTest_compact (ψ : ℝ → ℝ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioi (0 : ℝ)) :
    HasCompactSupport (fun s : BellmanPositiveTime => ψ s.val) := by
  have hk : IsCompact ((Subtype.val : BellmanPositiveTime → ℝ) ⁻¹' tsupport ψ) := by
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' hc
    intro s hsψ
    exact ⟨⟨s, hs hsψ⟩, rfl⟩
  exact hk.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_comp_subset_preimage ψ continuous_subtype_val)

/-- The literal radial integral is the positive Lebesgue integral with s^(3-β). -/
theorem bellmanRadialWeight_integral (β : ℝ) (f : ℝ → ℝ) :
    (∫ s, f s.val ∂bellmanRadialWeight β) =
      ∫ s in Ioi (0 : ℝ), s ^ (3 - β) * f s := by
  have hm : Measurable (fun s : BellmanPositiveTime =>
      ENNReal.ofReal (s.val ^ (3 - β))) := by fun_prop
  rw [bellmanRadialWeight, integral_withDensity_eq_integral_toReal_smul hm]
  · have hw (s : BellmanPositiveTime) :
        (ENNReal.ofReal (s.val ^ (3 - β))).toReal = s.val ^ (3 - β) :=
      ENNReal.toReal_ofReal (Real.rpow_nonneg s.property.le _)
    simp only [hw, smul_eq_mul]
    have hem : MeasurableEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ioi
    have he := hem.integral_map
      (fun s : ℝ => s ^ (3 - β) * f s) (μ := bellmanPositiveTimeVolume)
    rw [map_bellmanPositiveTimeVolume_coe] at he
    exact he.symm
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

/-- Dividing a radial test by s^n reduces the literal radial exponent by n. -/
theorem bellmanRadialWeight_integral_div (β : ℝ) (ψ : ℝ → ℝ) (n : ℕ) :
    (∫ s, ψ s.val / s.val ^ n ∂bellmanRadialWeight β) =
      ∫ s in Ioi 0, s ^ ((3 - β) - n) * ψ s := by
  rw [bellmanRadialWeight_integral β (fun s => ψ s / s ^ n)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change s ^ (3 - β) * (ψ s / s ^ n) = s ^ ((3 - β) - n) * ψ s
  rw [Real.rpow_sub hs (3 - β) n, Real.rpow_natCast]
  ring

/-- A positive-position supported integrand has the same positive and full real integral. -/
theorem bellman_positiveIntegral_eq_full {ψ : ℝ → ℝ}
    (hs : Function.support ψ ⊆ Ioi 0) :
    (∫ s in Ioi 0, ψ s) = ∫ s, ψ s := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hn
  by_contra h
  simp_all

/-- The two radial factors satisfy the exact relation required by the angular equation. -/
theorem bellmanRadialWeight_deriv_relation (β a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hs : tsupport ζ ⊆ Ioo a b) :
    (∫ s, deriv ζ s.val / s.val ∂bellmanRadialWeight β) =
      (β - 2) * (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) := by
  have hd := tsupport_deriv_subset.trans hs
  have hs1 : Function.support (fun s => s ^ (2 - β) * deriv ζ s) ⊆ Ioc a b := by
    intro s h
    have hz := (mul_ne_zero_iff.mp h).2
    exact ⟨(hd (subset_tsupport _ hz)).1, (hd (subset_tsupport _ hz)).2.le⟩
  have hs2 : Function.support (fun s => s ^ (1 - β) * ζ s) ⊆ Ioc a b := by
    intro s h
    have hz := (mul_ne_zero_iff.mp h).2
    exact ⟨(hs (subset_tsupport _ hz)).1, (hs (subset_tsupport _ hz)).2.le⟩
  have h1 := bellmanRadialWeight_integral_div β (deriv ζ) 1
  simp at h1
  rw [h1, bellmanRadialWeight_integral_div β ζ 2]
  norm_num only
  have he1 : (3 - β) - 1 = 2 - β := by ring
  have he2 : (3 - β) - 2 = 1 - β := by ring
  rw [he1, he2, bellman_positiveIntegral_eq_full (fun s h => ha.trans (hs1 h).1),
    bellman_positiveIntegral_eq_full (fun s h => ha.trans (hs2 h).1),
    ← intervalIntegral.integral_eq_integral_of_support_subset hs1,
    ← intervalIntegral.integral_eq_integral_of_support_subset hs2]
  -- Radial integration by parts produces the source coefficient β-2.
  have hp : ∀ s ∈ uIcc a b, 0 < s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact ha.trans_le hs.1
  have hw : ContDiffOn ℝ 1 (fun s : ℝ => s ^ (2 - β)) (uIcc a b) :=
    contDiffOn_id.rpow_const_of_ne fun s hs => (hp s hs).ne'
  have hac := hw.absolutelyContinuousOnInterval
  have he := hac.integral_mul_deriv_eq_deriv_mul (ContDiffOn.absolutelyContinuousOnInterval
      (hζ.of_le (by simp)).contDiffOn)
  rw [(image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl a) (hs h).1)), (image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl b) (hs h).2)), mul_zero, mul_zero] at he
  have hd : (∫ s in a..b, deriv (fun z => z ^ (2 - β)) s * ζ s) =
      (2 - β) * (∫ s in a..b, s ^ (1 - β) * ζ s) := by
    calc
      _ = ∫ s in a..b, (2 - β) * (s ^ (1 - β) * ζ s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        change deriv (fun z => z ^ (2 - β)) s * ζ s =
          (2 - β) * (s ^ (1 - β) * ζ s)
        rw [(Real.hasDerivAt_rpow_const (Or.inl (hp s hs).ne')).deriv]
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  linarith

/-- Dividing a positive-radius compact test by a power of s is integrable for every degree. -/
theorem bellmanRadialTest_integrable (β : ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioi (0 : ℝ)) (n : ℕ) :
    Integrable (fun s : BellmanPositiveTime => ψ s.val / s.val ^ n)
      (bellmanRadialWeight β) := by
  have hcont : Continuous (fun s : BellmanPositiveTime => ψ s.val / s.val ^ n) :=
    (hψ.comp continuous_subtype_val).div (continuous_subtype_val.pow n)
      (fun s => pow_ne_zero n s.property.ne')
  apply hcont.integrable_of_hasCompactSupport
  convert! (bellmanRadialTest_compact ψ hc hs).mul_right
    (f' := fun s : BellmanPositiveTime => (s.val ^ n)⁻¹) using 1

/-- Multiplying a compact angular test by a polynomial is integrable for any Radon angular
measure. -/
theorem bellmanAngularTestFactor_integrable (F : Measure ℝ) [IsFiniteMeasureOnCompacts F]
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (n : ℕ) :
    Integrable (fun y => y ^ n * ψ y) F := by
  exact ((continuous_id.pow n).mul hψ).integrable_of_hasCompactSupport hc.mul_left

/-- The radial coordinate equals s at the source coordinate point. -/
theorem bellmanTestRadius_angularPoint (w : BellmanPositiveTime × ℝ) :
    bellmanTestRadius (bellmanAngularPoint w).val = w.1.val := Real.pow_rpow_inv_natCast w.1.property.le (by norm_num)

/-- The angular coordinate equals y at the source coordinate point. -/
theorem bellmanTestAngle_angularPoint (w : BellmanPositiveTime × ℝ) :
    bellmanTestAngle (bellmanAngularPoint w).val = w.2 := by
  rw [bellmanTestAngle, bellmanTestRadius_angularPoint]
  change w.1.val * w.2 / w.1.val = w.2
  grind

/-- The radial coordinate has derivative dX/(3s²) on positive position. -/
theorem bellmanTestRadius_hasFDerivAt (w : BellmanPositiveTime × ℝ) :
    HasFDerivAt bellmanTestRadius
      ((1 / (3 * w.1.val ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (bellmanAngularPoint w).val := by
  have hx : 0 < (bellmanAngularPoint w).val.1 := pow_pos w.1.property 3
  have hd := (hasFDerivAt_fst ).rpow_const
    (p := (3 : ℝ)⁻¹) (Or.inl hx.ne')
  have he : ((bellmanAngularPoint w).val.1 ^ ((3 : ℝ)⁻¹ - 1)) =
      (w.1.val ^ 2)⁻¹ := by
    change (w.1.val ^ 3) ^ (3⁻¹ - 1) = _
    rw [← Real.rpow_natCast_mul w.1.property.le]
    norm_num
  rw [he] at hd
  convert hd using 1
  congr 1
  simp
  ring

/-- The chain rule for a separated expression in the actual angular coordinates. -/
theorem bellmanSeparatedExpression_hasFDerivAt (ζ φ : ℝ → ℝ)
    (w : BellmanPositiveTime × ℝ) (hζ : DifferentiableAt ℝ ζ w.1.val)
    (hφ : DifferentiableAt ℝ φ w.2) :
    HasFDerivAt (bellmanSeparatedExpression ζ φ)
      ((ζ w.1.val * deriv φ w.2) •
        (w.1.val⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ -
          (w.2 / (3 * w.1.val ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (φ w.2 * deriv ζ w.1.val) •
          ((1 / (3 * w.1.val ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ))
      (bellmanAngularPoint w).val := by
  have hz : HasDerivAt ζ (deriv ζ w.1.val)
      (bellmanTestRadius (bellmanAngularPoint w).val) := by
    rw [bellmanTestRadius_angularPoint]
    exact hζ.hasDerivAt
  have hp : HasDerivAt φ (deriv φ w.2)
      (bellmanTestAngle (bellmanAngularPoint w).val) := by
    rw [bellmanTestAngle_angularPoint]
    exact hφ.hasDerivAt
  -- The angular coordinate has the chain-rule differential dv/s-y dX/(3s³).
  have bellmanTestAngle_hasFDerivAt : HasFDerivAt bellmanTestAngle
        (w.1.val⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ -
          (w.2 / (3 * w.1.val ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (bellmanAngularPoint w).val := by
    have hn : bellmanTestRadius (bellmanAngularPoint w).val ≠ 0 := by
      rw [bellmanTestRadius_angularPoint]
      exact w.1.property.ne'
    have hd := (hasFDerivAt_snd ).mul ((hasDerivAt_inv hn).comp_hasFDerivAt (bellmanAngularPoint w).val
      (bellmanTestRadius_hasFDerivAt w))
    rw [bellmanTestRadius_angularPoint] at hd
    convert! hd using 1
    rw [Function.comp_apply, bellmanTestRadius_angularPoint]
    apply ContinuousLinearMap.ext
    intro z
    change w.1.val⁻¹ * z.2 - w.2 / (3 * w.1.val ^ 3) * z.1 =
      (w.1.val * w.2) * (-(w.1.val ^ 2)⁻¹ *
        (1 / (3 * w.1.val ^ 2) * z.1)) + w.1.val⁻¹ * z.2
    field_simp
    ring
  convert! ((hz.comp_hasFDerivAt (bellmanAngularPoint w).val
    (bellmanTestRadius_hasFDerivAt w)).mul
    (hp.comp_hasFDerivAt (bellmanAngularPoint w).val (bellmanTestAngle_hasFDerivAt))) using 1
  simp [Function.comp_apply, bellmanTestRadius_angularPoint,
    bellmanTestAngle_angularPoint, smul_smul, mul_assoc]

/-- The actual homogeneous stationary pair has angular measures satisfying the source
equation. -/
theorem exists_angular_adjoint (R β : ℝ) (μ η : Measure BellmanPuncturedPlane) (hp : IsBellmanAdjointPair 1 R β μ η):
    ∃ F H ,
      (μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β F ∧
        η.restrict {q | 0 < q.val.1} = bellmanAngularRep β H) ∧
      IsBellmanAngularAdjointPair 1 R β F H := by
  -- Homogeneous compared Radon measures have the exact source angular representation.
  obtain ⟨F, H, hrep, hF, hFi, hH, hHi, hlo, hhi⟩ : ∃ F H : Measure ℝ,
          (μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β F ∧
            η.restrict {q | 0 < q.val.1} = bellmanAngularRep β H) ∧
          IsFiniteMeasureOnCompacts F ∧ Measure.InnerRegular F ∧
          IsFiniteMeasureOnCompacts H ∧ Measure.InnerRegular H ∧ F ≤ H ∧
          H ≤ ENNReal.ofReal R • F := by
      refine ⟨bellmanAngularMeasure β μ, bellmanAngularMeasure β η, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨bellmanAngularMeasure_representation β μ hp.1.1 hp.2.2.2.2.2.2.1,
          bellmanAngularMeasure_representation β η hp.2.1.1 hp.2.2.2.2.2.2.2⟩
      · exact bellmanAngularMeasure_finiteOnCompacts β μ hp.1.1
      · exact bellmanAngularMeasure_innerRegular β μ hp.1.1
      · exact bellmanAngularMeasure_finiteOnCompacts β η hp.2.1.1
      · exact bellmanAngularMeasure_innerRegular β η hp.2.1.1
      · apply bellmanAngularMeasure_mono
        simpa only [ENNReal.ofReal_one, one_smul] using hp.2.2.2.1
      · rw [← bellmanAngularMeasure_smul]
        exact bellmanAngularMeasure_mono β hp.2.2.2.2.1
  let := hF
  let := hH
  refine ⟨F, H, hrep, hF, hFi, hH, hHi, ?_, hhi, ?_⟩
  · simp_all
  intro φ hφ hcφ
  -- An explicit smooth radial test makes the common angular multiplier strictly positive.
  obtain ⟨ζ, hζ, hcζ, hsζ, hK, hrel⟩ : ∃ ζ , ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ Ioo 1 3 ∧
        0 < (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) ∧
        (∫ s, deriv ζ s.val / s.val ∂bellmanRadialWeight β) =
          (β - 2) * (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) := by
    let ζ : ContDiffBump (2 : ℝ) :=
      { rIn := 1 / 4
        rOut := 1 / 2
        rIn_pos := by norm_num
        rIn_lt_rOut := by norm_num }
    have hs : tsupport ζ ⊆ Ioo 1 3 := by
      rw [ζ.tsupport_eq]
      intro s hs
      rw [Metric.mem_closedBall, Real.dist_eq] at hs
      grind
    have hc : HasCompactSupport (fun s : BellmanPositiveTime => ζ s.val / s.val ^ 2) := by
      convert! (bellmanRadialTest_compact ζ ζ.hasCompactSupport (fun s hsζ => lt_trans (by norm_num) (hs hsζ).1)).mul_right
         using 1
    have hcont : Continuous (fun s : BellmanPositiveTime => ζ s.val / s.val ^ 2) :=
      (ζ.continuous.comp continuous_subtype_val).div (continuous_subtype_val.pow 2)
        (fun s => pow_ne_zero 2 s.property.ne')
    have hself := ζ.one_of_mem_closedBall (Metric.mem_closedBall_self
      (by norm_num))
    have hp : 0 < (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) := by
      apply hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hc (fun s => div_nonneg ζ.nonneg (sq_nonneg _))
        (x := ⟨2, by norm_num⟩)
      positivity
    exact ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, hs, hp,
      bellmanRadialWeight_deriv_relation β 1 3 (by norm_num) (by norm_num) ζ ζ.contDiff hs⟩
  have hsζp : tsupport ζ ⊆ Ioi (0 : ℝ) :=
    fun s hs => lt_trans (by norm_num) (hsζ hs).1
  -- Compact angular tests with positive radial support satisfy the punctured-test support
  -- rule.
  -- The separated test extended by zero is smooth, including on the position axis.
  have he := hp.2.2.2.2.2.1 (bellmanAngularTest ζ φ) (by
      apply contDiff_iff_contDiffAt.mpr
      intro q
      by_cases hq : 0 < q.1
      · -- The separated expression is smooth at every point with positive position.
        exact ContDiffAt.congr_of_eventuallyEq
          (by
              have hr : ContDiffAt ℝ (⊤ : ℕ∞) bellmanTestRadius q :=
                contDiffAt_fst.rpow_const_of_ne hq.ne'
              exact (hζ.contDiffAt.comp q hr).mul (hφ.contDiffAt.comp q (contDiffAt_snd.div hr (Real.rpow_pos_of_pos hq _).ne')))
          (bellmanAngularTest_eventuallyEq_positive ζ φ q hq)
      · by_cases hn : q.1 = 0
        · have hz := fun h => (lt_irrefl 0) (hsζp h)
          have hr : ContinuousAt bellmanTestRadius q :=
            continuousAt_fst.rpow_const (Or.inr (by norm_num))
          have hr0 : bellmanTestRadius q = 0 := by simp [bellmanTestRadius, hn]
          have hec : ∀ᶠ z in 𝓝 q, ζ (bellmanTestRadius z) = 0 := by
            have ht : Tendsto bellmanTestRadius (𝓝 q) (𝓝 0) := hr0 ▸ hr
            exact ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hz)
          apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          filter_upwards [hec] with z hz
          simp [bellmanAngularTest, bellmanSeparatedExpression, hz, ite_self]
        · apply (contDiffAt_const ).congr_of_eventuallyEq
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (lt_of_le_of_ne (le_of_not_gt hq) hn)] with z hz
          exact ite_eq_right (not_lt_of_gt hz)) (bellmanAngularTest_support_data ζ φ hcζ hcφ hsζp).1 (by
      intro q hq he
      have hx := (bellmanAngularTest_support_data ζ φ hcζ hcφ hsζp).2 hq
      grind)
  let fx :=
    fun q => q.2 * fderiv ℝ (bellmanAngularTest ζ φ) q (1, 0)
  let fv :=
    fun q => fderiv ℝ (fun z => fderiv ℝ (bellmanAngularTest ζ φ) z (0, 1)) q (0, 1)
  have hts := (bellmanAngularTest_support_data ζ φ hcζ hcφ hsζp).2
  rw [← bellman_integral_positive_restrict μ fx (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ (1, 0)).trans hts)),
    ← bellman_integral_positive_restrict η fv ((tsupport_fderiv_apply_subset ℝ (0, 1)).trans
      ((tsupport_fderiv_apply_subset ℝ (0, 1)).trans hts)), hrep.1, hrep.2] at he
  -- The transport integral factors into the two exact radial and angular terms.
  have bellmanAngularRep_transport_integral : (∫ q, q.val.2 * fderiv ℝ (bellmanAngularTest ζ φ) q.val (1, 0)
        ∂bellmanAngularRep β F) =
        (1 / 3) * (∫ s, deriv ζ s.val / s.val ∂bellmanRadialWeight β) *
          (∫ y, y * φ y ∂F) -
        (1 / 3) * (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) *
          (∫ y, y ^ 2 * deriv φ y ∂F) := by
    have hr1 : Integrable (fun s => deriv ζ s.val / s.val)
        (bellmanRadialWeight β) := by
      simpa using bellmanRadialTest_integrable β (deriv ζ)
        (contDiff_infty_iff_deriv.mp hζ).2.continuous hcζ.deriv (tsupport_deriv_subset.trans hsζp) 1
    have ha1 : Integrable (fun y => y * φ y) F := by
      simpa using bellmanAngularTestFactor_integrable F φ
        hφ.continuous hcφ 1
    rw [bellmanAngularRep,
      isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.integral_map]
    have hfun : (fun w => (bellmanAngularPoint w).val.2 *
        fderiv ℝ (bellmanAngularTest ζ φ) (bellmanAngularPoint w).val (1, 0)) =
        (fun w =>
          (1 / 3) * (deriv ζ w.1.val / w.1.val * (w.2 * φ w.2)) -
          (1 / 3) * (ζ w.1.val / w.1.val ^ 2 * (w.2 ^ 2 * deriv φ w.2))) := by
      funext w
      -- The zero extension has the exact source transport derivative at every angular point.
      have bellmanAngularTest_transport : (bellmanAngularPoint w).val.2 *
            fderiv ℝ (bellmanAngularTest ζ φ) (bellmanAngularPoint w).val (1, 0) =
            w.2 / (3 * w.1.val) * deriv ζ w.1.val * φ w.2 -
              w.2 ^ 2 / (3 * w.1.val ^ 2) * ζ w.1.val * deriv φ w.2 := by
        rw [(bellmanAngularTest_eventuallyEq_positive ζ φ (bellmanAngularPoint w).val
          (pow_pos w.1.property 3)).fderiv_eq]
        -- The transport derivative has exactly the source factors y/(3s) and -y²/(3s²).
        rw [(bellmanSeparatedExpression_hasFDerivAt ζ φ w (ContDiff.differentiable hζ (of_eq_true (Eq.trans (congrArg Not (Eq.trans WithTop.coe_eq_zero._simp_1 ENat.top_ne_zero._simp_1)) not_false_eq_true)) ↑w.1) (ContDiff.differentiable hφ (of_eq_true (Eq.trans (congrArg Not (Eq.trans WithTop.coe_eq_zero._simp_1 ENat.top_ne_zero._simp_1)) not_false_eq_true)) w.2)).fderiv]
        change (w.1.val * w.2) *
          ((ζ w.1.val * deriv φ w.2) * (w.1.val⁻¹ * 0 - w.2 / (3 * w.1.val ^ 3) * 1) +
            (φ w.2 * deriv ζ w.1.val) * (1 / (3 * w.1.val ^ 2) * 1)) = _
        grind
      rw [bellmanAngularTest_transport]
      ring
    rw [hfun, integral_sub ((hr1.mul_prod ha1).const_mul (1 / 3))
      (((bellmanRadialTest_integrable β ζ hζ.continuous hcζ hsζp 2).mul_prod (bellmanAngularTestFactor_integrable F (deriv φ) (contDiff_infty_iff_deriv.mp hφ).2.continuous hcφ.deriv 2)).const_mul (1 / 3)), integral_const_mul, integral_const_mul,
      integral_prod_mul (fun s : BellmanPositiveTime => deriv ζ s.val / s.val)
        (fun y => y * φ y),
      integral_prod_mul (fun s : BellmanPositiveTime => ζ s.val / s.val ^ 2)
        (fun y => y ^ 2 * deriv φ y)]
    ring
  -- The second velocity integral factors with the same radial multiplier as the angular
  -- equation.
  have bellmanAngularRep_velocity_integral : (∫ q, fderiv ℝ (fun z => fderiv ℝ (bellmanAngularTest ζ φ) z (0, 1))
        q.val (0, 1) ∂bellmanAngularRep β H) =
        (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) *
          (∫ y, deriv (deriv φ) y ∂H) := by
    rw [bellmanAngularRep,
      isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.integral_map]
    have hfun : (fun w =>
        fderiv ℝ (fun z => fderiv ℝ (bellmanAngularTest ζ φ) z (0, 1))
          (bellmanAngularPoint w).val (0, 1)) =
        (fun w =>
          (ζ w.1.val / w.1.val ^ 2) * deriv (deriv φ) w.2) := by
      funext w
      -- The second velocity derivative of the zero extension is exactly ζ(s)φ''(y)/s².
      have bellmanAngularTest_velocity_second : fderiv ℝ (fun q => fderiv ℝ (bellmanAngularTest ζ φ) q (0, 1))
            (bellmanAngularPoint w).val (0, 1) =
            ζ w.1.val * deriv (deriv φ) w.2 / w.1.val ^ 2 := by
        have hf : (fun q => fderiv ℝ (bellmanAngularTest ζ φ) q (0, 1)) =ᶠ[
            𝓝 (bellmanAngularPoint w).val]
            (fun q => fderiv ℝ (bellmanSeparatedExpression ζ φ) q (0, 1)) := by
          filter_upwards [(bellmanAngularTest_eventuallyEq_positive ζ φ (bellmanAngularPoint w).val
          (pow_pos w.1.property 3)).fderiv (𝕜 := ℝ)] with q hq
          grind
        rw [hf.fderiv_eq]
        -- The second velocity derivative is exactly ζ(s)φ''(y)/s².
        have hn : bellmanTestRadius (bellmanAngularPoint w).val ≠ 0 := by
          rw [bellmanTestRadius_angularPoint]
          exact w.1.property.ne'
        have he : (fun q => fderiv ℝ (bellmanSeparatedExpression ζ φ) q (0, 1)) =ᶠ[
            𝓝 (bellmanAngularPoint w).val]
            (bellmanSeparatedExpression ζ (deriv φ) * (fun y => y⁻¹) ∘ bellmanTestRadius) := by
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (pow_pos w.1.property 3)] with q hqp
          -- The first velocity formula holds throughout the open positive-position half-plane.
          have bellmanSeparatedExpression_velocity_positive : fderiv ℝ (bellmanSeparatedExpression ζ φ) q (0, 1) =
                bellmanSeparatedExpression ζ (deriv φ) q / bellmanTestRadius q := by
            let w := bellmanAngularHomeomorph.symm ⟨q, hqp⟩
            rw [← bellmanAngularPoint_inverse q hqp]
            -- The first velocity derivative is ζ(s)φ'(y)/s.
            have bellmanSeparatedExpression_velocity : fderiv ℝ (bellmanSeparatedExpression ζ φ) (bellmanAngularPoint w).val (0, 1) =
                  ζ w.1.val * deriv φ w.2 / w.1.val := by
              rw [(bellmanSeparatedExpression_hasFDerivAt ζ φ w ((hζ.differentiable (by simp)) ↑w.1) ((hφ.differentiable (by simp)) w.2)).fderiv]
              change (ζ w.1.val * deriv φ w.2) *
                (w.1.val⁻¹ * 1 - w.2 / (3 * w.1.val ^ 3) * 0) +
                  (φ w.2 * deriv ζ w.1.val) * (1 / (3 * w.1.val ^ 2) * 0) = _
              ring
            rw [bellmanSeparatedExpression_velocity]
            rw [bellmanSeparatedExpression, bellmanTestRadius_angularPoint,
              bellmanTestAngle_angularPoint]
          rw [bellmanSeparatedExpression_velocity_positive]
          rfl
        rw [(((bellmanSeparatedExpression_hasFDerivAt ζ (deriv φ) w
          (hζ.differentiable (by simp) _) ((contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp) _)).mul ((hasDerivAt_inv hn).comp_hasFDerivAt (bellmanAngularPoint w).val
          (bellmanTestRadius_hasFDerivAt w))).congr_of_eventuallyEq he).fderiv]
        simp only [bellmanSeparatedExpression, bellmanTestRadius_angularPoint,
          bellmanTestAngle_angularPoint, Function.comp_apply]
        change (ζ w.1.val * deriv φ w.2) *
            (-(w.1.val ^ 2)⁻¹ * (1 / (3 * w.1.val ^ 2) * 0)) +
          w.1.val⁻¹ * ((ζ w.1.val * deriv (deriv φ) w.2) *
            (w.1.val⁻¹ * 1 - w.2 / (3 * w.1.val ^ 3) * 0) +
            (deriv φ w.2 * deriv ζ w.1.val) * (1 / (3 * w.1.val ^ 2) * 0)) = _
        ring
      rw [bellmanAngularTest_velocity_second]
      ring
    rw [hfun]
    exact integral_prod_mul (fun s : BellmanPositiveTime => ζ s.val / s.val ^ 2)
      (deriv (deriv φ))
  rw [bellmanAngularRep_transport_integral,
    bellmanAngularRep_velocity_integral, hrel] at he
  grind

/-- A genuine homogeneous pair produces compatible angular measures, densities and finite
tails. -/
theorem exists_angular_densities_tail (R β : ℝ) (hR : 1 ≤ R) (μ η : Measure BellmanPuncturedPlane) (hp : IsBellmanAdjointPair 1 R β μ η):
    ∃ (F H : Measure ℝ) (f h J : ℝ → ℝ),
      (μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β F ∧
        η.restrict {q | 0 < q.val.1} = bellmanAngularRep β H) ∧
      (
      F = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
      H = volume.withDensity (fun y => ENNReal.ofReal (h y)) ∧
      LocallyIntegrable f volume ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
      (∀ a b , a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
      (∀ a b , a ≤ b → AbsolutelyContinuousOnInterval J a b) ∧
      (∀ᵐ y ∂volume, f y ≤ h y ∧ h y ≤ R * f y) ∧
      (∀ᵐ y ∂volume, deriv h y = J y - y ^ 2 * f y / 3) ∧
      (∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y)) ∧
      IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y | 2 < |y|} volume := by
  obtain ⟨F, H, hrep, hang⟩ := exists_angular_adjoint R β μ η hp
  obtain ⟨f, h, J, hd⟩ := angular_has_densities R β hR F H hang
  let := hp.1.1
  let := hang.1
  exact ⟨F, H, f, h, J, hrep, hd,
    bellmanAngularDensity_tail β μ F hrep.1 f hd.1 hd.2.2.1 hd.2.2.2.1⟩

end KineticAleksandrovChallenge
