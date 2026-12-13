module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.OriginExtensionContinuous
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.Geometry
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.HomogeneousTestLift
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open Real

variable (w : BellmanPositiveTime × ℝ)

section
open Set MeasureTheory
/-- Each coordinate is bounded by its exact gauge weight. -/
theorem bellmanGauge_coordinate_bounds (q : ℝ × ℝ) :
    |q.1| ≤ bellmanGauge q ^ 3 ∧ |q.2| ≤ bellmanGauge q := by
  have hr := bellmanGauge_nonneg q
  have he := bellmanGauge_pow_six q
  unfold bellmanGaugePower at he
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (pow_nonneg hr 3)).mp
    rw [sq_abs, ← pow_mul]
    norm_num only at *
    nlinarith [show 0 ≤ q.2 ^ 6 by positivity]
  · apply (pow_le_pow_iff_left₀ (abs_nonneg _) hr (by decide : 6 ≠ 0)).mp
    rw [pow_abs, abs_of_nonneg (by positivity : 0 ≤ q.2 ^ 6)]
    nlinarith [sq_nonneg q.1]

/-- Absolute real powers of exponent greater than minus one are locally integrable. -/
theorem bellman_abs_rpow_locallyIntegrable (p : ℝ) (hp : -1 < p) :
    LocallyIntegrable (fun x : ℝ => |x| ^ p) volume := by
  have hm : Measurable (fun x : ℝ => |x| ^ p) :=
    measurable_of_continuousOn_compl_singleton 0
      (continuous_abs.continuousOn.rpow_const (fun x hx => Or.inl
        (abs_pos.mpr (by simpa only [mem_compl_iff, mem_singleton_iff] using hx)).ne'))
  apply locallyIntegrable_of_norm_le_rpow (by simp) (C := 1) (α := -p)
  · simpa using (show -p < 1 by linarith)
  · filter_upwards [] with x
    simp only [norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),
      neg_neg, one_mul]
    exact le_rfl
  · exact hm.aestronglyMeasurable

section
variable {f : (ℝ × ℝ) → ℝ} {X v : ℝ} (hf : DifferentiableAt ℝ f (X, v))
include hf

/-- The position slice derivative is the literal position jet. -/
theorem bellman_hasDerivAt_first :
    HasDerivAt (fun Y => f (Y, v)) (bellmanDx f (X, v)) X := by
  have hh := hf.hasFDerivAt.comp_hasDerivAt X
    ((hasDerivAt_id X).prodMk (hasDerivAt_const X v))
  simpa only [bellmanDx, Function.comp_def, id_eq] using hh

/-- The velocity slice derivative is the literal velocity jet. -/
theorem bellman_hasDerivAt_second :
    HasDerivAt (fun w => f (X, w)) (bellmanDv f (X, v)) v := by
  have hh := hf.hasFDerivAt.comp_hasDerivAt v
    ((hasDerivAt_const v X).prodMk (hasDerivAt_id v))
  simpa only [bellmanDv, Function.comp_def, id_eq] using hh

end

/-- Positive Radon measure on the actual punctured plane. -/
def IsBellmanRadon (μ : Measure BellmanPuncturedPlane) : Prop :=
  IsFiniteMeasureOnCompacts μ ∧ Measure.InnerRegular μ

/-- The source's unnormalized homogeneous adjoint pair, without a density assumption. -/
def IsBellmanAdjointPair (lam Lam β : ℝ) (μ η : Measure BellmanPuncturedPlane) : Prop :=
  IsBellmanRadon μ ∧ IsBellmanRadon η ∧ (μ ≠ 0 ∨ η ≠ 0) ∧
    ENNReal.ofReal lam • μ ≤ η ∧ η ≤ ENNReal.ofReal Lam • μ ∧
    IsBellmanStationaryAdjointPair μ η ∧
    HasBellmanDensityDegree β μ ∧ HasBellmanDensityDegree β η

/-- Admissible degrees for the source's unnormalized ellipticity interval. -/
def bellmanDegrees (lam Lam : ℝ) : Set ℝ :=
  {β | ∃ μ η : Measure BellmanPuncturedPlane, IsBellmanAdjointPair lam Lam β μ η}

/-- The normalized pair condition is exactly membership in the degree set. -/
theorem mem_bellmanAdmissibleDegrees_iff (ratio β : ℝ) :
    β ∈ bellmanAdmissibleDegrees ratio ↔
      ∃ μ η : Measure BellmanPuncturedPlane, IsBellmanAdjointPair 1 ratio β μ η := by
  simp only [bellmanAdmissibleDegrees, mem_ofPred_eq, IsBellmanAdjointPair,
    IsBellmanRadon, ENNReal.ofReal_one, one_smul, and_assoc]

/-- Nontriviality of a compared pair forces its first measure to be nonzero. -/
theorem IsBellmanAdjointPair.left_ne_zero {lam Lam β : ℝ}
    {μ η : Measure BellmanPuncturedPlane} (h : IsBellmanAdjointPair lam Lam β μ η) :
    μ ≠ 0 := by
  intro hμ
  have hη : η = 0 := le_antisymm (by simpa only [hμ, smul_zero] using h.2.2.2.2.1)
    (bot_le : (⊥ : Measure BellmanPuncturedPlane) ≤ η)
  rcases h.2.2.1 with h | h
  · exact h hμ
  · exact h hη
end

section
open MeasureTheory Set
/-- The open positive-position half-plane, with its actual product-plane carrier. -/
abbrev BellmanPositivePositionPlane := {q : ℝ × ℝ // 0 < q.1}

/-- The source coordinates X=s³ and v=sy on positive position. -/
def bellmanAngularPoint (w : BellmanPositiveTime × ℝ) : BellmanPuncturedPlane :=
  ⟨(w.1.val ^ 3, w.1.val * w.2), by
    intro h
    have hx := congrArg Prod.fst h
    exact (pow_ne_zero 3 (ne_of_gt w.1.property)) hx⟩

/-- The source radial measure for density degree β, with no angular density assumption. -/
def bellmanRadialWeight (β : ℝ) : Measure BellmanPositiveTime :=
  bellmanPositiveTimeVolume.withDensity (fun s => ENNReal.ofReal (s.val ^ (3 - β)))

/-- The literal homogeneous representation of an arbitrary positive angular measure. -/
def bellmanAngularRep (β : ℝ) (F : Measure ℝ) : Measure BellmanPuncturedPlane :=
  Measure.map bellmanAngularPoint ((bellmanRadialWeight β).prod F)

/-- The positive cubic root used in the inverse coordinate map. -/
def bellmanPositionRoot (q : BellmanPositivePositionPlane) : BellmanPositiveTime :=
  ⟨q.val.1 ^ ((3 : ℝ)⁻¹), rpow_pos_of_pos q.property _⟩

/-- The position root cubed is the original positive position. -/
theorem bellmanPositionRoot_cube (q : BellmanPositivePositionPlane) :
    (bellmanPositionRoot q).val ^ 3 = q.val.1 :=
  rpow_inv_natCast_pow q.property.le (by norm_num : (3 : ℕ) ≠ 0)

/-- Radial-angular coordinates are a homeomorphism onto the positive-position half-plane. -/
def bellmanAngularHomeomorph :
    (BellmanPositiveTime × ℝ) ≃ₜ BellmanPositivePositionPlane where
  toFun w := ⟨(w.1.val ^ 3, w.1.val * w.2), pow_pos w.1.property 3⟩
  invFun q := (bellmanPositionRoot q, q.val.2 / (bellmanPositionRoot q).val)
  left_inv w := by
    have he : ((w.1.val ^ 3 : ℝ) ^ ((3 : ℝ)⁻¹)) = w.1.val :=
      pow_rpow_inv_natCast w.1.property.le (by norm_num : (3 : ℕ) ≠ 0)
    apply Prod.ext
    · apply Subtype.ext
      exact he
    · dsimp [bellmanPositionRoot]
      rw [he, mul_div_cancel_left₀ _ w.1.property.ne']
  right_inv q := by
    apply Subtype.ext
    exact Prod.ext (bellmanPositionRoot_cube q)
      (mul_div_cancel₀ q.val.2 (bellmanPositionRoot q).property.ne')
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    have hroot : Continuous (fun q : BellmanPositivePositionPlane =>
        q.val.1 ^ ((3 : ℝ)⁻¹)) := by
      apply Continuous.rpow_const
      · fun_prop
      · intro q
        exact Or.inl q.property.ne'
    apply Continuous.prodMk
    · exact hroot.subtype_mk _
    · exact (continuous_snd.comp continuous_subtype_val).div hroot
        (fun q => (rpow_pos_of_pos q.property _).ne')

/-- The literal angular point map is continuous. -/
theorem continuous_bellmanAngularPoint : Continuous bellmanAngularPoint := by
  unfold bellmanAngularPoint
  fun_prop

/-- Positive radial scaling acts as the kinetic dilation in the source coordinates. -/
theorem bellmanAngularPoint_dilation (r : ℝ) (hr : 0 < r)
    (w : BellmanPositiveTime × ℝ) :
    bellmanDilation r hr (bellmanAngularPoint w) =
      bellmanAngularPoint (⟨r * w.1.val, mul_pos hr w.1.property⟩, w.2) := by
  apply Subtype.ext
  change (r ^ 3 * w.1.val ^ 3, r * (w.1.val * w.2)) =
    ((r * w.1.val) ^ 3, (r * w.1.val) * w.2)
  ext <;> ring
end

/-- Positive radius and log radius are homeomorphic, with exponential as the inverse. -/
def bellmanLogRadiusHomeomorph : BellmanPositiveTime ≃ₜ ℝ where
  toFun s := log s.val
  invFun t := ⟨exp t, exp_pos t⟩
  left_inv s := by
    apply Subtype.ext
    exact exp_log s.property
  right_inv t := log_exp t
  continuous_toFun := continuous_subtype_val.log (fun s => s.property.ne')
  continuous_invFun := continuous_exp.subtype_mk _

/-- The log-radius/angular product coordinates retain the literal angular variable. -/
def bellmanLogAngularHomeomorph : (BellmanPositiveTime × ℝ) ≃ₜ (ℝ × ℝ) :=
  bellmanLogRadiusHomeomorph.prodCongr (Homeomorph.refl ℝ)

section
open MeasureTheory Set Topology
/-- The positive-position half-plane embeds in the actual punctured plane. -/
def bellmanPositivePositionInclusion (q : BellmanPositivePositionPlane) :
    BellmanPuncturedPlane := ⟨q.val, by
  intro h
  have hx := congrArg Prod.fst h
  exact q.property.ne' hx⟩

/-- The positive-position inclusion is an open embedding. -/
theorem isOpenEmbedding_bellmanPositivePositionInclusion :
    IsOpenEmbedding bellmanPositivePositionInclusion := by
  have hpunct : IsOpenEmbedding (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  apply IsOpenEmbedding.of_comp bellmanPositivePositionInclusion hpunct
  change IsOpenEmbedding (Subtype.val : BellmanPositivePositionPlane → ℝ × ℝ)
  exact (isOpen_lt continuous_const continuous_fst).isOpenEmbedding_subtypeVal

/-- The literal coordinate point is the positive-position inclusion after the homeomorphism. -/
theorem bellmanAngularPoint_eq_comp :
    bellmanAngularPoint = bellmanPositivePositionInclusion ∘ bellmanAngularHomeomorph := rfl

/-- The source coordinates form an open embedding into the punctured plane. -/
theorem isOpenEmbedding_bellmanAngularPoint : IsOpenEmbedding bellmanAngularPoint := by
  rw [bellmanAngularPoint_eq_comp]
  exact isOpenEmbedding_bellmanPositivePositionInclusion.comp
    bellmanAngularHomeomorph.isOpenEmbedding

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

/-- Pullback along the literal source coordinates, retaining possible angular singular
measures. -/
def bellmanAngularPullback (μ : Measure BellmanPuncturedPlane) :
    Measure (BellmanPositiveTime × ℝ) := Measure.comap bellmanAngularPoint μ

/-- Mapping the coordinate pullback recovers precisely restriction to positive position. -/
theorem map_bellmanAngularPullback (μ : Measure BellmanPuncturedPlane) :
    Measure.map bellmanAngularPoint (bellmanAngularPullback μ) =
      μ.restrict {q | 0 < q.val.1} := by
  rw [bellmanAngularPullback,
    isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.map_comap,
    range_bellmanAngularPoint]

/-- Pulling back a locally finite measure gives a locally finite coordinate measure. -/
theorem bellmanAngularPullback_finiteOnCompacts (μ : Measure BellmanPuncturedPlane)
    (hμ : IsFiniteMeasureOnCompacts μ) : IsFiniteMeasureOnCompacts (bellmanAngularPullback μ) := by
  let : IsFiniteMeasureOnCompacts μ := hμ
  exact IsFiniteMeasureOnCompacts.comap' μ continuous_bellmanAngularPoint
    isOpenEmbedding_bellmanAngularPoint.measurableEmbedding
end

section
open MeasureTheory Set
variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]

/-- A homeomorphism transports a measurable density by its actual inverse. -/
theorem bellman_map_withDensity (T : A ≃ₜ B) (μ : Measure A)
    (f : A → ENNReal) (hf : Measurable f) :
    Measure.map T (μ.withDensity f) =
      (Measure.map T μ).withDensity (fun q => f (T.symm q)) := by
  ext S hS
  rw [Measure.map_apply T.measurable hS, withDensity_apply _ (T.measurable hS),
    withDensity_apply _ hS]
  rw [setLIntegral_map hS (show Measurable (fun q => f (T.symm q)) from
    hf.comp T.symm.measurable) T.measurable]
  simp

/-- A continuous real weight preserves finiteness on compact sets. -/
theorem bellman_withDensity_finiteOnCompacts [T2Space A] (μ : Measure A)
    [IsFiniteMeasureOnCompacts μ] (f : A → ℝ) (hf : Continuous f) :
    IsFiniteMeasureOnCompacts (μ.withDensity (fun q => ENNReal.ofReal (f q))) where
  lt_top_of_isCompact K hK := by
    obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn
    calc
      μ.withDensity (fun q => ENNReal.ofReal (f q)) K =
          ∫⁻ q in K, ENNReal.ofReal (f q) ∂μ := withDensity_apply _ hK.measurableSet
      _ ≤ ∫⁻ _q in K, ENNReal.ofReal M ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
        exact ENNReal.ofReal_le_ofReal (hM ⟨q, hq, rfl⟩)
      _ = ENNReal.ofReal M * μ K := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top hK.measure_lt_top

/-- A homeomorphism preserves finiteness on compact sets. -/
theorem bellman_map_homeomorph_finiteOnCompacts [T2Space A] [T2Space B]
    (T : A ≃ₜ B) (μ : Measure A) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (Measure.map T μ) where
  lt_top_of_isCompact K hK := by
    rw [Measure.map_apply T.measurable hK.measurableSet]
    have he : T ⁻¹' K = T.symm '' K := by
      ext q
      constructor
      · intro hq
        exact ⟨T q, hq, T.symm_apply_apply q⟩
      · rintro ⟨z, hz, rfl⟩
        change T (T.symm z) ∈ K
        rw [T.apply_symm_apply]
        exact hz
    rw [he]
    exact (hK.image T.symm.continuous).measure_lt_top

/-- A positive position scale acts as an actual homeomorphism of the positive radial carrier. -/
def bellmanRadialScale (r : ℝ) (hr : 0 < r) :
    BellmanPositiveTime ≃ₜ BellmanPositiveTime where
  toFun s := ⟨r * s.val, mul_pos hr s.property⟩
  invFun s := ⟨r⁻¹ * s.val, mul_pos (inv_pos.mpr hr) s.property⟩
  left_inv s := by
    apply Subtype.ext
    simp only [inv_mul_cancel_left₀ hr.ne']
  right_inv s := by
    apply Subtype.ext
    simp only [mul_inv_cancel_left₀ hr.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Positive radial volume transforms by the inverse radial factor. -/
theorem map_bellmanPositiveTimeVolume_radialScale (r : ℝ) (hr : 0 < r) :
    Measure.map (bellmanRadialScale r hr) bellmanPositiveTimeVolume =
      ENNReal.ofReal r⁻¹ • bellmanPositiveTimeVolume := by
  have he : MeasurableEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  apply he.map_injective
  rw [Measure.map_map he.measurable (bellmanRadialScale r hr).measurable]
  change Measure.map ((fun t : ℝ => r * t) ∘
    (Subtype.val : BellmanPositiveTime → ℝ)) bellmanPositiveTimeVolume = _
  rw [← Measure.map_map (by fun_prop) he.measurable,
    map_bellmanPositiveTimeVolume_coe, map_positiveVolume_mul r hr,
    Measure.map_smul _ he.measurable.aemeasurable, map_bellmanPositiveTimeVolume_coe]
end

section
open MeasureTheory Measure Set
/-- The literal radial weight is finite on compact subsets of positive radius. -/
instance bellmanRadialWeight_finiteOnCompacts (β : ℝ) :
    IsFiniteMeasureOnCompacts (bellmanRadialWeight β) := by
  apply bellman_withDensity_finiteOnCompacts
  apply Continuous.rpow_const continuous_subtype_val
  intro s
  exact Or.inl s.property.ne'

/-- The literal radial weight is sigma finite. -/
instance bellmanRadialWeight_sigmaFinite (β : ℝ) : SigmaFinite (bellmanRadialWeight β) := by
  let : LocallyCompactSpace BellmanPositiveTime := isOpen_Ioi.locallyCompactSpace
  infer_instance

/-- Positive radial Lebesgue measure gives positive mass to every nonempty open radial set. -/
instance bellmanPositiveTimeVolume_isOpenPosMeasure :
    IsOpenPosMeasure bellmanPositiveTimeVolume := by
  constructor
  intro U hU hUne
  have he : Topology.IsOpenEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
    isOpen_Ioi.isOpenEmbedding_subtypeVal
  have ho : IsOpen (Subtype.val '' U : Set ℝ) := he.isOpen_iff_image_isOpen.mp hU
  rw [bellmanPositiveTimeVolume, he.measurableEmbedding.comap_apply,
    Measure.restrict_apply ho.measurableSet]
  have hs : (Subtype.val '' U : Set ℝ) ⊆ Ioi (0 : ℝ) := by
    rintro s ⟨t, _, rfl⟩
    exact t.property
  rw [inter_eq_left.mpr hs]
  exact (ho.measure_pos volume (hUne.image Subtype.val)).ne'

/-- The source radial measure is positive on every nonempty open radial set. -/
instance bellmanRadialWeight_isOpenPosMeasure (β : ℝ) :
    IsOpenPosMeasure (bellmanRadialWeight β) := by
  have hm : Measurable (fun s : BellmanPositiveTime =>
      ENNReal.ofReal (s.val ^ (3 - β))) := by fun_prop
  have hn : ∀ᵐ s ∂bellmanPositiveTimeVolume,
      ENNReal.ofReal (s.val ^ (3 - β)) ≠ 0 :=
    ae_of_all _ fun s => (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos s.property _)).ne'
  have hac := withDensity_absolutelyContinuous' hm.aemeasurable hn
  constructor
  intro U hU hUne hz
  exact (hU.measure_pos bellmanPositiveTimeVolume hUne).ne'
    (hac hz)
end

section
open Set
/-- The real-valued radius used in a separated test on positive position. -/
def bellmanTestRadius (q : ℝ × ℝ) : ℝ := q.1 ^ ((3 : ℝ)⁻¹)

/-- The angular coordinate used in a separated test on positive position. -/
def bellmanTestAngle (q : ℝ × ℝ) : ℝ := q.2 / bellmanTestRadius q

/-- The literal separated expression, before extension across the position axis. -/
def bellmanSeparatedExpression (ζ φ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ζ (bellmanTestRadius q) * φ (bellmanTestAngle q)

/-- The radial coordinate equals s at the source coordinate point. -/
theorem bellmanTestRadius_angularPoint :
    bellmanTestRadius (bellmanAngularPoint w).val = w.1.val := by
  exact pow_rpow_inv_natCast w.1.property.le (by norm_num : (3 : ℕ) ≠ 0)

/-- The angular coordinate equals y at the source coordinate point. -/
theorem bellmanTestAngle_angularPoint :
    bellmanTestAngle (bellmanAngularPoint w).val = w.2 := by
  rw [bellmanTestAngle, bellmanTestRadius_angularPoint]
  change w.1.val * w.2 / w.1.val = w.2
  field_simp [w.1.property.ne']

/-- The radial coordinate has derivative dX/(3s²) on positive position. -/
theorem bellmanTestRadius_hasFDerivAt :
    HasFDerivAt bellmanTestRadius
      ((1 / (3 * w.1.val ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (bellmanAngularPoint w).val := by
  have hx := pow_pos w.1.property 3
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := (bellmanAngularPoint w).val)).rpow_const
    (p := (3 : ℝ)⁻¹) (Or.inl hx.ne')
  change HasFDerivAt bellmanTestRadius
    (((3 : ℝ)⁻¹ * ((bellmanAngularPoint w).val.1 ^ ((3 : ℝ)⁻¹ - 1))) •
      ContinuousLinearMap.fst ℝ ℝ ℝ) _ at hd
  have he : ((bellmanAngularPoint w).val.1 ^ ((3 : ℝ)⁻¹ - 1)) =
      (w.1.val ^ 2)⁻¹ := by
    change (w.1.val ^ 3) ^ ((3 : ℝ)⁻¹ - 1) = _
    rw [← rpow_natCast_mul w.1.property.le]
    norm_num
  rw [he] at hd
  convert hd using 1
  congr 1
  simp
  ring

/-- The angular coordinate has the chain-rule differential dv/s-y dX/(3s³). -/
theorem bellmanTestAngle_hasFDerivAt :
    HasFDerivAt bellmanTestAngle
      (w.1.val⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (w.2 / (3 * w.1.val ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (bellmanAngularPoint w).val := by
  have hn : bellmanTestRadius (bellmanAngularPoint w).val ≠ 0 := by
    rw [bellmanTestRadius_angularPoint]
    exact w.1.property.ne'
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt (bellmanAngularPoint w).val
    (bellmanTestRadius_hasFDerivAt w)
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := (bellmanAngularPoint w).val)).mul hi
  rw [bellmanTestRadius_angularPoint] at hd
  convert! hd using 1
  rw [Function.comp_apply, bellmanTestRadius_angularPoint]
  apply ContinuousLinearMap.ext
  intro z
  change w.1.val⁻¹ * z.2 - w.2 / (3 * w.1.val ^ 3) * z.1 =
    (w.1.val * w.2) * (-(w.1.val ^ 2)⁻¹ *
      (1 / (3 * w.1.val ^ 2) * z.1)) + w.1.val⁻¹ * z.2
  field_simp [w.1.property.ne']
  ring
end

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
  have hd := (hz.comp_hasFDerivAt (bellmanAngularPoint w).val
    (bellmanTestRadius_hasFDerivAt w)).mul
    (hp.comp_hasFDerivAt (bellmanAngularPoint w).val (bellmanTestAngle_hasFDerivAt w))
  convert! hd using 1
  simp only [Function.comp_apply, bellmanTestRadius_angularPoint,
    bellmanTestAngle_angularPoint, smul_smul, mul_assoc]

/-- The transport derivative has exactly the source factors y/(3s) and -y²/(3s²). -/
theorem bellmanSeparatedExpression_transport (ζ φ : ℝ → ℝ)
    (w : BellmanPositiveTime × ℝ) (hζ : DifferentiableAt ℝ ζ w.1.val)
    (hφ : DifferentiableAt ℝ φ w.2) :
    (bellmanAngularPoint w).val.2 *
      fderiv ℝ (bellmanSeparatedExpression ζ φ) (bellmanAngularPoint w).val (1, 0) =
      w.2 / (3 * w.1.val) * deriv ζ w.1.val * φ w.2 -
        w.2 ^ 2 / (3 * w.1.val ^ 2) * ζ w.1.val * deriv φ w.2 := by
  rw [(bellmanSeparatedExpression_hasFDerivAt ζ φ w hζ hφ).fderiv]
  change (w.1.val * w.2) *
    ((ζ w.1.val * deriv φ w.2) * (w.1.val⁻¹ * 0 - w.2 / (3 * w.1.val ^ 3) * 1) +
      (φ w.2 * deriv ζ w.1.val) * (1 / (3 * w.1.val ^ 2) * 1)) = _
  field_simp [w.1.property.ne']
  ring

/-- The first velocity derivative is ζ(s)φ'(y)/s. -/
theorem bellmanSeparatedExpression_velocity (ζ φ : ℝ → ℝ)
    (w : BellmanPositiveTime × ℝ) (hζ : DifferentiableAt ℝ ζ w.1.val)
    (hφ : DifferentiableAt ℝ φ w.2) :
    fderiv ℝ (bellmanSeparatedExpression ζ φ) (bellmanAngularPoint w).val (0, 1) =
      ζ w.1.val * deriv φ w.2 / w.1.val := by
  rw [(bellmanSeparatedExpression_hasFDerivAt ζ φ w hζ hφ).fderiv]
  change (ζ w.1.val * deriv φ w.2) *
    (w.1.val⁻¹ * 1 - w.2 / (3 * w.1.val ^ 3) * 0) +
      (φ w.2 * deriv ζ w.1.val) * (1 / (3 * w.1.val ^ 2) * 0) = _
  simp only [mul_one, mul_zero, sub_zero, add_zero, div_eq_mul_inv]

section
open MeasureTheory
/-- The source angular equation with the literal measure comparison bounds.
No density, regularity of a density, or moment bound is included in this predicate. -/
def IsBellmanAngularAdjointPair (lam Lam β : ℝ) (F H : Measure ℝ) : Prop :=
  IsFiniteMeasureOnCompacts F ∧ Measure.InnerRegular F ∧
    IsFiniteMeasureOnCompacts H ∧ Measure.InnerRegular H ∧ ENNReal.ofReal lam • F ≤ H ∧
    H ≤ ENNReal.ofReal Lam • F ∧
    ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ y, deriv (deriv φ) y ∂H) - (1 / 3 : ℝ) * (∫ y, y ^ 2 * deriv φ y ∂F) +
        ((β - 2) / 3) * (∫ y, y * φ y ∂F) = 0
end

section
open MeasureTheory Set
/-- The angular equation gives a literal locally integrable flux with a weighted-measure
derivative. -/
theorem bellmanAngularFlux_weak (R β : ℝ) (F H : Measure ℝ)
    (hang : IsBellmanAngularAdjointPair 1 R β F H) :
    ∃ j : ℝ, ∀ φ : BellmanRealTest,
      (∫ x, deriv φ x ∂H) =
        (1 / 3 : ℝ) * (∫ x, x ^ 2 * φ x ∂F) -
          (∫ x, φ x * (j - ((β - 2) / 3) * bellmanMeasurePrimitive F id 0 x)) := by
  let : IsFiniteMeasureOnCompacts F := hang.1
  let : IsFiniteMeasureOnCompacts H := hang.2.2.1
  let A := bellmanMeasurePrimitive F id 0
  have hA :=
    bellmanMeasurePrimitive_locallyIntegrable F id continuous_id
  have h1H : LocallyIntegrable (fun _ : ℝ => (1 : ℝ)) H :=
    continuous_const.locallyIntegrable
  have h2F : LocallyIntegrable (fun x : ℝ => x ^ 2) F :=
    (continuous_id.pow 2).locallyIntegrable
  let L : BellmanRealTest →ₗ[ℝ] ℝ :=
    (bellmanWeightedTestIntegral H (fun _ => 1)).comp bellmanTestDerivativeLinearMap -
      (1 / 3 : ℝ) • bellmanWeightedTestIntegral F (fun x => x ^ 2) -
      ((β - 2) / 3) • bellmanWeightedTestIntegral volume A
  have hL (φ : BellmanRealTest) : L φ = (∫ x, deriv φ x ∂H) -
      (1 / 3 : ℝ) * (∫ x, φ x * x ^ 2 ∂F) -
      ((β - 2) / 3) * (∫ x, φ x * A x) := by
    change bellmanWeightedTestIntegral H (fun _ => 1) (bellmanTestDerivative φ) -
      (1 / 3 : ℝ) * bellmanWeightedTestIntegral F (fun x => x ^ 2) φ -
      ((β - 2) / 3) * bellmanWeightedTestIntegral volume A φ = _
    rw [bellmanWeightedTestIntegral_apply H _ h1H,
      bellmanWeightedTestIntegral_apply F _ h2F,
      bellmanWeightedTestIntegral_apply volume A hA]
    simp only [bellmanTestDerivative, mul_one]
    rfl
  have hzero : ∀ φ : BellmanRealTest, L (bellmanTestDerivative φ) = 0 := by
    intro φ
    rw [hL]
    change (∫ x, deriv (deriv φ) x ∂H) -
      (1 / 3 : ℝ) * (∫ x, deriv φ x * x ^ 2 ∂F) -
      ((β - 2) / 3) * (∫ x, deriv φ x * A x) = 0
    have he := hang.2.2.2.2.2.2 φ φ.contDiff φ.hasCompactSupport
    have hw := bellmanMeasurePrimitive_weak F id continuous_id φ
      φ.contDiff φ.hasCompactSupport
    have hswap : (∫ x, deriv φ x * A x) = -∫ x, x * φ x ∂F := by
      rw [show (fun x => deriv φ x * A x) = (fun x => A x * deriv φ x) by
        funext x; ring]
      exact hw
    have hswap2 : (∫ x, deriv φ x * x ^ 2 ∂F) = ∫ x, x ^ 2 * deriv φ x ∂F := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => mul_comm _ _
    rw [hswap, hswap2]
    linear_combination he
  obtain ⟨k, hk⟩ := bellman_test_derivative_kernel L hzero
  refine ⟨-k, ?_⟩
  intro φ
  have he := hk φ
  rw [hL] at he
  have hiA : Integrable (fun x => φ x * A x) volume := by
    simpa only [smul_eq_mul] using
      hA.integrable_smul_left_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
  have hiφ : Integrable (fun x => φ x) volume :=
    φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hJI : (∫ x, φ x * (-k - ((β - 2) / 3) * A x)) =
      -k * (∫ x, φ x) - ((β - 2) / 3) * (∫ x, φ x * A x) := by
    rw [show (fun x => φ x * (-k - ((β - 2) / 3) * A x)) =
        (fun x => -k * φ x - ((β - 2) / 3) * (φ x * A x)) by funext x; ring,
      integral_sub (hiφ.const_mul (-k)) (hiA.const_mul _),
      integral_const_mul, integral_const_mul]
  change (∫ x, deriv φ x ∂H) =
    (1 / 3 : ℝ) * (∫ x, x ^ 2 * φ x ∂F) -
      (∫ x, φ x * (-k - ((β - 2) / 3) * A x))
  rw [hJI, show (fun x => x ^ 2 * φ x) = (fun x => φ x * x ^ 2) by funext x; ring]
  linarith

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
end

end HypoellipticAleksandrov.KineticAleksandrov
