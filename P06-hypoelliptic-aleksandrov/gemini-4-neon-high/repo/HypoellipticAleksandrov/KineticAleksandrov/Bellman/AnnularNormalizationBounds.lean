module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularDisintegrationLogFactorization
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularEquationTestIntegrability
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.FundamentalMeasureEndpoint
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AxisAnnihilationJets
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open MeasureTheory Set

/-- The normalized unit-log-radius section of the actual reweighted homogeneous measure. -/
def bellmanAngularMeasure (β : ℝ) (μ : Measure BellmanPuncturedPlane) : Measure ℝ :=
  bellmanRadialHaarFactor⁻¹ • bellmanUnitSection (bellmanLogAngularMeasure β μ)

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

/-- The weighted log-coordinate factorization uses the actual radial reference measure. -/
theorem bellmanLogAngularMeasure_factorization_radial (β : ℝ)
    (μ : Measure BellmanPuncturedPlane) (hμ : IsFiniteMeasureOnCompacts μ)
    (hd : HasBellmanDensityDegree β μ) :
    bellmanLogAngularMeasure β μ =
      bellmanLogRadialHaar.prod (bellmanAngularMeasure β μ) := by
  let : IsFiniteMeasureOnCompacts (bellmanLogAngularMeasure β μ) :=
    bellmanLogAngularMeasure_finiteOnCompacts β μ hμ
  let : IsFiniteMeasureOnCompacts (bellmanUnitSection (bellmanLogAngularMeasure β μ)) :=
    bellmanUnitSection_finiteOnCompacts _
  rw [bellmanLogRadialHaar_eq_smul_volume, bellmanAngularMeasure,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    mul_inv_cancel₀ bellmanRadialHaarFactor_ne_zero, one_smul]
  exact bellmanLogAngularMeasure_factorization β μ hμ hd

/-- The actual coordinate measure after degree removal factors as ds/s times its angular
measure. -/
theorem bellmanAngularPullback_reweighted_factorization (β : ℝ)
    (μ : Measure BellmanPuncturedPlane) (hμ : IsFiniteMeasureOnCompacts μ)
    (hd : HasBellmanDensityDegree β μ) :
    (bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β) =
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
  exact bellmanLogAngularMeasure_factorization_radial β μ hμ hd

/-- Undoing the degree weight on ds/s gives exactly s^(3-β) ds. -/
theorem bellmanRadialHaar_reweight (β : ℝ) :
    bellmanRadialHaar.withDensity
      (fun s : BellmanPositiveTime => ENNReal.ofReal (s.val ^ (4 - β))) =
      bellmanRadialWeight β := by
  have h1 : Measurable (fun s : BellmanPositiveTime => ENNReal.ofReal s.val⁻¹) := by
    fun_prop
  have h2 : Measurable (fun s : BellmanPositiveTime =>
      ENNReal.ofReal (s.val ^ (4 - β))) := by fun_prop
  rw [bellmanRadialHaar, ← withDensity_mul _ h1 h2]
  unfold bellmanRadialWeight
  congr 1
  funext s
  change ENNReal.ofReal s.val⁻¹ * ENNReal.ofReal (s.val ^ (4 - β)) = _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr s.property.le),
    ← Real.rpow_neg_one, ← Real.rpow_add s.property]
  congr 1
  congr 1
  ring

/-- The inverse degree-removing weight is the reciprocal real-power weight. -/
theorem bellmanRadialDegreeWeight_inv (β : ℝ) (w : BellmanPositiveTime × ℝ) :
    (bellmanRadialDegreeWeight β w)⁻¹ = ENNReal.ofReal (w.1.val ^ (4 - β)) := by
  rw [bellmanRadialDegreeWeight,
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos w.1.property _),
    ← Real.rpow_neg w.1.property.le]
  congr 1
  congr 1
  ring

/-- The actual homogeneous coordinate measure is s^(3-β) ds times its actual angular measure. -/
theorem bellmanAngularPullback_factorization (β : ℝ)
    (μ : Measure BellmanPuncturedPlane) (hμ : IsFiniteMeasureOnCompacts μ)
    (hd : HasBellmanDensityDegree β μ) :
    bellmanAngularPullback μ =
      (bellmanRadialWeight β).prod (bellmanAngularMeasure β μ) := by
  let : IsFiniteMeasureOnCompacts (bellmanAngularMeasure β μ) :=
    bellmanAngularMeasure_finiteOnCompacts β μ hμ
  have hn : ∀ᵐ w ∂bellmanAngularPullback μ, bellmanRadialDegreeWeight β w ≠ 0 :=
    ae_of_all _ fun w => (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos w.1.property _)).ne'
  have ht : ∀ᵐ w ∂bellmanAngularPullback μ, bellmanRadialDegreeWeight β w ≠ ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_ne_top
  have he := congrArg (fun ρ : Measure (BellmanPositiveTime × ℝ) =>
    ρ.withDensity (fun w => (bellmanRadialDegreeWeight β w)⁻¹))
      (bellmanAngularPullback_reweighted_factorization β μ hμ hd)
  rw [withDensity_inv_same (measurable_bellmanRadialDegreeWeight β) hn ht] at he
  have hw :=
    funext (bellmanRadialDegreeWeight_inv β)
  rw [hw] at he
  have hm : Measurable (fun s : BellmanPositiveTime =>
      ENNReal.ofReal (s.val ^ (4 - β))) := by fun_prop
  rw [← prod_withDensity_left (μ := bellmanRadialHaar)
    (ν := bellmanAngularMeasure β μ) hm, bellmanRadialHaar_reweight] at he
  exact he

/-- Mapping the proved product representation yields the exact positive-position restriction. -/
theorem bellmanAngularMeasure_representation (β : ℝ)
    (μ : Measure BellmanPuncturedPlane) (hμ : IsFiniteMeasureOnCompacts μ)
    (hd : HasBellmanDensityDegree β μ) :
    μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β (bellmanAngularMeasure β μ) := by
  rw [← map_bellmanAngularPullback μ, bellmanAngularPullback_factorization β μ hμ hd]
  rfl

/-- Pulling back through the angular embedding preserves measure comparison. -/
theorem bellmanAngularPullback_mono {μ η : Measure BellmanPuncturedPlane} (h : μ ≤ η) :
    bellmanAngularPullback μ ≤ bellmanAngularPullback η := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [bellmanAngularPullback, bellmanAngularPullback,
    isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.comap_apply μ E,
    isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.comap_apply η E]
  exact h _

/-- Weighting both compared measures by the same nonnegative density preserves comparison. -/
theorem bellman_withDensity_mono_measure {A : Type*} [MeasurableSpace A]
    {μ η : Measure A} (h : μ ≤ η) (f : A → ENNReal) :
    μ.withDensity f ≤ η.withDensity f := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [withDensity_apply _ hE, withDensity_apply _ hE]
  exact lintegral_mono' (Measure.restrict_mono Subset.rfl h) le_rfl

/-- The canonical angular section preserves comparison of the original measures. -/
theorem bellmanAngularMeasure_mono (β : ℝ)
    {μ η : Measure BellmanPuncturedPlane} (h : μ ≤ η) :
    bellmanAngularMeasure β μ ≤ bellmanAngularMeasure β η := by
  have hp := bellman_withDensity_mono_measure (bellmanAngularPullback_mono h)
    (bellmanRadialDegreeWeight β)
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

/-- Homogeneous compared Radon measures have the exact source angular representation. -/
theorem angular_disintegration (R β : ℝ) (_hR : 1 ≤ R) (_hβ : 3 ≤ β)
    (μ η : Measure BellmanPuncturedPlane) (hp : IsBellmanAdjointPair 1 R β μ η) :
    ∃ F H : Measure ℝ,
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
    simpa using hp.2.2.2.1
  · rw [← bellmanAngularMeasure_smul]
    exact bellmanAngularMeasure_mono β hp.2.2.2.2.1

/-- The actual homogeneous stationary pair has angular measures satisfying the source
equation. -/
theorem exists_angular_adjoint (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (μ η : Measure BellmanPuncturedPlane) (hp : IsBellmanAdjointPair 1 R β μ η) :
    ∃ F H : Measure ℝ,
      (μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β F ∧
        η.restrict {q | 0 < q.val.1} = bellmanAngularRep β H) ∧
      IsBellmanAngularAdjointPair 1 R β F H := by
  obtain ⟨F, H, hrep, hF, hFi, hH, hHi, hlo, hhi⟩ :=
    angular_disintegration R β hR hβ μ η hp
  let : IsFiniteMeasureOnCompacts F := hF
  let : IsFiniteMeasureOnCompacts H := hH
  refine ⟨F, H, hrep, hF, hFi, hH, hHi, ?_, hhi, ?_⟩
  · simpa only [ENNReal.ofReal_one, one_smul] using hlo
  intro φ hφ hcφ
  obtain ⟨ζ, hζ, hcζ, hsζ, hK, hrel⟩ := exists_bellmanAngularRadialTest β
  have hsζp : tsupport ζ ⊆ Ioi (0 : ℝ) :=
    fun s hs => lt_trans (by norm_num : (0 : ℝ) < 1) (hsζ hs).1
  have ht := bellmanAngularTest_contDiff ζ φ hζ hφ hsζp
  have hc := (bellmanAngularTest_support_data ζ φ hcζ hcφ hsζp).1
  have hs := bellmanAngularTest_support_punctured ζ φ hcζ hcφ hsζp
  have he := hp.2.2.2.2.2.1 (bellmanAngularTest ζ φ) ht hc hs
  let fx : ℝ × ℝ → ℝ :=
    fun q => q.2 * fderiv ℝ (bellmanAngularTest ζ φ) q (1, 0)
  let fv : ℝ × ℝ → ℝ :=
    fun q => fderiv ℝ (fun z => fderiv ℝ (bellmanAngularTest ζ φ) z (0, 1)) q (0, 1)
  have hts := (bellmanAngularTest_support_data ζ φ hcζ hcφ hsζp).2
  have hsx : tsupport fx ⊆ {q : ℝ × ℝ | 0 < q.1} :=
    tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ (1, 0)).trans hts)
  have hsv : tsupport fv ⊆ {q : ℝ × ℝ | 0 < q.1} :=
    (tsupport_fderiv_apply_subset ℝ (0, 1)).trans
      ((tsupport_fderiv_apply_subset ℝ (0, 1)).trans hts)
  change (∫ q, fx q.val ∂μ) + (∫ q, fv q.val ∂η) = 0 at he
  rw [← bellman_integral_positive_restrict μ fx hsx,
    ← bellman_integral_positive_restrict η fv hsv, hrep.1, hrep.2] at he
  change (∫ q, q.val.2 * fderiv ℝ (bellmanAngularTest ζ φ) q.val (1, 0)
    ∂bellmanAngularRep β F) +
    (∫ q, fderiv ℝ (fun z => fderiv ℝ (bellmanAngularTest ζ φ) z (0, 1))
      q.val (0, 1) ∂bellmanAngularRep β H) = 0 at he
  rw [bellmanAngularRep_transport_integral β F ζ φ hζ hφ hcζ hcφ hsζp,
    bellmanAngularRep_velocity_integral β H ζ φ hζ hφ, hrel] at he
  have hzero : (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) *
      ((∫ y, deriv (deriv φ) y ∂H) - (1 / 3 : ℝ) * (∫ y, y ^ 2 * deriv φ y ∂F) +
        ((β - 2) / 3) * (∫ y, y * φ y ∂F)) = 0 := by
    linear_combination he
  exact (mul_eq_zero.mp hzero).resolve_left hK.ne'

/-- The source rectangle combines both velocity signs while avoiding zero velocity. -/
def bellmanAngularTailRectangle : Set BellmanPuncturedPlane :=
  {q | 0 ≤ q.val.1 ∧ q.val.1 ≤ 1 ∧ 1 ≤ |q.val.2| ∧ |q.val.2| ≤ 2}

/-- The velocity annulus on the real line is compact. -/
theorem bellman_velocity_annulus_compact : IsCompact {v : ℝ | 1 ≤ |v| ∧ |v| ≤ 2} := by
  apply isCompact_Icc.of_isClosed_subset
    ((isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const))
  intro v hv
  exact abs_le.mp hv.2

/-- The rectangle stays compact on the punctured plane because its velocities avoid zero. -/
theorem bellmanAngularTailRectangle_isCompact : IsCompact bellmanAngularTailRectangle := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ {v : ℝ | 1 ≤ |v| ∧ |v| ≤ 2}) :=
    isCompact_Icc.prod bellman_velocity_annulus_compact
  have he : bellmanAngularTailRectangle =
      (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) ⁻¹'
        (Icc (0 : ℝ) 1 ×ˢ {v : ℝ | 1 ≤ |v| ∧ |v| ≤ 2}) := by
    ext q
    simp only [bellmanAngularTailRectangle, mem_ofPred_eq, mem_preimage,
      mem_prod, mem_Icc, and_assoc]
  rw [he]
  apply Topology.IsInducing.subtypeVal.isCompact_preimage' hK
  intro q hq
  refine ⟨⟨q, ?_⟩, rfl⟩
  intro hz
  have hv := hq.2.1
  rw [hz] at hv
  norm_num at hv

/-- In radial coordinates the source rectangle contains the full velocity strips at large
angle. -/
theorem bellmanAngularTail_strip_subset :
    {w : BellmanPositiveTime × ℝ | 2 < |w.2| ∧
      1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2} ⊆
      bellmanAngularPoint ⁻¹' bellmanAngularTailRectangle := by
  intro w hw
  change 2 < |w.2| ∧ 1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2 at hw
  change 0 ≤ w.1.val ^ 3 ∧ w.1.val ^ 3 ≤ 1 ∧
    1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2
  have hs : w.1.val ≤ 1 := by
    have hv := hw.2.2
    rw [abs_mul, abs_of_pos w.1.property] at hv
    nlinarith [w.1.property, hw.1]
  exact ⟨pow_nonneg w.1.property.le 3,
    (pow_le_pow_left₀ w.1.property.le hs 3).trans_eq (one_pow 3), hw.2.1, hw.2.2⟩

/-- Local finiteness on the original plane bounds both angular velocity strips. -/
theorem bellmanAngularTail_strip_finite (β : ℝ) (μ : Measure BellmanPuncturedPlane)
    [IsFiniteMeasureOnCompacts μ] (F : Measure ℝ) [IsFiniteMeasureOnCompacts F]
    (hrep : μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β F) :
    (bellmanRadialWeight β).prod F
      {w : BellmanPositiveTime × ℝ | 2 < |w.2| ∧
        1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2} < ⊤ := by
  have hm := bellmanAngularTailRectangle_isCompact.measurableSet
  have he : (bellmanRadialWeight β).prod F
      (bellmanAngularPoint ⁻¹' bellmanAngularTailRectangle) =
      μ.restrict {q | 0 < q.val.1} bellmanAngularTailRectangle := by
    rw [hrep, bellmanAngularRep, Measure.map_apply continuous_bellmanAngularPoint.measurable hm]
  calc
    _ ≤ (bellmanRadialWeight β).prod F
        (bellmanAngularPoint ⁻¹' bellmanAngularTailRectangle) :=
      measure_mono bellmanAngularTail_strip_subset
    _ = _ := he
    _ ≤ μ bellmanAngularTailRectangle := Measure.restrict_le_self _
    _ < ⊤ := bellmanAngularTailRectangle_isCompact.measure_lt_top

section
open Measure
/-- The radial reference strip has positive mass for every density degree. -/
theorem bellmanRadialWeight_reference_ne_zero (β : ℝ) :
    bellmanRadialWeight β {s : BellmanPositiveTime | 1 ≤ s.val ∧ s.val ≤ 2} ≠ 0 := by
  have ho : IsOpen {s : BellmanPositiveTime | 1 < s.val ∧ s.val < 2} :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hn : ({s : BellmanPositiveTime | 1 < s.val ∧ s.val < 2} : Set _).Nonempty := by
    refine ⟨⟨3 / 2, by norm_num⟩, ?_⟩
    norm_num
  have hm := ho.measure_pos (bellmanRadialWeight β) hn
  apply ne_of_gt
  exact hm.trans_le (measure_mono (fun s hs => ⟨hs.1.le, hs.2.le⟩))

/-- Integrating the two-sided velocity strips gives the literal angular tail factor. -/
theorem bellmanAngularTail_strip_mass (β : ℝ) (F : Measure ℝ)
    [IsFiniteMeasureOnCompacts F] :
    (bellmanRadialWeight β).prod F
      {w : BellmanPositiveTime × ℝ | 2 < |w.2| ∧
        1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2} =
      bellmanRadialWeight β {s | 1 ≤ s.val ∧ s.val ≤ 2} *
        (∫⁻ y in {y : ℝ | 2 < |y|}, ENNReal.ofReal (|y| ^ (β - 4)) ∂F) := by
  have hm : MeasurableSet {w : BellmanPositiveTime × ℝ | 2 < |w.2| ∧
      1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2} := by measurability
  rw [Measure.prod_apply_symm hm]
  have hf : (fun y => bellmanRadialWeight β
      ((fun s => (s, y)) ⁻¹' {w : BellmanPositiveTime × ℝ | 2 < |w.2| ∧
        1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2})) =
      {y : ℝ | 2 < |y|}.indicator (fun y =>
        ENNReal.ofReal (|y| ^ (β - 4)) *
          bellmanRadialWeight β {s | 1 ≤ s.val ∧ s.val ≤ 2}) := by
    funext y
    by_cases hy : 2 < |y|
    · rw [indicator_of_mem (show y ∈ {y : ℝ | 2 < |y|} from hy)]
      have he : ((fun s => (s, y)) ⁻¹'
          {w : BellmanPositiveTime × ℝ | 2 < |w.2| ∧
            1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2}) =
          {s : BellmanPositiveTime | 1 ≤ |y| * s.val ∧ |y| * s.val ≤ 2} := by
        ext s
        simp only [mem_preimage, mem_ofPred_eq, hy, true_and, abs_mul,
          abs_of_pos s.property, mul_comm s.val |y|]
      rw [he]
      exact bellmanRadialWeight_velocity_strip β |y| (by linarith)
    · rw [indicator_of_notMem (show y ∉ {y : ℝ | 2 < |y|} from hy)]
      have he : ((fun s => (s, y)) ⁻¹'
          {w : BellmanPositiveTime × ℝ | 2 < |w.2| ∧
            1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2}) = ∅ := by
        ext s
        simp only [mem_preimage, mem_ofPred_eq, hy, false_and, mem_empty_iff_false]
      rw [he, measure_empty]
  rw [hf, lintegral_indicator (by measurability), lintegral_mul_const _ (by fun_prop)]
  exact mul_comm _ _

/-- Local finiteness of the original measure implies finite weighted angular tail mass. -/
theorem bellmanAngularTail_lintegral_finite (β : ℝ) (μ : Measure BellmanPuncturedPlane)
    [IsFiniteMeasureOnCompacts μ] (F : Measure ℝ) [IsFiniteMeasureOnCompacts F]
    (hrep : μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β F) :
    (∫⁻ y in {y : ℝ | 2 < |y|}, ENNReal.ofReal (|y| ^ (β - 4)) ∂F) < ⊤ := by
  have hm := bellmanAngularTail_strip_finite β μ F hrep
  rw [bellmanAngularTail_strip_mass] at hm
  exact ENNReal.lt_top_of_mul_ne_top_right hm.ne (bellmanRadialWeight_reference_ne_zero β)
end

/-- The source's closed unit annulus on the punctured carrier. -/
def bellmanUnitAnnulus : Set BellmanPuncturedPlane :=
  {q | 1 ≤ bellmanGauge q.val ∧ bellmanGauge q.val ≤ 2}

/-- A dyadic annulus is the literal dilation image of the unit annulus. -/
def bellmanDyadicAnnulus (j : ℤ) : Set BellmanPuncturedPlane :=
  bellmanDilation (2 ^ j) (zpow_pos (by norm_num) j) '' bellmanUnitAnnulus

/-- Closed positive-radius shells are compact on the punctured carrier. -/
theorem bellman_shell_punctured_isCompact (a b : ℝ) (ha : 0 < a) :
    IsCompact {q : BellmanPuncturedPlane | a ≤ bellmanGauge q.val ∧
      bellmanGauge q.val ≤ b} := by
  apply Topology.IsInducing.subtypeVal.isCompact_preimage'
    (bellmanGauge_shell_isCompact a b)
  intro q hq
  refine ⟨⟨q, ?_⟩, rfl⟩
  intro he
  have hn := hq.1
  rw [he] at hn
  norm_num [bellmanGauge, bellmanGaugePower] at hn
  linarith

/-- The closed unit annulus is compact. -/
theorem bellmanUnitAnnulus_isCompact : IsCompact bellmanUnitAnnulus :=
  bellman_shell_punctured_isCompact 1 2 (by norm_num)

/-- Membership in a dyadic annulus is the corresponding gauge interval. -/
theorem mem_bellmanDyadicAnnulus_iff (j : ℤ) (q : BellmanPuncturedPlane) :
    q ∈ bellmanDyadicAnnulus j ↔
      2 ^ j ≤ bellmanGauge q.val ∧ bellmanGauge q.val ≤ 2 * 2 ^ j := by
  let r : ℝ := 2 ^ j
  have hr : 0 < r := zpow_pos (by norm_num) _
  constructor
  · rintro ⟨p, hp, rfl⟩
    change r ≤ bellmanGauge (bellmanPlaneDilation r p.val) ∧
      bellmanGauge (bellmanPlaneDilation r p.val) ≤ 2 * r
    rw [bellmanGauge_dilation r hr]
    exact ⟨by nlinarith only [hp.1, hr], by nlinarith only [hp.2, hr]⟩
  · intro hq
    let T := bellmanDilationHomeomorph r hr
    refine ⟨T.symm q, ?_, T.apply_symm_apply q⟩
    have he : bellmanGauge q.val = r * bellmanGauge (T.symm q).val := by
      have h := bellmanGauge_dilation r hr (T.symm q).val
      change bellmanGauge (T (T.symm q)).val = _ at h
      rw [T.apply_symm_apply] at h
      exact h
    change 1 ≤ bellmanGauge (T.symm q).val ∧ bellmanGauge (T.symm q).val ≤ 2
    constructor <;> nlinarith only [hq.1, hq.2, he, hr]

/-- Every punctured point belongs to some dyadic annulus. -/
theorem bellmanDyadicAnnulus_iUnion : (⋃ j : ℤ, bellmanDyadicAnnulus j) = univ := by
  apply eq_univ_of_forall
  intro q
  obtain ⟨j, hj⟩ := exists_mem_Ico_zpow (bellmanGauge_pos q.val q.property)
    (by norm_num : (1 : ℝ) < 2)
  apply mem_iUnion.mpr
  refine ⟨j, (mem_bellmanDyadicAnnulus_iff j q).mpr ⟨hj.1, ?_⟩⟩
  simpa only [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm] using hj.2.le

/-- Nonzero homogeneous Radon measures have positive mass on the closed unit annulus. -/
theorem bellmanUnitAnnulus_measure_ne_zero (beta : ℝ) (mu : Measure BellmanPuncturedPlane)
    (hmu : mu ≠ 0) (hd : HasBellmanDensityDegree beta mu) :
    mu bellmanUnitAnnulus ≠ 0 := by
  intro hzero
  have hj : ∀ j : ℤ, mu (bellmanDyadicAnnulus j) = 0 := by
    intro j
    rw [bellmanDyadicAnnulus,
      hd _ _ _ bellmanUnitAnnulus_isCompact.measurableSet, hzero, mul_zero]
  have hz : mu univ = 0 := by
    rw [← bellmanDyadicAnnulus_iUnion]
    exact measure_iUnion_null hj
  exact hmu (Measure.measure_univ_eq_zero.mp hz)

section
open scoped ENNReal NNReal
section
variable (j : ℤ)

/-- Adjacent dyadic radii differ by exactly two. -/
theorem bellman_dyadic_succ : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]

/-- Open thick dyadic annuli supply the finite compact-cover argument. -/
def bellmanOpenDyadicAnnulus : Set BellmanPuncturedPlane :=
  {q | 2 ^ j < bellmanGauge q.val ∧ bellmanGauge q.val < 4 * 2 ^ j}

/-- Every open thick annulus is open in the punctured topology. -/
theorem bellmanOpenDyadicAnnulus_isOpen : IsOpen (bellmanOpenDyadicAnnulus j) :=
  (isOpen_lt continuous_const (bellmanGauge_continuous.comp continuous_subtype_val)).inter
    (isOpen_lt (bellmanGauge_continuous.comp continuous_subtype_val) continuous_const)

end

/-- Thick dyadic annuli cover the punctured plane by open sets. -/
theorem bellmanOpenDyadicAnnulus_iUnion :
    (⋃ j : ℤ, bellmanOpenDyadicAnnulus j) = univ := by
  apply eq_univ_of_forall
  intro q
  obtain ⟨j, hj⟩ := exists_mem_Ico_zpow (bellmanGauge_pos q.val q.property)
    (by norm_num : (1 : ℝ) < 2)
  have he : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
    convert bellman_dyadic_succ (j - 1) using 1
    congr 1
    omega
  have hr : 0 < (2 : ℝ) ^ (j - 1) := zpow_pos (by norm_num) _
  refine mem_iUnion.mpr ⟨j - 1, ?_⟩
  rw [bellman_dyadic_succ] at hj
  constructor <;> nlinarith only [he, hr, hj.1, hj.2]

/-- Each thick annulus is covered by two adjacent closed source annuli. -/
theorem bellmanOpenDyadicAnnulus_subset (j : ℤ) :
    bellmanOpenDyadicAnnulus j ⊆ bellmanDyadicAnnulus j ∪ bellmanDyadicAnnulus (j + 1) := by
  intro q hq
  rcases le_or_gt (bellmanGauge q.val) (2 * (2 : ℝ) ^ j) with h | h
  · exact Or.inl ((mem_bellmanDyadicAnnulus_iff j q).mpr ⟨hq.1.le, h⟩)
  · apply Or.inr
    apply (mem_bellmanDyadicAnnulus_iff (j + 1) q).mpr
    rw [bellman_dyadic_succ]
    exact ⟨h.le, by linarith only [hq.2]⟩

/-- Fixed positive dilation factors are uniformly bounded over a bounded degree interval. -/
theorem bellman_degree_factor_bounded (r : ℝ) (hr : 0 < r) (a b : ℝ) :
    ∃ C : ℝ≥0, ∀ beta ∈ Icc a b, ENNReal.ofReal (r ^ (4 - beta)) ≤ C := by
  have hc : Continuous (fun beta : ℝ => r ^ (4 - beta)) :=
    (Real.continuous_const_rpow hr.ne').comp (continuous_const.sub continuous_id)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc.continuousOn
  refine ⟨⟨max 0 M, le_max_left _ _⟩, ?_⟩
  intro beta hbeta
  have hb : r ^ (4 - beta) ≤ max 0 M :=
    (hM (mem_image_of_mem _ hbeta)).trans (le_max_right _ _)
  have h := ENNReal.ofReal_le_ofReal hb
  exact h.trans_eq (ENNReal.ofReal_eq_coe_nnreal (le_max_left 0 M))

/-- Bounded homogeneous degrees and a common annular mass bound control every compact. -/
theorem bellman_homogeneous_compact_bound (beta : ℕ → ℝ)
    (mu : ℕ → Measure BellmanPuncturedPlane)
    (hd : ∀ n, HasBellmanDensityDegree (beta n) (mu n))
    (hm : ∀ n, mu n bellmanUnitAnnulus ≤ 1)
    (hb : ∃ a b : ℝ, ∀ n, a ≤ beta n ∧ beta n ≤ b)
    (K : Set BellmanPuncturedPlane) (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ n, mu n K ≤ C := by
  obtain ⟨a, b, hb⟩ := hb
  have hf (j : ℤ) := bellman_degree_factor_bounded (2 ^ j)
    (zpow_pos (by norm_num) j) a b
  choose C hC using hf
  have hclosed (n : ℕ) (j : ℤ) : mu n (bellmanDyadicAnnulus j) ≤ C j := by
    rw [bellmanDyadicAnnulus, hd n _ _ _ bellmanUnitAnnulus_isCompact.measurableSet]
    calc ENNReal.ofReal ((2 ^ j) ^ (4 - beta n)) * mu n bellmanUnitAnnulus
        ≤ ENNReal.ofReal ((2 ^ j) ^ (4 - beta n)) * 1 := mul_le_mul_right (hm n) _
      _ ≤ C j := by rw [mul_one]; exact hC j _ (hb n)
  have hopen (n : ℕ) (j : ℤ) :=
    (measure_mono (bellmanOpenDyadicAnnulus_subset j)).trans
      ((measure_union_le _ _).trans (add_le_add (hclosed n j) (hclosed n (j + 1))))
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover bellmanOpenDyadicAnnulus
    bellmanOpenDyadicAnnulus_isOpen (by rw [bellmanOpenDyadicAnnulus_iUnion]; exact subset_univ K)
  refine ⟨∑ j ∈ s, (C j + C (j + 1)), ?_⟩
  intro n
  calc mu n K ≤ mu n (⋃ j ∈ s, bellmanOpenDyadicAnnulus j) := measure_mono hs
    _ ≤ ∑ j ∈ s, mu n (bellmanOpenDyadicAnnulus j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ s, ((C j : ℝ≥0∞) + C (j + 1)) := Finset.sum_le_sum (fun j _ => hopen n j)
    _ = _ := by simp only [ENNReal.ofNNReal_finsetSum, ENNReal.coe_add]
end

end HypoellipticAleksandrov.KineticAleksandrov
