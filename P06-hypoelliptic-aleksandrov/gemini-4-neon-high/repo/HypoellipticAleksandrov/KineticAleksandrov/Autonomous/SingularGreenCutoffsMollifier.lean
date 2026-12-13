module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensityArithmetic
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonMaximum
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionMollificationLineWeak
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ClockCalculusDirectional
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsConvolutionC2
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.HomogeneousReconstructionApproximation
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

variable {alpha : ℝ} {Phi : (ℝ × ℝ) → ℝ}

section
open Set MeasureTheory HypoellipticAleksandrov
open scoped ENNReal
/-- The source geometric-cover density theorem from the band estimate and zero capacity. -/
theorem below_four_near_velocity_density (hband : BelowFourBandStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha q : ℝ)
    (ha : bellmanAdjointExponent (Lam / lam) ((le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)) - 2 < alpha ∧ alpha < 1)
    (hq : 1 < q ∧ q < (4 - (1 - alpha)) / (3 - (1 - alpha))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (Z₀ : Point) (R : ℝ) (hR : 0 < R) (P : Point)
      (hP : P ∈ forwardCylinder Z₀ R hR),
      |Z₀.velocity 0| ≤ 8 * R →
      ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        (stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z₀ R hR)
          (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
            (forwardCylinder Z₀ R hR) =
          (volume.restrict (forwardCylinder Z₀ R hR)).withDensity
            (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) (volume.restrict (forwardCylinder Z₀ R hR)) ∧
        (eLpNorm G (ENNReal.ofReal q)
          (volume.restrict (forwardCylinder Z₀ R hR))).toReal ≤ C * R ^ (6 / q - 4) := by
  have hx := belowFour_exponent_range lam Lam hlam hLam alpha q ha hq
  let delta := 4 - 3 * q + (1 - alpha) * (q - 1)
  have hd := hx.2.2
  have hq0 := zero_lt_one.trans hq.1
  obtain ⟨C, hC, hc⟩ := hband hH hLE lam Lam hlam hLam alpha q ha ⟨hq.1, hx.2.1⟩
  let total := ∑' j, geometricBandPower delta j
  have ht := geometricBandPower_tsum_pos delta hd
  refine ⟨(2 * C * total) ^ (1 / q), by positivity, ?_⟩
  intro A Z₀ R hR P hP hnear
  let Q := forwardCylinder Z₀ R hR
  let D := densityObservationStrip Z₀ R hR
  let ν := stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z₀ R hR)
    (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)
  let S : Bool × ℕ → Set Point := fun i =>
    {z | z.velocity 0 ∈ (geometricCoreClock R hR i.2 i.1).core}
  have hS (i : Bool × ℕ) : MeasurableSet (S i) :=
    (isClosed_Icc.preimage ((continuous_apply 0).comp continuous_velocity)).measurableSet
  have hQ : MeasurableSet Q := (isOpen_forwardCylinder Z₀ R hR).measurableSet
  have hQD : Q ⊆ D := cylinder_subset_density_strip Z₀ R hR
  have hmeasure : volume.restrict Q ≤ volume.restrict D := Measure.restrict_mono_set _ hQD
  have hlocal (i : Bool × ℕ) : ∃ f : Point → ℝ, Measurable f ∧ (∀ z, 0 ≤ f z) ∧
      ν.restrict (S i) = (volume.restrict D).withDensity (fun z => ENNReal.ofReal (f z)) ∧
      MemLp f (ENNReal.ofReal q) (volume.restrict D) ∧
      (eLpNorm f (ENNReal.ofReal q) (volume.restrict D)).toReal ≤
        (C * R ^ (6 - 4 * q) * geometricBandPower delta i.2) ^ (1 / q) := by
    have hb := hc A (geometricCoreClock R hR i.2 i.1) Z₀ R hR P hP
      (geometricCoreClock_center R hR i.2 i.1)
      (geometricCoreClock_radius R hR i.2 i.1)
    have hr : (geometricCoreClock R hR i.2 i.1).r / R = 4 * (7 / 8 : ℝ) ^ i.2 := by
      dsimp [geometricCoreClock, geometricCoreScale]
      field_simp [ne_of_gt hR]
      ring
    simpa only [hr, geometricBandPower] using hb
  choose f hfm hf0 hfd hfp hfn using hlocal
  have hle (i : Bool × ℕ) : (ν.restrict Q).restrict (S i) ≤
      (volume.restrict Q).withDensity (fun z => ENNReal.ofReal (f i z)) := by
    have he : (ν.restrict Q).restrict (S i) =
        (volume.restrict Q).withDensity (fun z => ENNReal.ofReal (f i z)) := by
      rw [Measure.restrict_comm (hS i), hfd i, restrict_withDensity hQ,
        Measure.restrict_restrict hQ, inter_eq_left.mpr hQD]
    exact he.le
  have hcover : (ν.restrict Q) (⋃ i, S i)ᶜ = 0 := by
    rw [Measure.restrict_apply (MeasurableSet.iUnion hS).compl]
    apply measure_mono_null (t := {z | z.velocity 0 = 0})
    · intro z hz
      by_contra hv
      have hvQ := (capacityCylinderPole Z₀ z R hR hz.2).2.2
      have hab : |z.velocity 0| ≤ 9 * R := by
        have h := abs_le.mp hnear
        change Z₀.velocity 0 - R < z.velocity 0 ∧
          z.velocity 0 < Z₀.velocity 0 + R at hvQ
        apply abs_le.mpr
        constructor <;> linarith [h.1, h.2, hvQ.1, hvQ.2]
      obtain ⟨j, s, hs⟩ := geometricCoreClock_covers R (z.velocity 0) hR hv hab
      exact hz.1 (mem_iUnion.mpr ⟨(s, j), hs⟩)
    · exact cylinder_strip_velocity_slice_zero hH hLE hlam hLam A Z₀ P R hR hP 0
  have : IsFiniteMeasure ν := stripGreen_isFiniteMeasure hH hLE hlam hLam A
    (capacityCylinderInterval Z₀ R hR) (Z₀.time + R ^ 2)
    (capacityCylinderPole Z₀ P R hR hP)
  have := density_volume_sigmaFinite
  obtain ⟨g, hgm, hg0, hgd, hgi⟩ := density_of_countable_cover
    (volume.restrict Q) (ν.restrict Q) S hS hcover f hfm hf0 q hq0 hle
  have hi : ∫⁻ z, ‖g z‖ₑ ^ q ∂volume.restrict Q ≤
      ENNReal.ofReal (2 * C * total * R ^ (6 - 4 * q)) := by
    apply hgi.trans
    calc
      (∑' i, ∫⁻ z, ‖f i z‖ₑ ^ q ∂volume.restrict Q) ≤
          ∑' i : Bool × ℕ,
            ENNReal.ofReal (C * R ^ (6 - 4 * q) * geometricBandPower delta i.2) := by
        apply ENNReal.tsum_le_tsum
        intro i
        exact (lintegral_mono' hmeasure le_rfl).trans
          (density_power_integral_le (volume.restrict D) (f i) q
            (C * R ^ (6 - 4 * q) * geometricBandPower delta i.2) hq0
            (by unfold geometricBandPower; positivity) (hfp i) (hfn i))
      _ = _ := geometricBandPower_sum C R delta (6 - 4 * q) hC.le hR hd
  obtain ⟨hgp, hgn⟩ := density_norm_of_power_bound (volume.restrict Q) g hgm q
    (2 * C * total * R ^ (6 - 4 * q)) hq0 (by positivity) hi
  refine ⟨g, hgm, hg0, hgd, hgp, ?_⟩
  exact hgn.trans_eq (geometricBandPower_root C R delta q hC.le hR hd hq0)
end

section
open Set MeasureTheory BarrierRegularization
open scoped Convolution
section
variable (eta : ℝ → ℝ)
include eta

/-- Position-only convolution, leaving the velocity coordinate fixed. -/
def positionConvolution (Phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ X, eta (q.1 - X) * Phi (X, q.2)

/-- A compact smooth approximate-identity kernel at any fixed positive scale. -/
def IsNonnegativeUnitSmoothMollifier : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) eta ∧ HasCompactSupport eta ∧
    (∀ X, 0 ≤ eta X) ∧ (∫ X, eta X) = 1

/-- The convolution is the ordinary scalar convolution of each position fiber. -/
theorem positionConvolution_eq (Phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) :
    positionConvolution eta Phi q =
      ((fun X => Phi (X, q.2)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] eta) q.1 := by
  unfold positionConvolution convolution
  congr 1
  funext X
  exact mul_comm _ _

end

/-- Smoothing in position gives C∞ position fibers even on the zero-velocity line. -/
theorem barrier_position_convolution_smooth
    (h : IsBellmanHomogeneous alpha Phi) (ha : 0 < alpha)
    (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta) (v : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun X => positionConvolution eta (bellmanOriginExtension Phi) (X, v)) := by
  have hf : LocallyIntegrable (fun X => bellmanOriginExtension Phi (X, v)) volume :=
    ((h.origin_extension_continuous ha).comp
    (continuous_id.prodMk continuous_const)).locallyIntegrable
  simpa only [positionConvolution_eq] using
    heta.2.1.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf heta.1

/-- Any locally integrable fiber can be tested against a translated compact smooth kernel. -/
theorem position_kernel_integrable (eta f : ℝ → ℝ) (heta : Continuous eta)
    (hc : HasCompactSupport eta) (hf : LocallyIntegrable f volume) (X : ℝ) :
    Integrable (fun Y => eta (X - Y) * f Y) volume := by
  have hh := hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf heta X
  simpa only [ConvolutionExistsAt, ContinuousLinearMap.mul_apply', mul_comm] using hh

/-- All source velocity fibers are locally integrable, including at velocity zero. -/
theorem barrier_velocity_fibers_locallyIntegrable
    (h : IsBellmanHomogeneous alpha Phi) (ha : 0 < alpha) (ha1 : alpha < 1) (v : ℝ) :
    LocallyIntegrable (fun X => bellmanDv Phi (X, v)) volume ∧
      LocallyIntegrable (fun X => bellmanDvv Phi (X, v)) volume := by
  have hi (f : ℝ → ℝ) (hf : ∀ a b, IntegrableOn f (Icc a b) volume) :
      LocallyIntegrable f volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_lt
    apply (hf (-R) R).mono_set
    intro x hx
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using (hR x hx).le)
  exact ⟨hi _ (fun a b => (barrier_jet_fiber_integrable h ha ha1 v a b).2.1),
    hi _ (fun a b => (barrier_jet_fiber_integrable h ha ha1 v a b).2.2)⟩

/-- The convolved source weight is a genuine integrable position fiber. -/
theorem barrier_weight_fiber_locallyIntegrable (alpha : ℝ) (ha : 0 < alpha)
    (ha1 : alpha < 1) (v : ℝ) :
    LocallyIntegrable (fun X => bellmanGauge (X, v) ^ (alpha - 2)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hm : Measurable (fun X => bellmanGauge (X, v) ^ (alpha - 2)) :=
    ((bellmanGauge_continuous.comp (continuous_id.prodMk continuous_const)).measurable).pow_const _
  have hb := ((bellman_abs_rpow_locallyIntegrable ((alpha - 2) / 3)
    (by linarith)).integrableOn_isCompact hK)
  apply hb.mono' hm.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with X hX
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (bellmanGauge_nonneg _) _)]
  have hh := barrier_position_fiber_bound (alpha - 2) (by linarith)
    (fun q => bellmanGauge q ^ (alpha - 2)) 1 zero_le_one
    (fun q _ => by rw [abs_of_nonneg (Real.rpow_nonneg (bellmanGauge_nonneg _) _), one_mul])
    X v hX
  simpa only [one_mul, abs_of_nonneg (Real.rpow_nonneg (bellmanGauge_nonneg _) _)] using hh

/-- The coefficient is held at the evaluation point while integrating the source inequality.
This is an inequality for the convolved actual source jets, without any derivative of `a`. -/
theorem barrier_convolved_jet_inequality {lam Lam alpha c : ℝ}
    {Phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha Phi)
    (ha : 0 < alpha) (ha1 : alpha < 1)
    (hbound : ∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
      c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b Phi q)
    (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta)
    (A : SmoothAutonomous lam Lam) (Y : ℝ) (q : ℝ × ℝ) :
    c * positionConvolution eta (fun w => bellmanGauge w ^ (alpha - 2))
      (q.1 - Y, q.2) ≤
      q.2 * positionConvolution eta (bellmanDx Phi) (q.1 - Y, q.2) +
        A.a q.1 q.2 * positionConvolution eta (bellmanDvv Phi) (q.1 - Y, q.2) := by
  have hiX := position_kernel_integrable eta _ heta.1.continuous heta.2.1
    (barrier_dx_fiber_locallyIntegrable h ha ha1 q.2) (q.1 - Y)
  have hivv := position_kernel_integrable eta _ heta.1.continuous heta.2.1
    (barrier_velocity_fibers_locallyIntegrable h ha ha1 q.2).2 (q.1 - Y)
  have hiw := position_kernel_integrable eta _ heta.1.continuous heta.2.1
    (barrier_weight_fiber_locallyIntegrable alpha ha ha1 q.2) (q.1 - Y)
  have hh := integral_mono_ae (hiw.const_mul c)
    ((hiX.const_mul q.2).add (hivv.const_mul (A.a q.1 q.2))) ?_
  · simpa only [positionConvolution, Pi.add_apply, integral_add (hiX.const_mul q.2)
      (hivv.const_mul (A.a q.1 q.2)), integral_const_mul] using hh
  · filter_upwards [volume.ae_ne (0 : ℝ)] with X hX
    have hq : (X, q.2) ∈ bellmanPuncturedSet := fun he => hX (congrArg Prod.fst he)
    have hb := hbound (X, q.2) hq (A.a q.1 q.2) (A.bounds q.1 q.2)
    have hi := mul_le_mul_of_nonneg_left hb (heta.2.2.1 (q.1 - Y - X))
    dsimp only [bellmanOperator] at hi
    simpa only [Pi.add_apply, mul_add, mul_left_comm, mul_assoc] using hi
end

section
open Set MeasureTheory Filter BarrierRegularization
open scoped Topology
section
variable (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta)
include heta

/-- A dominated source velocity jet passes through the position integral.
The derivative and majorant hypotheses here are discharged by the homogeneous source jets. -/
theorem position_convolution_velocity_hasDerivAt
    (f g : (ℝ × ℝ) → ℝ) (X : ℝ) (v : ℝ)
    (hf : LocallyIntegrable (fun Y => f (Y, v)) volume)
    (hg : Measurable g) (p C : ℝ) (hp : -1 < p)
    (hb : ∀ Y : ℝ, Y ≠ 0 → ∀ w : ℝ, |g (Y, w)| ≤ C * |Y| ^ p)
    (hd : ∀ Y : ℝ, Y ≠ 0 → ∀ w : ℝ,
      HasDerivAt (fun u => f (Y, u)) (g (Y, w)) w)
    (hfm : ∀ w : ℝ, Measurable (fun Y => f (Y, w))) :
    HasDerivAt (fun w => positionConvolution eta f (X, w))
      (positionConvolution eta g (X, v)) v := by
  have hbound := (position_kernel_integrable eta (fun Y => |Y| ^ p)
    heta.1.continuous heta.2.1 (bellman_abs_rpow_locallyIntegrable p hp) X).const_mul C
  unfold positionConvolution
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w Y => eta (X - Y) * f (Y, w))
    (F' := fun w Y => eta (X - Y) * g (Y, w))
    (s := univ) (bound := fun Y => C * (eta (X - Y) * |Y| ^ p)) (μ := volume)
    (by simp) ?_ (position_kernel_integrable eta _ heta.1.continuous heta.2.1 hf X)
    ?_ ?_ hbound ?_).2
  · exact Eventually.of_forall (fun w =>
      ((heta.1.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
        (hfm w)).aestronglyMeasurable)
  · exact ((heta.1.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
      (hg.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · filter_upwards [volume.ae_ne (0 : ℝ)] with Y hY w _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heta.2.2.1 (X - Y))]
    exact (mul_le_mul_of_nonneg_left (hb Y hY w) (heta.2.2.1 (X - Y))).trans_eq
      (by ring)
  · filter_upwards [volume.ae_ne (0 : ℝ)] with Y hY w _
    exact (hd Y hY w).const_mul (eta (X - Y))

/-- A uniformly dominated source velocity fiber has a continuous position integral. -/
theorem position_convolution_velocity_continuous
    (g : (ℝ × ℝ) → ℝ) (X : ℝ) (hg : Measurable g)
    (p C : ℝ) (hp : -1 < p)
    (hb : ∀ Y : ℝ, Y ≠ 0 → ∀ w : ℝ, |g (Y, w)| ≤ C * |Y| ^ p)
    (hc : ∀ Y : ℝ, Y ≠ 0 → Continuous (fun w => g (Y, w))) :
    Continuous (fun w => positionConvolution eta g (X, w)) := by
  have hbound := (position_kernel_integrable eta (fun Y => |Y| ^ p)
    heta.1.continuous heta.2.1 (bellman_abs_rpow_locallyIntegrable p hp) X).const_mul C
  apply continuous_iff_continuousAt.mpr
  intro v
  unfold positionConvolution
  apply continuousAt_of_dominated (bound := fun Y => C * (eta (X - Y) * |Y| ^ p))
  · exact Eventually.of_forall (fun w =>
      ((heta.1.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
        (hg.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
  · exact Eventually.of_forall (fun w => by
      filter_upwards [volume.ae_ne (0 : ℝ)] with Y hY
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heta.2.2.1 (X - Y))]
      exact (mul_le_mul_of_nonneg_left (hb Y hY w) (heta.2.2.1 (X - Y))).trans_eq
        (by ring))
  · exact hbound
  · filter_upwards [volume.ae_ne (0 : ℝ)] with Y hY
    exact (continuous_const.mul (hc Y hY)).continuousAt

end

section
variable (h : IsBellmanHomogeneous alpha Phi) (ha : 0 < alpha) (ha1 : alpha < 1) (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta)
include h ha ha1 heta

/-- Both actual velocity derivatives commute with position convolution, including at v=0. -/
theorem barrier_position_convolution_velocity_jets (X v : ℝ) :
    HasDerivAt (fun w => positionConvolution eta (bellmanOriginExtension Phi) (X, w))
      (positionConvolution eta (bellmanDv Phi) (X, v)) v ∧
    HasDerivAt (fun w => positionConvolution eta (bellmanDv Phi) (X, w))
      (positionConvolution eta (bellmanDvv Phi) (X, v)) v := by
  obtain ⟨_, _, ⟨Cv, hCv, hbv⟩, ⟨Cvv, hCvv, hbvv⟩⟩ := h.origin_jet_bounds
  have hmv := measurable_of_continuousOn_compl_singleton (0, 0)
    (h.directional_contDiffOn (0, 1)).continuousOn
  have hmvv := measurable_of_continuousOn_compl_singleton (0, 0) h.dvv_continuousOn
  constructor
  · apply position_convolution_velocity_hasDerivAt eta heta _ _ X v
      ((h.origin_extension_continuous ha).comp
        (continuous_id.prodMk continuous_const)).locallyIntegrable
      hmv ((alpha - 1) / 3) Cv (by linarith)
      (fun Y hY w => barrier_position_fiber_bound (alpha - 1) (by linarith)
        _ Cv hCv hbv Y w hY)
    · intro Y hY w
      have hq : (Y, w) ∈ bellmanPuncturedSet := fun he => hY (congrArg Prod.fst he)
      have hd := (h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
        (by norm_num)
      exact (bellman_hasDerivAt_second hd).congr_of_eventuallyEq
        ((barrierExtension_eventuallyEq Phi hq).comp_tendsto
          ((continuous_const.prodMk continuous_id).tendsto w))
    · intro w
      exact (h.origin_extension_continuous ha).measurable.comp
        (measurable_id.prodMk measurable_const)
  · apply position_convolution_velocity_hasDerivAt eta heta _ _ X v
      (barrier_velocity_fibers_locallyIntegrable h ha ha1 v).1
      hmvv ((alpha - 2) / 3) Cvv (by linarith)
      (fun Y hY w => barrier_position_fiber_bound (alpha - 2) (by linarith)
        _ Cvv hCvv hbvv Y w hY)
    · intro Y hY w
      have hq : (Y, w) ∈ bellmanPuncturedSet := fun he => hY (congrArg Prod.fst he)
      have hd := ((h.directional_contDiffOn (0, 1)).contDiffAt
        (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt (by norm_num)
      exact bellman_hasDerivAt_second hd
    · intro w
      exact hmv.comp (measurable_id.prodMk measurable_const)

/-- The position-regularized barrier is C² in velocity at every position. -/
theorem barrier_position_convolution_velocity_c2 (X : ℝ) :
    ContDiff ℝ 2 (fun v => positionConvolution eta (bellmanOriginExtension Phi) (X, v)) := by
  have hj := barrier_position_convolution_velocity_jets h ha ha1 eta heta X
  have he := funext fun v => (hj v).1.deriv
  have he2 := funext fun v => (hj v).2.deriv
  obtain ⟨_, _, _, ⟨C, hC, hb⟩⟩ := h.origin_jet_bounds
  have hc : Continuous (fun v => positionConvolution eta (bellmanDvv Phi) (X, v)) := by
    apply position_convolution_velocity_continuous eta heta _ X
      (measurable_of_continuousOn_compl_singleton (0, 0) h.dvv_continuousOn)
      ((alpha - 2) / 3) C (by linarith)
      (fun Y hY w => barrier_position_fiber_bound (alpha - 2) (by linarith) _ C hC hb Y w hY)
    intro Y hY
    exact h.dvv_continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun w he => hY (congrArg Prod.fst he))
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun v => (hj v).1.differentiableAt, (by norm_num), ?_⟩
  rw [he, contDiff_one_iff_deriv, he2]
  exact ⟨fun v => (hj v).2.differentiableAt, hc⟩
end

end

section
open Set MeasureTheory BarrierRegularization
open scoped Convolution
/-- The position derivative of the convolution equals the convolved actual source jet. -/
theorem barrier_position_convolution_position_jet
    (h : IsBellmanHomogeneous alpha Phi) (ha : 0 < alpha) (ha1 : alpha < 1)
    (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta) (X v : ℝ) :
    HasDerivAt (fun w => positionConvolution eta (bellmanOriginExtension Phi) (w, v))
      (positionConvolution eta (bellmanDx Phi) (X, v)) X := by
  have hf : LocallyIntegrable (fun Y => bellmanOriginExtension Phi (Y, v)) volume :=
    ((h.origin_extension_continuous ha).comp
      (continuous_id.prodMk continuous_const)).locallyIntegrable
  have hd := HasCompactSupport.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hf heta.2.1 (heta.1.of_le (by norm_cast)) X
  have hs :=
    heta.2.1.comp_homeomorph (Homeomorph.subLeft X)
  have ht : ContDiff ℝ 1 (fun Y => eta (X - Y)) :=
    (heta.1.of_le (by norm_cast)).comp (contDiff_const.sub contDiff_id)
  have hw := barrier_position_fiber_weak_dx h ha ha1 v _ ht hs
  simp only [deriv_comp_const_sub, mul_neg, integral_neg] at hw
  have he : positionConvolution (deriv eta) (bellmanOriginExtension Phi) (X, v) =
      positionConvolution eta (bellmanDx Phi) (X, v) := by
    dsimp only [positionConvolution]
    simpa only [neg_inj, mul_comm] using hw
  have hefun : ((fun Y => bellmanOriginExtension Phi (Y, v))
      ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] eta) =
      (fun w => positionConvolution eta (bellmanOriginExtension Phi) (w, v)) :=
    funext fun w => (positionConvolution_eq eta _ (w, v)).symm
  rw [hefun, ← positionConvolution_eq (deriv eta) _ (X, v), he] at hd
  exact hd

/-- The precise separate regularity asserted for the position-regularized barrier. -/
def IsCInfinityPositionC2Velocity (f : (ℝ × ℝ) → ℝ) : Prop :=
  (∀ v : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun X => f (X, v))) ∧
    ∀ X : ℝ, ContDiff ℝ 2 (fun v => f (X, v))

/-- Regularity and the scalar forward-operator inequality for any actual source barrier.
The conclusion displays `v ∂X + a(X,v) ∂vv` without introducing another PDE interface. -/
theorem barrier_position_regularization_of_positive_degree
    {lam Lam alpha c : ℝ} {Phi : (ℝ × ℝ) → ℝ}
    (ha : 0 < alpha) (ha1 : alpha < 1) (h : IsBellmanHomogeneous alpha Phi)
    (hbound : ∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
      c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b Phi q)
    (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta) :
    IsCInfinityPositionC2Velocity (positionConvolution eta (bellmanOriginExtension Phi)) ∧
      ∀ (A : SmoothAutonomous lam Lam) (Y : ℝ) (q : ℝ × ℝ),
        c * positionConvolution eta (fun w => bellmanGauge w ^ (alpha - 2))
          (q.1 - Y, q.2) ≤
        q.2 * deriv (fun X =>
          positionConvolution eta (bellmanOriginExtension Phi) (X - Y, q.2)) q.1 +
        A.a q.1 q.2 * deriv (deriv (fun v =>
          positionConvolution eta (bellmanOriginExtension Phi) (q.1 - Y, v))) q.2 := by
  refine ⟨⟨barrier_position_convolution_smooth h ha eta heta,
    barrier_position_convolution_velocity_c2 h ha ha1 eta heta⟩, ?_⟩
  intro A Y q
  have hx := barrier_position_convolution_position_jet h ha ha1 eta heta (q.1 - Y) q.2
  have hxshift := hx.comp q.1 ((hasDerivAt_id q.1).sub_const Y)
  have he : deriv (fun v =>
      positionConvolution eta (bellmanOriginExtension Phi) (q.1 - Y, v)) =
      (fun v => positionConvolution eta (bellmanDv Phi) (q.1 - Y, v)) := by
    funext v
    exact (barrier_position_convolution_velocity_jets h ha ha1 eta heta (q.1 - Y) v).1.deriv
  have hvv := (barrier_position_convolution_velocity_jets h ha ha1 eta heta
    (q.1 - Y) q.2).2.deriv
  rw [he, hvv]
  have hxe : deriv (fun X =>
      positionConvolution eta (bellmanOriginExtension Phi) (X - Y, q.2)) q.1 =
      positionConvolution eta (bellmanDx Phi) (q.1 - Y, q.2) := by
    simpa only [Function.comp_def, id_eq, mul_one] using hxshift.deriv
  rw [hxe]
  exact barrier_convolved_jet_inequality h ha ha1 hbound eta heta A Y q
end

section
open HypoellipticAleksandrov
/-- The position convolution agrees with the literal parameter integral. -/
theorem positionConvolution_barrier_eq (eta : ℝ → ℝ) (phi : (ℝ × ℝ) → ℝ) :
    positionConvolution eta (bellmanOriginExtension phi) =
      positionBarrierConvolution eta phi := rfl

/-- Position smoothing has joint C² regularity required by the compact Green API. -/
theorem barrier_position_regularization_joint {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1)
    (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta) :
    ContDiff ℝ 2 (positionConvolution eta (bellmanOriginExtension phi)) := by
  rw [positionConvolution_barrier_eq]
  exact positionBarrierConvolution_contDiff h ha ha1 eta
    (heta.1.of_le (by simp)) heta.2.1
end

section
open Set MeasureTheory
section
variable (eta : ℝ → ℝ)

/-- The position convolution can integrate the mollifier at a fixed displacement. -/
theorem positionConvolution_displacement (Phi : (ℝ × ℝ) → ℝ)
    (q : ℝ × ℝ) :
    positionConvolution eta Phi q = ∫ Y, eta Y * Phi (q.1 - Y, q.2) := by
  have hh := integral_sub_left_eq_self
    (fun Y : ℝ => eta (q.1 - Y) * Phi (Y, q.2)) volume q.1
  simpa only [positionConvolution, sub_sub_cancel] using hh.symm

/-- Continuous barrier fibers against a fixed compact mollifier are genuinely integrable. -/
theorem positionConvolution_displacement_integrable
    (heta : IsNonnegativeUnitSmoothMollifier eta) (Phi : (ℝ × ℝ) → ℝ)
    (hPhi : Continuous Phi) (q : ℝ × ℝ) :
    Integrable (fun Y : ℝ => eta Y * Phi (q.1 - Y, q.2)) volume := by
  have hc : Continuous (fun Y : ℝ => eta Y * Phi (q.1 - Y, q.2)) :=
    heta.1.continuous.mul
      (hPhi.comp ((continuous_const.sub continuous_id).prodMk continuous_const))
  exact hc.integrable_of_hasCompactSupport heta.2.1.mul_right

/-- A nonnegative normalized position convolution preserves the same coordinate modulus. -/
theorem positionConvolution_modulus
    (heta : IsNonnegativeUnitSmoothMollifier eta) (Phi : (ℝ × ℝ) → ℝ)
    (hPhi : Continuous Phi) (alpha D : ℝ) (hD : 0 ≤ D)
    (hm : ∀ z w : ℝ × ℝ, |Phi z - Phi w| ≤
      D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha)) :
    ∀ z w : ℝ × ℝ, |positionConvolution eta Phi z - positionConvolution eta Phi w| ≤
      D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha) := by
  intro z w
  let B := D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hzi := positionConvolution_displacement_integrable eta heta Phi hPhi z
  have hwi := positionConvolution_displacement_integrable eta heta Phi hPhi w
  have hηi : Integrable eta volume :=
    heta.1.continuous.integrable_of_hasCompactSupport heta.2.1
  have hbd (Y : ℝ) : |eta Y * Phi (z.1 - Y, z.2) - eta Y * Phi (w.1 - Y, w.2)| ≤
      eta Y * B := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (heta.2.2.1 Y)]
    apply mul_le_mul_of_nonneg_left _ (heta.2.2.1 Y)
    have he : z.1 - Y - (w.1 - Y) = z.1 - w.1 := by ring
    simpa using hm (z.1 - Y, z.2) (w.1 - Y, w.2)
  rw [positionConvolution_displacement, positionConvolution_displacement,
    ← integral_sub hzi hwi]
  calc
    _ ≤ ∫ Y, |eta Y * Phi (z.1 - Y, z.2) - eta Y * Phi (w.1 - Y, w.2)| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ Y, eta Y * B := integral_mono (hzi.sub hwi).abs (hηi.mul_const B) hbd
    _ = B := by rw [integral_mul_const, heta.2.2.2, one_mul]
end

end

section
open MeasureTheory Filter Set
open scoped Topology Convolution
section
variable (n : ℕ)
include n

/-- The positive position smoothing radius tends to zero. -/
def barrierMollifierRadius : ℝ := 1 / ((n : ℝ) + 1)

/-- Every smoothing radius is strictly positive. -/
theorem barrierMollifierRadius_pos : 0 < barrierMollifierRadius n := by
  dsimp only [barrierMollifierRadius]
  positivity

/-- The source position bump at the actual shrinking radius. -/
def barrierMollifierBump : ContDiffBump (0 : ℝ) :=
  ⟨barrierMollifierRadius n / 2, barrierMollifierRadius n,
    half_pos (barrierMollifierRadius_pos n), half_lt_self (barrierMollifierRadius_pos n)⟩

/-- The actual nonnegative normalized smooth position mollifier. -/
def barrierMollifier : ℝ → ℝ := (barrierMollifierBump n).normed volume

/-- Every sequence member satisfies the mollifier conditions. -/
theorem barrierMollifier_spec : IsNonnegativeUnitSmoothMollifier (barrierMollifier n) :=
  ⟨(barrierMollifierBump n).contDiff_normed,
    (barrierMollifierBump n).hasCompactSupport_normed,
    (barrierMollifierBump n).nonneg_normed, (barrierMollifierBump n).integral_normed⟩

end

/-- The outer support radii tend to zero. -/
theorem barrierMollifierRadius_tendsto :
    Tendsto barrierMollifierRadius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The actual position-smoothed continuous barrier converges at every physical point. -/
theorem barrier_position_mollifier_tendsto {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (q : ℝ × ℝ) :
    Tendsto (fun n => positionConvolution (barrierMollifier n)
      (bellmanOriginExtension phi) q) atTop (𝓝 (bellmanOriginExtension phi q)) := by
  have hc : Continuous (fun X : ℝ => bellmanOriginExtension phi (X, q.2)) :=
    (h.origin_extension_continuous ha).comp (continuous_id.prodMk continuous_const)
  have hh := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    (φ := barrierMollifierBump) barrierMollifierRadius_tendsto hc q.1
  simpa only [positionConvolution_displacement, barrierMollifier, convolution_def,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hh
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
