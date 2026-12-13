module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsWeightBasic
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassCoefficientIntegral
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensityArithmetic
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.IntegratedVelocitySource
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open HypoellipticAleksandrov MeasureTheory Set

variable (alpha : ℝ)

section
open Filter
open scoped ENNReal
/-- The actual position-regularized homogeneous Bellman barrier satisfies occupation Green.
No modulus, joint regularity, bounded jet or Green identity is taken as a premise. -/
theorem deterministic_regularized_barrier_green
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam alpha c : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    {phi : Z → ℝ} (h : IsBellmanHomogeneous alpha phi)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hc : 0 < c)
    (hbound : ∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
      c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b phi q)
    (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta)
    (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal) (hT : 0 < (T : ℝ)) (Y : ℝ) :
    let E := fullSpaceEvolution hH hLE hlam hLam A
    let Phi := positionConvolution eta (bellmanOriginExtension phi)
    ENNReal.ofReal c *
      (∫⁻ q, ENNReal.ofReal (positionConvolution eta
        (fun w => bellmanGauge w ^ (alpha - 2)) (q.1 - Y, q.2))
          ∂physicalOccupationMeasure E z T) ≤
      ENNReal.ofReal ((∫ q, Phi (q.1 - Y, q.2) ∂kernelXV E T z) - Phi (z.1 - Y, z.2)) := by
  let E := fullSpaceEvolution hH hLE hlam hLam A
  let Phi := positionConvolution eta (bellmanOriginExtension phi)
  let f := fun q : Z => Phi (q.1 - Y, q.2)
  let w := fun q : Z => positionConvolution eta
    (fun u => bellmanGauge u ^ (alpha - 2)) (q.1 - Y, q.2)
  have hE := fullSpaceEvolution_spec hH hLE hlam hLam A
  let : IsProbabilityMeasure (kernelXV E T z) := ⟨kernelXV_mass_one hlam A E hE T z⟩
  have hPhi := barrier_position_regularization_joint h ha ha1 eta heta
  have hf : ContDiff ℝ 2 f := hPhi.comp
    ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  obtain ⟨D, hD, hm⟩ := BarrierRegularization.barrier_coordinate_modulus h ha ha1
  have hconvmod := positionConvolution_modulus eta heta (bellmanOriginExtension phi)
    (h.origin_extension_continuous ha) alpha D hD hm
  have hfm (q u : Z) : |f q - f u| ≤
      D * (|q.1 - u.1| ^ (alpha / 3) + |q.2 - u.2| ^ alpha) := by grind
  obtain ⟨Bv, hBv, hbv⟩ := barrier_smoothed_velocity_bounded h ha ha1 eta heta
  have hfbv (q : Z) : |deriv (fun v => f (q.1, v)) q.2| ≤ Bv := hbv (q.1 - Y, q.2)
  have hw : Measurable w := (positionConvolution_measurable eta heta.1.continuous.measurable
    _ (bellmanGauge_continuous.measurable.pow_const _)).comp
      ((measurable_fst.sub measurable_const).prodMk measurable_snd)
  have hwn (q : Z) : 0 ≤ w q := integral_nonneg
    (fun X => mul_nonneg (heta.2.2.1 _) (Real.rpow_nonneg (bellmanGauge_nonneg _) _))
  have hfbound (q : Z) :=
    (barrier_position_regularization_of_positive_degree ha ha1 h hbound eta heta).2 A Y q
  have hdiff := (deterministic_barrier_endpoint_of_modulus hH hLE hlam hLam alpha D
    ha.le ha1.le hD Phi hPhi.continuous hconvmod A z T Y).1
  have hfi : Integrable f (kernelXV E T z) := by
    convert hdiff.add (integrable_const (Phi (z.1 - Y, z.2))) using 1
    funext q
    simp only [Pi.add_apply, f]
    rw [show q.1 - Y = -Y + q.1 by ring]
    ring
  exact barrier_green_cutoff_removal hH hlam hLam A E hE f hf alpha D Bv
    ha.le ha1.le hD hBv hfm hfbv c hc w hw hwn hfbound Y z T hT hfi
end

section
open Filter
open scoped Topology ENNReal
/-- Actual mollification preserves uniform integrability of signed endpoint differences. -/
theorem barrier_mollifier_endpoint_tendsto
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam alpha : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    {phi : Z → ℝ} (h : IsBellmanHomogeneous alpha phi)
    (ha : 0 < alpha) (ha1 : alpha < 1)
    (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal) (Y : ℝ) :
    let E := fullSpaceEvolution hH hLE hlam hLam A
    Tendsto (fun n : ℕ =>
      (∫ q, positionConvolution (barrierMollifier n) (bellmanOriginExtension phi)
        (q.1 - Y, q.2) ∂kernelXV E T z) -
      positionConvolution (barrierMollifier n) (bellmanOriginExtension phi) (z.1 - Y, z.2))
      atTop (𝓝 (∫ q, bellmanOriginExtension phi (q.1 - Y, q.2) -
        bellmanOriginExtension phi (z.1 - Y, z.2) ∂kernelXV E T z)) := by
  let E := fullSpaceEvolution hH hLE hlam hLam A
  have hE := fullSpaceEvolution_spec hH hLE hlam hLam A
  let : IsProbabilityMeasure (kernelXV E T z) := ⟨kernelXV_mass_one hlam A E hE T z⟩
  obtain ⟨D, hD, hm⟩ := BarrierRegularization.barrier_coordinate_modulus h ha ha1
  let Phi := fun n : ℕ => positionConvolution (barrierMollifier n) (bellmanOriginExtension phi)
  have hc (n : ℕ) : Continuous (Phi n) :=
    (barrier_position_regularization_joint h ha ha1 _ (barrierMollifier_spec n)).continuous
  have hmod (n : ℕ) := positionConvolution_modulus (barrierMollifier n) (barrierMollifier_spec n)
    (bellmanOriginExtension phi) (h.origin_extension_continuous ha) alpha D hD hm
  let f := fun n : ℕ => fun q : Z => Phi n (q.1 - Y, q.2) - Phi n (z.1 - Y, z.2)
  let g := fun q : Z => D * (|q.1 - z.1| ^ (alpha / 3) + |q.2 - z.2| ^ alpha)
  have hx := terminal_position_fractional_moment hH hLE hlam hLam A z T
    (a := alpha / 3) (by linarith) (by linarith)
  have hv := terminal_velocity_fractional_moment hH hLE hlam hLam A z T ha.le (by linarith)
  have hgi := (hx.1.add hv.1).const_mul D
  have hfm (n : ℕ) : Measurable (f n) :=
    ((hc n).measurable.comp ((measurable_fst.sub_const Y).prodMk measurable_snd)).sub_const _
  have hfb (n : ℕ) (q : Z) : ‖f n q‖ ≤ g q := by
    have he : q.1 - Y - (z.1 - Y) = q.1 - z.1 := by ring
    simpa using hmod n (q.1 - Y, q.2) (z.1 - Y, z.2)
  have hlim : Tendsto (fun n => ∫ q, f n q ∂kernelXV E T z) atTop
      (𝓝 (∫ q, bellmanOriginExtension phi (q.1 - Y, q.2) -
        bellmanOriginExtension phi (z.1 - Y, z.2) ∂kernelXV E T z)) := by
    apply tendsto_integral_of_dominated_convergence g (fun n => (hfm n).aestronglyMeasurable) hgi
      (fun n => Eventually.of_forall (hfb n))
    filter_upwards with q
    exact (barrier_position_mollifier_tendsto h ha (q.1 - Y, q.2)).sub
      (barrier_position_mollifier_tendsto h ha (z.1 - Y, z.2))
  apply hlim.congr'
  filter_upwards with n
  have hdiff :=
    hgi.mono' (hfm n).aestronglyMeasurable (Eventually.of_forall (hfb n))
  have hi : Integrable (fun q : Z => Phi n (q.1 - Y, q.2)) (kernelXV E T z) := by
    convert hdiff.add (integrable_const (Phi n (z.1 - Y, z.2))) using 1
    funext q
    simp
    ring
  rw [integral_sub hi (integrable_const _), integral_const, smul_eq_mul, measureReal_def,
    kernelXV_mass_one hlam A E hE, ENNReal.toReal_one, one_mul]

section
variable (ha : 0 < alpha) (ha1 : alpha < 1)
include ha ha1

/-- The regularized origin value has the explicit negative position-scale power lower bound. -/
theorem regularizedBarrierWeight_origin_lower (n : ℕ) :
    barrierMollifierRadius n ^ ((alpha - 2) / 3) ≤ regularizedBarrierWeight alpha n (0, 0) := by
  let eta := barrierMollifier n
  have heta := barrierMollifier_spec n
  have hi := position_kernel_integrable eta (fun X => bellmanGauge (X, 0) ^ (alpha - 2))
    heta.1.continuous heta.2.1 (barrier_weight_fiber_locallyIntegrable alpha ha ha1 0) 0
  have hiη := (barrierMollifierBump n).integrable_normed (μ := volume)
  have hbound : ∀ᵐ X : ℝ ∂volume,
      eta (0 - X) * barrierMollifierRadius n ^ ((alpha - 2) / 3) ≤
      eta (0 - X) * bellmanGauge (X, 0) ^ (alpha - 2) := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with X hX
    by_cases hη : eta (0 - X) = 0
    · simp only [hη, zero_mul, le_refl]
    have hsupport : 0 - X ∈ Function.support ((barrierMollifierBump n).normed volume) := hη
    rw [(barrierMollifierBump n).support_normed_eq] at hsupport
    have hx : |X| < barrierMollifierRadius n := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, zero_sub, abs_neg,
        barrierMollifierBump] using hsupport
    rw [barrier_weight_position_axis]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hX) hx.le (by linarith)) (heta.2.2.1 _)
  have hh := integral_mono_ae ((hiη.comp_sub_left 0).mul_const
    (barrierMollifierRadius n ^ ((alpha - 2) / 3))) hi hbound
  rw [integral_mul_const, integral_sub_left_eq_self, (barrierMollifierBump n).integral_normed,
    one_mul] at hh
  exact hh

/-- At the origin the regularized weight tends to positive infinity in real values. -/
theorem regularizedBarrierWeight_origin_atTop :
    Tendsto (fun n => regularizedBarrierWeight alpha n (0, 0)) atTop atTop := by
  have hr :=
    tendsto_nhdsWithin_iff.mpr ⟨barrierMollifierRadius_tendsto,
      Eventually.of_forall barrierMollifierRadius_pos⟩
  have hh := (tendsto_rpow_neg_nhdsGT_zero (by linarith : (alpha - 2) / 3 < 0)).comp hr
  exact tendsto_atTop_mono (regularizedBarrierWeight_origin_lower alpha ha ha1) hh

/-- The extended regularized weight tends to infinity at the origin, retaining any origin atom. -/
theorem regularizedBarrierWeight_origin_tendsto :
    Tendsto (fun n => ENNReal.ofReal (regularizedBarrierWeight alpha n (0, 0)))
      atTop (𝓝 ⊤) :=
  ENNReal.tendsto_ofReal_atTop.comp (regularizedBarrierWeight_origin_atTop alpha ha ha1)
end

end

section
open Filter
open scoped Topology ENNReal Convolution
/-- Away from the physical origin the mollified weight tends to the literal source weight. -/
theorem regularizedBarrierWeight_punctured_tendsto (q : Z) (hq : q ≠ (0, 0)) :
    Tendsto (fun n => ENNReal.ofReal (regularizedBarrierWeight alpha n q))
      atTop (𝓝 (rhoWeight (gamma alpha) q)) := by
  have hr := bellmanGauge_pos q hq
  have hbase : ContinuousAt (fun X : ℝ => bellmanGauge (X, q.2)) q.1 :=
    (bellmanGauge_continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hc : ContinuousAt (fun X : ℝ => bellmanGauge (X, q.2) ^ (alpha - 2)) q.1 :=
    hbase.rpow_const (Or.inl hr.ne')
  have hm : Measurable (fun X : ℝ => bellmanGauge (X, q.2) ^ (alpha - 2)) :=
    (bellmanGauge_continuous.measurable.comp
      (measurable_id.prodMk measurable_const)).pow_const _
  have hh := ContDiffBump.convolution_tendsto_right (μ := volume)
    (φ := barrierMollifierBump)
    (g := fun _ : ℕ => fun X : ℝ => bellmanGauge (X, q.2) ^ (alpha - 2))
    (k := fun _ : ℕ => q.1) barrierMollifierRadius_tendsto
    (Eventually.of_forall (fun _ => hm.aestronglyMeasurable))
    (hc.tendsto.comp tendsto_snd) tendsto_const_nhds
  have ht : Tendsto (fun n => regularizedBarrierWeight alpha n q)
      atTop (𝓝 (bellmanGauge q ^ (alpha - 2))) := by
    simpa only [regularizedBarrierWeight, positionConvolution_displacement,
      barrierMollifier, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hh
  have he : rhoWeight (gamma alpha) q = ENNReal.ofReal (bellmanGauge q ^ (alpha - 2)) := by
    change (ENNReal.ofReal (bellmanGauge q)) ^ (-(2 - alpha)) = _
    have he : -(2 - alpha) = alpha - 2 := by ring
    rw [he, ENNReal.ofReal_rpow_of_pos hr]
  rw [he]
  exact (ENNReal.continuous_ofReal.tendsto _).comp ht

/-- The extended source weight is the pointwise mollifier limit at every point, including atoms. -/
theorem regularizedBarrierWeight_tendsto (ha : 0 < alpha) (ha1 : alpha < 1)
    (q : Z) :
    Tendsto (fun n => ENNReal.ofReal (regularizedBarrierWeight alpha n q))
      atTop (𝓝 (rhoWeight (gamma alpha) q)) := by
  by_cases hq : q = (0, 0)
  · subst q
    rw [rhoWeight_origin (by dsimp only [gamma]; linarith : 0 < gamma alpha)]
    exact regularizedBarrierWeight_origin_tendsto alpha ha ha1
  · exact regularizedBarrierWeight_punctured_tendsto alpha q hq
end

section
open Filter
open scoped Topology ENNReal
/-- Position regularization and extended Fatou retain the singular weight at every atom.
The first bound is the signed terminal endpoint difference. -/
theorem deterministic_barrier_green_fatou
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam alpha c : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    {phi : Z → ℝ} (h : IsBellmanHomogeneous alpha phi)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hc : 0 < c)
    (hbound : ∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
      c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b phi q)
    (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal) (hT : 0 < (T : ℝ)) (Y : ℝ) :
    let E := fullSpaceEvolution hH hLE hlam hLam A
    ENNReal.ofReal c *
      (∫⁻ q, rhoWeight (gamma alpha) (q.1 - Y, q.2)
        ∂physicalOccupationMeasure E z T) ≤
      ENNReal.ofReal (∫ q, bellmanOriginExtension phi (q.1 - Y, q.2) -
        bellmanOriginExtension phi (z.1 - Y, z.2) ∂kernelXV E T z) := by
  let E := fullSpaceEvolution hH hLE hlam hLam A
  let f := fun n : ℕ => fun q : Z => ENNReal.ofReal c *
    ENNReal.ofReal (regularizedBarrierWeight alpha n (q.1 - Y, q.2))
  let F := fun q : Z => ENNReal.ofReal c * rhoWeight (gamma alpha) (q.1 - Y, q.2)
  let b := fun n : ℕ =>
    (∫ q, positionConvolution (barrierMollifier n) (bellmanOriginExtension phi)
      (q.1 - Y, q.2) ∂kernelXV E T z) -
    positionConvolution (barrierMollifier n) (bellmanOriginExtension phi) (z.1 - Y, z.2)
  have hm (n : ℕ) : Measurable (f n) := measurable_const.mul
    (ENNReal.measurable_ofReal.comp ((regularizedBarrierWeight_measurable alpha n).comp
      ((measurable_fst.sub_const Y).prodMk measurable_snd)))
  have hp (q : Z) : Tendsto (fun n => f n q) atTop (𝓝 (F q)) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto
      (rhoWeight (gamma alpha) (q.1 - Y, q.2)) |>.comp
        (regularizedBarrierWeight_tendsto alpha ha ha1 (q.1 - Y, q.2))
  have hi (n : ℕ) : (∫⁻ q, f n q ∂physicalOccupationMeasure E z T) ≤
      ENNReal.ofReal (b n) := by
    rw [show f n = fun q => ENNReal.ofReal c *
      ENNReal.ofReal (regularizedBarrierWeight alpha n (q.1 - Y, q.2)) from rfl,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact deterministic_regularized_barrier_green hH hLE hlam hLam h ha ha1 hc hbound
      _ (barrierMollifier_spec n) A z T hT Y
  have hh := singular_fatou_of_real_bounds (physicalOccupationMeasure E z T) f F hm hp b _
    (barrier_mollifier_endpoint_tendsto hH hLE hlam hLam h ha ha1 A z T Y) hi
  simpa only [F, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using hh

/-- A selected barrier gives a uniform quantitative occupation bound with no return-time input.
Both constants are chosen before the coefficient field, pole, time and translation. -/
theorem deterministic_barrier_occupation_uniform
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha : ℝ)
    (ha : bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) - 2 < alpha)
    (ha1 : alpha < 1) (M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal) (Y : ℝ),
        0 < (T : ℝ) → |z.2| ≤ M * Real.sqrt (T : ℝ) →
        let E := fullSpaceEvolution hH hLE hlam hLam A
        ENNReal.ofReal c *
          (∫⁻ q, rhoWeight (gamma alpha) (q.1 - Y, q.2)
            ∂physicalOccupationMeasure E z T) ≤
          ENNReal.ofReal (C * (T : ℝ) ^ (alpha / 2)) := by
  obtain ⟨hlo, _, _⟩ := exists_bellman_barrier lam Lam hlam hLam
  have ha0 := lt_of_le_of_lt (sub_nonneg.mpr hlo) ha
  obtain ⟨phi, c, D, h, hc, _, hbound, _⟩ :=
    exists_bellman_barrier_with_modulus lam Lam hlam hLam alpha ha ha1
  obtain ⟨C, hC, hendpoint⟩ :=
    deterministic_barrier_endpoint_uniform hH hLE hlam hLam h ha0 ha1 M
  refine ⟨c, C, hc, hC, ?_⟩
  intro A z T Y hT hz
  have he := hendpoint A z T Y hz
  apply (deterministic_barrier_green_fatou hH hLE hlam hLam h ha0 ha1 hc hbound
    A z T hT Y).trans
  apply ENNReal.ofReal_le_ofReal
  apply (integral_mono he.1 he.1.abs (fun q => le_abs_self _)).trans he.2
end

section
open scoped ENNReal
/-- The literal source box occupation estimate, with its constant before all dynamic data. -/
theorem deterministic_box_occupation
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha : ℝ)
    (ha : bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) - 2 < alpha)
    (ha1 : alpha < 1) (A0 M : ℝ) (hA0 : 0 < A0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (z : Z) (Y r : ℝ) (T : NNReal),
      0 < r → |z.2| ≤ M * Real.sqrt (T : ℝ) →
      (∫ t in Ioc 0 (T : ℝ),
        (kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (Real.toNNReal t) z
          (box A0 r Y)).toReal) ≤ C * r ^ (gamma alpha) * (T : ℝ) ^ (alpha / 2) := by
  obtain ⟨hlo, _, _⟩ := exists_bellman_barrier lam Lam hlam hLam
  have ha0 := lt_of_le_of_lt (sub_nonneg.mpr hlo) ha
  have hg : 0 < gamma alpha := by dsimp only [gamma]; linarith
  obtain ⟨c, B, hc, hB, hb⟩ :=
    deterministic_barrier_occupation_uniform hH hLE lam Lam hlam hLam alpha ha ha1 M
  let D := (A0 ^ 2 + A0 ^ 6) ^ (1 / 6 : ℝ)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D ^ (gamma alpha) * B / c, by positivity, ?_⟩
  intro A z Y r T hr hz
  let E := fullSpaceEvolution hH hLE hlam hLam A
  by_cases hT : (T : ℝ) = 0
  · simp only [hT, Ioc_self, Measure.restrict_empty, integral_zero_measure]
    positivity
  have hTp := lt_of_le_of_ne T.property (Ne.symm hT)
  let L := ∫⁻ q, rhoWeight (gamma alpha) (q.1 - Y, q.2)
    ∂physicalOccupationMeasure E z T
  have hw : L ≤ ENNReal.ofReal (B * (T : ℝ) ^ (alpha / 2) / c) := by
    have hh := mul_le_mul (le_refl ((ENNReal.ofReal c)⁻¹)) (hb A z T Y hTp hz) bot_le bot_le
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne'
      ENNReal.ofReal_ne_top, one_mul] at hh
    exact hh.trans_eq (by
      rw [ENNReal.ofReal_div_of_pos hc]
      simp only [div_eq_mul_inv]
      exact mul_comm _ _)
  have hbox := (box_measure_le_weight (physicalOccupationMeasure E z T) hA0 hr hg.le).trans
    (mul_le_mul le_rfl hw bot_le bot_le)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hD.le hr.le) _)] at hbox
  have he : (D * r) ^ (gamma alpha) * (B * (T : ℝ) ^ (alpha / 2) / c) =
      (D ^ (gamma alpha) * B / c) * r ^ (gamma alpha) * (T : ℝ) ^ (alpha / 2) := by
    rw [Real.mul_rpow hD.le hr.le]
    ring
  rw [he, physicalOccupationMeasure_apply _ _ _ _ (box_measurable A0 r Y),
    ← box_occupation_ofReal_integral] at hbox
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbox
end

/-- Averaging over `(2t,3t]` uses its length `t` and the full occupation through `3t`. -/
theorem box_return_time_average (E : FullSpaceEvolution) (z : Z) (A0 r Y t C : ℝ)
    (ht : 0 < t) (hC : 0 ≤ C)
    (hcomp : ∀ s ∈ Ioc (2 * t) (3 * t),
      (kernelXV E (Real.toNNReal t) z (box A0 r Y)).toReal ≤
        C * (kernelXV E (Real.toNNReal s) z (box A0 r Y)).toReal) :
    t * (kernelXV E (Real.toNNReal t) z (box A0 r Y)).toReal ≤
      C * ∫ s in Ioc 0 (3 * t),
        (kernelXV E (Real.toNNReal s) z (box A0 r Y)).toReal := by
  let f := fun s : ℝ => (kernelXV E (Real.toNNReal s) z (box A0 r Y)).toReal
  have hi := box_action_integrableOn E z A0 r Y (3 * t)
  have hs : Ioc (2 * t) (3 * t) ⊆ Ioc 0 (3 * t) :=
    fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hsmall := hi.mono_set hs
  have hmono := setIntegral_mono_on
    (integrableOn_const (C := f t) (by simp : volume (Ioc (2 * t) (3 * t)) ≠ ⊤))
    (hsmall.const_mul C) measurableSet_Ioc hcomp
  have hvol : volume.real (Ioc (2 * t) (3 * t)) = t := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [setIntegral_const, hvol, smul_eq_mul, integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
      (Filter.Eventually.of_forall hs)) hC)

/-- The kinetic scaling identity converts occupation decay to a dimensionless time ratio. -/
theorem box_decay_scaling {r t alpha : ℝ} (hr : 0 < r) (ht : 0 < t) :
    r ^ (gamma alpha) * t ^ (alpha / 2) / t = (t / r ^ 2) ^ (-gamma alpha / 2) := by
  have he : -gamma alpha / 2 = alpha / 2 - 1 := by dsimp only [gamma]; ring
  rw [Real.div_rpow ht.le (sq_nonneg r), he, Real.rpow_sub_one ht.ne']
  have hp : (r ^ 2 : ℝ) ^ (alpha / 2 - 1) = r ^ (-gamma alpha) := by
    rw [← Real.rpow_natCast_mul hr.le]
    congr 1
    dsimp only [gamma]
    ring
  rw [hp, Real.rpow_neg hr.le]
  have hpow := (Real.rpow_pos_of_pos hr (gamma alpha)).ne'
  field_simp

/-- Negative powers yield the source's `1+t/r²` decay, with a uniform large-time factor. -/
theorem box_decay_large_comparison {x g : ℝ} (hx : 1 ≤ x) (hg : 0 ≤ g) :
    x ^ (-g / 2) ≤ 2 ^ (g / 2) * (1 + x) ^ (-g / 2) := by
  have hx0 : 0 < x := by linarith
  have h1 : 0 < 1 + x := by linarith
  have hh := Real.rpow_le_rpow_of_nonpos h1 (by linarith : 1 + x ≤ 2 * x)
    (by linarith : -g / 2 ≤ 0)
  rw [Real.mul_rpow (by norm_num) hx0.le] at hh
  have hm := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (g / 2))
  have he : (2 : ℝ) ^ (g / 2) * 2 ^ (-g / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [show g / 2 + -g / 2 = 0 by ring, Real.rpow_zero]
  simpa only [← mul_assoc, he, one_mul] using hm

/-- Concentration follows from occupation and the full bounded-Borel return-time conclusion.
The explicit conditional input quantifies over every coefficient field and every nonnegative
bounded Borel datum; it is not a box-specific comparison assumption. -/
theorem box_concentration_of_return_time
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha : ℝ)
    (ha : bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) - 2 < alpha)
    (ha1 : alpha < 1) (A0 : ℝ) (hA0 : 0 < A0)
    (hReturn : ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (F : BoundedBorel (EvolutionAmbientState 1)), (∀ p, 0 ≤ F p) →
      ∀ (t s : NNReal) (z : Z), 0 < (t : ℝ) →
        2 * (t : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ 3 * (t : ℝ) →
        |z.2| ≤ Real.sqrt (t : ℝ) →
        let E := fullSpaceEvolution hH hLE hlam hLam A
        fullSpaceAction E F ⟨t, fun _ => z.1, fun _ => z.2⟩ ≤
          C * fullSpaceAction E F ⟨s, fun _ => z.1, fun _ => z.2⟩) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (z : Z) (Y r : ℝ) (t : NNReal),
      0 < r → |z.2| ≤ 3 * r →
      (kernelXV (fullSpaceEvolution hH hLE hlam hLam A) t z (box A0 r Y)).toReal ≤
        C * (1 + (t : ℝ) / r ^ 2) ^ (-gamma alpha / 2) := by
  obtain ⟨CR, hCR, hreturn⟩ := hReturn
  obtain ⟨B, hB, hocc⟩ :=
    deterministic_box_occupation hH hLE lam Lam hlam hLam alpha ha ha1 A0 1 hA0
  have hg : 0 < gamma alpha := by dsimp only [gamma]; linarith
  let K := CR * B * (3 : ℝ) ^ (alpha / 2)
  have hK : 0 < K := by dsimp only [K]; positivity
  let C := (10 : ℝ) ^ (gamma alpha / 2) + K * (2 : ℝ) ^ (gamma alpha / 2)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro A z Y r t hr hz
  let E := fullSpaceEvolution hH hLE hlam hLam A
  let f := fun s : ℝ => (kernelXV E (Real.toNNReal s) z (box A0 r Y)).toReal
  let x := (t : ℝ) / r ^ 2
  have hx : 0 ≤ x := div_nonneg t.property (sq_nonneg r)
  have hx1 : 0 < 1 + x := by linarith
  have hdecay : 0 ≤ (1 + x) ^ (-gamma alpha / 2) := Real.rpow_nonneg hx1.le _
  by_cases hlarge : 9 * r ^ 2 ≤ (t : ℝ)
  · have ht : 0 < (t : ℝ) := lt_of_lt_of_le (by positivity) hlarge
    have hv := hz.trans
      (Real.le_sqrt_of_sq_le (by nlinarith))
    have hfcomp (s : ℝ) (hs : s ∈ Ioc (2 * (t : ℝ)) (3 * (t : ℝ))) :
        f t ≤ CR * f s := by
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have hh := hreturn A (boxIndicatorDatum A0 r Y) (fun p => by
        change 0 ≤ (box A0 r Y).indicator (fun _ => (1 : ℝ)) (p.1 0, p.2 0)
        exact indicator_nonneg (fun _ _ => zero_le_one) _)
        t (Real.toNNReal s) z ht
        (by simpa only [Real.coe_toNNReal s hs0] using hs.1.le)
        (by simpa only [Real.coe_toNNReal s hs0] using hs.2) hv
      dsimp only at hh
      rw [← box_action_eq_fullSpaceAction A E
        (fullSpaceEvolution_spec hH hLE hlam hLam A) z t A0 r Y,
        ← box_action_eq_fullSpaceAction A E
        (fullSpaceEvolution_spec hH hLE hlam hLam A) z (Real.toNNReal s) A0 r Y] at hh
      simpa only [f, Real.toNNReal_coe] using hh
    have hav := box_return_time_average E z A0 r Y t CR ht hCR.le hfcomp
    have htime : 0 ≤ 3 * (t : ℝ) := by positivity
    have hoc := hocc A z Y r (Real.toNNReal (3 * (t : ℝ))) hr (by
      simpa only [Real.coe_toNNReal _ htime, one_mul] using
        hv.trans (Real.sqrt_le_sqrt (by linarith : (t : ℝ) ≤ 3 * (t : ℝ))))
    simp only [Real.coe_toNNReal _ htime] at hoc
    have hprod := hav.trans (mul_le_mul_of_nonneg_left hoc hCR.le)
    have hpow : (3 * (t : ℝ)) ^ (alpha / 2) =
        (3 : ℝ) ^ (alpha / 2) * (t : ℝ) ^ (alpha / 2) :=
      Real.mul_rpow (by norm_num) t.property
    rw [hpow] at hprod
    have hraw : f t ≤ K * (r ^ (gamma alpha) * (t : ℝ) ^ (alpha / 2) / (t : ℝ)) := by
      have hdiv : f t ≤
          (CR * (B * r ^ (gamma alpha) *
            ((3 : ℝ) ^ (alpha / 2) * (t : ℝ) ^ (alpha / 2)))) / (t : ℝ) :=
        (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hprod)
      convert hdiv using 1
      dsimp only [K]
      ring
    rw [box_decay_scaling hr ht] at hraw
    have hxlarge : 1 ≤ x := by
      dsimp only [x]
      apply (le_div_iff₀ (by positivity : 0 < r ^ 2)).mpr
      nlinarith
    have hfinal := hraw.trans (mul_le_mul_of_nonneg_left
      (box_decay_large_comparison hxlarge hg.le) hK.le)
    have hKC : K * (2 : ℝ) ^ (gamma alpha / 2) ≤ C := by
      dsimp only [C]
      exact le_add_of_nonneg_left (by positivity)
    have hbound : K * ((2 : ℝ) ^ (gamma alpha / 2) *
        (1 + x) ^ (-gamma alpha / 2)) ≤ C * (1 + x) ^ (-gamma alpha / 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hKC hdecay
    simpa only [f, Real.toNNReal_coe] using hfinal.trans hbound
  · have hxsmall : 1 + x ≤ 10 := by
      dsimp only [x]
      have hh := (div_lt_iff₀ (by positivity : 0 < r ^ 2)).mpr (lt_of_not_ge hlarge)
      linarith
    have hp := Real.rpow_le_rpow_of_nonpos hx1 hxsmall
      (by linarith : -gamma alpha / 2 ≤ 0)
    have hm := mul_le_mul_of_nonneg_left hp
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (gamma alpha / 2))
    have hone : (10 : ℝ) ^ (gamma alpha / 2) * 10 ^ (-gamma alpha / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
      rw [show gamma alpha / 2 + -gamma alpha / 2 = 0 by ring, Real.rpow_zero]
    rw [hone] at hm
    have hmass : (kernelXV E t z (box A0 r Y)).toReal ≤ 1 := by
      exact (ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (subset_univ _)).trans (kernelXV_mass_le_one E t z))).trans_eq
          ENNReal.toReal_one
    have hsmallC : (10 : ℝ) ^ (gamma alpha / 2) ≤ C := by
      dsimp only [C]
      exact le_add_of_nonneg_right (by positivity)
    exact (hmass.trans hm).trans (mul_le_mul_of_nonneg_right hsmallC hdecay)

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
