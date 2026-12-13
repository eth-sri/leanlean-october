module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularDisintegrationDensity
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.LeftRight

/-! # A uniform integrable time majorant away from the Gaussian pole -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open MeasureTheory Set

/-- Time decomposition of the Gaussian bound, for a squared-distance lower bound a. -/
def bellmanTimeMajorant (a : ℝ) (t : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator
    (fun _ => 64 * Real.sqrt 3 / (Real.pi * a ^ 2)) t +
  (Ioi (1 : ℝ)).indicator (fun s => Real.sqrt 3 / (2 * Real.pi) * s ^ (-2 : ℝ)) t

/-- The time majorant is integrable on the positive half-line. -/
theorem integrable_bellmanTimeMajorant a :
    Integrable (fun t => bellmanTimeMajorant a t.val)
      bellmanPositiveTimeVolume := by
  have hlarge : IntegrableOn (fun s => Real.sqrt 3 / (2 * Real.pi) *
      s ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hmap : Measure.map Subtype.val
      bellmanPositiveTimeVolume = volume.restrict (Ioi 0) := by
    convert! map_comap_subtype_coe measurableSet_Ioi
      (volume.restrict (Ioi (0 : ℝ))) using 1
    simp
  have h : Integrable (bellmanTimeMajorant a)
      (Measure.map Subtype.val bellmanPositiveTimeVolume) := by
    rw [hmap]
    exact (((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).add
      (hlarge.integrable_indicator measurableSet_Ioi)).restrict
  exact (MeasurableEmbedding.subtype_coe (s := Ioi 0)
    measurableSet_Ioi).integrable_map_iff.mp h

/-- The majorant is nonnegative at positive time. -/
theorem bellmanTimeMajorant_nonneg a (t : BellmanPositiveTime) :
    0 ≤ bellmanTimeMajorant a t.val := by
  apply add_nonneg
  · exact indicator_nonneg (fun _ _ => by positivity) _
  · apply indicator_nonneg _ _
    intro s hs
    have hspos : 0 < s := lt_trans (by norm_num) hs
    positivity

/-- The same time majorant bounds every point with squared distance at least a. -/
theorem bellmanGaussianKernel_le_timeMajorant a (ha : 0 < a)
    q (hq : a ≤ q.1 ^ 2 + q.2 ^ 2) t :
    bellmanGaussianKernel t q ≤ bellmanTimeMajorant a t.val := by
  by_cases ht : t.val ≤ 1
  · simp [bellmanTimeMajorant,
      indicator_of_mem (show t.val ∈ Ioc 0 1
      from ⟨t.property, ht⟩),
      indicator_of_notMem (show t.val ∉ Ioi 1
      from not_lt.mpr ht),
      add_zero]
    exact bellmanGaussianKernel_le_smallTime t ht q a ha hq
  · simp only [bellmanTimeMajorant, indicator_of_notMem
      (show t.val ∉ Ioc 0 1 from fun h => ht h.2),
      indicator_of_mem (show t.val ∈ Ioi 1 from lt_of_not_ge ht), zero_add]
    convert bellmanGaussianKernel_le t q using 1
    rw [Real.rpow_neg t.property.le, Real.rpow_two]
    ring

/-- Uniform bound on the actual time-integrated density away from the origin. -/
theorem bellmanFundamentalDensity_le_majorant a (ha : 0 < a)
    q (hq : a ≤ q.val.1 ^ 2 + q.val.2 ^ 2) :
    bellmanFundamentalDensity q ≤
      ∫⁻ t : BellmanPositiveTime, ENNReal.ofReal (bellmanTimeMajorant a t.val)
        ∂bellmanPositiveTimeVolume := lintegral_mono fun t => ENNReal.ofReal_le_ofReal
    (bellmanGaussianKernel_le_timeMajorant a ha q.val hq t)

/-- The integrated majorant is a finite uniform bound. -/
theorem bellmanTimeMajorant_lintegral_ne_top a :
    (∫⁻ t : BellmanPositiveTime, ENNReal.ofReal (bellmanTimeMajorant a t.val)
      ∂bellmanPositiveTimeVolume) ≠ ⊤ := by
  have h := integrable_bellmanTimeMajorant a
  exact (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable
    (ae_of_all _ (bellmanTimeMajorant_nonneg a))).mpr h

/-! # Integrable bounds for the time derivative away from the Gaussian pole -/

/-- The scalar time chart of the literal positive-time Gaussian. -/
def bellmanGaussianTimeChart (s : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.sqrt 3 / (2 * Real.pi * s ^ 2) *
    Real.exp (-3 * q.1 ^ 2 / s ^ 3 + 3 * q.1 * q.2 / s ^ 2 - q.2 ^ 2 / s)

/-- The coefficient of the Gaussian in its time derivative. -/
def bellmanGaussianTimeCoefficient (s : ℝ) (q : ℝ × ℝ) : ℝ :=
  9 * q.1 ^ 2 / s ^ 4 - 6 * q.1 * q.2 / s ^ 3 + q.2 ^ 2 / s ^ 2 - 2 / s

/-- A continuous polynomial bound for the time-derivative coefficient. -/
def bellmanGaussianTimeWeight (q : ℝ × ℝ) : ℝ :=
  9 * q.1 ^ 2 + 6 * |q.1 * q.2| + q.2 ^ 2 + 2

/-- The time chart has the polynomial Gaussian derivative on positive time. -/
theorem hasDerivAt_bellmanGaussianTimeChart t q :
    HasDerivAt (fun s => bellmanGaussianTimeChart s q)
      (bellmanGaussianTimeCoefficient t.val q * bellmanGaussianKernel t q) t.val := by
  convert hasDerivAt_bellmanGaussianKernel_time t q.1 q.2 using 1
  · rfl
  · rw [(hasDerivAt_bellmanGaussianKernel_position t q.1 q.2).deriv,
      (hasDerivAt_deriv_bellmanGaussianKernel_velocity t q.1 q.2).deriv]
    dsimp [bellmanGaussianTimeCoefficient]
    field_simp [ne_of_gt t.property]
    ring

/-- On sets away from the pole, the small-time Gaussian is bounded by a fourth power. -/
theorem bellmanGaussianKernel_le_smallTime_four t
    (ht : t.val ≤ 1) q a (ha : 0 < a)
    (hq : a ≤ q.1 ^ 2 + q.2 ^ 2) :
    bellmanGaussianKernel t q ≤
      (360 * 8 ^ 6 * Real.sqrt 3 / (Real.pi * a ^ 6)) * t.val ^ 4 := by
  have htp := t.property
  have hE : bellmanGaussianExponent t q ≤ -a / (8 * t.val) := by
    refine (bellmanGaussianExponent_le_smallTime t ht q).trans ?_
    gcongr
  have he : Real.exp (bellmanGaussianExponent t q) ≤
      720 / (a / (8 * t.val)) ^ 6 := by
    refine (Real.exp_le_exp.mpr hE).trans ?_
    rw [neg_div]
    let y := a / (8 * ↑t)
    have hy : 0 < y := by positivity
    have hm := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp y hy.le 6) (Real.exp_pos (-y)).le
    have hexp : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp] at hm
    norm_num at hm
    apply (le_div_iff₀ (pow_pos hy 6)).mpr
    nlinarith only [hm]
  refine (mul_le_mul_of_nonneg_left he
    (show 0 ≤ Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) by positivity)).trans_eq ?_
  field_simp [ne_of_gt t.property]
  ring

/-- The polynomial weight is nonnegative. -/
theorem bellmanGaussianTimeWeight_nonneg q :
    0 ≤ bellmanGaussianTimeWeight q := by
  unfold bellmanGaussianTimeWeight
  positivity

section
variable (t : BellmanPositiveTime)

/-- A small-time coefficient bound after multiplication by the fourth time power. -/
theorem bellmanGaussianTimeCoefficient_small
    (ht : t.val ≤ 1) q :
    |bellmanGaussianTimeCoefficient t.val q| ≤
      bellmanGaussianTimeWeight q / t.val ^ 4 := by
  have ht2 : t.val ^ 2 ≤ 1 := by nlinarith only [t.property, ht]
  have ht3 : t.val ^ 3 ≤ 1 := by
    bound
  have he : bellmanGaussianTimeCoefficient t.val q * t.val ^ 4 =
      9 * q.1 ^ 2 - 6 * q.1 * q.2 * t.val + q.2 ^ 2 * t.val ^ 2 - 2 * t.val ^ 3 := by
    dsimp [bellmanGaussianTimeCoefficient]
    field_simp [ne_of_gt t.property]
  apply (le_div_iff₀ (pow_pos t.property 4)).mpr
  rw [← abs_of_pos (pow_pos t.property 4), ← abs_mul, he]
  calc
    |9 * q.1 ^ 2 - 6 * q.1 * q.2 * t.val + q.2 ^ 2 * t.val ^ 2 - 2 * t.val ^ 3|
        ≤ |9 * q.1 ^ 2| + |6 * q.1 * q.2 * t.val| +
          |q.2 ^ 2 * t.val ^ 2| + |2 * t.val ^ 3| := by
            linarith only [abs_sub (9 * q.1 ^ 2) (6 * q.1 * q.2 * t.val),
              (abs_add_le (9 * q.1 ^ 2 - 6 * q.1 * q.2 * t.val)
                (q.2 ^ 2 * t.val ^ 2)), abs_sub
              (9 * q.1 ^ 2 - 6 * q.1 * q.2 * t.val + q.2 ^ 2 * t.val ^ 2)
              (2 * t.val ^ 3)]
    _ ≤ bellmanGaussianTimeWeight q := by
      simp only [abs_mul, abs_of_nonneg (sq_nonneg q.1),
        abs_of_nonneg (sq_nonneg q.2), abs_of_pos t.property,
        abs_of_nonneg (pow_nonneg t.property.le 2),
        abs_of_nonneg (pow_nonneg t.property.le 3)]
      norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp [bellmanGaussianTimeWeight]
      rw [mul_assoc 6, (abs_mul _ _).symm]
      nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 6 * |q.1 * q.2|),
        mul_le_mul_of_nonneg_left ht2 (sq_nonneg q.2), ht3]

/-- A large-time coefficient bound by the same polynomial weight. -/
theorem bellmanGaussianTimeCoefficient_large
    (ht : 1 ≤ t.val) q :
    |bellmanGaussianTimeCoefficient t.val q| ≤ bellmanGaussianTimeWeight q := by
  have hp n : 1 ≤ t.val ^ n := one_le_pow₀ ht
  calc
    |9 * q.1 ^ 2 / t.val ^ 4 - 6 * q.1 * q.2 / t.val ^ 3 +
        q.2 ^ 2 / t.val ^ 2 - 2 / t.val|
        ≤ |9 * q.1 ^ 2 / t.val ^ 4| + |6 * q.1 * q.2 / t.val ^ 3| +
          |q.2 ^ 2 / t.val ^ 2| + |2 / t.val| := by
            have h1 := abs_sub (9 * q.1 ^ 2 / t.val ^ 4)
              (6 * q.1 * q.2 / t.val ^ 3)
            linarith only [h1, (abs_add_le
              (9 * q.1 ^ 2 / t.val ^ 4 - 6 * q.1 * q.2 / t.val ^ 3)
              (q.2 ^ 2 / t.val ^ 2)), abs_sub
              (9 * q.1 ^ 2 / t.val ^ 4 - 6 * q.1 * q.2 / t.val ^ 3 +
                q.2 ^ 2 / t.val ^ 2) (2 / t.val)]
    _ ≤ bellmanGaussianTimeWeight q := by
      simp only [abs_div, abs_mul, abs_of_nonneg (sq_nonneg q.1),
        abs_of_nonneg (sq_nonneg q.2), abs_of_pos t.property,
        abs_of_nonneg (pow_nonneg t.property.le 2),
        abs_of_nonneg (pow_nonneg t.property.le 3),
        abs_of_nonneg (pow_nonneg t.property.le 4)]
      norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [mul_assoc, ← abs_mul]
      exact add_le_add (add_le_add (add_le_add
        (div_le_self (by positivity) (hp 4))
        (div_le_self (by positivity) (hp 3)))
        (div_le_self (sq_nonneg _) (hp 2))) (div_le_self (by norm_num) ht)

end

/-! # Compact-uniform bounds and Radon regularity of the fundamental measure -/

/-- Squared Euclidean distance is positive on the actual punctured plane. -/
theorem bellmanPunctured_sq_pos (q : BellmanPuncturedPlane) :
    0 < q.val.1 ^ 2 + q.val.2 ^ 2 := by
  refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  intro h
  apply q.property
  exact Prod.ext (by nlinarith only [h, sq_nonneg q.val.2]) (by nlinarith only [h, sq_nonneg q.val.1])

/-- A punctured compact set has a positive uniform squared-distance lower bound. -/
theorem bellmanPunctured_compact_lower_bound (K : Set BellmanPuncturedPlane)
    (hK : IsCompact K) : ∃ a, 0 < a ∧ ∀ q ∈ K, a ≤ q.val.1 ^ 2 + q.val.2 ^ 2 := by
  by_cases hne : K.Nonempty
  · have hc : Continuous (fun q : BellmanPuncturedPlane => q.val.1 ^ 2 + q.val.2 ^ 2) := by
      fun_prop
    obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    exact ⟨_, bellmanPunctured_sq_pos q, fun z hz => hmin hz⟩
  · refine ⟨1, by norm_num, ?_⟩
    intro q hq
    exact (hne ⟨q, hq⟩).elim

/-- Lebesgue measure pulled back to the punctured plane is finite on compact sets. -/
instance bellmanPuncturedVolume_finiteOnCompacts :
    IsFiniteMeasureOnCompacts bellmanPuncturedVolume := by
  apply IsFiniteMeasureOnCompacts.comap' _ continuous_subtype_val
  exact MeasurableEmbedding.subtype_coe (isOpen_compl_singleton.measurableSet)

/-- The time-integrated fundamental measure is finite on punctured compact sets. -/
instance bellmanFundamentalMeasure_finiteOnCompacts :
    IsFiniteMeasureOnCompacts bellmanFundamentalMeasure where
  lt_top_of_isCompact K hK := by
    obtain ⟨a, ha, hbound⟩ := bellmanPunctured_compact_lower_bound K hK
    let C : ENNReal := ∫⁻ t : BellmanPositiveTime,
      ENNReal.ofReal (bellmanTimeMajorant a t.val) ∂bellmanPositiveTimeVolume
    have hC : C ≠ ⊤ := bellmanTimeMajorant_lintegral_ne_top a
    calc
      bellmanFundamentalMeasure K = ∫⁻ q in K, bellmanFundamentalDensity q
          ∂bellmanPuncturedVolume := withDensity_apply _ hK.measurableSet
      _ ≤ ∫⁻ _q in K, C ∂bellmanPuncturedVolume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
        exact bellmanFundamentalDensity_le_majorant a ha q (hbound q hq)
      _ = C * bellmanPuncturedVolume K := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ⊤ := ENNReal.mul_lt_top hC.lt_top hK.measure_lt_top

/-- Inner regularity follows from local finiteness on the locally compact punctured plane. -/
instance bellmanFundamentalMeasure_innerRegular :
    Measure.InnerRegular bellmanFundamentalMeasure := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  infer_instance

/-- Both source Radon requirements hold for the actual time-integrated measure. -/
theorem bellmanFundamentalMeasure_radon : IsBellmanRadon bellmanFundamentalMeasure :=
  ⟨inferInstance, inferInstance⟩

/-! # Nontriviality of the literal time-integrated Gaussian measure -/

/-- Positive-time Lebesgue measure has infinite total mass. -/
theorem bellmanPositiveTimeVolume_univ : bellmanPositiveTimeVolume univ = ⊤ := by
  calc
    _ = (volume.restrict (Ioi 0))
        (Subtype.val '' (univ : Set BellmanPositiveTime)) := by
      convert! (MeasurableEmbedding.subtype_coe (s := Ioi 0)
        measurableSet_Ioi).comap_apply (volume.restrict (Ioi (0 : ℝ))) univ using 1
    _ = ⊤ := by
      simp only [image_univ, Subtype.range_val_subtype]
      change (volume.restrict (Ioi 0)) (Ioi 0) = ⊤
      simp

/-- The time-integrated Gaussian density is strictly positive off its pole. -/
theorem bellmanFundamentalDensity_pos q :
    0 < bellmanFundamentalDensity q := by
  have hf : Measurable (fun t =>
      ENNReal.ofReal (bellmanGaussianKernel t q.val)) :=
    ENNReal.measurable_ofReal.comp
      (continuous_bellmanGaussianKernel.comp
        (continuous_id.prodMk continuous_const)).measurable
  have hs : Function.support (fun t =>
      ENNReal.ofReal (bellmanGaussianKernel t q.val)) = univ := by
    apply eq_univ_of_forall
    intro t
    exact (ENNReal.ofReal_pos.mpr (bellmanGaussianKernel_pos t q.val)).ne'
  apply (lintegral_pos_iff_support hf).mpr
  rw [hs, bellmanPositiveTimeVolume_univ]
  exact ENNReal.zero_lt_top

/-- Punctured-plane Lebesgue measure retains the infinite mass of the whole plane. -/
theorem bellmanPuncturedVolume_univ : bellmanPuncturedVolume univ = ⊤ := by
  calc
    _ = volume
        (Subtype.val '' (univ : Set BellmanPuncturedPlane)) := by
      convert! (MeasurableEmbedding.subtype_coe
        (s := ({(0, 0)} : Set (ℝ × ℝ))ᶜ)
        isOpen_compl_singleton.measurableSet).comap_apply volume univ using 1
    _ = ⊤ := by
      simp
      have h := measure_add_measure_compl
        (μ := (volume : Measure (ℝ × ℝ))) (measurableSet_singleton (0, 0))
      have h0 : (volume : Measure (ℝ × ℝ)) {(0, 0)} = 0 := by
        rw [Measure.volume_eq_prod]
        simp
      have hu : (volume : Measure (ℝ × ℝ)) univ = ⊤ := by
        rw [Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod,
          Real.volume_univ, ENNReal.top_mul_top]
      rw [h0, zero_add, hu] at h
      exact h

/-! # Degree-two scaling of the time-integrated Gaussian density -/

/-- Time change of variables combines degree four of the kernel with degree two of time. -/
theorem bellmanFundamentalDensity_scaled_identity r hr
    q :
    ENNReal.ofReal ((r ^ 2)⁻¹) * bellmanFundamentalDensity (bellmanDilation r hr q) =
      ENNReal.ofReal (r⁻¹ ^ 4) * bellmanFundamentalDensity q := by
  have hf : Measurable (fun t => ENNReal.ofReal
      (bellmanGaussianKernel t (bellmanDilation r hr q).val)) :=
    ENNReal.measurable_ofReal.comp
      (continuous_bellmanGaussianKernel.comp
        (continuous_id.prodMk continuous_const)).measurable
  calc
    _ = ∫⁻ t, ENNReal.ofReal (bellmanGaussianKernel t (bellmanDilation r hr q).val)
        ∂Measure.map (bellmanScaledTime r hr) bellmanPositiveTimeVolume := by
      rw [map_bellmanPositiveTimeVolume_scaled, lintegral_smul_measure]
      rfl
    _ = ∫⁻ t, ENNReal.ofReal (bellmanGaussianKernel (bellmanScaledTime r hr t)
        (bellmanDilation r hr q).val) ∂bellmanPositiveTimeVolume :=
      lintegral_map hf (measurable_bellmanScaledTime r hr)
    _ = _ := by
      simp only [bellmanDilation_val, bellmanGaussianKernel_scaling,
        ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hr.le) 4)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The actual fundamental density has degree two under positive kinetic dilation. -/
theorem bellmanFundamentalDensity_dilation r hr
    q :
    bellmanFundamentalDensity (bellmanDilation r hr q) =
      ENNReal.ofReal (r⁻¹ ^ 2) * bellmanFundamentalDensity q := by
  have hc : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((r ^ 2)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 2),
      mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), ENNReal.ofReal_one]
  have hp : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (r⁻¹ ^ 4) =
      ENNReal.ofReal (r⁻¹ ^ 2) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 2)]
    congr 1
    field_simp
  calc
    _ = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((r ^ 2)⁻¹) *
        bellmanFundamentalDensity (bellmanDilation r hr q) := by rw [hc, one_mul]
    _ = ENNReal.ofReal (r ^ 2) *
        (ENNReal.ofReal (r⁻¹ ^ 4) * bellmanFundamentalDensity q) := by
      rw [mul_assoc, bellmanFundamentalDensity_scaled_identity]
    _ = _ := by rw [← mul_assoc, hp]

/-! # The determinant factor for kinetic dilation of punctured-plane volume -/

/-- Product-plane Lebesgue measure has no point masses. -/
instance bellmanPlaneVolume_nullSingleton : NullSingletonClass (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- Removing the origin does not change ambient Lebesgue measure. -/
theorem map_bellmanPuncturedVolume_coe :
    Measure.map Subtype.val bellmanPuncturedVolume =
      volume := by
  have hm : MeasurableSet {q : ℝ × ℝ | q ≠ (0, 0)} :=
    isOpen_compl_singleton.measurableSet
  calc
    _ = (volume : Measure (ℝ × ℝ)).restrict {q | q ≠ (0, 0)} := by
      convert! map_comap_subtype_coe hm volume using 1
    _ = _ := by
      apply Measure.restrict_eq_self_of_ae_mem
      apply ae_iff.mpr
      simp

/-- Positive kinetic dilation of the punctured plane is measurable. -/
theorem measurable_bellmanDilation r hr :
    Measurable (bellmanDilation r hr) := by
  apply Continuous.measurable
  unfold bellmanDilation
  fun_prop

/-- Punctured-plane volume has the same determinant scaling as ambient volume. -/
theorem map_bellmanPuncturedVolume_dilation r hr :
    Measure.map (bellmanDilation r hr) bellmanPuncturedVolume =
      ENNReal.ofReal (r⁻¹ ^ 4) • bellmanPuncturedVolume := by
  have he : MeasurableEmbedding (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_compl_singleton.measurableSet
  apply he.map_injective
  rw [Measure.map_map he.measurable (measurable_bellmanDilation r hr)]
  change Measure.map (bellmanPlaneDilation r ∘
    Subtype.val) bellmanPuncturedVolume = _
  rw [← Measure.map_map (by unfold bellmanPlaneDilation; fun_prop) he.measurable,
    map_bellmanPuncturedVolume_coe, show Measure.map (bellmanPlaneDilation r) volume = ENNReal.ofReal (r⁻¹ ^ 4) • volume from by
        rw [Measure.volume_eq_prod]
        change Measure.map (Prod.map (r ^ 3 * ·) (r * ·))
          (volume.prod volume) = _
        rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
          Real.map_volume_mul_left (pow_ne_zero 3 hr.ne'), Real.map_volume_mul_left hr.ne',
          Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
          ← ENNReal.ofReal_mul (abs_nonneg _)]
        congr 2
        rw [abs_of_pos (inv_pos.mpr (pow_pos hr 3)), abs_of_pos (inv_pos.mpr hr)]
        ring,
    Measure.map_smul _ he.measurable.aemeasurable, map_bellmanPuncturedVolume_coe]

/-! # Density-degree two for the actual fundamental measure -/

/-- Positive kinetic dilation is a homeomorphism of the actual punctured plane. -/
def bellmanDilationHomeomorph (r : ℝ) (hr : 0 < r) :
    BellmanPuncturedPlane ≃ₜ BellmanPuncturedPlane where
  toFun := bellmanDilation r hr
  invFun := bellmanDilation r⁻¹ (inv_pos.mpr hr)
  left_inv q := by
    apply Subtype.ext
    change bellmanPlaneDilation r⁻¹ (bellmanPlaneDilation r q.val) = q.val
    rw [bellmanPlaneDilation_comp, inv_mul_cancel₀ hr.ne']
    simp only [bellmanPlaneDilation, one_pow, one_mul, Prod.eta]
  right_inv q := by
    apply Subtype.ext
    change bellmanPlaneDilation r (bellmanPlaneDilation r⁻¹ q.val) = q.val
    rw [bellmanPlaneDilation_comp, mul_inv_cancel₀ hr.ne']
    simp only [bellmanPlaneDilation, one_pow, one_mul, Prod.eta]
  continuous_toFun := by unfold bellmanDilation; fun_prop
  continuous_invFun := by unfold bellmanDilation; fun_prop

/-- The degree-two mass scaling is proved for all measurable punctured-plane sets. -/
theorem bellmanFundamentalMeasure_densityDegree :
    HasBellmanDensityDegree 2 bellmanFundamentalMeasure := by
  intro r hr E hE
  let D := bellmanDilationHomeomorph r hr
  have hm := D.measurableEmbedding.measurableSet_image.mpr hE
  have hscale : ENNReal.ofReal (r⁻¹ ^ 4) * bellmanFundamentalMeasure (D '' E) =
      ENNReal.ofReal (r⁻¹ ^ 2) * bellmanFundamentalMeasure E := by
    calc
      _ = ∫⁻ q in D '' E, bellmanFundamentalDensity q
          ∂Measure.map D bellmanPuncturedVolume := by
        rw [show Measure.map D bellmanPuncturedVolume =
          ENNReal.ofReal (r⁻¹ ^ 4) • bellmanPuncturedVolume from
            map_bellmanPuncturedVolume_dilation r hr, setLIntegral_smul_measure,
          bellmanFundamentalMeasure, withDensity_apply _ hm]
        rfl
      _ = ∫⁻ q in E, bellmanFundamentalDensity (D q) ∂bellmanPuncturedVolume := by
        rw [setLIntegral_map hm measurable_bellmanFundamentalDensity D.measurable,
          D.injective.preimage_image E]
      _ = _ := by
        change (∫⁻ q in E, bellmanFundamentalDensity (bellmanDilation r hr q)
          ∂bellmanPuncturedVolume) = _
        simp only [bellmanFundamentalDensity_dilation]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          bellmanFundamentalMeasure, withDensity_apply _ hE]
  have hc : ENNReal.ofReal (r ^ 4) * ENNReal.ofReal (r⁻¹ ^ 4) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 4)]
    simp only [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, ENNReal.ofReal_one]
  have hp : ENNReal.ofReal (r ^ 4) * ENNReal.ofReal (r⁻¹ ^ 2) =
      ENNReal.ofReal (r ^ (4 - (2 : ℝ))) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 4)]
    norm_num only [show (4 : ℝ) - 2 = 2 from by norm_num, Real.rpow_two]
    congr 1
    field_simp
  calc
    _ = ENNReal.ofReal (r ^ 4) * ENNReal.ofReal (r⁻¹ ^ 4) *
        bellmanFundamentalMeasure (D '' E) := by rw [hc, one_mul]; rfl
    _ = ENNReal.ofReal (r ^ 4) *
        (ENNReal.ofReal (r⁻¹ ^ 2) * bellmanFundamentalMeasure E) := by
      rw [mul_assoc, hscale]
    _ = _ := by rw [← mul_assoc, hp]

/-! # Log radius as an actual coordinate homeomorphism -/

/-- Positive radius and log radius are homeomorphic, with exponential as the inverse. -/
def bellmanLogRadiusHomeomorph : BellmanPositiveTime ≃ₜ ℝ where
  toFun s := Real.log s.val
  invFun t := ⟨Real.exp t, Real.exp_pos t⟩
  left_inv s := by
    apply Subtype.ext
    exact Real.exp_log s.property
  right_inv t := Real.log_exp t
  continuous_toFun := continuous_subtype_val.log (fun s => s.property.ne')
  continuous_invFun := Real.continuous_exp.subtype_mk _

/-- The log-radius/angular product coordinates retain the literal angular variable. -/
def bellmanLogAngularHomeomorph : (BellmanPositiveTime × ℝ) ≃ₜ (ℝ × ℝ) :=
  bellmanLogRadiusHomeomorph.prodCongr (Homeomorph.refl ℝ)

open Measure
open scoped NNReal

/-! # The actual ds/s reference measure and its translation-invariant log-radius image -/

/-- The multiplicatively invariant reference radial measure is literally ds/s. -/
def bellmanRadialHaar : Measure BellmanPositiveTime :=
  bellmanPositiveTimeVolume.withDensity (fun s => ENNReal.ofReal s.val⁻¹)

/-- The reference measure is finite on compact subsets of the positive radial carrier. -/
instance bellmanRadialHaar_finiteOnCompacts : IsFiniteMeasureOnCompacts bellmanRadialHaar := by
  apply bellman_withDensity_finiteOnCompacts
  exact continuous_subtype_val.inv₀ (fun s => s.property.ne')

/-- The reference radial measure is sigma finite. -/
instance bellmanRadialHaar_sigmaFinite : SigmaFinite bellmanRadialHaar := by
  let : LocallyCompactSpace BellmanPositiveTime := isOpen_Ioi.locallyCompactSpace
  infer_instance

/-- The actual ds/s measure is invariant under every positive radial scaling. -/
theorem map_bellmanRadialHaar_radialScale r hr :
    Measure.map (bellmanRadialScale r hr) bellmanRadialHaar = bellmanRadialHaar := by
  have hf : Measurable (fun s : BellmanPositiveTime => ENNReal.ofReal s.val⁻¹) := by
    fun_prop
  rw [bellmanRadialHaar, bellman_map_withDensity _ _ _ hf,
    map_bellmanPositiveTimeVolume_radialScale, withDensity_smul_measure]
  have he : (fun s =>
      ENNReal.ofReal ((bellmanRadialScale r hr).symm s).val⁻¹) =
      ENNReal.ofReal r • (ENNReal.ofReal ·.val⁻¹) := by
    funext s
    change ENNReal.ofReal (r⁻¹ * s.val)⁻¹ = ENNReal.ofReal r * ENNReal.ofReal s.val⁻¹
    rw [mul_inv_rev, inv_inv, ← ENNReal.ofReal_mul hr.le, mul_comm]
  rw [he, withDensity_smul _ hf, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  simp [inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one, one_smul]

/-- The ds/s measure in log radius. -/
def bellmanLogRadialHaar : Measure ℝ :=
  Measure.map bellmanLogRadiusHomeomorph bellmanRadialHaar

/-- The reference log-radius measure is finite on compact sets. -/
instance bellmanLogRadialHaar_finiteOnCompacts :
    IsFiniteMeasureOnCompacts bellmanLogRadialHaar where
  lt_top_of_isCompact K hK := by
    rw [bellmanLogRadialHaar, Measure.map_apply bellmanLogRadiusHomeomorph.measurable
      hK.measurableSet]
    have he : bellmanLogRadiusHomeomorph ⁻¹' K = bellmanLogRadiusHomeomorph.symm '' K := by
      ext q
      constructor
      · intro hq
        exact ⟨bellmanLogRadiusHomeomorph q, hq,
          bellmanLogRadiusHomeomorph.symm_apply_apply q⟩
      · rintro ⟨z, hz, rfl⟩
        change bellmanLogRadiusHomeomorph (bellmanLogRadiusHomeomorph.symm z) ∈ K
        rw [bellmanLogRadiusHomeomorph.apply_symm_apply]
        exact hz
    rw [he]
    exact (hK.image bellmanLogRadiusHomeomorph.symm.continuous).measure_lt_top

/-- Positive radial scaling gives actual translation invariance in log radius. -/
instance bellmanLogRadialHaar_addInvariant : IsAddLeftInvariant bellmanLogRadialHaar := by
  constructor
  intro a
  rw [bellmanLogRadialHaar,
    Measure.map_map (by fun_prop) bellmanLogRadiusHomeomorph.measurable]
  have he : (fun x : ℝ => a + x) ∘ bellmanLogRadiusHomeomorph =
      bellmanLogRadiusHomeomorph ∘ bellmanRadialScale (Real.exp a) (Real.exp_pos a) := by
    funext s
    change a + Real.log s.val = Real.log (Real.exp a * s.val)
    rw [Real.log_mul (Real.exp_ne_zero a) s.property.ne', Real.log_exp]
  rw [he, ← Measure.map_map bellmanLogRadiusHomeomorph.measurable
    (bellmanRadialScale (Real.exp a) (Real.exp_pos a)).measurable,
    map_bellmanRadialHaar_radialScale]

/-- The finite Haar normalization factor of the literal log-radius reference measure. -/
def bellmanRadialHaarFactor : ℝ≥0 :=
  addHaarScalarFactor bellmanLogRadialHaar (volume : Measure ℝ)

/-- The actual log-radius reference measure is its finite Haar factor times volume. -/
theorem bellmanLogRadialHaar_eq_smul_volume :
    bellmanLogRadialHaar = bellmanRadialHaarFactor • volume :=
  isAddLeftInvariant_eq_smul bellmanLogRadialHaar volume

/-- The reference Haar factor is strictly positive, so normalization never divides by zero. -/
theorem bellmanRadialHaarFactor_ne_zero : bellmanRadialHaarFactor ≠ 0 := by
  intro h
  have he := bellmanLogRadialHaar_eq_smul_volume
  rw [h, zero_smul] at he
  exact ((Measure.map_ne_zero_iff bellmanLogRadiusHomeomorph.measurable.aemeasurable).mpr
    (by
      intro h
      have hac : bellmanPositiveTimeVolume ≪ bellmanRadialHaar :=
        withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun s =>
          (ENNReal.ofReal_pos.mpr (inv_pos.mpr s.property)).ne')
      have hz : bellmanPositiveTimeVolume = 0 := by
        rw [h] at hac
        exact absolutelyContinuous_zero_iff.mp hac
      have hu := bellmanPositiveTimeVolume_univ
      rw [hz] at hu
      exact ENNReal.zero_ne_top hu)) he

/-! # Measure-level radial homogeneity in the source coordinates -/

/-- Density degree gives the exact pushforward factor under kinetic dilation. -/
theorem HasBellmanDensityDegree.map_dilation {β} {μ}
    (hμ : HasBellmanDensityDegree β μ) r hr :
    Measure.map (bellmanDilation r hr) μ = ENNReal.ofReal (r ^ (β - 4)) • μ := by
  let D := bellmanDilationHomeomorph r hr
  ext E hE
  change (Measure.map D μ) E = _
  rw [Measure.map_apply D.measurable hE, Measure.smul_apply, smul_eq_mul]
  have hpre : D ⁻¹' E = bellmanDilation r⁻¹ (inv_pos.mpr hr) '' E := by
    ext q
    constructor
    · intro hq
      exact ⟨D q, hq, D.symm_apply_apply q⟩
    · rintro ⟨z, hz, rfl⟩
      change D (D.symm z) ∈ E
      rw [D.apply_symm_apply]
      exact hz
  rw [hpre, hμ r⁻¹ (inv_pos.mpr hr) E hE]
  have hp : (r⁻¹) ^ (4 - β) = r ^ (β - 4) := by
    rw [← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  rw [hp]

/-- Kinetic dilation preserves the positive-position part of the punctured carrier. -/
theorem bellmanDilation_preimage_positive r hr :
    bellmanDilation r hr ⁻¹' {q : BellmanPuncturedPlane | 0 < q.val.1} =
      {q : BellmanPuncturedPlane | 0 < q.val.1} := by
  ext q
  exact mul_pos_iff_of_pos_left (pow_pos hr 3)

section
variable {β : ℝ} {μ : Measure BellmanPuncturedPlane} (hμ : HasBellmanDensityDegree β μ)
include hμ

/-- Density degree also gives the exact pushforward factor on the positive-position
restriction. -/
theorem HasBellmanDensityDegree.map_positive_restrict
    r hr :
    Measure.map (bellmanDilation r hr) (μ.restrict {q | 0 < q.val.1}) =
      ENNReal.ofReal (r ^ (β - 4)) • μ.restrict {q | 0 < q.val.1} := by
  have hm : MeasurableSet {q : BellmanPuncturedPlane | 0 < q.val.1} :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).measurableSet
  rw [← bellmanDilation_preimage_positive r hr,
    ← Measure.restrict_map (measurable_bellmanDilation r hr) hm,
    hμ.map_dilation, Measure.restrict_smul, bellmanDilation_preimage_positive]

/-- The source coordinate pullback has the same degree, acting only on its radial coordinate. -/
theorem HasBellmanDensityDegree.map_angularPullback
    r hr :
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
    exact (show bellmanDilation r hr (bellmanAngularPoint w) = bellmanAngularPoint (⟨r * w.1.val, mul_pos hr w.1.property⟩, w.2) from by
        apply Subtype.ext
        change (r ^ 3 * w.1.val ^ 3, r * (w.1.val * w.2)) =
          ((r * w.1.val) ^ 3, r * w.1.val * w.2)
        ext <;> ring).symm
  rw [hc, ← Measure.map_map (measurable_bellmanDilation r hr) he.measurable,
    map_bellmanAngularPullback, hμ.map_positive_restrict]

end

/-! # Reweighting a homogeneous radial measure into a translation-invariant measure -/

/-- The exact weight which removes the radial density degree. -/
def bellmanRadialDegreeWeight (β : ℝ) (w : BellmanPositiveTime × ℝ) : ENNReal :=
  ENNReal.ofReal (w.1.val ^ (β - 4))

/-- The degree-removing radial weight is measurable. -/
theorem measurable_bellmanRadialDegreeWeight β :
    Measurable (bellmanRadialDegreeWeight β) := by
  unfold bellmanRadialDegreeWeight
  fun_prop

/-- The exact degree weight at the inverse radial scaling. -/
theorem bellmanRadialDegreeWeight_inverse_scale β r hr
    w :
    bellmanRadialDegreeWeight β
      (((bellmanRadialScale r hr).prodCongr (Homeomorph.refl ℝ)).symm w) =
      ENNReal.ofReal (r ^ (4 - β)) * bellmanRadialDegreeWeight β w := by
  change ENNReal.ofReal ((r⁻¹ * w.1.val) ^ (β - 4)) = _
  rw [Real.mul_rpow (inv_nonneg.mpr hr.le) w.1.property.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _),
    bellmanRadialDegreeWeight]
  have hp : (r⁻¹) ^ (β - 4) = r ^ (4 - β) := by
    rw [← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  rw [hp]

/-- The reciprocal degree factors multiply to one. -/
theorem bellmanRadial_degreeFactors_cancel (β r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal (r ^ (β - 4)) * ENNReal.ofReal (r ^ (4 - β)) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
  simp

/-- Reweighting the actual homogeneous coordinate measure makes radial scaling invariant. -/
theorem HasBellmanDensityDegree.map_reweighted_angularPullback {β}
    {μ} (hμ : HasBellmanDensityDegree β μ)
    r hr :
    Measure.map ((bellmanRadialScale r hr).prodCongr (Homeomorph.refl ℝ))
      ((bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β)) =
      (bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β) := by
  rw [bellman_map_withDensity _ _ _ (measurable_bellmanRadialDegreeWeight β),
    hμ.map_angularPullback, withDensity_smul_measure]
  have he : (fun w => bellmanRadialDegreeWeight β
      (((bellmanRadialScale r hr).prodCongr (Homeomorph.refl ℝ)).symm w)) =
      ENNReal.ofReal (r ^ (4 - β)) • bellmanRadialDegreeWeight β := by
    funext w
    exact bellmanRadialDegreeWeight_inverse_scale β r hr w
  rw [he, withDensity_smul _ (measurable_bellmanRadialDegreeWeight β), smul_smul,
    bellmanRadial_degreeFactors_cancel β r hr, one_smul]

/-- The literal reweighted homogeneous measure in log-radius/angular coordinates. -/
def bellmanLogAngularMeasure (β : ℝ) (μ : Measure BellmanPuncturedPlane) :
    Measure (ℝ × ℝ) :=
  Measure.map bellmanLogAngularHomeomorph
    ((bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β))

/-- Homogeneity gives first-coordinate translation invariance of the actual log-radius
measure. -/
theorem HasBellmanDensityDegree.logAngularMeasure_invariant {β}
    {μ} (hμ : HasBellmanDensityDegree β μ) a :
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
    hμ.map_reweighted_angularPullback]

/-! # A uniform integrable derivative majorant away from the Gaussian pole -/

/-- Time decomposition of the Gaussian derivative bound, for a squared-distance lower bound a. -/
def bellmanDerivativeMajorant (a : ℝ) (t : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator
    (fun _ => 360 * 8 ^ 6 * Real.sqrt 3 / (Real.pi * a ^ 6)) t +
  (Ioi (1 : ℝ)).indicator (fun s => Real.sqrt 3 / (2 * Real.pi) * s ^ (-2 : ℝ)) t

/-- The derivative majorant is integrable on the positive half-line. -/
theorem integrable_bellmanDerivativeMajorant a :
    Integrable (fun t => bellmanDerivativeMajorant a t.val)
      bellmanPositiveTimeVolume := by
  have hlarge : IntegrableOn (fun s => Real.sqrt 3 / (2 * Real.pi) *
      s ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hmap : Measure.map Subtype.val
      bellmanPositiveTimeVolume = volume.restrict (Ioi 0) := by
    convert! map_comap_subtype_coe measurableSet_Ioi
      (volume.restrict (Ioi (0 : ℝ))) using 1
    simp
  have h : Integrable (bellmanDerivativeMajorant a)
      (Measure.map Subtype.val bellmanPositiveTimeVolume) := by
    rw [hmap]
    exact (((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).add
      (hlarge.integrable_indicator measurableSet_Ioi)).restrict
  exact (MeasurableEmbedding.subtype_coe (s := Ioi 0)
    measurableSet_Ioi).integrable_map_iff.mp h

/-- The actual Gaussian time derivative has an integrable separated bound. -/
theorem bellmanGaussianTimeDerivative_le_majorant a (ha : 0 < a)
    q (hq : a ≤ q.1 ^ 2 + q.2 ^ 2) t :
    ‖bellmanGaussianTimeCoefficient t.val q * bellmanGaussianKernel t q‖ ≤
      bellmanGaussianTimeWeight q * bellmanDerivativeMajorant a t.val := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (bellmanGaussianKernel_pos t q)]
  by_cases ht : t.val ≤ 1
  · simp [bellmanDerivativeMajorant,
      indicator_of_mem
      (show t.val ∈ Ioc 0 1 from ⟨t.property, ht⟩),
      indicator_of_notMem (show t.val ∉ Ioi 1 from not_lt.mpr ht), add_zero]
    refine (mul_le_mul (bellmanGaussianTimeCoefficient_small t ht q)
      (bellmanGaussianKernel_le_smallTime_four t ht q a ha hq)
      (bellmanGaussianKernel_pos t q).le
      (div_nonneg (bellmanGaussianTimeWeight_nonneg q) (by positivity))).trans_eq ?_
    field_simp [ne_of_gt t.property]
  · have h1 := lt_of_not_ge ht
    simp only [bellmanDerivativeMajorant, indicator_of_notMem
      (show t.val ∉ Ioc 0 1 from fun h => ht h.2),
      indicator_of_mem (show t.val ∈ Ioi 1 from h1), zero_add]
    refine (mul_le_mul (bellmanGaussianTimeCoefficient_large t h1.le q)
      (bellmanGaussianKernel_le t q) (bellmanGaussianKernel_pos t q).le
      (bellmanGaussianTimeWeight_nonneg q)).trans_eq ?_
    rw [Real.rpow_neg t.property.le, Real.rpow_two]
    ring

open Filter
open scoped Topology

/-! # Vanishing endpoints and the integrated Gaussian time equation away from the pole -/

/-- The scalar time chart vanishes at the initial endpoint away from the pole. -/
theorem bellmanGaussianTimeChart_tendsto_zero (q : BellmanPuncturedPlane) :
    Tendsto (fun s => bellmanGaussianTimeChart s q.val) (𝓝[>] 0) (𝓝 0) := by
  let a := q.val.1 ^ 2 + q.val.2 ^ 2
  let C := 360 * 8 ^ 6 * Real.sqrt 3 / (Real.pi * a ^ 6)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa using (tendsto_const_nhds.mul ((tendsto_id.mono_left inf_le_left).pow 4) :
      Tendsto (C * · ^ 4) (𝓝[>] 0) (𝓝 (C * 0 ^ 4)))) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (bellmanGaussianKernel_pos ⟨s, hs⟩ q.val).le
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs h1
    exact bellmanGaussianKernel_le_smallTime_four ⟨s, hs⟩ h1.le q.val a (bellmanPunctured_sq_pos q) le_rfl

section
variable (q : BellmanPuncturedPlane)

/-- The integrated time derivative of the Gaussian is zero away from its pole. -/
theorem integral_bellmanGaussianTimeDerivative_eq_zero :
    (∫ t : BellmanPositiveTime,
      bellmanGaussianTimeCoefficient t.val q.val * bellmanGaussianKernel t q.val
        ∂bellmanPositiveTimeVolume) = 0 := by
  let f' := fun s =>
    bellmanGaussianTimeCoefficient s q.val * bellmanGaussianTimeChart s q.val
  have he : MeasurableEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hi : IntegrableOn f' (Ioi 0) := by
    rw [IntegrableOn, ← map_bellmanPositiveTimeVolume_coe, he.integrable_map_iff]
    have hm : Measurable (fun t =>
        bellmanGaussianTimeCoefficient t.val q.val * bellmanGaussianKernel t q.val) := by
      unfold bellmanGaussianTimeCoefficient bellmanGaussianKernel bellmanGaussianExponent
      fun_prop
    refine ((integrable_bellmanDerivativeMajorant (q.val.1 ^ 2 + q.val.2 ^ 2)).const_mul
      (bellmanGaussianTimeWeight q.val)).mono' hm.aestronglyMeasurable ?_
    exact ae_of_all _ (bellmanGaussianTimeDerivative_le_majorant _
      (bellmanPunctured_sq_pos q) q.val le_rfl)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (by
      apply continuousWithinAt_Ioi_iff_Ici.mp
      simpa [ContinuousWithinAt, bellmanGaussianTimeChart] using
        bellmanGaussianTimeChart_tendsto_zero q)
    (fun s hs => hasDerivAt_bellmanGaussianTimeChart ⟨s, hs⟩ q.val) hi
    (by
      have hlim : Tendsto (Real.sqrt 3 / (2 * Real.pi) * · ^ (-2 : ℝ))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
      · filter_upwards [Ioi_mem_atTop 0] with s hs
        exact (bellmanGaussianKernel_pos ⟨s, hs⟩ q.val).le
      · filter_upwards [Ioi_mem_atTop 0] with s hs
        have hspos := hs
        calc
          bellmanGaussianTimeChart s q.val = bellmanGaussianKernel ⟨s, hspos⟩ q.val := rfl
          _ ≤ Real.sqrt 3 / (2 * Real.pi * s ^ 2) := bellmanGaussianKernel_le _ _
          _ = _ := by
            rw [Real.rpow_neg hspos.le, Real.rpow_two]
            ring)
  rw [← map_bellmanPositiveTimeVolume_coe, he.integral_map] at h
  simpa [f', bellmanGaussianTimeChart, bellmanGaussianKernel,
    bellmanGaussianExponent] using h

end

/-! # Absolute integrability and Fubini for compact tests away from the pole -/

/-- Punctured Lebesgue measure is sigma-finite on its locally compact carrier. -/
instance bellmanPuncturedVolume_sigmaFinite : SigmaFinite bellmanPuncturedVolume := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  infer_instance

section
variable {f : ℝ × ℝ → ℝ}

/-- A compact test supported away from the origin remains compact on the punctured plane. -/
theorem bellman_test_compact_subtype (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ {q | q ≠ (0, 0)}) :
    HasCompactSupport (fun q : BellmanPuncturedPlane => f q.val) := by
  have hK : IsCompact ((Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) ⁻¹' tsupport f) := by
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' hc
    intro q hq
    exact ⟨⟨q, hs hq⟩, rfl⟩
  exact hK.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_comp_subset_preimage f continuous_subtype_val)

section
variable (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ {q | q ≠ (0, 0)})
include hf hc hs

/-- Compactly supported continuous tests are integrable for the actual fundamental measure. -/
theorem bellman_integrable_fundamental_test :
    Integrable (fun q => f q.val) bellmanFundamentalMeasure :=
  (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (bellman_test_compact_subtype hc hs)

/-- Absolute spacetime integrability of the Gaussian against a compact punctured test. -/
theorem bellman_integrable_gaussian_test :
    Integrable (fun w =>
      bellmanGaussianKernel w.1 w.2.val * f w.2.val)
      (bellmanPositiveTimeVolume.prod bellmanPuncturedVolume) := by
  have hcp := bellman_test_compact_subtype hc hs
  obtain ⟨a, ha, hb⟩ := bellmanPunctured_compact_lower_bound _ hcp
  have hm : Measurable (fun w : BellmanPositiveTime × BellmanPuncturedPlane =>
      bellmanGaussianKernel w.1 w.2.val * f w.2.val) := by
    apply Continuous.measurable
    exact (continuous_bellmanGaussianKernel.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).mul
      (hf.comp (continuous_subtype_val.comp continuous_snd))
  refine ((integrable_bellmanTimeMajorant a).mul_prod
    ((hf.comp continuous_subtype_val).integrable_of_hasCompactSupport hcp).abs).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (bellmanGaussianKernel_pos w.1 w.2.val)]
  by_cases hq : w.2 ∈ tsupport (f ·.val)
  · exact mul_le_mul_of_nonneg_right
      (bellmanGaussianKernel_le_timeMajorant a ha w.2.val (hb _ hq) w.1) (abs_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hq]

/-- Absolute spacetime integrability of the Gaussian time derivative against a compact test. -/
theorem bellman_integrable_gaussian_timeDerivative_test :
    Integrable (fun w =>
      (bellmanGaussianTimeCoefficient w.1.val w.2.val *
        bellmanGaussianKernel w.1 w.2.val) * f w.2.val)
      (bellmanPositiveTimeVolume.prod bellmanPuncturedVolume) := by
  have hcp := bellman_test_compact_subtype hc hs
  obtain ⟨a, ha, hb⟩ := bellmanPunctured_compact_lower_bound _ hcp
  have hweight : Continuous bellmanGaussianTimeWeight := by
    unfold bellmanGaussianTimeWeight
    fun_prop
  have hm : Measurable (fun w : BellmanPositiveTime × BellmanPuncturedPlane =>
      (bellmanGaussianTimeCoefficient w.1.val w.2.val *
        bellmanGaussianKernel w.1 w.2.val) * f w.2.val) := by
    apply Measurable.mul (Measurable.mul ?_ ((continuous_bellmanGaussianKernel.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).measurable))
      (hf.measurable.comp (measurable_subtype_coe.comp measurable_snd))
    unfold bellmanGaussianTimeCoefficient
    fun_prop
  refine ((integrable_bellmanDerivativeMajorant a).mul_prod
    ((hweight.comp continuous_subtype_val).mul (hf.comp continuous_subtype_val).abs
      |>.integrable_of_hasCompactSupport hcp.abs.mul_left)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  by_cases hq : w.2 ∈ tsupport (f ·.val)
  · simpa [mul_assoc, mul_comm, mul_left_comm] using (mul_le_mul_of_nonneg_right
      (bellmanGaussianTimeDerivative_le_majorant a ha w.2.val (hb _ hq) w.1)
      (abs_nonneg (f w.2.val)))
  · simp [image_eq_zero_of_notMem_tsupport hq]

end

end

/-- The literal density's real value is the Bochner integral of the positive kernel. -/
theorem bellmanFundamentalDensity_toReal q :
    (bellmanFundamentalDensity q).toReal =
      ∫ t, bellmanGaussianKernel t q.val ∂bellmanPositiveTimeVolume :=
        (integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun t => (bellmanGaussianKernel_pos t q.val).le)
          (integrable_bellmanGaussianKernel_time q).aestronglyMeasurable).symm

section
variable {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
  (hs : tsupport f ⊆ {q | q ≠ (0, 0)})
include hf hc hs

/-- Fundamental-measure integration is the time integral of the literal Gaussian pairing. -/
theorem bellmanFundamentalMeasure_integral_test :
    (∫ q : BellmanPuncturedPlane, f q.val ∂bellmanFundamentalMeasure) =
      ∫ t : BellmanPositiveTime, (∫ q : ℝ × ℝ, bellmanGaussianKernel t q * f q)
        ∂bellmanPositiveTimeVolume := by
  have he : MeasurableEmbedding (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_compl_singleton.measurableSet
  rw [bellmanFundamentalMeasure, integral_withDensity_eq_integral_toReal_smul
    measurable_bellmanFundamentalDensity
    (ae_of_all _ fun q => (bellmanFundamentalDensity_ne_top q).lt_top)]
  simp [smul_eq_mul, bellmanFundamentalDensity_toReal, ← integral_mul_const]
  rw [integral_integral_swap
    (f := fun q : BellmanPuncturedPlane => fun t =>
      bellmanGaussianKernel t q.val * f q.val)
    (bellman_integrable_gaussian_test hf hc hs).swap]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  rw [← map_bellmanPuncturedVolume_coe, he.integral_map]

end

/-! # Locally finite slices of a measure invariant under radial translation -/

/-- The first-coordinate marginal with the second coordinate restricted to B. -/
def bellmanFirstSlice (ρ : Measure (ℝ × ℝ)) (B : Set ℝ) : Measure ℝ :=
  Measure.map Prod.fst (ρ.restrict (univ ×ˢ B))

/-- The angular section obtained by restricting log radius to the unit interval. -/
def bellmanUnitSection (ρ : Measure (ℝ × ℝ)) : Measure ℝ :=
  Measure.map Prod.snd (ρ.restrict (Ioc (0 : ℝ) 1 ×ˢ univ))

/-- The first slice evaluates a rectangle of the original measure. -/
theorem bellmanFirstSlice_apply ρ {A B}
    (hA : MeasurableSet A) :
    bellmanFirstSlice ρ B A = ρ (A ×ˢ B) := by
  rw [bellmanFirstSlice, Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA)]
  congr 1
  ext q
  simp

/-- The unit section evaluates the unit-radius rectangle of the original measure. -/
theorem bellmanUnitSection_apply ρ {B}
    (hB : MeasurableSet B) :
    bellmanUnitSection ρ B = ρ (Ioc 0 1 ×ˢ B) := by
  rw [bellmanUnitSection, Measure.map_apply measurable_snd hB,
    Measure.restrict_apply (measurable_snd hB)]
  congr 1
  ext q
  simp
  tauto

/-- A compact angular slice has finite mass on compact radial sets. -/
theorem bellmanFirstSlice_finiteOnCompacts ρ
    [IsFiniteMeasureOnCompacts ρ] {B} (hB : IsCompact B) :
    IsFiniteMeasureOnCompacts (bellmanFirstSlice ρ B) where
  lt_top_of_isCompact A hA := by
    rw [bellmanFirstSlice_apply ρ hA.measurableSet]
    exact (hA.prod hB).measure_lt_top

/-- The unit-radius angular section is locally finite. -/
theorem bellmanUnitSection_finiteOnCompacts ρ
    [IsFiniteMeasureOnCompacts ρ] : IsFiniteMeasureOnCompacts (bellmanUnitSection ρ) where
  lt_top_of_isCompact B hB := by
    rw [bellmanUnitSection_apply ρ hB.measurableSet]
    exact lt_of_le_of_lt (measure_mono (prod_mono Ioc_subset_Icc_self Subset.rfl))
      (isCompact_Icc.prod hB).measure_lt_top

/-! # Product factorization of a locally finite measure invariant in its first coordinate -/

/-- Closed bounded intervals form finite spanning sets for a locally finite real measure. -/
theorem bellman_finiteSpanning_closedIntervals (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] :
    Nonempty (μ.FiniteSpanningSetsIn {S | ∃ a b, a ≤ b ∧ Icc a b = S}) := by
  refine ⟨{
    set := fun n => Icc (-n) n
    set_mem := fun n => ⟨_, _, neg_le_self (Nat.cast_nonneg n), rfl⟩
    finite := fun _ => isCompact_Icc.measure_lt_top
    spanning := ?_ }⟩
  ext x
  simp
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact ⟨n, by linarith only [neg_abs_le x, hn], by linarith only [le_abs_self x, hn]⟩

/-! # Factorization of the actual homogeneous measure after degree reweighting -/

/-- The actual reweighted log-coordinate measure remains finite on compact sets. -/
theorem bellmanLogAngularMeasure_finiteOnCompacts β
    μ (hμ : IsFiniteMeasureOnCompacts μ) :
    IsFiniteMeasureOnCompacts (bellmanLogAngularMeasure β μ) := by
  let : IsFiniteMeasureOnCompacts (bellmanAngularPullback μ) :=
    by
      let : IsFiniteMeasureOnCompacts μ := hμ
      exact IsFiniteMeasureOnCompacts.comap' μ continuous_bellmanAngularPoint
        isOpenEmbedding_bellmanAngularPoint.measurableEmbedding
  let : IsFiniteMeasureOnCompacts
      ((bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β)) :=
    bellman_withDensity_finiteOnCompacts (bellmanAngularPullback μ) _ (by
      apply Continuous.rpow_const
      · fun_prop
      · intro w
        exact Or.inl w.1.property.ne')
  exact bellman_map_homeomorph_finiteOnCompacts bellmanLogAngularHomeomorph _

/-! # The actual angular measure obtained from the homogeneous Radon measure -/

/-- The normalized unit-log-radius section of the actual reweighted homogeneous measure. -/
def bellmanAngularMeasure (β : ℝ) (μ : Measure BellmanPuncturedPlane) : Measure ℝ :=
  bellmanRadialHaarFactor⁻¹ • bellmanUnitSection (bellmanLogAngularMeasure β μ)

section
variable (β : ℝ) (μ : Measure BellmanPuncturedPlane) (hμ : IsFiniteMeasureOnCompacts μ)
include hμ

/-- The actual angular measure is finite on compact angular sets. -/
theorem bellmanAngularMeasure_finiteOnCompacts :
    IsFiniteMeasureOnCompacts (bellmanAngularMeasure β μ) := by
  let : IsFiniteMeasureOnCompacts (bellmanLogAngularMeasure β μ) :=
    bellmanLogAngularMeasure_finiteOnCompacts β μ hμ
  let : IsFiniteMeasureOnCompacts (bellmanUnitSection (bellmanLogAngularMeasure β μ)) :=
    bellmanUnitSection_finiteOnCompacts _
  exact IsFiniteMeasureOnCompacts.smul _ ENNReal.coe_ne_top

/-- The actual angular measure is inner regular. -/
theorem bellmanAngularMeasure_innerRegular :
    Measure.InnerRegular (bellmanAngularMeasure β μ) := by
  let : IsFiniteMeasureOnCompacts (bellmanAngularMeasure β μ) :=
    bellmanAngularMeasure_finiteOnCompacts β μ hμ
  infer_instance

section
variable (hd : HasBellmanDensityDegree β μ)
include hd

/-- The weighted log-coordinate factorization uses the actual radial reference measure. -/
theorem bellmanLogAngularMeasure_factorization_radial :
    bellmanLogAngularMeasure β μ =
      bellmanLogRadialHaar.prod (bellmanAngularMeasure β μ) := by
  let : IsFiniteMeasureOnCompacts (bellmanLogAngularMeasure β μ) :=
    bellmanLogAngularMeasure_finiteOnCompacts β μ hμ
  let : IsFiniteMeasureOnCompacts (bellmanUnitSection (bellmanLogAngularMeasure β μ)) :=
    bellmanUnitSection_finiteOnCompacts _
  rw [bellmanLogRadialHaar_eq_smul_volume, bellmanAngularMeasure,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    mul_inv_cancel₀ bellmanRadialHaarFactor_ne_zero, one_smul]
  let : IsFiniteMeasureOnCompacts (bellmanLogAngularMeasure β μ) :=
    bellmanLogAngularMeasure_finiteOnCompacts β μ hμ
  let ρ := bellmanLogAngularMeasure β μ
  let F := bellmanUnitSection ρ
  let : IsFiniteMeasureOnCompacts F := bellmanUnitSection_finiteOnCompacts ρ
  let C := {S | ∃ a b : ℝ, a ≤ b ∧ Icc a b = S}
  have hgen :=
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Icc ℝ)).symm
  have hpi : IsPiSystem C := isPiSystem_Icc id id
  obtain ⟨hvol⟩ := bellman_finiteSpanning_closedIntervals volume
  obtain ⟨hF⟩ := bellman_finiteSpanning_closedIntervals F
  apply Eq.symm
  apply Measure.prod_eq_generateFrom hgen hgen hpi hpi hvol hF
  rintro A ⟨a, b, hab, rfl⟩ B ⟨c, d, hcd, rfl⟩
  let B := Icc c d
  let ν := bellmanFirstSlice ρ B
  let : IsFiniteMeasureOnCompacts ν := bellmanFirstSlice_finiteOnCompacts ρ isCompact_Icc
  let : IsAddLeftInvariant ν := by
      constructor
      intro a
      let τ : ℝ × ℝ → ℝ × ℝ := fun q => (a + q.1, q.2)
      have ht : Measurable τ := by fun_prop
      have hpre : τ ⁻¹' (univ ×ˢ B) = univ ×ˢ B := rfl
      have hm : Measure.map τ (ρ.restrict (univ ×ˢ B)) = ρ.restrict (univ ×ˢ B) := by
        calc
          _ = (Measure.map τ ρ).restrict (univ ×ˢ B) := by
            rw [Measure.restrict_map ht (MeasurableSet.univ.prod isCompact_Icc.measurableSet), hpre]
          _ = _ := by rw [hd.logAngularMeasure_invariant]
      change Measure.map (a + ·)
        (Measure.map Prod.fst (ρ.restrict (univ ×ˢ B))) = _
      rw [Measure.map_map (by fun_prop) measurable_fst]
      calc
        _ = Measure.map Prod.fst (Measure.map τ (ρ.restrict (univ ×ˢ B))) := by
          rw [Measure.map_map measurable_fst ht]
          rfl
        _ = _ := by rw [hm]; rfl
  have he :=
    isAddLeftInvariant_eq_smul ν volume
  have hc : addHaarScalarFactor ν volume = bellmanUnitSection ρ B := by
    have h := congrArg (· (Ioc 0 1)) he
    rw [Measure.smul_apply, Real.volume_Ioc] at h
    norm_num at h
    rw [bellmanUnitSection_apply ρ isCompact_Icc.measurableSet]
    exact (bellmanFirstSlice_apply ρ measurableSet_Ioc).symm.trans h
      |>.symm
  rw [← bellmanFirstSlice_apply ρ measurableSet_Icc]
  change ν (Icc a b) = _
  rw [he, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hc, mul_comm]

end

end

/-! # Undoing the degree weight gives the literal source radial representation -/

/-- Undoing the degree weight on ds/s gives exactly s^(3-β) ds. -/
theorem bellmanRadialHaar_reweight β :
    bellmanRadialHaar.withDensity
      (fun s => ENNReal.ofReal (s.val ^ (4 - β))) =
      bellmanRadialWeight β := by
  have h1 : Measurable (fun s : BellmanPositiveTime => ENNReal.ofReal s.val⁻¹) := by
    fun_prop
  have h2 : Measurable (fun s : BellmanPositiveTime =>
      ENNReal.ofReal (s.val ^ (4 - β))) := by fun_prop
  rw [bellmanRadialHaar, ← withDensity_mul _ h1 h2]
  congr 1
  funext s
  change ENNReal.ofReal s.val⁻¹ * ENNReal.ofReal (s.val ^ (4 - β)) = _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr s.property.le),
    ← Real.rpow_neg_one, ← Real.rpow_add s.property]
  congr 1
  congr 1
  ring

/-- The inverse degree-removing weight is the reciprocal real-power weight. -/
theorem bellmanRadialDegreeWeight_inv β w :
    (bellmanRadialDegreeWeight β w)⁻¹ = ENNReal.ofReal (w.1.val ^ (4 - β)) := by
  rw [bellmanRadialDegreeWeight,
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos w.1.property _),
    ← Real.rpow_neg w.1.property.le]
  congr 1
  congr 1
  ring

/-- Mapping the proved product representation yields the exact positive-position restriction. -/
theorem bellmanAngularMeasure_representation β
    μ (hμ : IsFiniteMeasureOnCompacts μ)
    (hd : HasBellmanDensityDegree β μ) :
    μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β (bellmanAngularMeasure β μ) := by
  have bellmanAngularPullback_factorization :
    bellmanAngularPullback μ =
    (bellmanRadialWeight β).prod (bellmanAngularMeasure β μ) := by
    let : IsFiniteMeasureOnCompacts (bellmanAngularMeasure β μ) :=
      bellmanAngularMeasure_finiteOnCompacts β μ hμ
    have he := congrArg (fun ρ : Measure (BellmanPositiveTime × ℝ) =>
      ρ.withDensity (fun w => (bellmanRadialDegreeWeight β w)⁻¹))
        (by
          let : IsFiniteMeasureOnCompacts (bellmanAngularMeasure β μ) :=
            bellmanAngularMeasure_finiteOnCompacts β μ hμ
          apply bellmanLogAngularHomeomorph.measurableEmbedding.map_injective
          change _ =
            Measure.map (Prod.map bellmanLogRadiusHomeomorph id)
              (bellmanRadialHaar.prod (bellmanAngularMeasure β μ))
          rw [← Measure.map_prod_map _ _ bellmanLogRadiusHomeomorph.measurable measurable_id,
            Measure.map_id]
          exact bellmanLogAngularMeasure_factorization_radial β μ hμ hd)
    rw [withDensity_inv_same (measurable_bellmanRadialDegreeWeight β)
      (ae_of_all _ fun w => (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos w.1.property _)).ne')
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)] at he
    rw [funext (bellmanRadialDegreeWeight_inv β)] at he
    have hm : Measurable (fun s : BellmanPositiveTime =>
        ENNReal.ofReal (s.val ^ (4 - β))) := by fun_prop
    rw [← prod_withDensity_left (μ := bellmanRadialHaar)
      (ν := bellmanAngularMeasure β μ) hm, bellmanRadialHaar_reweight] at he
    exact he
  rw [← map_bellmanAngularPullback, bellmanAngularPullback_factorization]
  rfl

/-! # Comparison of the actual angular measures -/

/-- Pulling back through the angular embedding preserves measure comparison. -/
theorem bellmanAngularPullback_mono {μ η} (h : μ ≤ η) :
    bellmanAngularPullback μ ≤ bellmanAngularPullback η := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [bellmanAngularPullback, bellmanAngularPullback,
    isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.comap_apply,
    isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.comap_apply]
  exact h _

/-- The canonical angular section preserves comparison of the original measures. -/
theorem bellmanAngularMeasure_mono β
    {μ η} (h : μ ≤ η) :
    bellmanAngularMeasure β μ ≤ bellmanAngularMeasure β η := by
  have hs := Measure.map_mono
    (Measure.restrict_mono (s := Ioc (0 : ℝ) 1 ×ˢ univ) Subset.rfl
      (Measure.map_mono (show (bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β) ≤ (bellmanAngularPullback η).withDensity (bellmanRadialDegreeWeight β) from by
          apply Measure.le_iff.mpr
          intro E hE
          rw [withDensity_apply _ hE, withDensity_apply _ hE]
          exact lintegral_mono' (Measure.restrict_mono Subset.rfl (bellmanAngularPullback_mono h)) le_rfl) bellmanLogAngularHomeomorph.measurable)) measurable_snd
  exact smul_le_smul_left _ hs

/-- Angular extraction commutes with multiplying the original measure by a scalar. -/
theorem bellmanAngularMeasure_smul β (c : ENNReal)
    μ :
    bellmanAngularMeasure β (c • μ) = c • bellmanAngularMeasure β μ := by
  unfold bellmanAngularMeasure bellmanUnitSection bellmanLogAngularMeasure
    bellmanAngularPullback
  rw [Measure.comap_smul, withDensity_smul_measure, Measure.map_smul,
    Measure.restrict_smul, Measure.map_smul, smul_comm]
  all_goals fun_prop

/-! # Angular disintegration of actual homogeneous stationary Radon pairs -/

end HypoellipticAleksandrov.KineticAleksandrov
