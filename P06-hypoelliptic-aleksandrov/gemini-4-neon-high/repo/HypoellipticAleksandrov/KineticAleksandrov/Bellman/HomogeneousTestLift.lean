module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AxisAnnihilationJets
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open MeasureTheory Set Filter Topology

variable (t : BellmanPositiveTime)

/-- A uniform quadratic lower bound for the Gaussian precision at small positive time. -/
theorem bellmanGaussianExponent_le_smallTime (ht : t.val ≤ 1)
    (q : ℝ × ℝ) :
    bellmanGaussianExponent t q ≤ -(q.1 ^ 2 + q.2 ^ 2) / (8 * t.val) := by
  have ht2 : t.val ^ 2 ≤ 1 := by nlinarith only [t.property, ht]
  have hcoeff : 0 ≤ 24 - 7 * t.val ^ 2 := by linarith only [ht2]
  have hQ : 0 ≤ (24 - t.val ^ 2) * q.1 ^ 2 - 24 * t.val * q.1 * q.2 +
      7 * t.val ^ 2 * q.2 ^ 2 := by
    nlinarith only [sq_nonneg (12 * q.1 - 7 * t.val * q.2),
      mul_nonneg hcoeff (sq_nonneg q.1)]
  have hidentity : bellmanGaussianExponent t q +
      (q.1 ^ 2 + q.2 ^ 2) / (8 * t.val) =
      -((24 - t.val ^ 2) * q.1 ^ 2 - 24 * t.val * q.1 * q.2 +
        7 * t.val ^ 2 * q.2 ^ 2) / (8 * t.val ^ 3) := by
    dsimp [bellmanGaussianExponent]
    field_simp
    ring
  have hneg : -((24 - t.val ^ 2) * q.1 ^ 2 - 24 * t.val * q.1 * q.2 +
      7 * t.val ^ 2 * q.2 ^ 2) / (8 * t.val ^ 3) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hQ)
      (mul_nonneg (by norm_num) (pow_nonneg t.property.le 3))
  rw [← hidentity] at hneg
  rw [neg_div]
  linarith only [hneg]

/-- Exponential decay dominates the quadratic inverse-power singularity. -/
theorem bellman_exp_neg_le_inv_sq (y : ℝ) (hy : 0 < y) :
    Real.exp (-y) ≤ 2 / y ^ 2 := by
  have h := Real.pow_div_factorial_le_exp y hy.le 2
  have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (-y)).le
  have hexp : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hexp] at hm
  norm_num at hm
  apply (le_div_iff₀ (pow_pos hy 2)).mpr
  nlinarith only [hm]

/-- At small time the kernel is uniformly bounded on each plane set away from the origin. -/
theorem bellmanGaussianKernel_le_smallTime (ht : t.val ≤ 1)
    (q : ℝ × ℝ) (a : ℝ) (ha : 0 < a) (hq : a ≤ q.1 ^ 2 + q.2 ^ 2) :
    bellmanGaussianKernel t q ≤ 64 * Real.sqrt 3 / (Real.pi * a ^ 2) := by
  have hE : bellmanGaussianExponent t q ≤ -a / (8 * t.val) := by
    refine (bellmanGaussianExponent_le_smallTime t ht q).trans ?_
    exact div_le_div_of_nonneg_right (neg_le_neg hq)
      (mul_nonneg (by norm_num) t.property.le)
  have he : Real.exp (bellmanGaussianExponent t q) ≤
      2 / (a / (8 * t.val)) ^ 2 := by
    refine (Real.exp_le_exp.mpr hE).trans ?_
    rw [neg_div] at *
    exact bellman_exp_neg_le_inv_sq _
      (div_pos ha (mul_pos (by norm_num) t.property))
  have hc : 0 ≤ Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) :=
    div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hm := mul_le_mul_of_nonneg_left he hc
  unfold bellmanGaussianKernel
  refine hm.trans_eq ?_
  field_simp [ne_of_gt t.property]
  norm_num

/-- Away from the pole, the time integral defining the fundamental density is finite. -/
theorem integrable_bellmanGaussianKernel_time (q : BellmanPuncturedPlane) :
    Integrable (fun t => bellmanGaussianKernel t q.val) bellmanPositiveTimeVolume := by
  let f : ℝ → ℝ := fun s => Real.sqrt 3 / (2 * Real.pi * s ^ 2) *
    Real.exp (-3 * q.val.1 ^ 2 / s ^ 3 + 3 * q.val.1 * q.val.2 / s ^ 2 - q.val.2 ^ 2 / s)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have ha : 0 < q.val.1 ^ 2 + q.val.2 ^ 2 := by
    have hnonneg := add_nonneg (sq_nonneg q.val.1) (sq_nonneg q.val.2)
    refine lt_of_le_of_ne hnonneg ?_
    intro h
    apply q.property
    have hx : q.val.1 = 0 := by nlinarith only [h, sq_nonneg q.val.2]
    have hv : q.val.2 = 0 := by nlinarith only [h, sq_nonneg q.val.1]
    exact Prod.ext hx hv
  let C := Real.sqrt 3 / (2 * Real.pi)
  let M : ℝ := 64 * Real.sqrt 3 / (Real.pi * (q.val.1 ^ 2 + q.val.2 ^ 2) ^ 2)
  have hsmall : IntegrableOn f (Ioc 0 1) := by
    refine (integrableOn_const (measure_Ioc_lt_top :
      (volume : Measure ℝ) (Ioc (0 : ℝ) 1) < ⊤).ne (C := M)).mono'
      hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hpos := bellmanGaussianKernel_pos ⟨s, hs.1⟩ q.val
    change ‖bellmanGaussianKernel ⟨s, hs.1⟩ q.val‖ ≤ M
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    exact bellmanGaussianKernel_le_smallTime ⟨s, hs.1⟩ hs.2 q.val
      (q.val.1 ^ 2 + q.val.2 ^ 2) ha le_rfl
  have hlarge : IntegrableOn f (Ioi 1) := by
    have hi := (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1)
      (by norm_num) (by norm_num)).const_mul C
    refine hi.mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hspos : 0 < s := lt_trans (by norm_num) hs
    have hpos := bellmanGaussianKernel_pos ⟨s, hspos⟩ q.val
    change ‖bellmanGaussianKernel ⟨s, hspos⟩ q.val‖ ≤ C * s ^ (-2 : ℝ)
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    have h := bellmanGaussianKernel_le ⟨s, hspos⟩ q.val
    convert h using 1
    dsimp [C]
    rw [Real.rpow_neg hspos.le, Real.rpow_two]
    ring
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext s
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact lt_trans (by norm_num) h
    · intro h
      by_cases h1 : s ≤ 1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
  have hall : IntegrableOn f (Ioi 0) := by
    rw [← hunion]
    exact hsmall.union hlarge
  have hmap : Measure.map (Subtype.val : BellmanPositiveTime → ℝ)
      bellmanPositiveTimeVolume = volume.restrict (Ioi (0 : ℝ)) := by
    unfold bellmanPositiveTimeVolume
    convert! map_comap_subtype_coe (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (volume.restrict (Ioi (0 : ℝ))) using 1
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_self]
  have hfi : Integrable f (Measure.map (Subtype.val : BellmanPositiveTime → ℝ)
      bellmanPositiveTimeVolume) := by
    rw [hmap]
    exact hall
  change Integrable (f ∘ (Subtype.val : BellmanPositiveTime → ℝ))
    bellmanPositiveTimeVolume
  exact (MeasurableEmbedding.subtype_coe (s := Ioi (0 : ℝ))
    measurableSet_Ioi).integrable_map_iff.mp hfi

/-- The literal fundamental density is finite at every punctured-plane point. -/
theorem bellmanFundamentalDensity_ne_top (q : BellmanPuncturedPlane) :
    bellmanFundamentalDensity q ≠ ⊤ := by
  have h := integrable_bellmanGaussianKernel_time q
  exact (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable
    (ae_of_all _ (fun t => (bellmanGaussianKernel_pos t q.val).le))).mpr h

section
variable (a : ℝ)

/-- Time decomposition of the Gaussian bound, for a squared-distance lower bound a. -/
def bellmanTimeMajorant (t : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator
    (fun _ => 64 * Real.sqrt 3 / (Real.pi * a ^ 2)) t +
  (Ioi (1 : ℝ)).indicator (fun s => Real.sqrt 3 / (2 * Real.pi) * s ^ (-2 : ℝ)) t

/-- The time majorant is integrable on the positive half-line. -/
theorem integrable_bellmanTimeMajorant :
    Integrable (fun t : BellmanPositiveTime => bellmanTimeMajorant a t.val)
      bellmanPositiveTimeVolume := by
  have hsmall : IntegrableOn (fun _ : ℝ => 64 * Real.sqrt 3 / (Real.pi * a ^ 2))
      (Ioc (0 : ℝ) 1) := integrableOn_const measure_Ioc_lt_top.ne
  have hlarge : IntegrableOn (fun s : ℝ => Real.sqrt 3 / (2 * Real.pi) *
      s ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hi :=
    (hsmall.integrable_indicator measurableSet_Ioc).add
      (hlarge.integrable_indicator measurableSet_Ioi)
  have hmap : Measure.map (Subtype.val : BellmanPositiveTime → ℝ)
      bellmanPositiveTimeVolume = volume.restrict (Ioi (0 : ℝ)) := by
    unfold bellmanPositiveTimeVolume
    convert! map_comap_subtype_coe (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (volume.restrict (Ioi (0 : ℝ))) using 1
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_self]
  have h : Integrable (bellmanTimeMajorant a)
      (Measure.map (Subtype.val : BellmanPositiveTime → ℝ) bellmanPositiveTimeVolume) := by
    rw [hmap]
    exact hi.restrict
  exact (MeasurableEmbedding.subtype_coe (s := Ioi (0 : ℝ))
    measurableSet_Ioi).integrable_map_iff.mp h

/-- The majorant is nonnegative at positive time. -/
theorem bellmanTimeMajorant_nonneg (t : BellmanPositiveTime) :
    0 ≤ bellmanTimeMajorant a t.val := by
  unfold bellmanTimeMajorant
  apply add_nonneg
  · exact indicator_nonneg (fun _ _ => by positivity) _
  · apply indicator_nonneg _ _
    intro s hs
    have hspos : 0 < s := lt_trans (by norm_num) hs
    positivity

/-- The same time majorant bounds every point with squared distance at least a. -/
theorem bellmanGaussianKernel_le_timeMajorant (ha : 0 < a)
    (q : ℝ × ℝ) (hq : a ≤ q.1 ^ 2 + q.2 ^ 2) (t : BellmanPositiveTime) :
    bellmanGaussianKernel t q ≤ bellmanTimeMajorant a t.val := by
  by_cases ht : t.val ≤ 1
  · simp only [bellmanTimeMajorant, indicator_of_mem (show t.val ∈ Ioc (0 : ℝ) 1
      from ⟨t.property, ht⟩), indicator_of_notMem (show t.val ∉ Ioi (1 : ℝ)
      from not_lt.mpr ht), add_zero]
    exact bellmanGaussianKernel_le_smallTime t ht q a ha hq
  · have h1 : 1 < t.val := lt_of_not_ge ht
    simp only [bellmanTimeMajorant, indicator_of_notMem
      (show t.val ∉ Ioc (0 : ℝ) 1 from fun h => ht h.2),
      indicator_of_mem (show t.val ∈ Ioi (1 : ℝ) from h1), zero_add]
    convert bellmanGaussianKernel_le t q using 1
    rw [Real.rpow_neg t.property.le, Real.rpow_two]
    ring

/-- Uniform bound on the actual time-integrated density away from the origin. -/
theorem bellmanFundamentalDensity_le_majorant (ha : 0 < a)
    (q : BellmanPuncturedPlane) (hq : a ≤ q.val.1 ^ 2 + q.val.2 ^ 2) :
    bellmanFundamentalDensity q ≤
      ∫⁻ t : BellmanPositiveTime, ENNReal.ofReal (bellmanTimeMajorant a t.val)
        ∂bellmanPositiveTimeVolume := by
  exact lintegral_mono fun t => ENNReal.ofReal_le_ofReal
    (bellmanGaussianKernel_le_timeMajorant a ha q.val hq t)

/-- The integrated majorant is a finite uniform bound. -/
theorem bellmanTimeMajorant_lintegral_ne_top :
    (∫⁻ t : BellmanPositiveTime, ENNReal.ofReal (bellmanTimeMajorant a t.val)
      ∂bellmanPositiveTimeVolume) ≠ ⊤ := by
  have h := integrable_bellmanTimeMajorant a
  exact (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable
    (ae_of_all _ (bellmanTimeMajorant_nonneg a))).mpr h

end

section
variable (s : ℝ) (q : ℝ × ℝ)

/-- The scalar time chart of the literal positive-time Gaussian. -/
def bellmanGaussianTimeChart : ℝ :=
  Real.sqrt 3 / (2 * Real.pi * s ^ 2) *
    Real.exp (-3 * q.1 ^ 2 / s ^ 3 + 3 * q.1 * q.2 / s ^ 2 - q.2 ^ 2 / s)

/-- The coefficient of the Gaussian in its time derivative. -/
def bellmanGaussianTimeCoefficient : ℝ :=
  9 * q.1 ^ 2 / s ^ 4 - 6 * q.1 * q.2 / s ^ 3 + q.2 ^ 2 / s ^ 2 - 2 / s

end

/-- A continuous polynomial bound for the time-derivative coefficient. -/
def bellmanGaussianTimeWeight (q : ℝ × ℝ) : ℝ :=
  9 * q.1 ^ 2 + 6 * |q.1 * q.2| + q.2 ^ 2 + 2

/-- The time chart has the polynomial Gaussian derivative on positive time. -/
theorem hasDerivAt_bellmanGaussianTimeChart (q : ℝ × ℝ) :
    HasDerivAt (fun s => bellmanGaussianTimeChart s q)
      (bellmanGaussianTimeCoefficient t.val q * bellmanGaussianKernel t q) t.val := by
  convert hasDerivAt_bellmanGaussianKernel_time t q.1 q.2 using 1
  · rfl
  · rw [(hasDerivAt_bellmanGaussianKernel_position t q.1 q.2).deriv,
      (hasDerivAt_deriv_bellmanGaussianKernel_velocity t q.1 q.2).deriv]
    dsimp [bellmanGaussianTimeCoefficient]
    field_simp [ne_of_gt t.property]
    ring

/-- Sixth-order exponential decay dominates the inverse-power singularity. -/
theorem bellman_exp_neg_le_inv_six (y : ℝ) (hy : 0 < y) :
    Real.exp (-y) ≤ 720 / y ^ 6 := by
  have h := Real.pow_div_factorial_le_exp y hy.le 6
  have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (-y)).le
  have hexp : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hexp] at hm
  norm_num at hm
  apply (le_div_iff₀ (pow_pos hy 6)).mpr
  nlinarith only [hm]

/-- On sets away from the pole, the small-time Gaussian is bounded by a fourth power. -/
theorem bellmanGaussianKernel_le_smallTime_four
    (ht : t.val ≤ 1) (q : ℝ × ℝ) (a : ℝ) (ha : 0 < a)
    (hq : a ≤ q.1 ^ 2 + q.2 ^ 2) :
    bellmanGaussianKernel t q ≤
      (360 * 8 ^ 6 * Real.sqrt 3 / (Real.pi * a ^ 6)) * t.val ^ 4 := by
  have htp := t.property
  have hE : bellmanGaussianExponent t q ≤ -a / (8 * t.val) := by
    refine (bellmanGaussianExponent_le_smallTime t ht q).trans ?_
    exact div_le_div_of_nonneg_right (neg_le_neg hq) (by positivity)
  have he : Real.exp (bellmanGaussianExponent t q) ≤
      720 / (a / (8 * t.val)) ^ 6 := by
    refine (Real.exp_le_exp.mpr hE).trans ?_
    rw [neg_div]
    exact bellman_exp_neg_le_inv_six _ (by positivity)
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) by positivity)
  unfold bellmanGaussianKernel
  refine hm.trans_eq ?_
  field_simp [ne_of_gt t.property]
  ring

/-- The polynomial weight is nonnegative. -/
theorem bellmanGaussianTimeWeight_nonneg (q : ℝ × ℝ) :
    0 ≤ bellmanGaussianTimeWeight q := by
  unfold bellmanGaussianTimeWeight
  positivity

/-- A small-time coefficient bound after multiplication by the fourth time power. -/
theorem bellmanGaussianTimeCoefficient_small
    (ht : t.val ≤ 1) (q : ℝ × ℝ) :
    |bellmanGaussianTimeCoefficient t.val q| ≤
      bellmanGaussianTimeWeight q / t.val ^ 4 := by
  have ht2 : t.val ^ 2 ≤ 1 := by nlinarith only [t.property, ht]
  have ht3 : t.val ^ 3 ≤ 1 := by
    calc t.val ^ 3 = t.val ^ 2 * t.val := by ring
         _ ≤ 1 * 1 := mul_le_mul ht2 ht t.property.le (by norm_num)
         _ = 1 := one_mul _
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
            have h1 := abs_sub (9 * q.1 ^ 2) (6 * q.1 * q.2 * t.val)
            have h2 := abs_add_le (9 * q.1 ^ 2 - 6 * q.1 * q.2 * t.val)
              (q.2 ^ 2 * t.val ^ 2)
            have h3 := abs_sub
              (9 * q.1 ^ 2 - 6 * q.1 * q.2 * t.val + q.2 ^ 2 * t.val ^ 2)
              (2 * t.val ^ 3)
            linarith only [h1, h2, h3]
    _ ≤ bellmanGaussianTimeWeight q := by
      simp only [abs_mul, abs_of_nonneg (sq_nonneg q.1),
        abs_of_nonneg (sq_nonneg q.2), abs_of_pos t.property,
        abs_of_nonneg (pow_nonneg t.property.le 2),
        abs_of_nonneg (pow_nonneg t.property.le 3)]
      norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hx : |q.1| * |q.2| = |q.1 * q.2| := (abs_mul _ _).symm
      dsimp [bellmanGaussianTimeWeight]
      rw [mul_assoc 6, hx]
      nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 6 * |q.1 * q.2|),
        mul_le_mul_of_nonneg_left ht2 (sq_nonneg q.2), ht3]

/-- A large-time coefficient bound by the same polynomial weight. -/
theorem bellmanGaussianTimeCoefficient_large
    (ht : 1 ≤ t.val) (q : ℝ × ℝ) :
    |bellmanGaussianTimeCoefficient t.val q| ≤ bellmanGaussianTimeWeight q := by
  have hp (n : ℕ) : 1 ≤ t.val ^ n := one_le_pow₀ ht
  unfold bellmanGaussianTimeCoefficient
  calc
    |9 * q.1 ^ 2 / t.val ^ 4 - 6 * q.1 * q.2 / t.val ^ 3 +
        q.2 ^ 2 / t.val ^ 2 - 2 / t.val|
        ≤ |9 * q.1 ^ 2 / t.val ^ 4| + |6 * q.1 * q.2 / t.val ^ 3| +
          |q.2 ^ 2 / t.val ^ 2| + |2 / t.val| := by
            have h1 := abs_sub (9 * q.1 ^ 2 / t.val ^ 4)
              (6 * q.1 * q.2 / t.val ^ 3)
            have h2 := abs_add_le
              (9 * q.1 ^ 2 / t.val ^ 4 - 6 * q.1 * q.2 / t.val ^ 3)
              (q.2 ^ 2 / t.val ^ 2)
            have h3 := abs_sub
              (9 * q.1 ^ 2 / t.val ^ 4 - 6 * q.1 * q.2 / t.val ^ 3 +
                q.2 ^ 2 / t.val ^ 2) (2 / t.val)
            linarith only [h1, h2, h3]
    _ ≤ bellmanGaussianTimeWeight q := by
      simp only [abs_div, abs_mul, abs_of_nonneg (sq_nonneg q.1),
        abs_of_nonneg (sq_nonneg q.2), abs_of_pos t.property,
        abs_of_nonneg (pow_nonneg t.property.le 2),
        abs_of_nonneg (pow_nonneg t.property.le 3),
        abs_of_nonneg (pow_nonneg t.property.le 4)]
      norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp [bellmanGaussianTimeWeight]
      rw [mul_assoc 6, ← abs_mul]
      exact add_le_add (add_le_add (add_le_add
        (div_le_self (by positivity) (hp 4))
        (div_le_self (by positivity) (hp 3)))
        (div_le_self (sq_nonneg _) (hp 2))) (div_le_self (by norm_num) ht)

section
variable (a : ℝ)

/-- Time decomposition of the Gaussian derivative bound, for a squared-distance lower bound a. -/
def bellmanDerivativeMajorant (t : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator
    (fun _ => 360 * 8 ^ 6 * Real.sqrt 3 / (Real.pi * a ^ 6)) t +
  (Ioi (1 : ℝ)).indicator (fun s => Real.sqrt 3 / (2 * Real.pi) * s ^ (-2 : ℝ)) t

/-- The derivative majorant is integrable on the positive half-line. -/
theorem integrable_bellmanDerivativeMajorant :
    Integrable (fun t : BellmanPositiveTime => bellmanDerivativeMajorant a t.val)
      bellmanPositiveTimeVolume := by
  have hsmall : IntegrableOn (fun _ : ℝ => 360 * 8 ^ 6 * Real.sqrt 3 / (Real.pi * a ^ 6))
      (Ioc (0 : ℝ) 1) := integrableOn_const measure_Ioc_lt_top.ne
  have hlarge : IntegrableOn (fun s : ℝ => Real.sqrt 3 / (2 * Real.pi) *
      s ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hi :=
    (hsmall.integrable_indicator measurableSet_Ioc).add
      (hlarge.integrable_indicator measurableSet_Ioi)
  have hmap : Measure.map (Subtype.val : BellmanPositiveTime → ℝ)
      bellmanPositiveTimeVolume = volume.restrict (Ioi (0 : ℝ)) := by
    unfold bellmanPositiveTimeVolume
    convert! map_comap_subtype_coe (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (volume.restrict (Ioi (0 : ℝ))) using 1
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_self]
  have h : Integrable (bellmanDerivativeMajorant a)
      (Measure.map (Subtype.val : BellmanPositiveTime → ℝ) bellmanPositiveTimeVolume) := by
    rw [hmap]
    exact hi.restrict
  exact (MeasurableEmbedding.subtype_coe (s := Ioi (0 : ℝ))
    measurableSet_Ioi).integrable_map_iff.mp h

/-- The actual Gaussian time derivative has an integrable separated bound. -/
theorem bellmanGaussianTimeDerivative_le_majorant (ha : 0 < a)
    (q : ℝ × ℝ) (hq : a ≤ q.1 ^ 2 + q.2 ^ 2) (t : BellmanPositiveTime) :
    ‖bellmanGaussianTimeCoefficient t.val q * bellmanGaussianKernel t q‖ ≤
      bellmanGaussianTimeWeight q * bellmanDerivativeMajorant a t.val := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (bellmanGaussianKernel_pos t q)]
  by_cases ht : t.val ≤ 1
  · simp only [bellmanDerivativeMajorant, indicator_of_mem
      (show t.val ∈ Ioc (0 : ℝ) 1 from ⟨t.property, ht⟩),
      indicator_of_notMem (show t.val ∉ Ioi (1 : ℝ) from not_lt.mpr ht), add_zero]
    have h := mul_le_mul (bellmanGaussianTimeCoefficient_small t ht q)
      (bellmanGaussianKernel_le_smallTime_four t ht q a ha hq)
      (bellmanGaussianKernel_pos t q).le
      (div_nonneg (bellmanGaussianTimeWeight_nonneg q) (by positivity))
    refine h.trans_eq ?_
    field_simp [ne_of_gt t.property]
  · have h1 : 1 < t.val := lt_of_not_ge ht
    simp only [bellmanDerivativeMajorant, indicator_of_notMem
      (show t.val ∉ Ioc (0 : ℝ) 1 from fun h => ht h.2),
      indicator_of_mem (show t.val ∈ Ioi (1 : ℝ) from h1), zero_add]
    have h := mul_le_mul (bellmanGaussianTimeCoefficient_large t h1.le q)
      (bellmanGaussianKernel_le t q) (bellmanGaussianKernel_pos t q).le
      (bellmanGaussianTimeWeight_nonneg q)
    refine h.trans_eq ?_
    rw [Real.rpow_neg t.property.le, Real.rpow_two]
    ring

end

/-- The positive-time subtype volume pushes forward to restricted real volume. -/
theorem map_bellmanPositiveTimeVolume_coe :
    Measure.map (Subtype.val : BellmanPositiveTime → ℝ) bellmanPositiveTimeVolume =
      volume.restrict (Ioi (0 : ℝ)) := by
  unfold bellmanPositiveTimeVolume
  convert! map_comap_subtype_coe (s := {t : ℝ | 0 < t}) measurableSet_Ioi
    (volume.restrict (Ioi (0 : ℝ))) using 1
  change volume.restrict (Ioi (0 : ℝ)) =
    (volume.restrict (Ioi (0 : ℝ))).restrict (Ioi 0)
  rw [Measure.restrict_restrict measurableSet_Ioi, inter_self]

/-- Positive scaling preserves the positive half-line and rescales its volume. -/
theorem map_positiveVolume_mul (s : ℝ) (hs : 0 < s) :
    Measure.map (fun t : ℝ => s * t) (volume.restrict (Ioi (0 : ℝ))) =
      ENNReal.ofReal s⁻¹ • volume.restrict (Ioi (0 : ℝ)) := by
  have hp : (fun t : ℝ => s * t) ⁻¹' Ioi (0 : ℝ) = Ioi 0 := by
    ext t
    exact mul_pos_iff_of_pos_left hs
  calc
    _ = (Measure.map (fun t : ℝ => s * t) volume).restrict (Ioi 0) := by
      rw [Measure.restrict_map (by fun_prop) measurableSet_Ioi, hp]
    _ = _ := by
      rw [Real.map_volume_mul_left hs.ne', Measure.restrict_smul,
        abs_of_pos (inv_pos.mpr hs)]

section
variable (r : ℝ)

/-- The positive-time scaling map is measurable. -/
theorem measurable_bellmanScaledTime (hr : 0 < r) :
    Measurable (bellmanScaledTime r hr) := by
  apply Continuous.measurable
  unfold bellmanScaledTime
  fun_prop

/-- Time volume scales by the inverse square of the kinetic dilation factor. -/
theorem map_bellmanPositiveTimeVolume_scaled (hr : 0 < r) :
    Measure.map (bellmanScaledTime r hr) bellmanPositiveTimeVolume =
      ENNReal.ofReal ((r ^ 2)⁻¹) • bellmanPositiveTimeVolume := by
  have hcoe : MeasurableEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  apply hcoe.map_injective
  have hmap := Measure.map_map hcoe.measurable (measurable_bellmanScaledTime r hr)
    (μ := bellmanPositiveTimeVolume)
  rw [hmap]
  change Measure.map ((fun t : ℝ => r ^ 2 * t) ∘
      (Subtype.val : BellmanPositiveTime → ℝ)) bellmanPositiveTimeVolume = _
  rw [← Measure.map_map (by fun_prop) measurable_subtype_coe,
    map_bellmanPositiveTimeVolume_coe, map_positiveVolume_mul _ (pow_pos hr 2),
    Measure.map_smul _ hcoe.measurable.aemeasurable, map_bellmanPositiveTimeVolume_coe]

/-- Time change of variables combines degree four of the kernel with degree two of time. -/
theorem bellmanFundamentalDensity_scaled_identity (hr : 0 < r)
    (q : BellmanPuncturedPlane) :
    ENNReal.ofReal ((r ^ 2)⁻¹) * bellmanFundamentalDensity (bellmanDilation r hr q) =
      ENNReal.ofReal (r⁻¹ ^ 4) * bellmanFundamentalDensity q := by
  have hf : Measurable (fun t : BellmanPositiveTime => ENNReal.ofReal
      (bellmanGaussianKernel t (bellmanDilation r hr q).val)) :=
    ENNReal.measurable_ofReal.comp
      (continuous_bellmanGaussianKernel.comp
        (continuous_id.prodMk continuous_const)).measurable
  calc
    _ = ∫⁻ t, ENNReal.ofReal (bellmanGaussianKernel t (bellmanDilation r hr q).val)
        ∂(Measure.map (bellmanScaledTime r hr) bellmanPositiveTimeVolume) := by
      rw [map_bellmanPositiveTimeVolume_scaled, lintegral_smul_measure]
      rfl
    _ = ∫⁻ t, ENNReal.ofReal (bellmanGaussianKernel (bellmanScaledTime r hr t)
        (bellmanDilation r hr q).val) ∂bellmanPositiveTimeVolume :=
      lintegral_map hf (measurable_bellmanScaledTime r hr)
    _ = _ := by
      simp only [show (bellmanDilation r hr q).val = bellmanPlaneDilation r q.val from rfl,
        bellmanGaussianKernel_scaling,
        ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hr.le) 4)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The actual fundamental density has degree two under positive kinetic dilation. -/
theorem bellmanFundamentalDensity_dilation (hr : 0 < r)
    (q : BellmanPuncturedPlane) :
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
    _ = (ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((r ^ 2)⁻¹)) *
        bellmanFundamentalDensity (bellmanDilation r hr q) := by rw [hc, one_mul]
    _ = ENNReal.ofReal (r ^ 2) *
        (ENNReal.ofReal (r⁻¹ ^ 4) * bellmanFundamentalDensity q) := by
      rw [mul_assoc, bellmanFundamentalDensity_scaled_identity r hr q]
    _ = _ := by rw [← mul_assoc, hp]

/-- The anisotropic dilation is a genuine continuous linear map of the plane. -/
def bellmanDilationLinear : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (r ^ 3 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (r • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The position chain rule has the anisotropic cubic factor. -/
theorem bellmanDx_comp_dilation (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ)
    (hphi : DifferentiableAt ℝ phi (bellmanPlaneDilation r q)) :
    bellmanDx (fun z => phi (bellmanPlaneDilation r z)) q =
      r ^ 3 * bellmanDx phi (bellmanPlaneDilation r q) := by
  have hf := hphi.hasFDerivAt.comp q (bellmanDilationLinear r).hasFDerivAt
  change HasFDerivAt (fun z => phi (bellmanPlaneDilation r z)) _ q at hf
  rw [bellmanDx, hf.fderiv]
  simp only [ContinuousLinearMap.comp_apply, bellmanDilationLinear,
    ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero]
  have he : (r ^ 3, (0 : ℝ)) = r ^ 3 • ((1 : ℝ), (0 : ℝ)) := by simp
  rw [he, map_smul]
  rfl

/-- The velocity chain rule has the linear radial factor. -/
theorem bellmanDv_comp_dilation (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ)
    (hphi : DifferentiableAt ℝ phi (bellmanPlaneDilation r q)) :
    bellmanDv (fun z => phi (bellmanPlaneDilation r z)) q =
      r * bellmanDv phi (bellmanPlaneDilation r q) := by
  have hf := hphi.hasFDerivAt.comp q (bellmanDilationLinear r).hasFDerivAt
  change HasFDerivAt (fun z => phi (bellmanPlaneDilation r z)) _ q at hf
  rw [bellmanDv, hf.fderiv]
  simp only [ContinuousLinearMap.comp_apply, bellmanDilationLinear,
    ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero]
  have he : ((0 : ℝ), r) = r • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [he, map_smul]
  rfl

/-- The second velocity chain rule has the quadratic radial factor. -/
theorem bellmanDvv_comp_dilation (hr : 0 < r)
    (phi : (ℝ × ℝ) → ℝ) (hp : ContDiffOn ℝ 2 phi bellmanPuncturedSet)
    (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet) :
    bellmanDvv (fun z => phi (bellmanPlaneDilation r z)) q =
      r ^ 2 * bellmanDvv phi (bellmanPlaneDilation r q) := by
  have hmap (z : ℝ × ℝ) (hz : z ∈ bellmanPuncturedSet) :=
    bellmanPlaneDilation_ne_zero r hr z hz
  have hd (z : ℝ × ℝ) (hz : z ∈ bellmanPuncturedSet) :=
    ((hp _ (hmap z hz)).contDiffAt
      (bellmanPuncturedSet_isOpen.mem_nhds (hmap z hz))).differentiableAt (by norm_num)
  have hv : ContDiffOn ℝ 1 (bellmanDv phi) bellmanPuncturedSet :=
    (hp.fderiv_of_isOpen bellmanPuncturedSet_isOpen (m := 1) (by norm_num)).clm_apply
      contDiffOn_const
  have hvd :=
    ((hv _ (hmap q hq)).contDiffAt
      (bellmanPuncturedSet_isOpen.mem_nhds (hmap q hq))).differentiableAt (by norm_num)
  have he : bellmanDv (fun z => phi (bellmanPlaneDilation r z)) =ᶠ[𝓝 q]
      fun z => r * bellmanDv phi (bellmanPlaneDilation r z) := by
    filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
    exact bellmanDv_comp_dilation r phi z (hd z hz)
  have hf := (hvd.hasFDerivAt.comp q (bellmanDilationLinear r).hasFDerivAt).const_mul r
  change HasFDerivAt (fun z => r * bellmanDv phi (bellmanPlaneDilation r z)) _ q at hf
  rw [bellmanDvv, he.fderiv_eq, hf.fderiv]
  simp only [ContinuousLinearMap.comp_apply, bellmanDilationLinear,
    ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero]
  have he0 : ((0 : ℝ), r) = r • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [he0, map_smul]
  change r * (r * bellmanDvv phi (bellmanPlaneDilation r q)) = _
  ring

/-- Both terms in the Bellman operator acquire the same quadratic factor under dilation. -/
theorem bellmanOperator_comp_dilation (hr : 0 < r)
    (phi : (ℝ × ℝ) → ℝ) (hp : ContDiffOn ℝ 2 phi bellmanPuncturedSet)
    (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet) (b : ℝ) :
    bellmanOperator b (fun z => phi (bellmanPlaneDilation r z)) q =
      r ^ 2 * bellmanOperator b phi (bellmanPlaneDilation r q) := by
  have hmap := bellmanPlaneDilation_ne_zero r hr q hq
  have hd := ((hp _ hmap).contDiffAt
    (bellmanPuncturedSet_isOpen.mem_nhds hmap)).differentiableAt (by norm_num)
  rw [bellmanOperator, bellmanDx_comp_dilation r phi q hd,
    bellmanDvv_comp_dilation r hr phi hp q hq, bellmanOperator]
  simp only [bellmanPlaneDilation]
  ring

end

/-- The test lift is the actual positive-radius integral with degree minus one minus alpha. -/
def lift (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ r : BellmanPositiveTime, r.val ^ (-1 - alpha) *
    zeta (bellmanPlaneDilation r.val q) ∂bellmanPositiveTimeVolume

/-- Regularity extends across the zero neighborhood of any test supported away from zero. -/
theorem bellman_compact_test_contDiff_order (n : WithTop ℕ∞) (zeta : (ℝ × ℝ) → ℝ)
    (hz : ContDiffOn ℝ n zeta bellmanPuncturedSet)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet) : ContDiff ℝ n zeta := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ bellmanPuncturedSet
  · exact (hz q hq).contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)
  · have hn : q ∉ tsupport zeta := fun ht => hq (hs ht)
    have he : zeta =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport zeta).isOpen_compl.mem_nhds hn] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- A compact test supported away from zero is globally C², including its zero neighborhood. -/
theorem bellman_compact_test_contDiff (zeta : (ℝ × ℝ) → ℝ)
    (hz : ContDiffOn ℝ 2 zeta bellmanPuncturedSet)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet) : ContDiff ℝ 2 zeta :=
  bellman_compact_test_contDiff_order 2 zeta hz hs

end HypoellipticAleksandrov.KineticAleksandrov
