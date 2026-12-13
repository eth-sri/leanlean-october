module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.BarrierFunctionSpaceLinear
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Maps.Basic

/-! # Explicit positive-time Kolmogorov Gaussian

The covariance is ((2t³/3,t²),(t²,2t)). The sign of the mixed term corresponds to
forward transport with velocity v, hence the adjoint operator -v∂X+∂vv.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

/-- The Gaussian is defined only at strictly positive times. -/
abbrev BellmanPositiveTime := {t : ℝ // 0 < t}

/-- The exponent of the diffusivity-one joint position-velocity kernel. -/
def bellmanGaussianExponent (t : BellmanPositiveTime) (q : ℝ × ℝ) : ℝ :=
  -3 * q.1 ^ 2 / t.val ^ 3 + 3 * q.1 * q.2 / t.val ^ 2 - q.2 ^ 2 / t.val

/-- The covariance-normalized diffusivity-one Kolmogorov kernel. -/
def bellmanGaussianKernel (t : BellmanPositiveTime) (q : ℝ × ℝ) : ℝ :=
  Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) * Real.exp (bellmanGaussianExponent t q)

/-- Completion of the square identifies the Gaussian decay. -/
theorem bellmanGaussianExponent_eq t q :
    bellmanGaussianExponent t q =
      -3 / t.val ^ 3 * (q.1 - t.val * q.2 / 2) ^ 2 - q.2 ^ 2 / (4 * t.val) := by
  dsimp [bellmanGaussianExponent]
  field_simp [ne_of_gt t.property]
  ring

/-- The kernel is strictly positive. -/
theorem bellmanGaussianKernel_pos t q :
    0 < bellmanGaussianKernel t q := mul_pos (div_pos (Real.sqrt_pos.2 (by norm_num))
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos t.property 2)))
    (Real.exp_pos _)

/-- The kernel is bounded by its Gaussian prefactor. -/
theorem bellmanGaussianKernel_le t q :
    bellmanGaussianKernel t q ≤ Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) := by
  have hc : 0 ≤ Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) := by positivity
  calc
    _ ≤ Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (by
          rw [bellmanGaussianExponent_eq]
          rw [neg_div, neg_mul]
          exact sub_nonpos.mpr ((neg_nonpos.mpr
            (mul_nonneg (div_nonneg (by norm_num) (pow_nonneg t.property.le 3)) (sq_nonneg _))).trans
              (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) t.property.le))))) hc
    _ = _ := mul_one _

/-- Parabolic rescaling of positive time. -/
def bellmanScaledTime (r : ℝ) (hr : 0 < r) (t : BellmanPositiveTime) :
    BellmanPositiveTime := ⟨r ^ 2 * t.val, mul_pos (pow_pos hr 2) t.property⟩

/-- The exponent is invariant under the joint time and kinetic dilation. -/
theorem bellmanGaussianExponent_scaling r hr
    t q :
    bellmanGaussianExponent (bellmanScaledTime r hr t) (bellmanPlaneDilation r q) =
      bellmanGaussianExponent t q := by
  dsimp [bellmanGaussianExponent, bellmanScaledTime, bellmanPlaneDilation]
  field_simp [ne_of_gt t.property, ne_of_gt hr]

/-- The explicit kernel scales with the position-velocity homogeneous dimension four. -/
theorem bellmanGaussianKernel_scaling r hr
    t q :
    bellmanGaussianKernel (bellmanScaledTime r hr t) (bellmanPlaneDilation r q) =
      r⁻¹ ^ 4 * bellmanGaussianKernel t q := by
  simp only [bellmanGaussianKernel, bellmanGaussianExponent_scaling]
  dsimp [bellmanScaledTime]
  field_simp [ne_of_gt t.property, ne_of_gt hr]

/-! # Elementary estimates for the time-integrated Gaussian away from its pole -/

/-- A uniform quadratic lower bound for the Gaussian precision at small positive time. -/
theorem bellmanGaussianExponent_le_smallTime t (ht : t.val ≤ 1)
    q :
    bellmanGaussianExponent t q ≤ -(q.1 ^ 2 + q.2 ^ 2) / (8 * t.val) := by
  have ht2 : t.val ^ 2 ≤ 1 := by nlinarith only [t.property, ht]
  have hcoeff : 0 ≤ 24 - 7 * t.val ^ 2 := by linarith only [ht2]
  have hidentity : bellmanGaussianExponent t q +
      (q.1 ^ 2 + q.2 ^ 2) / (8 * t.val) =
      -((24 - t.val ^ 2) * q.1 ^ 2 - 24 * t.val * q.1 * q.2 +
        7 * t.val ^ 2 * q.2 ^ 2) / (8 * t.val ^ 3) := by
    dsimp [bellmanGaussianExponent]
    field_simp
    ring
  have hneg : -((24 - t.val ^ 2) * q.1 ^ 2 - 24 * t.val * q.1 * q.2 +
      7 * t.val ^ 2 * q.2 ^ 2) / (8 * t.val ^ 3) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by
      nlinarith only [sq_nonneg (12 * q.1 - 7 * t.val * q.2),
        mul_nonneg hcoeff (sq_nonneg q.1)]))
      (mul_nonneg (by norm_num) (pow_nonneg t.property.le 3))
  rw [← hidentity] at hneg
  rw [neg_div]
  linarith only [hneg]

/-- At small time the kernel is uniformly bounded on each plane set away from the origin. -/
theorem bellmanGaussianKernel_le_smallTime t (ht : t.val ≤ 1)
    q a (ha : 0 < a) (hq : a ≤ q.1 ^ 2 + q.2 ^ 2) :
    bellmanGaussianKernel t q ≤ 64 * Real.sqrt 3 / (Real.pi * a ^ 2) := by
  have hE : bellmanGaussianExponent t q ≤ -a / (8 * t.val) := by
    refine (bellmanGaussianExponent_le_smallTime t ht q).trans ?_
    bound
  have he : Real.exp (bellmanGaussianExponent t q) ≤
      2 / (a / (8 * t.val)) ^ 2 := by
    refine (Real.exp_le_exp.mpr hE).trans ?_
    rw [neg_div] at *
    let y := a / (8 * ↑t)
    have hy : 0 < y := div_pos ha (mul_pos (by norm_num) t.property)
    have hm := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp y hy.le 2) (Real.exp_pos (-y)).le
    have hexp : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp] at hm
    norm_num at hm
    apply (le_div_iff₀ (pow_pos hy 2)).mpr
    nlinarith only [hm]
  refine (mul_le_mul_of_nonneg_left he (div_nonneg (Real.sqrt_nonneg _) (by positivity))).trans_eq ?_
  field_simp [ne_of_gt t.property]
  norm_num

/-! # Spatial derivatives of the explicit Kolmogorov Gaussian -/

section
variable (t : BellmanPositiveTime)

section
variable (X v : ℝ)

/-- The exponent's position derivative. -/
theorem hasDerivAt_bellmanGaussianExponent_position :
    HasDerivAt (fun x => bellmanGaussianExponent t (x, v))
      (-6 * X / t.val ^ 3 + 3 * v / t.val ^ 2) X := by
  convert ((((hasDerivAt_id X).pow 2).const_mul (-3)).div_const (t.val ^ 3)).add
    ((((hasDerivAt_id X).const_mul 3).mul_const v).div_const (t.val ^ 2)) |>.sub
      (hasDerivAt_const X (v ^ 2 / t.val)) using 1
  · rfl
  · dsimp
    ring

/-- The exponent's velocity derivative. -/
theorem hasDerivAt_bellmanGaussianExponent_velocity :
    HasDerivAt (fun y => bellmanGaussianExponent t (X, y))
      (3 * X / t.val ^ 2 - 2 * v / t.val) v := by
  convert ((hasDerivAt_const v (-3 * X ^ 2 / t.val ^ 3)).add
    (((hasDerivAt_id v).const_mul (3 * X)).div_const (t.val ^ 2))).sub
      (((hasDerivAt_id v).pow 2).div_const t.val) using 1
  · rfl
  simp

/-- The kernel's position derivative with the explicit transport sign. -/
theorem hasDerivAt_bellmanGaussianKernel_position :
    HasDerivAt (fun x => bellmanGaussianKernel t (x, v))
      ((-6 * X / t.val ^ 3 + 3 * v / t.val ^ 2) *
        bellmanGaussianKernel t (X, v)) X := by
  convert (hasDerivAt_bellmanGaussianExponent_position t X v).exp.const_mul
    (Real.sqrt 3 / (2 * Real.pi * t.val ^ 2)) using 1
  all_goals simp only [bellmanGaussianKernel]
  ring

/-- The kernel's velocity derivative. -/
theorem hasDerivAt_bellmanGaussianKernel_velocity :
    HasDerivAt (fun y => bellmanGaussianKernel t (X, y))
      ((3 * X / t.val ^ 2 - 2 * v / t.val) * bellmanGaussianKernel t (X, v)) v := by
  convert (hasDerivAt_bellmanGaussianExponent_velocity t X v).exp.const_mul
    (Real.sqrt 3 / (2 * Real.pi * t.val ^ 2)) using 1
  all_goals simp only [bellmanGaussianKernel]
  ring

/-- The pointwise first velocity derivative, as a function identity. -/
theorem deriv_bellmanGaussianKernel_velocity :
    deriv (fun y => bellmanGaussianKernel t (X, y)) v =
      (3 * X / t.val ^ 2 - 2 * v / t.val) * bellmanGaussianKernel t (X, v) :=
  (hasDerivAt_bellmanGaussianKernel_velocity t X v).deriv

/-- The kernel's second velocity derivative. -/
theorem hasDerivAt_deriv_bellmanGaussianKernel_velocity :
    HasDerivAt (fun y => deriv (fun z => bellmanGaussianKernel t (X, z)) y)
      (((3 * X / t.val ^ 2 - 2 * v / t.val) ^ 2 - 2 / t.val) *
        bellmanGaussianKernel t (X, v)) v := by
  have hcoeff : HasDerivAt (3 * X / t.val ^ 2 - 2 * · / t.val)
      (-2 / t.val) v := by
    convert (hasDerivAt_const v (3 * X / t.val ^ 2)).sub
      (((hasDerivAt_id v).const_mul 2).div_const t.val) using 1
    · rfl
    · ring
  simp [deriv_bellmanGaussianKernel_velocity]
  convert hcoeff.mul (hasDerivAt_bellmanGaussianKernel_velocity t X v) using 1
  ring

end

/-- The explicit Gaussian is smooth in the spatial variables. -/
theorem contDiff_bellmanGaussianKernel :
    ContDiff ℝ (⊤ : ℕ∞) (bellmanGaussianKernel t) := by
  unfold bellmanGaussianKernel bellmanGaussianExponent
  fun_prop

/-- The time derivative of the exponent, computed at a strictly positive time. -/
theorem hasDerivAt_bellmanGaussianExponent_time X v :
    HasDerivAt (fun s => -3 * X ^ 2 / s ^ 3 + 3 * X * v / s ^ 2 - v ^ 2 / s)
      (9 * X ^ 2 / t.val ^ 4 - 6 * X * v / t.val ^ 3 + v ^ 2 / t.val ^ 2) t.val := by
  have ht := ne_of_gt t.property
  convert (((hasDerivAt_const t.val (-3 * X ^ 2)).div
    ((hasDerivAt_id t.val).pow 3) (pow_ne_zero 3 ht)).add
      ((hasDerivAt_const t.val (3 * X * v)).div
        ((hasDerivAt_id t.val).pow 2) (pow_ne_zero 2 ht))).sub
          ((hasDerivAt_const t.val (v ^ 2)).div (hasDerivAt_id t.val) ht) using 1
  · rfl
  · dsimp
    field_simp
    ring

/-- The positive-time Gaussian solves the forward Kolmogorov equation. -/
theorem hasDerivAt_bellmanGaussianKernel_time X v :
    HasDerivAt (fun s => Real.sqrt 3 / (2 * Real.pi * s ^ 2) *
      Real.exp (-3 * X ^ 2 / s ^ 3 + 3 * X * v / s ^ 2 - v ^ 2 / s))
      (-v * deriv (fun x => bellmanGaussianKernel t (x, v)) X +
        deriv (fun y => deriv (fun z => bellmanGaussianKernel t (X, z)) y) v) t.val := by
  have hpref := (hasDerivAt_const t.val (Real.sqrt 3)).div
    (((hasDerivAt_id t.val).pow 2).const_mul (2 * Real.pi))
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 2 (ne_of_gt t.property)))
  have h := hpref.mul (hasDerivAt_bellmanGaussianExponent_time t X v).exp
  convert h using 1
  · rfl
  · rw [(hasDerivAt_bellmanGaussianKernel_position t X v).deriv,
      (hasDerivAt_deriv_bellmanGaussianKernel_velocity t X v).deriv]
    simp only [bellmanGaussianKernel, bellmanGaussianExponent]
    dsimp
    field_simp
    ring

end

open MeasureTheory

/-! # Directional Gaussian derivatives and compact test jets -/

/-- A fixed directional derivative of a smooth function is smooth. -/
theorem bellman_contDiff_direction {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) v :
    ContDiff ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ f q v) := by fun_prop

/-- The Fréchet position derivative equals the computed scalar derivative. -/
theorem bellmanGaussianKernel_fderiv_position t q :
    fderiv ℝ (bellmanGaussianKernel t) q (1, 0) =
      (-6 * q.1 / t.val ^ 3 + 3 * q.2 / t.val ^ 2) *
        bellmanGaussianKernel t q := by
  have h := (((contDiff_bellmanGaussianKernel t).differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  exact h.unique (hasDerivAt_bellmanGaussianKernel_position t q.1 q.2)

/-- The Fréchet velocity derivative equals the computed scalar derivative. -/
theorem bellmanGaussianKernel_fderiv_velocity t q :
    fderiv ℝ (bellmanGaussianKernel t) q (0, 1) =
      (3 * q.1 / t.val ^ 2 - 2 * q.2 / t.val) * bellmanGaussianKernel t q := by
  have h := (((contDiff_bellmanGaussianKernel t).differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  exact h.unique (hasDerivAt_bellmanGaussianKernel_velocity t q.1 q.2)

/-- The second Fréchet velocity derivative equals the computed scalar derivative. -/
theorem bellmanGaussianKernel_fderiv_velocity_twice
    t q :
    fderiv ℝ (fun z => fderiv ℝ (bellmanGaussianKernel t) z (0, 1)) q (0, 1) =
      ((3 * q.1 / t.val ^ 2 - 2 * q.2 / t.val) ^ 2 - 2 / t.val) *
        bellmanGaussianKernel t q := by
  have h := ((bellman_contDiff_direction (contDiff_bellmanGaussianKernel t) (0, 1)
    |>.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  have he : (fun y => fderiv ℝ (bellmanGaussianKernel t) (q.1, y) (0, 1)) =
      (deriv (fun z => bellmanGaussianKernel t (q.1, z))) := by
    funext y
    rw [bellmanGaussianKernel_fderiv_velocity, deriv_bellmanGaussianKernel_velocity]
  change HasDerivAt (fun y => fderiv ℝ (bellmanGaussianKernel t) (q.1, y) (0, 1)) _ _ at h
  rw [he] at h
  exact h.unique (hasDerivAt_deriv_bellmanGaussianKernel_velocity t q.1 q.2)

open Set

/-! # Literal time-integrated Kolmogorov measure

The time and plane measures are pullbacks along the open-subtype embeddings. No value of
an integrand at nonpositive time and no assumed fundamental-solution existence is used.
-/

/-- Lebesgue measure restricted to positive time, on its actual subtype. -/
def bellmanPositiveTimeVolume : Measure BellmanPositiveTime :=
  Measure.comap Subtype.val (volume.restrict (Ioi (0 : ℝ)))

/-- The positive-time measure is finite on compact subsets. -/
instance bellmanPositiveTimeVolume_finiteOnCompacts :
    IsFiniteMeasureOnCompacts bellmanPositiveTimeVolume := by
  exact IsFiniteMeasureOnCompacts.comap' _ continuous_subtype_val
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi)

/-- The positive-time measure is sigma finite. -/
instance bellmanPositiveTimeVolume_sigmaFinite : SigmaFinite bellmanPositiveTimeVolume := by
  let : LocallyCompactSpace BellmanPositiveTime := isOpen_Ioi.locallyCompactSpace
  infer_instance

/-- Lebesgue measure on the actual punctured position-velocity plane. -/
def bellmanPuncturedVolume : Measure BellmanPuncturedPlane :=
  Measure.comap Subtype.val (volume : Measure (ℝ × ℝ))

/-- The source's nonnegative time-integrated Gaussian density, without a finiteness premise. -/
def bellmanFundamentalDensity (q : BellmanPuncturedPlane) : ENNReal :=
  ∫⁻ t, ENNReal.ofReal (bellmanGaussianKernel t q.val) ∂bellmanPositiveTimeVolume

/-- The literal constant-diffusion fundamental measure on the punctured plane. -/
def bellmanFundamentalMeasure : Measure BellmanPuncturedPlane :=
  bellmanPuncturedVolume.withDensity bellmanFundamentalDensity

/-- Joint continuity of the kernel in strictly positive time and spatial position. -/
theorem continuous_bellmanGaussianKernel :
    Continuous (fun w : BellmanPositiveTime × (ℝ × ℝ) =>
      bellmanGaussianKernel w.1 w.2) := by
  unfold bellmanGaussianKernel bellmanGaussianExponent
  fun_prop (disch := aesop)

/-- Measurability of the time-integrated density follows from Tonelli measurability. -/
theorem measurable_bellmanFundamentalDensity : Measurable bellmanFundamentalDensity := by
  have h : Measurable (fun w : BellmanPuncturedPlane × BellmanPositiveTime =>
      ENNReal.ofReal (bellmanGaussianKernel w.2 w.1.val)) := by
    apply ENNReal.measurable_ofReal.comp
    exact continuous_bellmanGaussianKernel.measurable.comp
      (measurable_snd.prodMk (measurable_subtype_coe.comp measurable_fst))
  exact h.lintegral_prod_right'

/-! # Integrability in time of the Gaussian away from the origin -/

/-- Away from the pole, the time integral defining the fundamental density is finite. -/
theorem integrable_bellmanGaussianKernel_time (q : BellmanPuncturedPlane) :
    Integrable (fun t => bellmanGaussianKernel t q.val) bellmanPositiveTimeVolume := by
  let f := fun s => Real.sqrt 3 / (2 * Real.pi * s ^ 2) *
    Real.exp (-3 * q.val.1 ^ 2 / s ^ 3 + 3 * q.val.1 * q.val.2 / s ^ 2 - q.val.2 ^ 2 / s)
  have hf : Measurable f := by fun_prop
  let C := Real.sqrt 3 / (2 * Real.pi)
  let M := 64 * Real.sqrt 3 / (Real.pi * (q.val.1 ^ 2 + q.val.2 ^ 2) ^ 2)
  have hsmall : IntegrableOn f (Ioc 0 1) := by
    refine (integrableOn_const measure_Ioc_lt_top.ne (C := M)).mono'
      hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change ‖bellmanGaussianKernel ⟨s, hs.1⟩ q.val‖ ≤ M
    rw [Real.norm_eq_abs, abs_of_pos (bellmanGaussianKernel_pos ⟨s, hs.1⟩ q.val)]
    refine bellmanGaussianKernel_le_smallTime ⟨s, hs.1⟩ hs.2 q.val
      (q.val.1 ^ 2 + q.val.2 ^ 2) ?_ le_rfl
    refine lt_of_le_of_ne (add_nonneg (sq_nonneg q.val.1) (sq_nonneg q.val.2)) ?_
    intro h
    apply q.property
    exact Prod.ext (by nlinarith only [h, sq_nonneg q.val.2]) (by nlinarith only [h, sq_nonneg q.val.1])
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    grind
  have hmap : Measure.map Subtype.val
      bellmanPositiveTimeVolume = volume.restrict (Ioi 0) := by
    convert! map_comap_subtype_coe (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (volume.restrict (Ioi 0)) using 1
    simp
  have hfi : Integrable f (Measure.map Subtype.val
      bellmanPositiveTimeVolume) := by
    rw [hmap]
    rw [← hunion]
    refine hsmall.union ?_
    refine ((integrableOn_Ioi_rpow_of_lt (a := (-2)) (c := 1)
      (by norm_num) (by norm_num)).const_mul C).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hspos : 0 < s := lt_trans (by norm_num) hs
    change ‖bellmanGaussianKernel ⟨s, hspos⟩ q.val‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (bellmanGaussianKernel_pos ⟨s, hspos⟩ q.val)]
    have h := bellmanGaussianKernel_le ⟨s, hspos⟩ q.val
    convert h using 1
    rw [Real.rpow_neg hspos.le, Real.rpow_two]
    ring
  exact (MeasurableEmbedding.subtype_coe (s := Ioi 0)
    measurableSet_Ioi).integrable_map_iff.mp hfi

/-- The literal fundamental density is finite at every punctured-plane point. -/
theorem bellmanFundamentalDensity_ne_top q :
    bellmanFundamentalDensity q ≠ ⊤ := by
  have h := integrable_bellmanGaussianKernel_time q
  exact (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable
    (ae_of_all _ (fun t => (bellmanGaussianKernel_pos t q.val).le))).mpr h

/-! # The positive-time change of variables for kinetic dilation -/

/-- The positive-time subtype volume pushes forward to restricted real volume. -/
theorem map_bellmanPositiveTimeVolume_coe :
    Measure.map Subtype.val bellmanPositiveTimeVolume =
      volume.restrict (Ioi 0) := by
  convert! map_comap_subtype_coe measurableSet_Ioi
    (volume.restrict (Ioi (0 : ℝ))) using 1
  change _ =
    (volume.restrict (Ioi (0 : ℝ))).restrict (Ioi 0)
  simp

/-- Positive scaling preserves the positive half-line and rescales its volume. -/
theorem map_positiveVolume_mul s (hs : 0 < s) :
    Measure.map (fun t => s * t) (volume.restrict (Ioi (0 : ℝ))) =
      ENNReal.ofReal s⁻¹ • volume.restrict (Ioi 0) := by
  have hp : (s * ·) ⁻¹' Ioi 0 = Ioi 0 := by
    ext t
    exact mul_pos_iff_of_pos_left hs
  calc
    _ = (Measure.map (s * ·) volume).restrict (Ioi 0) := by
      rw [Measure.restrict_map (by fun_prop) measurableSet_Ioi, hp]
    _ = _ := by
      rw [Real.map_volume_mul_left hs.ne', Measure.restrict_smul,
        abs_of_pos (inv_pos.mpr hs)]

/-- The positive-time scaling map is measurable. -/
theorem measurable_bellmanScaledTime r hr :
    Measurable (bellmanScaledTime r hr) := by
  apply Continuous.measurable
  unfold bellmanScaledTime
  fun_prop

/-- Time volume scales by the inverse square of the kinetic dilation factor. -/
theorem map_bellmanPositiveTimeVolume_scaled r hr :
    Measure.map (bellmanScaledTime r hr) bellmanPositiveTimeVolume =
      ENNReal.ofReal ((r ^ 2)⁻¹) • bellmanPositiveTimeVolume := by
  have hcoe : MeasurableEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  apply hcoe.map_injective
  rw [Measure.map_map hcoe.measurable (measurable_bellmanScaledTime r hr)
    (μ := bellmanPositiveTimeVolume)]
  change Measure.map ((r ^ 2 * ·) ∘
      Subtype.val) bellmanPositiveTimeVolume = _
  rw [← Measure.map_map (by fun_prop) measurable_subtype_coe,
    map_bellmanPositiveTimeVolume_coe, map_positiveVolume_mul _ (pow_pos hr 2),
    Measure.map_smul _ hcoe.measurable.aemeasurable, map_bellmanPositiveTimeVolume_coe]

/-! # Literal positive-position radial and angular coordinates -/

/-- The open positive-position half-plane, with its actual product-plane carrier. -/
abbrev BellmanPositivePositionPlane := {q : ℝ × ℝ // 0 < q.1}

/-- The source coordinates X=s³ and v=sy on positive position. -/
def bellmanAngularPoint (w : BellmanPositiveTime × ℝ) : BellmanPuncturedPlane :=
  ⟨(w.1.val ^ 3, w.1.val * w.2), by
    intro h
    have hx : w.1.val ^ 3 = 0 := congrArg Prod.fst h
    exact (pow_ne_zero 3 (ne_of_gt w.1.property)) hx⟩

/-- The source radial measure for density degree β, with no angular density assumption. -/
def bellmanRadialWeight (β : ℝ) : Measure BellmanPositiveTime :=
  bellmanPositiveTimeVolume.withDensity (fun s => ENNReal.ofReal (s.val ^ (3 - β)))

/-- The literal homogeneous representation of an arbitrary positive angular measure. -/
def bellmanAngularRep (β : ℝ) (F : Measure ℝ) : Measure BellmanPuncturedPlane :=
  Measure.map bellmanAngularPoint ((bellmanRadialWeight β).prod F)

/-- The positive cubic root used in the inverse coordinate map. -/
def bellmanPositionRoot (q : BellmanPositivePositionPlane) : BellmanPositiveTime :=
  ⟨q.val.1 ^ ((3 : ℝ)⁻¹), Real.rpow_pos_of_pos q.property _⟩

/-- The position root cubed is the original positive position. -/
theorem bellmanPositionRoot_cube q :
    (bellmanPositionRoot q).val ^ 3 = q.val.1 :=
  Real.rpow_inv_natCast_pow q.property.le (by norm_num : 3 ≠ 0)

/-- Radial-angular coordinates are a homeomorphism onto the positive-position half-plane. -/
def bellmanAngularHomeomorph :
    (BellmanPositiveTime × ℝ) ≃ₜ BellmanPositivePositionPlane where
  toFun w := ⟨(w.1.val ^ 3, w.1.val * w.2), pow_pos w.1.property 3⟩
  invFun q := (bellmanPositionRoot q, q.val.2 / (bellmanPositionRoot q).val)
  left_inv w := by
    have he : ((w.1.val ^ 3 : ℝ) ^ ((3 : ℝ)⁻¹)) = w.1.val :=
      Real.pow_rpow_inv_natCast w.1.property.le (by norm_num : (3 : ℕ) ≠ 0)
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
        (fun q => (Real.rpow_pos_of_pos q.property _).ne')

/-- The literal angular point map is continuous. -/
theorem continuous_bellmanAngularPoint : Continuous bellmanAngularPoint := by
  unfold bellmanAngularPoint
  fun_prop

open Topology

/-! # The open coordinate embedding and the exact restricted-measure bridge -/

/-- The positive-position half-plane embeds in the actual punctured plane. -/
def bellmanPositivePositionInclusion (q : BellmanPositivePositionPlane) :
    BellmanPuncturedPlane := ⟨q.val, by
  intro h
  have hx := congrArg Prod.fst h
  exact q.property.ne' hx⟩

/-- The positive-position inclusion is an open embedding. -/
theorem isOpenEmbedding_bellmanPositivePositionInclusion :
    IsOpenEmbedding bellmanPositivePositionInclusion := by
  apply IsOpenEmbedding.of_comp bellmanPositivePositionInclusion
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  exact (isOpen_lt continuous_const continuous_fst).isOpenEmbedding_subtypeVal

/-- The literal coordinate point is the positive-position inclusion after the homeomorphism. -/
theorem bellmanAngularPoint_eq_comp :
    bellmanAngularPoint = bellmanPositivePositionInclusion ∘ bellmanAngularHomeomorph := rfl

/-- The source coordinates form an open embedding into the punctured plane. -/
theorem isOpenEmbedding_bellmanAngularPoint : IsOpenEmbedding bellmanAngularPoint :=
  isOpenEmbedding_bellmanPositivePositionInclusion.comp
    bellmanAngularHomeomorph.isOpenEmbedding

/-- The angular coordinate image is exactly the positive-position portion of the carrier. -/
theorem range_bellmanAngularPoint :
    range bellmanAngularPoint = {q : BellmanPuncturedPlane | 0 < q.val.1} := by
  ext q
  constructor
  · rintro ⟨w, rfl⟩
    exact pow_pos w.1.property 3
  · intro hq
    refine ⟨bellmanAngularHomeomorph.symm ⟨q.val, hq⟩, ?_⟩
    rw [bellmanAngularPoint_eq_comp, Function.comp_apply,
      bellmanAngularHomeomorph.apply_symm_apply]
    apply Subtype.ext
    rfl

/-- Pullback along the literal source coordinates, retaining possible angular singular
measures. -/
def bellmanAngularPullback (μ : Measure BellmanPuncturedPlane) :
    Measure (BellmanPositiveTime × ℝ) := Measure.comap bellmanAngularPoint μ

/-- Mapping the coordinate pullback recovers precisely restriction to positive position. -/
theorem map_bellmanAngularPullback μ :
    Measure.map bellmanAngularPoint (bellmanAngularPullback μ) =
      μ.restrict {q | 0 < q.val.1} := by
  rw [bellmanAngularPullback,
    isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.map_comap,
    range_bellmanAngularPoint]

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Density transport and locally finite continuous weights for radial factorization -/

namespace HypoellipticAleksandrov.KineticAleksandrov
open MeasureTheory Set

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]

/-- A homeomorphism transports a measurable density by its actual inverse. -/
theorem bellman_map_withDensity (T : A ≃ₜ B) μ
    f (hf : Measurable f) :
    Measure.map T (μ.withDensity f) =
      (Measure.map T μ).withDensity (fun q => f (T.symm q)) := by
  ext S hS
  rw [Measure.map_apply T.measurable hS, withDensity_apply _ (T.measurable hS),
    withDensity_apply _ hS]
  rw [setLIntegral_map hS (show Measurable (fun q => f (T.symm q)) from
    hf.comp T.symm.measurable) T.measurable]
  simp

section
variable [T2Space A]

/-- A continuous real weight preserves finiteness on compact sets. -/
theorem bellman_withDensity_finiteOnCompacts (μ : Measure A)
    [IsFiniteMeasureOnCompacts μ] f (hf : Continuous f) :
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
theorem bellman_map_homeomorph_finiteOnCompacts [T2Space B]
    (T : A ≃ₜ B) μ [IsFiniteMeasureOnCompacts μ] :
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

end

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
theorem map_bellmanPositiveTimeVolume_radialScale r hr :
    Measure.map (bellmanRadialScale r hr) bellmanPositiveTimeVolume =
      ENNReal.ofReal r⁻¹ • bellmanPositiveTimeVolume := by
  have he : MeasurableEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  apply he.map_injective
  rw [Measure.map_map he.measurable (bellmanRadialScale r hr).measurable]
  change Measure.map ((r * ·) ∘
    Subtype.val) bellmanPositiveTimeVolume = _
  rw [← Measure.map_map (by fun_prop) he.measurable,
    map_bellmanPositiveTimeVolume_coe, map_positiveVolume_mul r hr,
    Measure.map_smul _ he.measurable.aemeasurable, map_bellmanPositiveTimeVolume_coe]

end HypoellipticAleksandrov.KineticAleksandrov
