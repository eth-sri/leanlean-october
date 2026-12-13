/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GaussianFields.LogCorrelated.ABK.Constants
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public noncomputable section

namespace GaussianFields

open MeasureTheory
open scoped ENNReal Topology

/-!
# GaussianFields.LogCorrelated/ABK/Volume

Port of the corresponding GaussianFields source module.
-/

/-- The Mathlib `EuclideanSpace` norm of `WithLp.toLp 2 x` is the project
Euclidean norm of `x`. -/
theorem norm_toLp_two_eq_euclideanNorm {d : Nat} (x : Vec d) :
    ‖WithLp.toLp 2 x‖ = euclideanNorm x := by
  rw [EuclideanSpace.norm_eq, euclideanNorm, euclideanNormSq_eq_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _hi
  rw [Real.norm_eq_abs, sq_abs]
  ring

/-- The ABK unit ball is the preimage of Mathlib's Euclidean unit ball under `toLp`. -/
theorem preimage_toLp_two_unitBall (d : Nat) :
    (fun x => WithLp.toLp 2 x) ⁻¹'
        Metric.ball 0 1 =
      abkUnitBall d := by
  ext x
  simp [Set.mem_preimage, Metric.mem_ball, abkUnitBall, abkBall, Set.mem_ofPred_eq,
    dist_eq_norm, sub_zero, norm_toLp_two_eq_euclideanNorm]

/-- Convert the power of `sqrt π` in the Euclidean ball volume to a real power of `π`. -/
theorem sqrt_pi_pow_eq_pi_rpow_half_mul (d : Nat) :
    Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le (1 / (2 : ℝ)) d]
  ring_nf

/-- Gamma-function form of the ABK covariance prefactor
`d |B_1| / (2π)^d`. -/
theorem abkLGFCovarianceConstant_eq_gammaFormula (d : Nat) (hd : 0 < d) :
    abkLGFCovarianceConstant d =
      2 ^ (1 - (d : ℝ)) * Real.pi ^ (-(d : ℝ) / 2) /
        Real.Gamma (d / 2) := by
  /- Exact real-valued volume of the ABK Euclidean unit ball. -/
  have abkUnitBallVolume_eq_sqrt_pi_div_gamma :
      abkUnitBallVolume d =
        Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1) := by
    rw [abkUnitBallVolume]
    conv_lhs => rhs; equals ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)) =>
      have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
      rw [← preimage_toLp_two_unitBall d, (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
          measurableSet_ball.nullMeasurableSet]
      simpa using EuclideanSpace.volume_ball (Fin d) 0 1
    exact ENNReal.toReal_ofReal (by positivity)
  let s : ℝ := d / 2
  have hs_pos : 0 < s := by
    positivity
  rw [abkLGFCovarianceConstant, abkUnitBallVolume_eq_sqrt_pi_div_gamma,
    sqrt_pi_pow_eq_pi_rpow_half_mul, show Real.Gamma (d / 2 + 1) =
    (d / 2) * Real.Gamma (d / 2) by
    exact Real.Gamma_add_one hs_pos.ne',
    mul_pow]
  simp [Real.rpow_sub (by norm_num : (0 : ℝ) < 2) 1 (d : ℝ)]
  conv_rhs => lhs; rhs; rw [show -(d : ℝ) / 2 = d / 2 - d by ring, Real.rpow_sub Real.pi_pos ((d : ℝ) / 2) (d : ℝ)]; simp
  field_simp

/-- In two dimensions the ABK covariance prefactor is `1/(2π)`. -/
theorem abkLGFCovarianceConstant_two :
    abkLGFCovarianceConstant 2 = (2 * Real.pi)⁻¹ := by
  rw [abkLGFCovarianceConstant_eq_gammaFormula 2 (by norm_num)]
  norm_num
  rw [Real.rpow_neg_one]
  ring

/-- The canonical ABK normalization radicand is nonnegative. -/
theorem abkNormalizationRadicand_nonneg {d : Nat} (ζ : ABKCutoff d) :
    0 ≤ abkNormalizationRadicand ζ := by
  have hvol : 0 ≤ abkUnitBallVolume d := ENNReal.toReal_nonneg
  have hnum :=
    mul_nonneg (Nat.cast_nonneg d) hvol
  have hden :=
    mul_nonneg (le_of_lt (abkM0_pos ζ))
      (le_of_lt (pow_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) d))
  unfold abkNormalizationRadicand
  positivity

end GaussianFields

namespace GaussianFields

open MeasureTheory
open scoped Convolution ENNReal Topology

/-!
# GaussianFields.LogCorrelated/ABK/Radial

Port of the corresponding GaussianFields source module.
-/

/-- Triangle inequality for the project Euclidean norm, transferred from Mathlib's
`EuclideanSpace` norm. -/
theorem euclideanNorm_add_le {d : Nat} (x y : Vec d) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y := by
  rw [← norm_toLp_two_eq_euclideanNorm, ← norm_toLp_two_eq_euclideanNorm,
    ← norm_toLp_two_eq_euclideanNorm y]
  exact norm_add_le _ _

/-- The hand-written ABK cutoff self-convolution is Mathlib convolution. -/
theorem abkCutoffSelfConvolution_eq_convolution {d : Nat} (ζ : ABKCutoff d)
    (x : Vec d) :
    abkCutoffSelfConvolution ζ x =
      (ζ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        ζ) x := by
  rfl

/-- The cutoff self-convolution is continuous. -/
theorem continuous_abkCutoffSelfConvolution {d : Nat} (ζ : ABKCutoff d) :
    Continuous (abkCutoffSelfConvolution ζ) := by
  have hζ_int : Integrable ζ volume :=
    ζ.continuous.integrable_of_hasCompactSupport ζ.hasCompactSupport
  refine (ζ.hasCompactSupport.continuous_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hζ_int.locallyIntegrable ζ.continuous).congr ?_
  intro x
  rfl

/-- The unscaled cutoff self-convolution vanishes outside the Euclidean ball of radius `2`. -/
theorem abkCutoffSelfConvolution_eq_zero_of_two_lt_norm {d : Nat}
    (ζ : ABKCutoff d) {x : Vec d} (hx : 2 < euclideanNorm x) :
    abkCutoffSelfConvolution ζ x = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards with y
  by_cases hy : ζ y = 0
  · simp [hy]
  by_cases hxy : ζ (x - y) = 0
  · simp [hxy]
  exfalso
  refine (not_lt_of_ge ?_) hx
  trans euclideanNorm y + euclideanNorm (x - y)
  · refine le_of_eq_of_le ?_ (euclideanNorm_add_le y _)
    simp
  refine le_of_le_of_eq (add_le_add (ζ.support_subset_unitBall hy) (ζ.support_subset_unitBall hxy)) ?_
  norm_num

/-- The canonical radial representative has Euclidean norm `|s|` in positive dimension. -/
theorem euclideanNorm_abkRadialPoint {d : Nat} (hd : 0 < d) (s : ℝ) :
    euclideanNorm (abkRadialPoint d s) = |s| := by
  rw [euclideanNorm, euclideanNormSq_eq_sum]
  conv_lhs => rhs; equals s * s =>
    let i0 : Fin d := ⟨0, hd⟩
    refine Finset.sum_eq_single i0 ?_ ?_
    · intro i _hi hne
      have hi : (i : Nat) ≠ 0 := by
        intro hi0
        apply hne
        ext
        exact hi0
      simp [abkRadialPoint, hi]
    · simp
  simpa [pow_two] using Real.sqrt_sq_eq_abs s

/-- Nonnegative radii are represented with the prescribed Euclidean norm. -/
theorem euclideanNorm_abkRadialPoint_of_nonneg {d : Nat} (hd : 0 < d)
    {s : ℝ} (hs : 0 ≤ s) :
    euclideanNorm (abkRadialPoint d s) = s := by
  rw [euclideanNorm_abkRadialPoint hd s, abs_of_nonneg hs]

/-- Radial representative form of the support cutoff for `ζ * ζ`. -/
theorem abkCutoffSelfConvolution_radial_eq_zero_of_two_lt {d : Nat} (hd : 0 < d)
    (ζ : ABKCutoff d) {t : ℝ} (ht : 2 < t) :
    abkCutoffSelfConvolution ζ (abkRadialPoint d t) = 0 := abkCutoffSelfConvolution_eq_zero_of_two_lt_norm ζ
    (by simpa [euclideanNorm_abkRadialPoint_of_nonneg hd (le_of_lt (by linarith))]
      using ht)

/-- The cutoff self-convolution is radial when the cutoff is radial. -/
theorem abkCutoffSelfConvolution_radial {d : Nat} (ζ : ABKCutoff d) {x y : Vec d}
    (h : euclideanNorm x = euclideanNorm y) :
    abkCutoffSelfConvolution ζ x = abkCutoffSelfConvolution ζ y := by
  let xE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  let yE := WithLp.toLp 2 y
  let R :=
    Submodule.reflection (ℝ ∙ (xE - yE))ᗮ
  let e :=
    ((MeasurableEquiv.toLp 2 _).trans R.toMeasurableEquiv).trans
      (MeasurableEquiv.toLp 2 _).symm
  have he_norm : ∀ v : Vec d, euclideanNorm (e v) = euclideanNorm v := by
    intro v
    rw [← norm_toLp_two_eq_euclideanNorm, ← norm_toLp_two_eq_euclideanNorm v]
    exact R.norm_map _
  have he_sub : ∀ v : Vec d, e (x - v) = y - e v := by
    intro v
    apply WithLp.toLp_injective 2
    change R (WithLp.toLp 2 x - WithLp.toLp 2 v) =
      WithLp.toLp 2 y - WithLp.toLp 2 (e v)
    rw [map_sub, Submodule.reflection_sub (by simpa [xE, yE, norm_toLp_two_eq_euclideanNorm] using h)]
    rfl
  symm
  trans ∫ v : Vec d,
    ζ (e v) * ζ (y - e v) ∂volume
  · unfold abkCutoffSelfConvolution
    rw [← ((PiLp.volume_preserving_ofLp (Fin d)).comp
      ((LinearIsometryEquiv.measurePreserving R).comp (PiLp.volume_preserving_toLp (Fin d)))).integral_comp' (f := e)
      (g := fun u : Vec d => ζ u * ζ (y - u))]
  refine Eq.trans ?_ rfl
  refine integral_congr_ae ?_
  filter_upwards with v
  rw [ζ.radial _ _ (he_norm v)]
  congr 1
  rw [← he_sub v]
  exact ζ.radial _ _ (he_norm _)

end GaussianFields

namespace GaussianFields

open Filter MeasureTheory
open scoped ENNReal Topology

/-!
# GaussianFields.LogCorrelated/ABK/Dilation

Port of the corresponding GaussianFields source module.
-/

/-- The real dimension of `Vec d`. -/
@[simp]
theorem finrank_real_vec (d : Nat) : Module.finrank ℝ (Vec d) = d := by
  simp [Vec]

/-- The scaled self-convolution `(ζ_r * ζ_r)(x)`. -/
def abkScaledCutoffSelfConvolution {d : Nat} (ζ : ABKCutoff d)
    (r : ℝ) (x : Vec d) : ℝ :=
  ∫ y : Vec d, abkScaledCutoff ζ r y * abkScaledCutoff ζ r (x - y)

/-- The scaled cutoff self-convolution obeys the exact ABK dilation law
`(ζ_r * ζ_r)(x) = r^d (ζ * ζ)(x/r)` for positive `r`. -/
theorem abkScaledCutoffSelfConvolution_eq_pow_mul {d : Nat} (ζ : ABKCutoff d)
    {r : ℝ} (hr : 0 < r) (x : Vec d) :
    abkScaledCutoffSelfConvolution ζ r x =
      r ^ d * abkCutoffSelfConvolution ζ (r⁻¹ • x) := by
  let F : Vec d → ℝ := fun u => ζ u * ζ (r⁻¹ • x - u)
  unfold abkScaledCutoffSelfConvolution abkCutoffSelfConvolution abkScaledCutoff
  conv_rhs => equals (∫ x : Vec d, F (r⁻¹ • x) ∂volume) =>
    symm
    simpa using MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg
      (μ := volume) F hr.le
  refine integral_congr_ae ?_
  filter_upwards with y
  have hsub : r⁻¹ • (x - y) = r⁻¹ • x - r⁻¹ • y := by
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  simp [F, hsub]

/-- The scaled cutoff is even, inherited from radiality of the ABK cutoff. -/
theorem abkScaledCutoff_neg {d : Nat} (ζ : ABKCutoff d) (r : ℝ) (x : Vec d) :
    abkScaledCutoff ζ r (-x) = abkScaledCutoff ζ r x := by
  unfold abkScaledCutoff
  exact ζ.radial _ _ (by conv_lhs => arg 1; equals -(r⁻¹ • x) =>
                           ext i
                           simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
                           ring
                         rw [euclideanNorm_neg])

/-- The overlap of two translated scaled cutoffs is the scaled cutoff self-convolution at the
separation vector. -/
theorem integral_abkScaledCutoff_mul_abkScaledCutoff_sub_eq_selfConvolution {d : Nat}
    (ζ : ABKCutoff d) (r : ℝ) (x z : Vec d) :
    (∫ y : Vec d,
        abkScaledCutoff ζ r (x - y) * abkScaledCutoff ζ r (z - y)
        ∂volume) =
      abkScaledCutoffSelfConvolution ζ r (x - z) := by
  let F : Vec d → ℝ := fun u =>
    abkScaledCutoff ζ r u * abkScaledCutoff ζ r (z - x + u)
  trans ∫ y : Vec d, F (x - y) ∂volume
  · refine integral_congr_ae ?_
    filter_upwards with y
    dsimp [F]
    ring
  trans ∫ y : Vec d, F (-y) ∂volume
  · simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using (MeasureTheory.measurePreserving_add_right volume (-x)).integral_comp'
      (f := MeasurableEquiv.addRight (-x)) (fun y => F (-y))
  rw [(Measure.measurePreserving_neg (volume : Measure (Vec d))).integral_comp
    (Homeomorph.neg (Vec d)).measurableEmbedding F]
  refine integral_congr_ae ?_
  filter_upwards with y
  dsimp [F]
  conv_lhs => arg 2; arg 3; equals -(x - z - y) =>
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  rw [abkScaledCutoff_neg]

/-!
# GaussianFields.LogCorrelated/ABK/Power

Port of the corresponding GaussianFields source module.
-/

/-- Reciprocal-change-of-variables form of `M_α^{-1}`:
`∫ r^{-1-α} (ζ*ζ)(1/r) dr = ∫ t^{α-1} (ζ*ζ)(t) dt`. -/
theorem abkMAlphaInv_eq_integral_rpow_selfConvolution {d : Nat}
    (ζ : ABKCutoff d) (α : ℝ) :
    abkMAlphaInv ζ α =
      ∫ t in Set.Ioi 0,
        t ^ (α - 1) * abkCutoffSelfConvolution ζ (abkRadialPoint d t)
        ∂(volume : Measure ℝ) := by
  unfold abkMAlphaInv
  rw [← integral_comp_rpow_Ioi (fun t =>
    t ^ (α - 1) * abkCutoffSelfConvolution ζ (abkRadialPoint d t)) (by norm_num : (-1 : ℝ) ≠ 0)]
  refine integral_congr_ae ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
  have hr_pos := hr
  conv_lhs => arg 1; equals r ^ (-2 : ℝ) * (r⁻¹) ^ (α - 1) =>
    rw [Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos]
    ring
  rw [Real.rpow_neg_one]
  norm_num
  ring

/-- One-dimensional scale substitution in the ABK radial power-decomposition integral. -/
theorem abkMAlphaInv_radial_scale {d : Nat} (ζ : ABKCutoff d) (α : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ r in Set.Ioi 0,
        r ^ (-(1 + α)) *
          abkCutoffSelfConvolution ζ (abkRadialPoint d (ρ * r⁻¹))
        ∂(volume : Measure ℝ)) =
      ρ ^ (-α) * abkMAlphaInv ζ α := by
  let G : ℝ → ℝ := fun s =>
    s ^ (-(1 + α)) * abkCutoffSelfConvolution ζ (abkRadialPoint d s⁻¹)
  let H : ℝ → ℝ := fun r =>
    r ^ (-(1 + α)) * abkCutoffSelfConvolution ζ (abkRadialPoint d (ρ * r⁻¹))
  have hpoint :
      ∀ᵐ r ∂volume.restrict (Set.Ioi 0),
        G (ρ⁻¹ * r) = ρ ^ (1 + α) * H r := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
    have hr := hr
    change
      (ρ⁻¹ * r) ^ (-(1 + α)) *
          abkCutoffSelfConvolution ζ (abkRadialPoint d ((ρ⁻¹ * r)⁻¹)) =
        ρ ^ (1 + α) *
          (r ^ (-(1 + α)) *
            abkCutoffSelfConvolution ζ (abkRadialPoint d (ρ * r⁻¹)))
    rw [Real.mul_rpow (inv_nonneg.mpr hρ.le) hr.le, Real.inv_rpow hρ.le, Real.rpow_neg hρ.le,
      inv_inv]
    conv_lhs => arg 2; arg 2; arg 2; equals ρ * r⁻¹ => field_simp
    ring
  have hInt := integral_congr_ae hpoint
  rw [integral_const_mul] at hInt
  have hscale_ne :=
    (Real.rpow_pos_of_pos hρ (1 + α)).ne'
  conv_rhs => lhs; equals (ρ ^ (1 + α))⁻¹ * ρ =>
    symm
    rw [Real.rpow_add hρ 1 α, Real.rpow_one, Real.rpow_neg hρ.le]
    field_simp
  rw [mul_assoc]
  conv_rhs => rhs; equals (∫ r in Set.Ioi 0, G (ρ⁻¹ * r) ∂volume) =>
    symm
    simpa [G, abkMAlphaInv, smul_eq_mul, hρ.ne'] using integral_comp_mul_left_Ioi G 0 (inv_pos.mpr hρ)
  grind

/-- Full vector form of the ABK power-decomposition integral. -/
theorem abk_powerDecomposition_integral_eq {d : Nat} (hd : 0 < d)
    (ζ : ABKCutoff d) (α : ℝ) {x : Vec d} (hx : 0 < euclideanNorm x) :
    (∫ r in Set.Ioi 0,
        r ^ (-(1 + d + α)) *
          abkScaledCutoffSelfConvolution ζ r x
        ∂volume) =
      euclideanNorm x ^ (-α) * abkMAlphaInv ζ α := by
  rw [← abkMAlphaInv_radial_scale ζ α hx]
  refine integral_congr_ae ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
  have hr_pos := hr
  have hinv_nonneg := inv_nonneg.mpr hr_pos.le
  have hnorm :
      euclideanNorm (r⁻¹ • x) =
        euclideanNorm (abkRadialPoint d (euclideanNorm x * r⁻¹)) := by
    rw [euclideanNorm_inv_smul, abs_of_nonneg hinv_nonneg,
      euclideanNorm_abkRadialPoint_of_nonneg hd (mul_nonneg (euclideanNorm_nonneg x) hinv_nonneg)]
    ring
  conv_lhs => equals r ^ (-(1 + α)) * abkCutoffSelfConvolution ζ (r⁻¹ • x) =>
    rw [abkScaledCutoffSelfConvolution_eq_pow_mul ζ hr_pos x]
    have hpow :
        r ^ (-(1 + d + α)) * r ^ d = r ^ (-(1 + α)) := by
      rw [show r ^ d = r ^ (d : ℝ) by
        simp, ← Real.rpow_add hr_pos]
      congr 1
      ring
    grind
  rw [abkCutoffSelfConvolution_radial ζ hnorm]

/-!
# GaussianFields.LogCorrelated/ABK/MAlpha

Port of the corresponding GaussianFields source module.
-/

/-- Finite-interval integral of `t^(α-1)`. -/
theorem integral_interval_rpow_sub_one {α a b : ℝ} (hα : 0 < α) :
    (∫ t in a..b, t ^ (α - 1) ∂volume) =
      (b ^ α - a ^ α) / α := by
  rw [integral_rpow (Or.inl (by linarith : -1 < α - 1))]
  ring_nf

/-- Uniform bound for an Abel-density interval integral. -/
theorem abs_alpha_mul_integral_interval_rpow_mul_le {α a b C : ℝ}
    {F : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b)
    (hbound : ∀ t ∈ Set.Ioc a b, |F t| ≤ C) :
    |α * ∫ t in a..b, t ^ (α - 1) * F t ∂(volume : Measure ℝ)| ≤
      C * (b ^ α - a ^ α) := by
  have hbound_ae :
      ∀ᵐ t : ℝ, t ∈ Set.Ioc a b →
        ‖t ^ (α - 1) * F t‖ ≤ C * t ^ (α - 1) := by
    filter_upwards with t ht
    have hpow_nonneg := Real.rpow_nonneg (lt_of_le_of_lt ha ht.1).le (α - 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nonneg]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (hbound t ht) hpow_nonneg) ?_
    ring
  refine le_of_le_of_eq (b := α * ∫ t in a..b, C * t ^ (α - 1) ∂volume) ?_ ?_
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le hab hbound_ae ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C)) hα.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hα]
  trans α * (C * ((b ^ α - a ^ α) / α))
  · rw [intervalIntegral.integral_const_mul, integral_interval_rpow_sub_one hα]
  field_simp

/-- Abel-error estimate: if `F` is uniformly small near zero and bounded on `(0,A]`, then
`α ∫₀ᴬ t^(α-1) F(t) dt → 0` as `α → 0+`. -/
theorem tendsto_alpha_mul_integral_interval_rpow_mul_zero {A B : ℝ}
    {F : ℝ → ℝ} (hA : 0 < A)
    (hsmall : ∀ ε > 0, ∃ δ, 0 < δ ∧ δ ≤ A ∧ ∀ t ∈ Set.Ioc 0 δ, |F t| ≤ ε)
    (hbound : ∀ t ∈ Set.Ioc 0 A, |F t| ≤ B)
    (hint : ∀ α : ℝ, 0 < α →
      IntervalIntegrable (fun t => t ^ (α - 1) * F t)
        volume 0 A) :
    Tendsto
      (fun α =>
        α * ∫ t in 0..A, t ^ (α - 1) * F t ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / 4
  have hη_pos : 0 < η := by positivity
  rcases hsmall η hη_pos with ⟨δ, hδ_pos, hδ_le, hδ_small⟩
  have hδ_nonneg : 0 ≤ δ := hδ_pos.le
  have hA_tendsto :
      Tendsto (fun α : ℝ => A ^ α) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h :=
      Real.continuousAt_const_rpow (a := A) (b := 0) hA.ne'
    simpa using h.mono_left nhdsWithin_le_nhds
  have hδ_tendsto :
      Tendsto (fun α : ℝ => δ ^ α) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h :=
      Real.continuousAt_const_rpow (a := δ) (b := 0) hδ_pos.ne'
    simpa using h.mono_left nhdsWithin_le_nhds
  have hnear_tendsto :
      Tendsto (η * δ ^ ·) (𝓝[>] (0 : ℝ)) (𝓝 η) := by
    simpa using hδ_tendsto.const_mul η
  have htail_eventually :=
    Metric.tendsto_nhds.mp (by simpa using (hA_tendsto.sub hδ_tendsto).const_mul B) (ε / 2) (by positivity)
  have hnear_eventually :
      ∀ᶠ α : ℝ in 𝓝[>] 0, η * δ ^ α < ε / 2 :=
    hnear_tendsto.eventually (Iio_mem_nhds (by dsimp [η]; linarith))
  filter_upwards [self_mem_nhdsWithin, htail_eventually, hnear_eventually] with
    α hα_pos htail hnear
  have hα := hα_pos
  have hInt0A := hint α hα
  have hIntδA :
      IntervalIntegrable (fun t => t ^ (α - 1) * F t)
        volume δ A := hInt0A.mono_set
      (Set.uIcc_subset_uIcc
        (by rw [Set.mem_uIcc]; grind)
        (by simp))
  have hmain :
      |α * ∫ t in 0..A, t ^ (α - 1) * F t ∂volume| < ε := by
    calc
      |α * ∫ t in 0..A, t ^ (α - 1) * F t ∂volume|
          = |α * ∫ t in 0..δ, t ^ (α - 1) * F t ∂volume +
              α * ∫ t in δ..A, t ^ (α - 1) * F t ∂volume| := by
            conv_lhs => arg 1; arg 2; equals (∫ t in 0..δ, t ^ (α - 1) * F t ∂volume) +
              ∫ t in δ..A, t ^ (α - 1) * F t ∂volume =>
              rw [← intervalIntegral.integral_add_adjacent_intervals (hInt0A.mono_set
                (Set.uIcc_subset_uIcc
                  (by simp)
                  (by rw [Set.mem_uIcc]; grind))) hIntδA]
            ring_nf
      _ ≤ |α * ∫ t in 0..δ, t ^ (α - 1) * F t ∂volume| +
            |α * ∫ t in δ..A, t ^ (α - 1) * F t ∂volume| :=
            abs_add_le _ _
      _ ≤ η * δ ^ α + B * (A ^ α - δ ^ α) :=
            add_le_add (by
              have h :=
                abs_alpha_mul_integral_interval_rpow_mul_le
                 
                  hα (by norm_num) hδ_pos.le hδ_small
              have hzero : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα.ne'
              simpa [hzero] using h) (abs_alpha_mul_integral_interval_rpow_mul_le
             
              hα hδ_nonneg hδ_le (fun t ht => hbound t ⟨hδ_pos.trans ht.1, ht.2⟩))
      _ ≤ η * δ ^ α + |B * (A ^ α - δ ^ α)| :=
            by
              bound
      _ < ε / 2 + ε / 2 := add_lt_add hnear (by simpa using htail)
      _ = ε := by ring
  simpa using hmain

/-- Abel limit on a finite interval for a function continuous at the lower endpoint, stated in
terms of the small-neighborhood and bounded-error estimates used by the ABK self-convolution. -/
theorem tendsto_alpha_mul_integral_interval_rpow {A B : ℝ} {F : ℝ → ℝ}
    (hA : 0 < A)
    (hsmall :
      ∀ ε > 0, ∃ δ, 0 < δ ∧ δ ≤ A ∧
        ∀ t ∈ Set.Ioc 0 δ, |F t - F 0| ≤ ε)
    (hbound : ∀ t ∈ Set.Ioc 0 A, |F t - F 0| ≤ B)
    (hint : ∀ α : ℝ, 0 < α →
      IntervalIntegrable (fun t => t ^ (α - 1) * (F t - F 0))
        volume 0 A) :
    Tendsto
      (fun α =>
        α * ∫ t in 0..A, t ^ (α - 1) * F t ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := by
  let G : ℝ → ℝ := (F · - F 0)
  have herror :
      Tendsto
        (fun α =>
          α * ∫ t in 0..A, t ^ (α - 1) * G t ∂volume)
        (𝓝[>] 0) (𝓝 0) :=
    tendsto_alpha_mul_integral_interval_rpow_mul_zero
      hA hsmall hbound hint
  have hA_ne := hA.ne'
  have hA_tendsto :
      Tendsto (A ^ ·) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (Real.continuousAt_const_rpow (b := 0) hA_ne).mono_left nhdsWithin_le_nhds
  have hsum := herror.add (by simpa using hA_tendsto.const_mul (F 0))
  have hsum' :
      Tendsto
        (fun α =>
          α * ∫ t in 0..A, t ^ (α - 1) * G t ∂volume +
            F 0 * A ^ α)
        (𝓝[>] 0) (𝓝 (F 0)) := by
    simpa using hsum
  refine hsum'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα_mem
  have hα : 0 < α := hα_mem
  have hG_int := hint α hα
  have hrpow_int :
      IntervalIntegrable (· ^ (α - 1))
        volume 0 A :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
  have hconst_int :=
    hrpow_int.const_mul (F 0)
  symm
  trans α * ∫ t in 0..A,
    (t ^ (α - 1) * G t + F 0 * t ^ (α - 1)) ∂volume
  · grind
  rw [intervalIntegral.integral_add hG_int hconst_int, intervalIntegral.integral_const_mul,
    integral_interval_rpow_sub_one hα, Real.zero_rpow hα.ne']
  field_simp; ring

/-- At radial parameter zero, the self-convolution profile is `M_0`. -/
theorem abkCutoffSelfConvolution_radialProfile_zero {d : Nat}
    (ζ : ABKCutoff d) :
    abkCutoffSelfConvolution ζ (abkRadialPoint d 0) = abkM0 ζ := by
  rw [show abkRadialPoint d 0 = 0 by
    ext i
    simp [abkRadialPoint],
    abkCutoffSelfConvolution_zero]

/-- The Abel limit for the ABK radial self-convolution profile on `(0,2]`. -/
theorem tendsto_alpha_mul_integral_Ioc_two_abkSelfConvolution {d : Nat}
    (ζ : ABKCutoff d) :
    Tendsto
      (fun α =>
        α * ∫ t in Set.Ioc 0 2,
          t ^ (α - 1) * abkCutoffSelfConvolution ζ (abkRadialPoint d t)
          ∂volume)
      (𝓝[>] 0) (𝓝 (abkM0 ζ)) := by
  let F : ℝ → ℝ := fun t => abkCutoffSelfConvolution ζ (abkRadialPoint d t)
  /- The radial self-convolution profile is continuous. -/
  have hF_cont : Continuous F := (continuous_abkCutoffSelfConvolution ζ).comp (by
    refine continuous_pi ?_
    intro i
    by_cases hi : (i : Nat) = 0
    · simp only [abkRadialPoint, ite_eq_left hi]
      continuity
    · simpa [abkRadialPoint, hi] using continuous_const)
  have hF0 : F 0 = abkM0 ζ := abkCutoffSelfConvolution_radialProfile_zero ζ
  let H : ℝ → ℝ := fun t => |F t - F 0|
  have hH_cont : Continuous H := (hF_cont.sub continuous_const).abs
  have hBdd : BddAbove (H '' Set.Icc 0 2) :=
    isCompact_Icc.bddAbove_image hH_cont.continuousOn
  rcases hBdd with ⟨B, hB⟩
  have hsmall :
      ∀ ε > 0, ∃ δ, 0 < δ ∧ δ ≤ 2 ∧
        ∀ t ∈ Set.Ioc 0 δ, |F t - F 0| ≤ ε := by
    intro ε hε
    rcases (Metric.tendsto_nhdsWithin_nhds.mp (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)) ε hε with
      ⟨δ₀, hδ₀_pos, hδ₀⟩
    refine ⟨min (δ₀ / 2) 2, ?_, min_le_right _ _, ?_⟩
    · exact lt_min (half_pos hδ₀_pos) (by norm_num)
    · intro t ht
      have hf := hδ₀ ht.1 (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
        refine lt_of_le_of_lt ht.2 ?_
        refine lt_of_le_of_lt (min_le_left _ _) ?_
        linarith)
      exact le_of_lt (by assumption)
  have hint : ∀ α : ℝ, 0 < α →
      IntervalIntegrable (fun t => t ^ (α - 1) * (F t - F 0))
        volume 0 2 := by
    intro α hα
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn (hF_cont.sub continuous_const).continuousOn
  have hlim :=
    tendsto_alpha_mul_integral_interval_rpow
      (by norm_num)
      hsmall (by
        intro t ht
        exact hB ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩) hint
  have hlim' := hlim
  simp [hF0] at hlim'
  refine hlim'.congr' ?_
  filter_upwards with α
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]

/-- The Appendix A limit `α M_α^{-1} → M_0`. -/
theorem tendsto_alpha_mul_abkMAlphaInv {d : Nat} (hd : 0 < d)
    (ζ : ABKCutoff d) :
    Tendsto (fun α => α * abkMAlphaInv ζ α)
      (𝓝[>] 0) (𝓝 (abkM0 ζ)) := by
  refine (tendsto_alpha_mul_integral_Ioc_two_abkSelfConvolution ζ).congr' ?_
  filter_upwards with α
  congr 1
  symm
  rw [abkMAlphaInv_eq_integral_rpow_selfConvolution ζ α]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi ?_ ?_
  · exact Set.Ioc_subset_Ioi_self
  · intro t ht
    rw [abkCutoffSelfConvolution_radial_eq_zero_of_two_lt hd ζ (lt_of_not_ge (by
      intro ht_le
      exact ht.2 ⟨ht.1, ht_le⟩)), mul_zero]

/-- Scalar logarithmic limit used in the covariance computation:
`(ρ^{-α} - 1) / α → -log ρ` as `α → 0+`. -/
theorem tendsto_rpow_neg_sub_one_div_nhdsGT_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun α => (ρ ^ (-α) - 1) / α)
      (𝓝[>] 0) (𝓝 (-Real.log ρ)) := by
  have hderiv : HasDerivAt (fun α : ℝ => ρ ^ (-α)) (-Real.log ρ) 0 := by
    simpa [Real.rpow_zero] using (hasDerivAt_neg' 0).const_rpow hρ
  refine (hderiv.tendsto_slope_zero.mono_left (by
    refine nhdsWithin_mono _ ?_
    intro x hx
    simp [hx.ne'])).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  rw [zero_add, neg_zero, Real.rpow_zero]
  ring

/-!
# GaussianFields.LogCorrelated/ABK/LogLimit

Port of the corresponding GaussianFields source module.
-/

/-- The logarithmic covariance kernel appearing in Appendix A. -/
def abkLogCovarianceKernel {d : Nat} (x y : Vec d) : ℝ :=
  -Real.log (euclideanNorm (x - y))

/-- Pointwise Riesz-kernel-to-log limit away from the diagonal. -/
theorem tendsto_euclideanNorm_rpow_neg_sub_one_div_nhdsGT_zero {d : Nat}
    {x y : Vec d} (hxy : x ≠ y) :
    Tendsto
      (fun α => (euclideanNorm (x - y) ^ (-α) - 1) / α)
      (𝓝[>] 0) (𝓝 (abkLogCovarianceKernel x y)) := by
  simpa [abkLogCovarianceKernel] using
    tendsto_rpow_neg_sub_one_div_nhdsGT_zero
      (abkEuclideanNorm_pos_of_ne_zero (by
        intro hzero
        exact hxy (sub_eq_zero.mp hzero)))

/-!
# GaussianFields.LogCorrelated/ABK/KernelPairing

Port of the corresponding GaussianFields source module.
-/

/-- Product-measure kernel pairing against two ABK test functions. -/
def abkKernelPairing {d : Nat} (ψ φ : MeanZeroTestFunction d)
    (K : Vec d → Vec d → ℝ) : ℝ :=
  ∫ p : Vec d × Vec d,
    ψ p.1 * φ p.2 * K p.1 p.2
    ∂((volume : Measure (Vec d)).prod (volume : Measure (Vec d)))

/-- The constant-kernel product integrand is integrable for compact mean-zero test functions. -/
theorem integrable_abkKernelPairing_const_one {d : Nat}
    (ψ φ : MeanZeroTestFunction d) :
    Integrable
      (fun p => ψ p.1 * φ p.2 * 1)
      (volume.prod volume) := by
  simpa using ψ.integrable.mul_prod φ.integrable

/-- The Riesz kernel `|x-y|^{-α}` used in Appendix A's Abel regularization. -/
def abkRieszKernel {d : Nat} (α : ℝ) (x y : Vec d) : ℝ :=
  (euclideanNorm (x - y)) ^ (-α)

/-- Product-measure pairing with the Riesz kernel. -/
def abkRieszPairing {d : Nat}
    (ψ φ : MeanZeroTestFunction d) (α : ℝ) : ℝ :=
  abkKernelPairing ψ φ (abkRieszKernel α)

/-- The centered Riesz slope `( |x-y|^{-α} - 1 ) / α`. -/
def abkCenteredRieszSlopeKernel {d : Nat} (α : ℝ) (x y : Vec d) : ℝ :=
  ((euclideanNorm (x - y)) ^ (-α) - 1) / α

/-- The centered Riesz difference `|x-y|^{-α} - 1`. -/
def abkCenteredRieszDifferenceKernel {d : Nat} (α : ℝ) (x y : Vec d) : ℝ :=
  (euclideanNorm (x - y)) ^ (-α) - 1

/-- Product-measure pairing with the centered Riesz slope kernel. -/
def abkCenteredRieszSlopePairing {d : Nat}
    (ψ φ : MeanZeroTestFunction d) (α : ℝ) : ℝ :=
  abkKernelPairing ψ φ (abkCenteredRieszSlopeKernel α)

/-- Product-measure pairing with the centered Riesz difference kernel. -/
def abkCenteredRieszDifferencePairing {d : Nat}
    (ψ φ : MeanZeroTestFunction d) (α : ℝ) : ℝ :=
  abkKernelPairing ψ φ (abkCenteredRieszDifferenceKernel α)

/-- Product-measure pairing with the logarithmic covariance kernel. -/
def abkLogCovariancePairing {d : Nat}
    (ψ φ : MeanZeroTestFunction d) : ℝ :=
  abkKernelPairing ψ φ abkLogCovarianceKernel

/-- Mean-zero cancellation identifies the Riesz pairing with its centered-difference version. -/
theorem abkCenteredRieszDifferencePairing_eq_rieszPairing {d : Nat}
    (ψ φ : MeanZeroTestFunction d) (α : ℝ)
    (hR :
      Integrable
        (fun p => ψ p.1 * φ p.2 * abkRieszKernel α p.1 p.2)
        (volume.prod volume)) :
    abkCenteredRieszDifferencePairing ψ φ α = abkRieszPairing ψ φ α := by
  let μ :=
    (volume : Measure (Vec d)).prod (volume : Measure (Vec d))
  unfold abkCenteredRieszDifferencePairing abkRieszPairing abkKernelPairing
  trans ∫ p : Vec d × Vec d,
    (ψ p.1 * φ p.2 * abkRieszKernel α p.1 p.2) -
      (ψ p.1 * φ p.2 * 1) ∂μ
  · refine integral_congr_ae ?_
    filter_upwards with p
    simp [abkCenteredRieszDifferenceKernel, abkRieszKernel]
    ring
  rw [integral_sub hR (integrable_abkKernelPairing_const_one ψ φ), show (∫ p : Vec d × Vec d, ψ p.1 * φ p.2 * 1 ∂μ) = 0 by
    /- Mean-zero test functions annihilate the constant kernel in product-measure pairing form. -/
    change abkKernelPairing ψ φ (fun _ _ => 1) = 0
    simp [abkKernelPairing, integral_prod_mul, ψ.integral_eq_zero, zero_mul],
    sub_zero]

/-- The diagonal is null for product Lebesgue measure in positive dimension. -/
theorem ae_fst_ne_snd_volume_prod {d : Nat} (hd : 0 < d) :
    ∀ᵐ p : Vec d × Vec d
      ∂volume.prod volume,
      p.1 ≠ p.2 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let μ : Measure (Vec d) := volume
  rw [Measure.ae_prod_iff_ae_ae (by measurability)]
  refine Filter.Eventually.of_forall ?_
  intro x
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := μ) x)] with y hy
  exact (hy ·.symm)

/-- A.e. pointwise limit of the centered Riesz slope kernel pairing integrand. -/
theorem ae_tendsto_abkCenteredRieszSlopeKernel_integrand {d : Nat} (hd : 0 < d)
    (ψ φ : MeanZeroTestFunction d) :
    ∀ᵐ p : Vec d × Vec d
      ∂volume.prod volume,
      Tendsto
        (ψ p.1 * φ p.2 * abkCenteredRieszSlopeKernel · p.1 p.2)
        (𝓝[>] 0)
        (𝓝 (ψ p.1 * φ p.2 * abkLogCovarianceKernel p.1 p.2)) := by
  filter_upwards [ae_fst_ne_snd_volume_prod hd] with p hp_ne
  simpa [abkCenteredRieszSlopeKernel, mul_assoc] using
    (tendsto_euclideanNorm_rpow_neg_sub_one_div_nhdsGT_zero
      hp_ne).const_mul (ψ p.1 * φ p.2)

/-- Combining dominated convergence for the centered slopes with `α M_α^{-1} → M_0` gives the
ABK centered Riesz pairing limit. -/
theorem tendsto_abkMAlphaInv_mul_centeredRieszDifferencePairing_of_dominated {d : Nat}
    (hd : 0 < d) (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d)
    (bound : Vec d × Vec d → ℝ)
    (hmeas :
      ∀ᶠ α : ℝ in 𝓝[>] 0,
        AEStronglyMeasurable
          (fun p =>
            ψ p.1 * φ p.2 * abkCenteredRieszSlopeKernel α p.1 p.2)
          (volume.prod volume))
    (hbound :
      ∀ᶠ α : ℝ in 𝓝[>] 0,
        ∀ᵐ p : Vec d × Vec d
          ∂volume.prod volume,
          ‖ψ p.1 * φ p.2 * abkCenteredRieszSlopeKernel α p.1 p.2‖ ≤ bound p)
    (hbound_int :
      Integrable bound (volume.prod volume)) :
    Tendsto
      (fun α =>
        abkMAlphaInv ζ α * abkCenteredRieszDifferencePairing ψ φ α)
      (𝓝[>] 0)
      (𝓝 (abkM0 ζ * abkLogCovariancePairing ψ φ)) := by
  /- Dominated convergence for the ABK centered Riesz slope pairings.  The concrete majorant is
the remaining local-integrability estimate near the diagonal. -/
  have tendsto_abkCenteredRieszSlopePairing_of_dominated :
      Tendsto (abkCenteredRieszSlopePairing ψ φ)
        (𝓝[>] 0) (𝓝 (abkLogCovariancePairing ψ φ)) := by
    exact tendsto_integral_filter_of_dominated_convergence
      bound hmeas hbound hbound_int
      (ae_tendsto_abkCenteredRieszSlopeKernel_integrand hd ψ φ)
  refine ((tendsto_alpha_mul_abkMAlphaInv hd ζ).mul (tendsto_abkCenteredRieszSlopePairing_of_dominated)).congr' ?_
  filter_upwards with α
  conv_rhs => rhs; equals α * abkCenteredRieszSlopePairing ψ φ α =>
    unfold abkCenteredRieszDifferencePairing abkCenteredRieszSlopePairing
      abkKernelPairing abkCenteredRieszDifferenceKernel abkCenteredRieszSlopeKernel
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards with p
    by_cases hα : α = 0
    · simp [hα]
    · field_simp
  ring

/-!
# GaussianFields.LogCorrelated/ABK/RegularizedCovariance

Port of the corresponding GaussianFields source module.
-/

/-- For fixed `x`, the α-regularized ABK self-convolution kernel paired against a test function is
the corresponding Riesz-kernel pairing multiplied by `M_α^{-1}`. -/
theorem integral_abkPowerDecomposition_kernel_eq_riesz_pairing {d : Nat}
    (hd : 0 < d) (ζ : ABKCutoff d) (φ : MeanZeroTestFunction d)
    (α : ℝ) (x : Vec d) :
    (∫ z : Vec d,
        φ z *
          (∫ r in Set.Ioi 0,
            r ^ (-(1 + d + α)) *
              abkScaledCutoffSelfConvolution ζ r (x - z)
            ∂volume)
        ∂volume) =
      abkMAlphaInv ζ α *
        (∫ z : Vec d,
          φ z * euclideanNorm (x - z) ^ (-α)
          ∂volume) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hzne : ∀ᵐ z : Vec d ∂volume, z ≠ x := by
    filter_upwards [(compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure (Vec d))) x))] with z hz
    simpa using hz
  trans ∫ z : Vec d,
    abkMAlphaInv ζ α *
      (φ z * euclideanNorm (x - z) ^ (-α))
    ∂volume
  · trans ∫ z : Vec d,
      φ z * (euclideanNorm (x - z) ^ (-α) * abkMAlphaInv ζ α)
      ∂volume
    · refine integral_congr_ae ?_
      filter_upwards [hzne] with z hz_ne
      rw [abk_powerDecomposition_integral_eq hd ζ α
        (abkEuclideanNorm_pos_of_ne_zero (by
          intro hzero
          exact hz_ne (Eq.symm (sub_eq_zero.mp hzero))))]
    refine integral_congr_ae ?_
    filter_upwards with z
    ring
  rw [integral_const_mul]

/-- Test-function pairing form of the α-regularized ABK power decomposition. -/
theorem integral_integral_abkPowerDecomposition_kernel_eq_riesz_pairing {d : Nat}
    (hd : 0 < d) (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d)
    (α : ℝ) :
    (∫ x : Vec d,
        ψ x *
          (∫ z : Vec d,
            φ z *
              (∫ r in Set.Ioi 0,
                r ^ (-(1 + d + α)) *
                  abkScaledCutoffSelfConvolution ζ r (x - z)
                ∂volume)
            ∂volume)
        ∂volume) =
      abkMAlphaInv ζ α *
        (∫ x : Vec d,
          ψ x *
            (∫ z : Vec d,
              φ z * euclideanNorm (x - z) ^ (-α)
              ∂volume)
          ∂volume) := by
  trans ∫ x : Vec d,
    ψ x *
      (abkMAlphaInv ζ α *
        (∫ z : Vec d,
          φ z * euclideanNorm (x - z) ^ (-α)
          ∂volume))
    ∂volume
  · refine integral_congr_ae ?_
    filter_upwards with x
    rw [integral_abkPowerDecomposition_kernel_eq_riesz_pairing hd ζ φ α x]
  trans ∫ x : Vec d,
    abkMAlphaInv ζ α *
      (ψ x *
        (∫ z : Vec d,
          φ z * euclideanNorm (x - z) ^ (-α)
          ∂volume))
    ∂volume
  · grind
  rw [integral_const_mul]

/-!
# GaussianFields.LogCorrelated/ABK/SpatialFubini

Port of the corresponding GaussianFields source module.
-/

/-- Pairing a fixed-scale ABK spatial convolution against a compactly supported continuous
function allows the convolution integral to be swapped by Fubini. -/
theorem integral_abkSpatialConvolution_mul_eq_integral_integral {d : Nat}
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) (r : ℝ)
    {F : Vec d → ℝ} (hF_cont : Continuous F) (hF_cs : HasCompactSupport F) :
    (∫ y : Vec d, abkSpatialConvolution ζ ψ r y * F y
        ∂volume) =
      ∫ x : Vec d,
        ψ x *
          (∫ y : Vec d, abkScaledCutoff ζ r (y - x) * F y
            ∂volume)
        ∂volume := by
  let G : Vec d → Vec d → ℝ := fun y x =>
    (abkScaledCutoff ζ r (y - x) * ψ x) * F y
  have hG_cont : Continuous (Function.uncurry G) := by
    have hsub : Continuous (fun p : Vec d × Vec d => p.1 - p.2) :=
      continuous_fst.sub continuous_snd
    exact ((ζ.continuous.comp ((continuous_const_smul (r⁻¹)).comp hsub)).mul (ψ.continuous.comp continuous_snd)).mul (hF_cont.comp continuous_fst)
  trans ∫ y : Vec d, ∫ x : Vec d, G y x ∂volume
    ∂volume
  · refine integral_congr_ae ?_
    filter_upwards with y
    unfold abkSpatialConvolution
    rw [integral_mul_const]
  rw [MeasureTheory.integral_integral_swap_of_hasCompactSupport hG_cont (by
    /- Compact support for the two-variable integrand used to pair an ABK spatial convolution
against a compactly supported test function. -/
    have hasCompactSupport_abkSpatialConvolution_pair_integrand :
        HasCompactSupport
          (Function.uncurry
            (fun y x =>
              (abkScaledCutoff ζ r (y - x) * ψ x) * F y)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hF_cs.isCompact.prod ψ.hasCompactSupport.isCompact) ?_
      intro p hp
      exact ⟨subset_tsupport F (by
        intro hzero
        exact hp (by simp [Function.uncurry, hzero])), subset_tsupport ψ (by
        intro hzero
        exact hp (by simp [Function.uncurry, hzero]))⟩
    simpa [G] using
      hasCompactSupport_abkSpatialConvolution_pair_integrand)]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with y
  ring

/-- Pairing a translated scaled cutoff against a fixed-scale ABK spatial convolution collapses to
the scaled cutoff self-convolution. -/
theorem integral_abkScaledCutoff_mul_abkSpatialConvolution_eq_selfConvolution_integral
    {d : Nat} (ζ : ABKCutoff d) (φ : MeanZeroTestFunction d) {r : ℝ}
    (hr : r ≠ 0) (x : Vec d) :
    (∫ y : Vec d,
        abkScaledCutoff ζ r (y - x) * abkSpatialConvolution ζ φ r y
        ∂volume) =
      ∫ z : Vec d,
        φ z * abkScaledCutoffSelfConvolution ζ r (x - z)
        ∂volume := by
  let F : Vec d → ℝ := fun y => abkScaledCutoff ζ r (y - x)
  have hF_cs : HasCompactSupport F := by
    simpa [F, Function.comp_def] using (hasCompactSupport_abkScaledCutoff ζ hr).comp_homeomorph (Homeomorph.subRight x)
  have hswap :=
    integral_abkSpatialConvolution_mul_eq_integral_integral
      (ζ := ζ) (ψ := φ) (r := r) ((continuous_abkScaledCutoff ζ r).comp (continuous_id.sub continuous_const)) hF_cs
  trans ∫ y : Vec d, abkSpatialConvolution ζ φ r y * F y
    ∂volume
  · refine integral_congr_ae ?_
    filter_upwards with y
    ring
  refine Eq.trans hswap ?_
  refine integral_congr_ae ?_
  filter_upwards with z
  congr 1
  dsimp [F]
  calc
    (∫ y : Vec d,
        abkScaledCutoff ζ r (y - z) * abkScaledCutoff ζ r (y - x)
        ∂volume)
        = ∫ y : Vec d,
            abkScaledCutoff ζ r (x - y) * abkScaledCutoff ζ r (z - y)
            ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards with y
          rw [show y - z = -(z - y) by
            ext i
            simp only [Pi.sub_apply, Pi.neg_apply]
            ring, show y - x = -(x - y) by
            ext i
            simp only [Pi.sub_apply, Pi.neg_apply]
            ring,
            abkScaledCutoff_neg, abkScaledCutoff_neg]
          ring
    _ = abkScaledCutoffSelfConvolution ζ r (x - z) := integral_abkScaledCutoff_mul_abkScaledCutoff_sub_eq_selfConvolution
            ζ r x z

/-- Fixed-scale spatial covariance identity: the `L²` inner product of two ABK spatial
convolutions is the double integral against the scaled cutoff self-convolution. -/
theorem integral_abkSpatialConvolution_mul_abkSpatialConvolution_eq_selfConvolution_integral
    {d : Nat} (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) {r : ℝ}
    (hr : 0 < r) :
    (∫ y : Vec d,
        abkSpatialConvolution ζ ψ r y * abkSpatialConvolution ζ φ r y
        ∂volume) =
      ∫ x : Vec d,
        ψ x *
          (∫ z : Vec d,
            φ z * abkScaledCutoffSelfConvolution ζ r (x - z)
            ∂volume)
        ∂volume := by
  refine Eq.trans (integral_abkSpatialConvolution_mul_eq_integral_integral
    (ζ := ζ) (ψ := ψ) (r := r) (continuous_abkSpatialConvolution ζ φ hr.ne') (hasCompactSupport_abkSpatialConvolution ζ φ hr)) ?_
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [integral_abkScaledCutoff_mul_abkSpatialConvolution_eq_selfConvolution_integral
    ζ φ hr.ne' x]

end GaussianFields

namespace GaussianFields

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

/-!
# GaussianFields.LogCorrelated/ABK/Covariance

Port of the corresponding GaussianFields source module.
-/

/-- The canonically normalized ABK product kernel is in `L²`. -/
theorem memLp_abkLogKernelProd_canonical {d : Nat} (hd : 0 < d)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) :
    MemLp (abkLogKernelProd (abkNormalization ζ) ζ ψ) 2
      volume :=
  memLp_abkLogKernelProd_of_abk_estimates hd

/-- The canonically normalized ABK log-correlated field evaluation. -/
def abkLogCorrelatedFieldL2Canonical {d : Nat} (hd : 0 < d)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) :
    Lp ℝ 2 (scaleSpaceWhiteNoiseMeasure d) :=
  abkLogCorrelatedFieldL2 (abkNormalization ζ) ζ ψ
    (memLp_abkLogKernelProd_canonical hd ζ ψ)

/-- Canonical covariance after the fixed-scale spatial Fubini rearrangement.  The spatial section
is the double integral against the scaled cutoff self-convolution. -/
theorem covariance_abkLogCorrelatedFieldL2Canonical_eq_scale_selfConvolution_integral
    {d : Nat} (hd : 0 < d) (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) :
    cov[abkLogCorrelatedFieldL2Canonical hd ζ ψ,
        abkLogCorrelatedFieldL2Canonical hd ζ φ;
        scaleSpaceWhiteNoiseMeasure d] =
      ∫ r : ℝ,
        if 0 < r then
          abkNormalizationRadicand ζ * r ^ (-((d : ℝ) + 1)) *
            (∫ x : Vec d,
              ψ x *
                (∫ z : Vec d,
                  φ z * abkScaledCutoffSelfConvolution ζ r (x - z)
                  ∂volume)
              ∂volume)
        else
          0 := by
  unfold abkLogCorrelatedFieldL2Canonical
  rw [covariance_abkLogCorrelatedFieldL2_eq_prod_integral]
  have hprod_int :
      Integrable
        (fun p =>
          abkLogKernelProd (abkNormalization ζ) ζ ψ p *
            abkLogKernelProd (abkNormalization ζ) ζ φ p)
        volume := by
    exact (memLp_abkLogKernelProd_canonical hd ζ ψ).integrable_mul (memLp_abkLogKernelProd_canonical hd ζ φ)
  rw [Measure.volume_eq_prod] at hprod_int ⊢
  rw [integral_prod _ hprod_int]
  refine integral_congr_ae ?_
  filter_upwards with r
  by_cases hr : 0 < r
  · have abkNormalization_sq : abkNormalization ζ ^ 2 = abkNormalizationRadicand ζ := Real.sq_sqrt (abkNormalizationRadicand_nonneg ζ)
    conv_lhs => equals abkNormalization ζ ^ 2 * r ^ (-((d : ℝ) + 1)) *
      (∫ y : Vec d,
        abkSpatialConvolution ζ ψ r y *
          abkSpatialConvolution ζ φ r y
        ∂volume) =>
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with y
      rw [abkLogKernelProd_mul, ite_eq_left hr]
    rw [integral_abkSpatialConvolution_mul_abkSpatialConvolution_eq_selfConvolution_integral
      ζ ψ φ hr,
      abkNormalization_sq, ite_eq_left hr]
  · trans 0
    · refine integral_eq_zero_of_ae ?_
      filter_upwards with y
      rw [abkLogKernelProd_mul, ite_eq_right hr]
      simp
    rw [ite_eq_right hr]

/-!
# GaussianFields.LogCorrelated/ABK/TestFunctionAlgebra

Port of the corresponding GaussianFields source module.
-/

/-! ## Pointwise algebraic structure on mean-zero test functions -/

namespace MeanZeroTestFunction

instance {d : Nat} : Add (MeanZeroTestFunction d) where
  add ψ φ :=
    { toFun := fun x => ψ x + φ x
      continuous := ψ.continuous.add φ.continuous
      hasCompactSupport := ψ.hasCompactSupport.add φ.hasCompactSupport
      integrable := ψ.integrable.add φ.integrable
      memLp_two := ψ.memLp_two.add φ.memLp_two
      integral_eq_zero := by
        rw [integral_add ψ.integrable φ.integrable, ψ.integral_eq_zero,
          φ.integral_eq_zero, add_zero] }

instance {d : Nat} : SMul ℝ (MeanZeroTestFunction d) where
  smul c ψ :=
    { toFun := fun x => c • ψ.toFun x
      continuous := ψ.continuous.const_smul c
      hasCompactSupport := by
        have hfun : (fun x : Vec d => c • ψ.toFun x) =
            (fun _ : Vec d => c) • ψ.toFun := by
          funext x
          exact (Pi.smul_apply' x (fun _ : Vec d => c) ψ.toFun).symm
        rw [hfun]
        exact ψ.hasCompactSupport.smul_left (f := fun _ : Vec d => c)
      integrable := by
        simpa only [smul_eq_mul] using ψ.integrable.const_mul c
      memLp_two := ψ.memLp_two.const_smul c
      integral_eq_zero := by
        rw [integral_smul, ψ.integral_eq_zero, smul_zero] }

@[simp]
theorem smul_apply {d : Nat} (c : ℝ) (ψ : MeanZeroTestFunction d) (x : Vec d) :
    (c • ψ) x = c • ψ x := rfl

end MeanZeroTestFunction

/-! ## Linearity of the ABK spatial convolution -/

theorem abkSpatialConvolution_add {d : Nat} (ζ : ABKCutoff d)
    (ψ φ : MeanZeroTestFunction d) (r : ℝ) (y : Vec d) :
    abkSpatialConvolution ζ (ψ + φ) r y =
      abkSpatialConvolution ζ ψ r y + abkSpatialConvolution ζ φ r y := by
  unfold abkSpatialConvolution
  rw [← integral_add (integrable_abkSpatialConvolution_integrand ζ ψ r y)
    (integrable_abkSpatialConvolution_integrand ζ φ r y)]
  refine integral_congr_ae ?_
  filter_upwards with x
  exact mul_add _ _ _

theorem abkSpatialConvolution_smul {d : Nat} (ζ : ABKCutoff d) (c : ℝ)
    (ψ : MeanZeroTestFunction d) (r : ℝ) (y : Vec d) :
    abkSpatialConvolution ζ (c • ψ) r y = c * abkSpatialConvolution ζ ψ r y := by
  unfold abkSpatialConvolution
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp only [MeanZeroTestFunction.smul_apply, smul_eq_mul]
  ring

/-! ## Linearity of the deterministic ABK kernels -/

theorem abkLogKernelProd_add {d : Nat} (normalization : ℝ) (ζ : ABKCutoff d)
    (ψ φ : MeanZeroTestFunction d) :
    abkLogKernelProd normalization ζ (ψ + φ) =
      abkLogKernelProd normalization ζ ψ + abkLogKernelProd normalization ζ φ := by
  funext p
  by_cases hp : 0 < p.1
  · simp [abkLogKernelProd, hp, abkSpatialConvolution_add, mul_add]
  · simp [abkLogKernelProd, hp]

theorem abkLogKernelProd_smul {d : Nat} (normalization : ℝ) (ζ : ABKCutoff d)
    (c : ℝ) (ψ : MeanZeroTestFunction d) :
    abkLogKernelProd normalization ζ (c • ψ) =
      c • abkLogKernelProd normalization ζ ψ := by
  funext p
  by_cases hp : 0 < p.1
  · simp only [abkLogKernelProd, ite_eq_left hp, abkSpatialConvolution_smul,
      Pi.smul_apply, smul_eq_mul]
    ring
  · simp [abkLogKernelProd, hp]

/-! ## Linearity of the `L²` kernel vectors -/

theorem abkLogKernelLp_add {d : Nat} (normalization : ℝ) (ζ : ABKCutoff d)
    (ψ φ : MeanZeroTestFunction d)
    (hψ :
      MemLp (abkLogKernelProd normalization ζ ψ) 2
        volume)
    (hφ :
      MemLp (abkLogKernelProd normalization ζ φ) 2
        volume)
    (hsum :
      MemLp (abkLogKernelProd normalization ζ (ψ + φ)) 2
        volume) :
    abkLogKernelLp normalization ζ (ψ + φ) hsum =
      abkLogKernelLp normalization ζ ψ hψ +
        abkLogKernelLp normalization ζ φ hφ := by
  unfold abkLogKernelLp
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _
    (Filter.EventuallyEq.of_eq (by
        funext z
        simp [abkLogKernel, abkLogKernelProd_add]))

theorem abkLogKernelLp_smul {d : Nat} (normalization : ℝ) (ζ : ABKCutoff d)
    (c : ℝ) (ψ : MeanZeroTestFunction d)
    (hψ :
      MemLp (abkLogKernelProd normalization ζ ψ) 2
        volume)
    (hsmul :
      MemLp (abkLogKernelProd normalization ζ (c • ψ)) 2
        volume) :
    abkLogKernelLp normalization ζ (c • ψ) hsmul =
      c • abkLogKernelLp normalization ζ ψ hψ := by
  unfold abkLogKernelLp
  rw [← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _
    (Filter.EventuallyEq.of_eq (by
        funext z
        simp [abkLogKernel, abkLogKernelProd_smul]))

/-! ## Linearity of the ABK field, general normalization -/

/-! ## Linearity of the canonically normalized ABK field -/

/-! ## Finite linear combinations are single white-noise evaluations -/

end GaussianFields
