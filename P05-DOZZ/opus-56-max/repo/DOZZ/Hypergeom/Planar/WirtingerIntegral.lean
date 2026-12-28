module

public import DOZZ.Hypergeom.Planar.TaylorFiniteDifference
public import DOZZ.Hypergeom.Planar.RieszConvolution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DOZZ.Hypergeom.ODE.ConnectionAnalyticContinuation
public import DOZZ.Hypergeom.ODE.PathLift
public import DOZZ.Hypergeom.ODE.ConnectionEulerTransform
public import DOZZ.Hypergeom.Planar.DerivativeIntegrable
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import DOZZ.Hypergeom.ConnectionDiagonalCoefficients
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Hypergeom.ODE.LiftUniqueness

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace DOZZ.Proofs

/-- Centered real second difference of the radial power. -/
def normPowerRealSecondDifference (k t : ℝ) (x : ℂ) : ℝ :=
  (‖x + (t : ℂ)‖ ^ k + ‖x - (t : ℂ)‖ ^ k - 2 * ‖x‖ ^ k) / t ^ 2

/-- The centered second difference of the parent kernel at the normalized center `1`. -/
def planarRealSecondDifferenceQuotient (k β t : ℝ) (u : ℂ) : ℝ :=
  ‖u‖ ^ (-β) * normPowerRealSecondDifference k t (u - 1)

/-- Pointwise limit of the radial real second difference, multiplied by the singular weight. -/
def planarRealSecondDifferenceLimit (k β : ℝ) (u : ℂ) : ℝ :=
  ‖u‖ ^ (-β) *
    ((k / 2) * (k / 2 - 1) * (‖u - 1‖ ^ 2) ^ (k / 2 - 2) *
        (2 * (u - 1).re) ^ 2 +
      (k / 2) * (‖u - 1‖ ^ 2) ^ (k / 2 - 1) * 2)

variable {k β : ℝ} (hk : 0 < k) (A : ℝ) (hβ : k < β) (hβ₂ : β < 2)

include hk

/-- A global Riesz majorant for the real second difference at nonzero steps. -/
theorem normPowerRealSecondDifference_le (hk₂ : k < 2) {x : ℂ} (t : ℝ) (hx : x ≠ 0) (ht : t ≠ 0) :
    |normPowerRealSecondDifference k t x| ≤
       2 * (k * (1 +  15 / 4  * ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2))) +
        (3 ^ k + 2 ^ k) * 2 ^ (2 - k))  * ‖x‖ ^ (k - 2) := by
  have hglobal := norm_rpow_centered_difference_le_global k hk x hk₂ hx t
  have htNorm : ‖(t : ℂ)‖ ^ 2 = t ^ 2 := by
    simp
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  change |(_ -
    2 * _) / t ^ 2| ≤ _
  rw [abs_div, abs_of_pos ht2]
  calc
    _ ≤ (2 * (k * (1 +  15 / 4  *
   ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))) +  2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k) ) * ‖x‖ ^ (k - 2) := (div_le_div_of_nonneg_right (by assumption) (le_of_lt ht2)).trans_eq (by grind)
    _ =  2 * (k * (1 +  15 / 4  *
        ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2))) +
        (3 ^ k + 2 ^ k) * 2 ^ (2 - k))  * ‖x‖ ^ (k - 2) := by
          ring

include hβ hβ₂ in
/-- Generic real second-derivative identification for a scaled, integrable parent. -/
theorem realSecondDifferenceLimit_integral_eq {α : ℝ} {F : ℂ → ℂ → ℝ} (hFint : ∀ z , Integrable (F z) volume) (hFscale : ∀ z ,  ∫ u , F z u  = ‖z‖ ^ α * A) (hpoint : ∀ t , t ≠ 0 → ∀ u , u ≠ 0 →
      planarRealSecondDifferenceQuotient k β t u =
        (F (1 + t) u + F (1 - t) u - 2 * F 1 u) / t ^ 2) :
     ∫ u , planarRealSecondDifferenceLimit k β u  = α * (α - 1) * A := by
  let l  := 𝓝[≠] (0 : ℝ)
  let P (t : ℝ) := ((∫ u , F (1 + t) u) + (∫ u , F (1 - t) u) -
                     2 * (∫ u , F 1 u)) / t ^ 2
  let A₀  := ∫ u , F 1 u
  have hA₀ : A₀ = A := by
    simpa using hFscale (1 : ℂ)
  have hParentEq : P =ᶠ[l]
      fun t => A₀ * normPowerRealSecondDifference α t 1 := by
    filter_upwards [] with t
    grind [normPowerRealSecondDifference]
  have hScaled : Tendsto (fun t  => A₀ * normPowerRealSecondDifference ..) l
      (𝓝 (A₀ * (α * (α - 1)))) := tendsto_const_nhds.mul (by
      convert (norm_rpow_real_centered_difference_tendsto α (1 : ℂ) (by norm_num)) using 1
      · rfl
      · simp
        ring)
  have hParentLimit : Tendsto P l (𝓝 (α * (α - 1) * A₀)) := by
    have h := hScaled.congr' hParentEq.symm
    grind
  have hQEq :
      (fun t  => ∫ u , planarRealSecondDifferenceQuotient k β t u) =ᶠ[l] P := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    let N (u : ℂ) := F (1 + t) u + F (1 - t) u - 2 * F 1 u
    have hzero := hFint 1
    have hpointAE : planarRealSecondDifferenceQuotient k β t =ᵐ[volume]
        fun u => (N u) / t ^ 2 := by
      filter_upwards [Measure.ae_ne volume (0 : ℂ)] with u hu
      grind
    have hsum : (∫ u , N u) =
        (∫ u , F (1 + t) u) +
          (∫ u , F (1 - t) u) - 2 * (∫ u , F 1 u) := by
      calc
        _ =
            (∫ u , F (1 + t) u + F (1 - t) u) -
              (∫ u , 2 * F 1 u) := integral_sub ((hFint (1 + t)).add (hFint (1 - t))) (hzero.const_mul 2)
        _ = _ := by
                grind [integral_add, integral_const_mul]
    have hIntEq : _ =
        (∫ u , _) / t ^ 2 := ((integral_congr_ae hpointAE).trans (by
                   rw [show (fun u  => N u / t ^ 2) =
                   fun u => (t ^ 2)⁻¹ * N u by grind,
                   integral_const_mul])).trans (by ring)
    grind
  have hlim := tendsto_nhds_unique ((show Tendsto _ _ (𝓝 (∫ u , planarRealSecondDifferenceLimit ..)) by
                          have hRiesz := positive_riesz_convolution_integrable hk hβ hβ₂ 1 (by norm_num)
                          exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun u =>  2 * (k * (1 +  15 / 4  * ((1 - k / 2) *
                                                                                                  (1 / 4) ^ (k / 2 - 2))) + (3 ^ k + 2 ^ k) * 2 ^ (2 - k))  * (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2)))
                            (by
                              filter_upwards [] with t
                              exact (show Integrable (planarRealSecondDifferenceQuotient k β t) volume by
                                  by_cases ht : t = 0
                                  · subst t
                                    rw [show planarRealSecondDifferenceQuotient k β 0 = fun _  => (0 : ℝ) by
                                        grind [planarRealSecondDifferenceQuotient, normPowerRealSecondDifference]]
                                    fun_prop
                                  · let bound (u : ℂ) := 2 * (k * (1 +  15 / 4  * ((1 - k / 2) *
                                                   (1 / 4) ^ (k / 2 - 2))) + (3 ^ k + 2 ^ k) * 2 ^ (2 - k))  * (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2))
                                    have hpoint : ∀ᵐ u ∂volume,
                                        ‖planarRealSecondDifferenceQuotient k β t u‖ ≤ bound u := by
                                      filter_upwards [Measure.ae_ne volume (1 : ℂ)] with u hu
                                      have hnorm : 0 ≤ ‖u‖ ^ (-β) := Real.rpow_nonneg (norm_nonneg u) _
                                      rw [planarRealSecondDifferenceQuotient, Real.norm_eq_abs, abs_mul,
                                        abs_of_nonneg hnorm]
                                      have hmul := mul_le_mul_of_nonneg_left (normPowerRealSecondDifference_le hk (by linarith) t (sub_ne_zero.mpr hu) ht) hnorm
                                      grind
                                    apply (show Integrable bound volume by fun_prop).mono'
                                      ((show Measurable (fun u => (norm) u ^ ((-β) : ℝ)) by fun_prop).mul
                                   (by
                                        unfold normPowerRealSecondDifference
                                        fun_prop)).aestronglyMeasurable
                                    assumption).aestronglyMeasurable) (by
                              filter_upwards [self_mem_nhdsWithin] with t ht
                              filter_upwards [Measure.ae_ne volume (1 : ℂ)] with u hu
                              have hnorm : 0 ≤ ‖u‖ ^ (-β) := Real.rpow_nonneg (norm_nonneg u) _
                              rw [planarRealSecondDifferenceQuotient, Real.norm_eq_abs, abs_mul,
                                abs_of_nonneg hnorm]
                              have hmul := mul_le_mul_of_nonneg_left (normPowerRealSecondDifference_le hk (by linarith) t (sub_ne_zero.mpr hu) (by assumption)) hnorm
                              grind) (by fun_prop) (by
                              filter_upwards [Measure.ae_ne volume (1 : ℂ)] with u hu
                              exact tendsto_const_nhds.mul (norm_rpow_real_centered_difference_tendsto k _ (sub_ne_zero.mpr hu)))).congr' hQEq) hParentLimit
  grind

omit hk

def planarTaylorLinearCounterterm (u z : ℂ) : ℝ :=
  (z / u + star z / star u).re

theorem planarTaylorLinearCounterterm_add (u z w : ℂ) :
    planarTaylorLinearCounterterm u (z + w) =
      planarTaylorLinearCounterterm u z + planarTaylorLinearCounterterm u w := by
  simp only [planarTaylorLinearCounterterm, add_div, star_add, Complex.add_re]
  ring

theorem continuousAt_realGamma_of_pos {x : ℝ} (hx : 0 < x) :
    ContinuousAt Real.Gamma x := Complex.continuous_re.continuousAt.comp ((Complex.continuousAt_Gamma x (by
                         intro m hm
                         have hxEq : x = -m := by exact_mod_cast hm
                         grind)).comp
                                                                            Complex.continuous_ofReal.continuousAt)

def planarRieszCoefficientReal (k β : ℝ) : ℝ :=
  ((k / 2) ^ 2 / ((2 + k - β) / 2) ^ 2) * Real.pi *
    (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
      Real.Gamma ((β - k) / 2) /
        (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
          Real.Gamma (1 + (k - β) / 2)))

def planarWirtingerTargetReal (k β : ℝ) : ℝ :=
  ((2 + k - β) / 2) * ((2 + k - β) / 2 - 1) *
    planarRieszCoefficientReal k β

include hk hβ hβ₂

theorem planarWirtinger_integral_at_one_from_parent (hA : A = DOZZ.planarGaussConstant k β) (hsecond :  ∫ u , planarRealSecondDifferenceLimit k β u  =
      (2 + k - β) * (1 + k - β) * A) :
     k / 2  * (k / 2 - 1) *
         ∫ u , DOZZ.planarWirtingerKernel k β 1 u  =
       (2 + k - β) / 2  * ((2 + k - β) / 2 - 1) *
        DOZZ.planarGaussConstant k β := by
  let W  :=  DOZZ.planarWirtingerKernel k β 1 
  let M  :=  DOZZ.planarMixedKernel k β 1 
  let q  := k / 2
  let p  := q * (q - 1)
  let α  := 2 + k - β
  let X  := ∫ u , (W u).re
  let m  := ∫ u , M u
  have hWInt : Integrable W volume := by
    apply (integrable_planarWirtingerKernel_iff β hk 1 (by norm_num)).2
    grind
  have hMData := planar_mixed_integral hk hβ hβ₂ 1 (by norm_num)
  have hMInt : Integrable M volume := by measurability
  have hXInt : Integrable (fun u : ℂ => (W u).re) volume := hWInt.re
  have hdecomp :  ∫ u , planarRealSecondDifferenceLimit k β u  =
      2 * (p * X + q ^ 2 * m) := by
    calc
      _ = ∫ u , 2 * (p * (W u).re + q ^ 2 * M u) := integral_congr_ae (by
        filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume 1] with u hu0 hu1
        simpa using  show planarRealSecondDifferenceLimit k β u = 2 * ( k / 2  * (k / 2 - 1) * (DOZZ.planarWirtingerKernel k β 1 u).re + (k / 2) ^ 2 * DOZZ.planarMixedKernel k β 1 u) by
            let v  := u - 1
            let r  := ‖u‖
            let s  := ‖v‖
            have hv : v ≠ 0 := by
              positivity
            have hs : 0 < s := by positivity
            have hpowAdd : s ^ (k - 4) * s ^ (2 : ℕ) = s ^ (k - 2) := by
              calc
                s ^ (k - 4) * s ^ (2 : ℕ) = s ^ ( k - 4  + 2) := Eq.trans (by simp) (Real.rpow_add hs (k - 4) 2).symm
                _ = s ^ (k - 2) := by ring_nf
            rw [planarRealSecondDifferenceLimit, show (DOZZ.planarWirtingerKernel k β 1 u).re =
                r ^ (-β) * ((s ^ k : ℝ) / v ^ 2).re by
                unfold DOZZ.planarWirtingerKernel
                rw [show (1 : ℂ) - u = -v by ring, neg_sq, show  ((s ^ k : ℝ) : ℂ) / (v ^ 2 * ((r ^ β : ℝ) : ℂ))  =
                     ((s ^ k : ℝ) : ℂ) / v ^ 2  / (r ^ β : ℝ) by ring_nf, Complex.div_ofReal_re, Real.rpow_neg (norm_nonneg u)]
                ring, show (((s ^ k : ℝ) : ℂ) / v ^ 2).re =
                s ^ (k - 4) * (2 * v.re ^ 2 - s ^ 2) by
                rw [Complex.div_re]
                simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul]
                rw [show (v ^ 2).re = 2 * v.re ^ 2 - s ^ 2 by
                    rw [pow_two, Complex.mul_re]
                    have hnorm : s ^ 2 = v.re ^ 2 + v.im ^ 2 := (Complex.normSq_eq_norm_sq v).symm.trans (by simp [Complex.normSq_apply, pow_two])
                    grind, show Complex.normSq (v ^ 2) = s ^ 4 by
                    grind [Complex.normSq_eq_norm_sq]]
                simp
                calc
                  s ^ k * (2 * v.re ^ 2 - s ^ 2) / s ^ 4 =
                       s ^ k / s ^ 4  * (2 * v.re ^ 2 - s ^ 2) := by ring
                  _ = s ^ (k - 4) * (2 * v.re ^ 2 - s ^ 2) := by
                    have hpow : s ^ k / s ^ (4 : ℕ) = s ^ (k - 4) := by
                      rw [← Real.rpow_natCast s 4]
                      exact (Real.rpow_sub hs k 4).symm
                    grind, show DOZZ.planarMixedKernel k β 1 u =
                r ^ (-β) * s ^ (k - 2) by
                unfold DOZZ.planarMixedKernel
                grind [Real.rpow_neg], show (s ^ (2 : ℕ)) ^ (k / 2 - 2) = s ^ (k - 4) by
                calc
                  (s ^ (2 : ℕ)) ^ (k / 2 - 2) = s ^ (2 * (k / 2 - 2)) := Eq.trans (by simp) (Real.rpow_mul hs.le 2 (k / 2 - 2)).symm
                  _ = s ^ (k - 4) := by ring_nf, show (s ^ (2 : ℕ)) ^ (k / 2 - 1) = s ^ (k - 2) by
                calc
                  (s ^ (2 : ℕ)) ^ (k / 2 - 1) = s ^ (2 * (k / 2 - 1)) := Eq.trans (by simp) (Real.rpow_mul hs.le 2 (k / 2 - 1)).symm
                  _ = s ^ (k - 2) := by ring_nf]
            grind )
      _ = 2 * ((∫ u , p * (W u).re) +  ∫ u , q ^ 2 * M u ) := by
        rw [integral_const_mul, integral_add (hXInt.const_mul p) (by fun_prop)]
      _ = _ := by
        rw [integral_const_mul, integral_const_mul]
  have hMvalue : (q ^ 2 * m : ℝ) = (α / 2) ^ 2 *
      DOZZ.planarGaussConstant k β := by
    simpa [q, α] using hMData.2
  have htarget : Complex.ofReal (p * X) =
      Complex.ofReal ( α / 2  * (α / 2 - 1)) * DOZZ.planarGaussConstant k β := by
    calc
      _ = Complex.ofReal (α * (α - 1) / 2 * A - q ^ 2 * m) :=
        congrArg Complex.ofReal (by grind)
      _ = Complex.ofReal (α * (α - 1) / 2) * A - Complex.ofReal (q ^ 2 * m) := (Complex.ofReal_sub _ _).trans (by simp)
      _ = Complex.ofReal (α * (α - 1) / 2) * DOZZ.planarGaussConstant k β -
          (α / 2) ^ 2 * DOZZ.planarGaussConstant k β := by grind
      _ = Complex.ofReal (α * (α - 1) / 2) * DOZZ.planarGaussConstant k β -
          Complex.ofReal ((α / 2) ^ 2) * DOZZ.planarGaussConstant k β := by simp
      _ = Complex.ofReal (α * (α - 1) / 2 - (α / 2) ^ 2) *
          DOZZ.planarGaussConstant k β := by
        rw [Complex.ofReal_sub]
        ring
      _ = _ := by
        ring_nf
  rw [show  ∫ u , W u  = X by
      exact (Complex.conj_eq_iff_re.mp ((show  ∫ u , W (star u)  = star (∫ u , W u) by
          exact (integral_congr_ae (Filter.Eventually.of_forall fun u =>  show DOZZ.planarWirtingerKernel k β 1 (star u) = star (DOZZ.planarWirtingerKernel k β 1 u) by
rw [DOZZ.planarWirtingerKernel, DOZZ.planarWirtingerKernel, show ‖star u - 1‖ ^ k = ‖u - 1‖ ^ k by rw [show star u - (1 : ℂ) = star (u - 1) by simp, norm_star]]
simp )).trans (by grind [starRingEnd_apply, integral_conj])).symm.trans ((LinearIsometryEquiv.measurePreserving Complex.conjLIE).integral_comp
                                                                                       Complex.conjLIE.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding W))).symm.trans (congrArg Complex.ofReal (integral_re hWInt).symm)]
  simpa [p, q, α] using htarget

theorem planarWirtinger_integral_at_one_value (hβne : β ≠ k + 1) :
     k / 2  * (k / 2 - 1) *
         ∫ u , DOZZ.planarWirtingerKernel k β 1 u  =
       (2 + k - β) / 2  * ((2 + k - β) / 2 - 1) *
        DOZZ.planarGaussConstant k β := by
  rcases lt_or_gt_of_ne hβne with hTaylor | hDifference
  · let A  := ∫ u , DOZZ.planarTaylorRemainder k β 1 u
    have hsecond :  ∫ u , planarRealSecondDifferenceLimit k β u  = (2 + k - β) * (1 + k - β) *  ∫ u , DOZZ.planarTaylorRemainder k β 1 u  := by
        let A  := ∫ u , DOZZ.planarTaylorRemainder k β 1 u
        have hFscale z :
             _  = _ * A := planarTaylorRemainder_integral_scale_norm hk hβ hβ₂ z
        have hresult := realSecondDifferenceLimit_integral_eq hk A hβ hβ₂ (integrable_planarTaylorRemainder hk hβ hβ₂ hTaylor) hFscale fun t ht u hu =>  by
            have hlinear : planarTaylorLinearCounterterm u (1 + t) + planarTaylorLinearCounterterm u (1 - t) - 2 * planarTaylorLinearCounterterm u 1 = 0 := by
                calc
                  _ = planarTaylorLinearCounterterm u
                        ((1 : ℂ) + t + (1 - t)) -
                      2 * planarTaylorLinearCounterterm u 1 := by
                        rw [← planarTaylorLinearCounterterm_add]
                  _ = planarTaylorLinearCounterterm u 2 -
                      2 * planarTaylorLinearCounterterm u 1 := by ring_nf
                  _ = 0 := by
                    rw [show (2 : ℂ) = 1 + 1 by norm_num, planarTaylorLinearCounterterm_add]
                    ring
            have hparent :
                DOZZ.planarTaylorRemainder k β (1 + t) u +
                  DOZZ.planarTaylorRemainder k β (1 - t) u -
                    2 * DOZZ.planarTaylorRemainder k β 1 u =
                  (‖u - 1 + t‖ ^ k + ‖u - 1 - t‖ ^ k -
                    2 * ‖u - 1‖ ^ k) / ‖u‖ ^ β := by
              unfold DOZZ.planarTaylorRemainder
              grind [planarTaylorLinearCounterterm]
            change _ *
                ((_ -
                  2 * _) / t ^ 2) = _
            grind [Real.rpow_neg] 
        grind
    exact planarWirtinger_integral_at_one_from_parent hk A hβ hβ₂ (by
        simpa [integral_complex_ofReal] using
          ((show ∀ z : ℂ, Integrable (DOZZ.planarTaylorRemainder k β z) volume ∧ ( ∫ u , DOZZ.planarTaylorRemainder k β z u  : ℂ) = (‖z‖ ^ (2 + k - β) : ℝ) * DOZZ.planarGaussConstant k β by
            have hA := planarTaylor_constant_from_discrete_laplacian hk hβ hβ₂ hTaylor
            intro z
            refine ⟨integrable_planarTaylorRemainder hk hβ hβ₂ hTaylor z, ?_⟩
            rw [integral_complex_ofReal]
            calc
              _ = Complex.ofReal (‖z‖ ^ (2 + k - β)) *
                  Complex.ofReal (∫ u , DOZZ.planarTaylorRemainder k β 1 u) := (congrArg Complex.ofReal (planarTaylorRemainder_integral_scale_norm hk hβ hβ₂ z)).trans (by simp)
              _ = Complex.ofReal (‖z‖ ^ (2 + k - β)) * DOZZ.planarGaussConstant k β := by grind) 1).2) (by assumption)
  · let A  := ∫ u , DOZZ.planarDifferenceKernel k β 1 u
    have hsecond :  ∫ u , planarRealSecondDifferenceLimit k β u  = (2 + k - β) * (1 + k - β) *  ∫ u , DOZZ.planarDifferenceKernel k β 1 u  := by
        let A  := ∫ u , DOZZ.planarDifferenceKernel k β 1 u
        have hFscale z :
             _  = _ * A := planarDifferenceKernel_integral_scale_norm hk hβ hβ₂ z
        have hresult := realSecondDifferenceLimit_integral_eq hk A hβ hβ₂ (integrable_planarDifferenceKernel hk hβ hβ₂ hDifference) hFscale (by
            intro t ht u hu
            change _ *
                ((_ -
                  2 * _) / t ^ 2) = _
            rw [Real.rpow_neg (norm_nonneg u) β]
            simp only [DOZZ.planarDifferenceKernel]
            ring_nf)
        grind
    exact planarWirtinger_integral_at_one_from_parent hk A hβ hβ₂ (by
        simpa [integral_complex_ofReal] using
          ((planar_difference_integral hk hβ₂ hDifference) 1).2) (by assumption)

theorem planarWirtinger_integral_tendsto_parameter :
    Tendsto (fun b  => ∫ u , DOZZ.planarWirtingerKernel k b 1 u)
      (𝓝 β) (𝓝 (∫ u , DOZZ.planarWirtingerKernel k β 1 u)) := by
  let δ  := min ((β - k) / 2) ((2 - β) / 2)
  let βlo  := β - δ
  let βhi  := β + δ
  let B (u : ℂ) := ‖u‖ ^ (-βlo) * ‖u - 1‖ ^ (k - 2) +
                     ‖u‖ ^ (-βhi) * ‖u - 1‖ ^ (k - 2)
  have hδ : 0 < δ := by positivity
  have hklo : k < βlo := by
    grind
  have hhi₂ : βhi < 2 := by
    grind
  have hβlo : βlo < β := by linarith
  have hβhi : β < βhi := by linarith
  have hparam : ∀ᶠ b  in 𝓝 β, βlo < b ∧ b < βhi := by
    filter_upwards [Ioo_mem_nhds hβlo hβhi] with b hb
    assumption
  have hlowInt := positive_riesz_convolution_integrable hk hklo (by linarith) (1 : ℂ) (by norm_num)
  have hhighInt := positive_riesz_convolution_integrable hk (by linarith) hhi₂ (1 : ℂ) (by norm_num)
  have hBInt : Integrable B volume := by
    fun_prop
  have hmeas : ∀ᶠ b  in 𝓝 β,
      AEStronglyMeasurable (DOZZ.planarWirtingerKernel k b 1) volume := by
    filter_upwards [hparam] with b hb
    have hi  :=
      (integrable_planarWirtingerKernel_iff b hk 1 (by norm_num)).2
        ⟨by linarith, by linarith⟩
    fun_prop
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence B
    hmeas (by
      filter_upwards [hparam] with b hb
      filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume 1] with u hu0 hu1
      rw [show ‖DOZZ.planarWirtingerKernel ..‖ =
          ‖u‖ ^ (-b) * ‖u - 1‖ ^ (k - 2) by grind [norm_planarWirtingerKernel_eq, Real.rpow_neg]]
      by_cases hrle : ‖u‖ ≤ 1
      · calc
          ‖u‖ ^ (-b) * ‖u - 1‖ ^ (k - 2) ≤
              ‖u‖ ^ (-βhi) * ‖u - 1‖ ^ (k - 2) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hu0) hrle (by linarith)) (by positivity)
          _ ≤ B u := by
            bound
      · calc
          ‖u‖ ^ (-b) * ‖u - 1‖ ^ (k - 2) ≤
              ‖u‖ ^ (-βlo) * ‖u - 1‖ ^ (k - 2) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hrle) (by linarith)) (by positivity)
          _ ≤ B u := by
            bound) hBInt (by
      filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume 1] with u hu0 hu1
      exact tendsto_const_nhds.div (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ((Real.continuousAt_const_rpow (norm_ne_zero_iff.mpr hu0)).tendsto : Tendsto ..))) (by
apply mul_ne_zero (by positivity)
apply Complex.ofReal_ne_zero.mpr <;> positivity))

theorem planarWirtingerTargetReal_eq :
     (2 + k - β) / 2  * ((2 + k - β) / 2 - 1) *
        DOZZ.planarGaussConstant k β =
       planarWirtingerTargetReal k β  := by
  have hGauss :  planarRieszCoefficientReal k β  =
      DOZZ.planarGaussConstant k β := by
    grind [planarRieszCoefficientReal, positive_riesz_coefficient_eq_planarGaussConstant]
  let a  := (2 + k - β) / 2
  have hcast :  (2 + (k : ℂ) - (β : ℂ)) / 2  *
      ((2 + (k : ℂ) - (β : ℂ)) / 2 - 1) =
        Complex.ofReal (a * (a - 1)) := by
    dsimp [a]
    simp
  calc
    _ = Complex.ofReal (a * (a - 1)) * DOZZ.planarGaussConstant k β := by grind
    _ = Complex.ofReal (a * (a - 1) * planarRieszCoefficientReal k β) := Eq.trans (by grind) (Complex.ofReal_mul _ _).symm
    _ = _ := by
      rfl

theorem planar_wirtinger_integral :
    ∀ z , z ≠ 0 → Integrable (DOZZ.planarWirtingerKernel k β z) volume ∧
      (k / 2 : ℝ) * (k / 2 - 1 : ℝ) *
         ∫ u , DOZZ.planarWirtingerKernel k β z u  =
        ((2 + k - β) / 2 : ℝ) * ((2 + k - β) / 2 - 1 : ℝ) *
          (‖z‖ ^ (2 + k - β) : ℝ) / z ^ 2 *
            DOZZ.planarGaussConstant k β := by
  intro z hz
  constructor
  · exact (integrable_planarWirtingerKernel_iff β hk z hz).2 ⟨hβ, hβ₂⟩
  · let r  := ‖z‖
    let ξ  := z / r
    have hr : 0 < r := by positivity
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hξ0 : ξ ≠ 0 := by
      positivity
    have hrpow : r ^ (2 + k - β) = r ^ 2 * r ^ (k - β) := by
      rw [← Real.rpow_natCast r 2]
      exact Eq.trans (by ring_nf) (Real.rpow_add hr 2 _)
    have hfactor : (ξ ^ 2)⁻¹ * (r ^ (k - β) : ℝ) =
        (r ^ (2 + k - β) : ℝ) / z ^ 2 := by
      rw [show (r ^ (2 + k - β)) =
        (r ^ 2) * r ^ (k - β) by assumption, show z ^ 2 = ξ ^ 2 * r ^ 2 by grind]
      field_simp
      simp
    have hscale : (∫ u , DOZZ.planarWirtingerKernel k β z u) = (ξ ^ 2)⁻¹ * (r ^ (k - β) : ℝ) * (∫ u , DOZZ.planarWirtingerKernel k β 1 u) := by
        have hξ : ‖ξ‖ = 1 := (by aesop)
        have hz : ξ * (r : ℂ) = z := (by grind)
        let g (u : ℂ) := DOZZ.planarWirtingerKernel k β z (ξ * u)
        have hscaling : (∫ u , g (r • u)) =
            (((r ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (∫ u , g u) := by
          have h := Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le)
          simp_all
        rw [show (fun u : ℂ => g _) = fun u =>
            (ξ ^ 2)⁻¹ * (r ^ (k - β - 2) : ℝ) *
              DOZZ.planarWirtingerKernel k β 1 u by
            funext u
            show DOZZ.planarWirtingerKernel k β z _ = (ξ ^ 2)⁻¹ * (r ^ (k - β - 2) : ℝ) * DOZZ.planarWirtingerKernel k β 1 u
            by_cases hv0 : u = 0
            · subst u
              simp [DOZZ.planarWirtingerKernel, ne_of_gt (lt_trans hk hβ)]
            · by_cases hv1 : u = 1
              · subst u
                simp [DOZZ.planarWirtingerKernel, hz]
              · have hξ0 : ξ ≠ 0 := by
                  intro h
                  simp_all
                have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
                have hnormV : ‖ξ * (r • u)‖ = r * ‖u‖ := by
                  simp [hξ, abs_of_pos hr]
                have hdiff : ξ * (r • u) - ξ * (r : ℂ) = ξ * (r : ℂ) * (u - 1) := by
                  change ξ * ((r : ℂ) * u) - ξ * (r : ℂ) = ξ * (r : ℂ) * (u - 1)
                  ring
                have hnormDiff : ‖ξ * (r • u) - z‖ = r * ‖u - 1‖ := by
                  aesop
                rw [DOZZ.planarWirtingerKernel, DOZZ.planarWirtingerKernel,
                  hnormDiff, hnormV, show (z - ξ * (r • u)) ^ 2 = ξ ^ 2 * (r : ℂ) ^ 2 * (1 - u) ^ 2 by grind, Real.mul_rpow hr.le (norm_nonneg _), Real.mul_rpow hr.le (norm_nonneg u)]
                field_simp [(Real.rpow_pos_of_pos hr β).ne', (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv0) β).ne']
                rw [show r ^ k = r ^ (k - β - 2) * (r ^ β * r ^ 2) by
                    calc
                      r ^ k = r ^ (k - β - 2) * r ^ (β + 2) := Eq.trans (by simp) (Real.rpow_add hr _ _)
                      _ = r ^ (k - β - 2) * (r ^ β * r ^ 2) := by
                        simp [Real.rpow_add hr β 2]]
                push_cast
                ring, integral_const_mul, show (∫ u , g u) =
            (∫ u , DOZZ.planarWirtingerKernel k β z u) by
            change (∫ u , DOZZ.planarWirtingerKernel k β z _) = _
            let c : Circle := ⟨ξ, by simpa [Submonoid.unitSphere] using hξ⟩
            simpa only [rotation_apply] using
              (LinearIsometryEquiv.measurePreserving _).integral_comp
                ((rotation c).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding)
                _] at hscaling
        have hrpow : r ^ 2 * r ^ (k - β - 2) = r ^ (k - β) := by
          rw [← Real.rpow_natCast r 2]
          exact (Real.rpow_add hr 2 _).symm.trans (by simp)
        have hrpowC : ((r ^ 2 : ℝ) : ℂ) * (r ^ (k - β - 2) : ℝ) =
            (r ^ (k - β) : ℝ) := (Complex.ofReal_mul _ _).symm.trans (by grind)
        have hleft : (r ^ 2 : ℝ) *
            ((ξ ^ 2)⁻¹ * (r ^ (k - β - 2) : ℝ) *
              (∫ u , DOZZ.planarWirtingerKernel k β 1 u)) =
            (ξ ^ 2)⁻¹ * (r ^ (k - β) : ℝ) *
              (∫ u , DOZZ.planarWirtingerKernel k β 1 u) := by
          grind
        simp_all
    have hbase : (k / 2) * (k / 2 - 1) * (∫ u , DOZZ.planarWirtingerKernel k β 1 u) = ((2 + k - β) / 2) * ((2 + k - β) / 2 - 1) * DOZZ.planarGaussConstant k β := by
        by_cases hβne : β ≠ k + 1
        · exact planarWirtinger_integral_at_one_value hk hβ hβ₂ hβne
        · have hβeq : β = k + 1 := by
            grind
          subst β
          let l  := 𝓝[≠] (k + 1)
          let L (b : ℝ) := ((k / 2) * (k / 2 - 1) : ℝ) *
                             (∫ u , DOZZ.planarWirtingerKernel k b 1 u)
          have hDCT := planarWirtinger_integral_tendsto_parameter (β := k + 1) hk (by linarith) (by linarith)
          have hinterval : ∀ᶠ b  in l, k < b ∧ b < 2 := by
            have hlow : ∀ᶠ b  in l, k < b :=
              (eventually_gt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
            have hhigh : ∀ᶠ b  in l, b < 2 :=
              (eventually_lt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
            simp_all
          have hlim  :=
            tendsto_nhds_unique (((show Tendsto L (𝓝 (k + 1))
              (𝓝 (L (k + 1))) by
              have hconst : Tendsto _ (𝓝 (k + 1))
                  (𝓝 (((k / 2) * (k / 2 - 1) : ℝ) : ℂ)) := tendsto_const_nhds
              exact hconst.mul hDCT).mono_left nhdsWithin_le_nhds).congr' (by
              filter_upwards [hinterval, self_mem_nhdsWithin] with b hb hbe
              have hvalue := planarWirtinger_integral_at_one_value hk hb.1 hb.2 (by assumption)
              have htarget := planarWirtingerTargetReal_eq hk hb.1 hb.2
              simpa [L] using hvalue.trans htarget)) ((Complex.continuous_ofReal.continuousAt.tendsto.comp (show ContinuousAt (planarWirtingerTargetReal k) (k + 1) by
let qA (b : ℝ) := (2 + k - b) / 2
let N (b : ℝ) := Real.Gamma (1 - b / 2) * Real.Gamma (k / 2) * Real.Gamma ((b - k) / 2)
let D (b : ℝ) := Real.Gamma (b / 2) * Real.Gamma (1 - k / 2) * Real.Gamma (1 + (k - b) / 2)
have hqA : ContinuousAt qA (k + 1) := by
  fun_prop
have hqA0 : qA (k + 1) ≠ 0 := by
  grind
have harg1 : ContinuousAt (fun b  => 1 - b / 2) (k + 1) := by fun_prop
have harg2 : ContinuousAt (fun b  => b / 2) (k + 1) := by fun_prop
have harg3 : ContinuousAt (fun b : ℝ => (b - k) / 2) (k + 1) := by fun_prop
have harg6 : ContinuousAt (fun b : ℝ => 1 + (k - b) / 2) (k + 1) := by fun_prop
have hΓ1 : ContinuousAt (fun b : ℝ => Real.Gamma (1 - b / 2)) (k + 1) := by
  have hp : 0 < 1 - (k + 1) / 2 := by linarith
  exact (continuousAt_realGamma_of_pos hp).comp_of_eq harg1 (by ring)
have hΓ2 : ContinuousAt (fun b : ℝ => Real.Gamma (b / 2)) (k + 1) := by
  have hp : 0 < (k + 1) / 2 := by linarith
  exact (continuousAt_realGamma_of_pos hp).comp_of_eq harg2 (by ring)
have hΓ3 : ContinuousAt (fun b : ℝ => Real.Gamma ((b - k) / 2)) (k + 1) := by
  have hp : 0 < ((k + 1) - k) / 2 := by norm_num
  exact (continuousAt_realGamma_of_pos hp).comp_of_eq harg3 (by ring)
have hΓ6 : ContinuousAt (fun b : ℝ => Real.Gamma (1 + (k - b) / 2)) (k + 1) := by
  have hp : 0 < 1 + (k - (k + 1)) / 2 := by norm_num
  exact (continuousAt_realGamma_of_pos hp).comp_of_eq harg6 (by ring)
have hN : ContinuousAt N (k + 1) := by
  fun_prop
have hD : ContinuousAt D (k + 1) := by
  fun_prop
have hDpos : 0 < D (k + 1) := by
  dsimp [D]
  have hp5 : 0 < 1 - k / 2 := by linarith
  have hp6 : 0 < 1 + (k - (k + 1)) / 2 := by norm_num
  positivity
have hbase : ContinuousAt (fun b : ℝ => Real.pi * (_ / _)) _ :=
  continuousAt_const.mul (hN.div hD hDpos.ne')
have hfactor : ContinuousAt (fun b : ℝ => (k / 2) ^ 2 / _ ^ 2) _ :=
  continuousAt_const.div (hqA.pow 2) (by positivity)
have hcoeff : ContinuousAt (fun b : ℝ => _ * (qA b - 1)) _ :=
  hqA.mul (hqA.sub continuousAt_const)
have htarget  := hcoeff.mul (hfactor.mul hbase)
have hfun : (fun b : ℝ => planarWirtingerTargetReal k b) =
    (fun b => qA b * (qA b - 1) *
      ((k / 2) ^ 2 / (qA b) ^ 2 * (Real.pi * (N b / D b)))) := by
  grind [planarWirtingerTargetReal, planarRieszCoefficientReal]
measurability).tendsto).mono_left nhdsWithin_le_nhds)
          have hlim' : (k / 2) * (k / 2 - 1) *
              (∫ u , DOZZ.planarWirtingerKernel k (k + 1) 1 u) =
                (planarWirtingerTargetReal k (k + 1)) := by
            aesop
          grind [planarWirtingerTargetReal_eq]
    calc
      _ = (k / 2 : ℝ) * (k / 2 - 1 : ℝ) *
          ((ξ ^ 2)⁻¹ * (r ^ (k - β) : ℝ) *
            (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u)) := by grind
      _ = ((ξ ^ 2)⁻¹ * (r ^ (k - β) : ℝ)) *
          ((k / 2 : ℝ) * (k / 2 - 1 : ℝ) *
            (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u)) := by ring
      _ = ((ξ ^ 2)⁻¹ * (r ^ (k - β) : ℝ)) *
          (((2 + k - β) / 2 : ℝ) * ((2 + k - β) / 2 - 1 : ℝ) *
            DOZZ.planarGaussConstant k β) := by
              push_cast
              grind
      _ = _ := by grind

end DOZZ.Proofs
