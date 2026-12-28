module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import DOZZ.Hypergeom.Planar.TaylorFiniteDifference
public import DOZZ.Hypergeom.Planar.TwoPointRpow

public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace DOZZ.Proofs

variable {k a : ℝ} (x : ℝ) {t b β s : ℝ} (y : ℝ) (hk : 0 < k) (hβ : k < β) (ha' : a < 1)
  (ha : 0 < a) (ht : 0 < t) (hs : 0 < s) (hβ₂ : β < 2) (hx : 0 < x) (hb' : b < 1) (z : ℂ)
  (hab : 1 < a + b) (hy : 0 < y) (hz : z ≠ 0)

include hx hy

/-- The positive beta integral on the positive half-line. -/
theorem beta_tail_integral_gamma :
     ∫ v  in Ioi 0, v ^ (x - 1) * (1 + v) ^ (-(x + y))  =
      Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) := by
  rw [beta_change_variables]
  have hbetaC := Complex.betaIntegral_eq_Gamma_mul_div
    x y (by assumption) (by assumption)
  rw [betaIntegral_ofReal] at hbetaC
  apply Complex.ofReal_injective
  simp_all [← Complex.ofReal_add, Complex.Gamma_ofReal]

omit hy

include ha

theorem lintegral_laplace_power :
     ∫⁻ t  in Ioi 0, ENNReal.ofReal
      (t ^ (a - 1) * Real.exp (-(x * t)))  =
      ENNReal.ofReal (Real.Gamma a * x ^ (-a)) := by
  have hInt : IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(x * t))) (Ioi 0) := by
    convert integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := a - 1) (b := x) (by linarith) one_pos hx using 1
    simp
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt (mem_Ioi.mp ht)) _)
        (Real.exp_nonneg _)), show ∫ t  in Ioi 0, t ^ (a - 1) * Real.exp _ = Real.Gamma a * x ^ (-a) by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hx]
      grind [Real.inv_rpow, Real.rpow_neg]]

omit hx

theorem lintegral_laplace_power_mul {r : ℝ} (hr : 0 < r) :
     ∫⁻ t  in Ioi 0, ENNReal.ofReal
      (t ^ (a - 1) * Real.exp (-(r ^ 2 * t)))  =
      ENNReal.ofReal (Real.Gamma a) * ENNReal.ofReal (r ^ (-2 * a)) := by
  rw [lintegral_laplace_power (r ^ 2) ha (by positivity), show (r ^ (2 : ℕ)) ^ (-a) = r ^ (-2 * a) by
      exact (Eq.trans (by simp) (Real.rpow_mul hr.le 2 (-a)).symm).trans (by simp), ← ENNReal.ofReal_mul (by positivity)]

omit ha

include hx hy in
theorem lintegral_beta_tail :
     ∫⁻ v  in Ioi 0, ENNReal.ofReal
      (v ^ (x - 1) * (1 + v) ^ (-(x + y)))  =
      ENNReal.ofReal (Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (by
      by_contra hnot
      have hBeta := beta_tail_integral_gamma x y hx hy
      rw [integral_undef hnot] at hBeta
      have hpos : 0 < Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) := by
        positivity
      grind) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt (mem_Ioi.mp hv)) _)
        (Real.rpow_nonneg (by grind) _)),
    beta_tail_integral_gamma x y hx hy]

include ht in
theorem lintegral_scale_Ioi {u : ℝ → ENNReal} :
     ∫⁻ s  in Ioi 0, u s  =
      ∫⁻ y  in Ioi 0, ENNReal.ofReal t * u (t * y) := by
  let f (y : ℝ) := t * y
  have hImage : f '' Ioi (0 : ℝ) = Ioi 0 := by
    ext s
    constructor
    · aesop
    · intro hs
      refine ⟨s / t, div_pos hs ht, ?_⟩
      grind
  have hmono : MonotoneOn f (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    nlinarith
  have hderiv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivWithinAt f t (Ioi (0 : ℝ)) y := by
    intro y hy
    have hfun : HasDerivAt f t y := by
      simpa using (hasDerivAt_id y).const_mul t
    exact hfun.hasDerivWithinAt
  have hchange := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioi hderiv hmono u
  grind

include ha' hb' hab in
/-- The two positive Laplace parameters reduce to the scale-ratio integral. -/
theorem laplace_parameter_lintegral {R : ℝ} (hR : 0 < R) :
     ∫⁻ t  in Ioi 0, ∫⁻ s  in Ioi 0,
      ENNReal.ofReal (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
        Real.exp (-( t * s / (t + s)  * R ^ (2 : ℝ))))  =
      ENNReal.ofReal (Real.Gamma (a + b - 1) * R ^ (-2 * (a + b - 1)) *
        (Real.Gamma (1 - a) * Real.Gamma (1 - b) / Real.Gamma (2 - a - b))) := by
  let F : ℝ → ℝ → ENNReal := fun t s => ENNReal.ofReal
    (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
      Real.exp (-( t * s / (t + s)  * R ^ (2 : ℝ))))
  calc
    _ =
        ∫⁻ t  in Ioi 0, ∫⁻ y  in Ioi 0,
          ENNReal.ofReal t * F t (t * y) := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact lintegral_scale_Ioi ht
    _ = ∫⁻ y  in Ioi 0, ∫⁻ t  in Ioi 0,
          ENNReal.ofReal t * F t (t * y) := by
            rw [lintegral_lintegral_swap (by fun_prop)]
    _ = _ := Eq.trans (by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          have hypos  := mem_Ioi.mp hy
          calc
            _ =
                ∫⁻ t  in Ioi 0, ENNReal.ofReal (y ^ (b - 1) / (1 + y)) *
                  ENNReal.ofReal (t ^ (a + b - 2) *
                    Real.exp (-( R ^ (2 : ℝ) * y / (1 + y)  * t))) := by
                  apply lintegral_congr_ae
                  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                  have htpos  := mem_Ioi.mp ht
                  calc
                    ENNReal.ofReal t * F t (t * y) = ENNReal.ofReal (y ^ (b - 1) / (1 + y) *
                          (t ^ (a + b - 2) *
                            Real.exp (-( R ^ (2 : ℝ) * y / (1 + y)  * t)))) := Eq.trans (by rw [← ENNReal.ofReal_mul htpos.le]) (congrArg ENNReal.ofReal (by
                    have hsum : t ^ (a - 1) * t ^ (b - 1) = t ^ (a + b - 2) := by
                      rw [← Real.rpow_add htpos]
                      ring_nf
                    grind [Real.mul_rpow]))
                    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]
            _ = _ := by rw [lintegral_const_mul _ (by fun_prop)]) (by
      let p := a + b - 1
      have hscale : 0 < Real.Gamma p * R ^ (-2 * p) :=
        mul_pos (Real.Gamma_pos_of_pos (by positivity)) (by positivity)
      calc
        _ =
          ∫⁻ y  in Ioi 0, ENNReal.ofReal
            ( Real.Gamma p * R ^ (-2 * p)  *
              (y ^ ( 1 - a  - 1) * (1 + y) ^ (-( 1 - a  + (1 - b))))) := by
                apply lintegral_congr_ae
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
                have hypos  := mem_Ioi.mp hy
                have hden : 0 < 1 + y := by linarith
                rw [show a + b - 2 = p - 1 by ring, lintegral_laplace_power _ (by positivity) (by positivity)]
                have hfactor : (R ^ (2 : ℝ) * y / (1 + y)) ^ (-p) =
                    R ^ (-2 * p) * y ^ (-p) * (1 + y) ^ p := by
                  rw [Real.div_rpow (by positivity) hden.le,
                    Real.mul_rpow (by positivity) hypos.le, show (R ^ (2 : ℝ)) ^ (-p) = R ^ (-2 * p) by
                      exact (Real.rpow_mul hR.le ..).symm.trans (by simp),
                    Real.rpow_neg hden.le]
                  field_simp
                have hysum : y ^ (b - 1) * y ^ (-p) = y ^ ( 1 - a  - 1) := by
                  rw [← Real.rpow_add hypos]
                  grind
                have hdenpow : (1 + y) ^ p / (1 + y) =
                    (1 + y) ^ (-( 1 - a  + (1 - b))) := by
                  rw [← Real.rpow_sub_one hden.ne']
                  grind
                rw [← ENNReal.ofReal_mul
                  (by positivity)]
                grind
        _ = ENNReal.ofReal (Real.Gamma p * R ^ (-2 * p)) *
             ∫⁻ y  in Ioi 0, ENNReal.ofReal
              (y ^ ( 1 - a  - 1) * (1 + y) ^ (-( 1 - a  + (1 - b))))  := by
                calc
                  _ =
                    ∫⁻ y  in Ioi 0, ENNReal.ofReal (Real.Gamma p * R ^ (-2 * p)) *
                      ENNReal.ofReal (y ^ ( 1 - a  - 1) * (1 + y) ^ (-( 1 - a  + (1 - b)))) := by
                        grind [ENNReal.ofReal_mul]
                  _ = _ := by rw [lintegral_const_mul _ (by fun_prop)]
        _ = ENNReal.ofReal (Real.Gamma p * R ^ (-2 * p) *
            (Real.Gamma (1 - a) * Real.Gamma (1 - b) / Real.Gamma (2 - a - b))) := by
                rw [lintegral_beta_tail (1 - a) (1 - b) (by linarith) (by linarith), show  1 - a  + (1 - b) = 2 - a - b by ring, ← ENNReal.ofReal_mul (le_of_lt hscale)]
        _ = _ := by rfl)

include ht hs

/-- The convolution of two planar Gaussians, obtained by completing the square. -/
theorem integral_planar_gaussian_product :
    ∫ u , Real.exp (-s * ‖u‖ ^ 2) * Real.exp (-t * ‖u - z‖ ^ 2) =
       Real.pi / (s + t)  * Real.exp (-(s * t / (s + t)) * ‖z‖ ^ 2) := by
  let q := s + t
  let c := t / q
  have hsq (u : ℂ) :
      s * ‖u‖ ^ 2 + t * ‖u - z‖ ^ 2 =
        q * ‖u - c • z‖ ^ 2 +  s * t / q  * ‖z‖ ^ 2 := by
    grind [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
  have hfun (u : ℂ) :
      Real.exp (-s * ‖u‖ ^ 2) * Real.exp (-t * ‖u - z‖ ^ 2) =
        Real.exp (-q * ‖u - c • z‖ ^ 2) * Real.exp (-(s * t / q) * ‖z‖ ^ 2) := by
    calc
      _ = Real.exp (-(s * ‖u‖ ^ 2 + t * ‖u - z‖ ^ 2)) := by
        rw [← Real.exp_add]
        ring_nf
      _ = Real.exp (-(q * ‖u - c • z‖ ^ 2 +  s * t / q  * ‖z‖ ^ 2)) := by grind
      _ = _ := by
        rw [← Real.exp_add]
        ring_nf
  calc
    _ =
        ∫ u , Real.exp (-q * ‖u - c • z‖ ^ 2) *
          Real.exp (-(s * t / q) * ‖z‖ ^ 2) := by
            grind
    _ = (∫ u , Real.exp (-q * ‖u - c • z‖ ^ 2)) *
          Real.exp (-(s * t / q) * ‖z‖ ^ 2) := by rw [integral_mul_const]
    _ = _ := by
      rw [show ∫ u , Real.exp (-q * ‖u - (c • z)‖ ^ 2) = Real.pi / q by
          have hgauss : ∫ u : ℂ, Real.exp (-q * ‖u‖ ^ 2) = Real.pi / q := by
            simpa using
               GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) (by positivity) 
          have hshift := (MeasureTheory.measurePreserving_add_right volume (c • z)).integral_comp
            (Homeomorph.addRight _).measurableEmbedding
            fun u  => Real.exp (-q * ‖u - (c • z)‖ ^ 2)
          simp_all]

theorem lintegral_laplace_gaussian_product (c : ℝ) :
     ∫⁻ u , ENNReal.ofReal c * ENNReal.ofReal
      (Real.exp (-(‖u‖ ^ 2 * t)) * Real.exp (-(‖u - z‖ ^ 2 * s)))  =
      ENNReal.ofReal c * ENNReal.ofReal
        ( Real.pi / (t + s)  * Real.exp (-(t * s / (t + s)) * ‖z‖ ^ 2)) := by
  calc
    _ = ENNReal.ofReal c *  ∫⁻ u , ENNReal.ofReal
        (Real.exp (-(‖u‖ ^ 2 * t)) * Real.exp (-(‖u - z‖ ^ 2 * s)))  := by
          rw [lintegral_const_mul _ (by fun_prop)]
    _ = _ := by
          rw [show  ∫⁻ u , ENNReal.ofReal
                (Real.exp (-(‖u‖ ^ 2 * t)) * Real.exp (-(‖u - z‖ ^ 2 * s)))  =
                 ∫⁻ u , ENNReal.ofReal
                  (Real.exp (-t * ‖u‖ ^ 2) * Real.exp (-s * ‖u - z‖ ^ 2))  by grind, show  ∫⁻ u , ENNReal.ofReal (Real.exp (-t * ‖u‖ ^ 2) * Real.exp (-s * ‖u - z‖ ^ 2))  = ENNReal.ofReal ( Real.pi / (t + s)  * Real.exp (-(t * s / (t + s)) * ‖z‖ ^ 2)) by
              let q := t + s
              let c := s / q
              have hq : 0 < q := by positivity
              have hsq u :
                  t * ‖u‖ ^ 2 + s * ‖u - z‖ ^ 2 =
                    q * ‖u - c • z‖ ^ 2 +  t * s / q  * ‖z‖ ^ 2 := by
                grind [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
              have hfun u :
                  Real.exp (-t * ‖u‖ ^ 2) * Real.exp (-s * ‖u - z‖ ^ 2) =
                    Real.exp (-q * ‖u - c • z‖ ^ 2) *
                      Real.exp (-(t * s / q) * ‖z‖ ^ 2) := by
                calc
                  _ = Real.exp (-(t * ‖u‖ ^ 2 + s * ‖u - z‖ ^ 2)) := by
                    rw [← Real.exp_add]
                    ring_nf
                  _ = Real.exp (-(q * ‖u - c • z‖ ^ 2 +  t * s / q  * ‖z‖ ^ 2)) := by
                    grind
                  _ = _ := by
                    rw [← Real.exp_add]
                    ring_nf
              have hbaseC : Integrable  fun u : ℂ => Complex.exp (-(q : ℂ) * ‖u‖ ^ 2)  := by
                simpa using
                   GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
                    (V := ℂ) (b := (q : ℂ)) (by assumption) 0 (0 : ℂ) 
              have hshift : Integrable  fun u  => Real.exp (-q * ‖u - c • z‖ ^ 2)  := by
                simpa [sub_eq_add_neg, add_comm] using (show Integrable  fun u : ℂ => Real.exp (-q * ‖u‖ ^ 2)  by
                    apply hbaseC.re.congr
                    filter_upwards [] with u
                    rw [show  -(q : ℂ) * ‖u‖ ^ 2  = (-(q * ‖u‖ ^ 2) : ℝ) by simp, show -q * ‖u‖ ^ 2 = -(q * ‖u‖ ^ 2) by ring]
                    rfl).comp_add_left _
              rw [← ofReal_integral_eq_lintegral_ofReal (by
                  apply (hshift.const_mul (Real.exp (-(t * s / q) * ‖z‖ ^ 2))).congr
                  filter_upwards [] with u
                  grind) (by
                  filter_upwards [] with u
                  positivity),
                integral_planar_gaussian_product hs ht z]]

omit ht hs

include ha ha' hb' hab hz in
theorem positive_riesz_lintegral_formula (hb : 0 < b) :
     ∫⁻ u , ENNReal.ofReal (‖u‖ ^ (-2 * a) * ‖u - z‖ ^ (-2 * b))  =
      ENNReal.ofReal (Real.pi *
        (Real.Gamma (a + b - 1) * ‖z‖ ^ (-2 * (a + b - 1)) *
          (Real.Gamma (1 - a) * Real.Gamma (1 - b) /
            (Real.Gamma a * Real.Gamma b * Real.Gamma (2 - a - b))))) := by
  let C  := ENNReal.ofReal (Real.Gamma a) * ENNReal.ofReal (Real.Gamma b)
  let T  := Real.Gamma (a + b - 1) * ‖z‖ ^ (-2 * (a + b - 1)) *
    (Real.Gamma (1 - a) * Real.Gamma (1 - b) / Real.Gamma (2 - a - b))
  have hCpos  := mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)
  have hC0 : C ≠ 0 := by
    positivity
  have hquot :
       ∫⁻ u : ℂ, ENNReal.ofReal (‖u‖ ^ (-2 * a) * ‖u - z‖ ^ (-2 * b))  =
        ENNReal.ofReal (Real.pi * T / (Real.Gamma a * Real.Gamma b)) := by
    apply (ENNReal.mul_left_inj hC0 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mp
    calc
      _ = C *  ∫⁻ u : ℂ,
          ENNReal.ofReal (‖u‖ ^ (-2 * a) * ‖u - z‖ ^ (-2 * b))  := by
            ring
      _ = _ :=  by
        let A : ℂ → ℝ → ENNReal := fun u t => ENNReal.ofReal
          (t ^ (a - 1) * Real.exp (-(‖u‖ ^ 2 * t)))
        let B : ℂ → ℝ → ENNReal := fun u s => ENNReal.ofReal
          (s ^ (b - 1) * Real.exp (-(‖u - z‖ ^ 2 * s)))
        let F (u : ℂ) (t s : ℝ) := A u t * B u s
        let C  := ENNReal.ofReal (Real.Gamma a) * ENNReal.ofReal (Real.Gamma b)
        have hFactor (u : ℂ) (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
            F u t s = ENNReal.ofReal (t ^ (a - 1) * s ^ (b - 1)) *
              ENNReal.ofReal (Real.exp (-(‖u‖ ^ 2 * t)) *
                Real.exp (-(‖u - z‖ ^ 2 * s))) := by
          dsimp [F, A, B]
          calc
            _ = ENNReal.ofReal
                  ( t ^ (a - 1) * Real.exp (-(‖u‖ ^ 2 * t))  *
                    (s ^ (b - 1) * Real.exp (-(‖u - z‖ ^ 2 * s)))) := by
                    rw [← ENNReal.ofReal_mul (by positivity)]
            _ = ENNReal.ofReal ( t ^ (a - 1) * s ^ (b - 1)  *
                  (Real.exp (-(‖u‖ ^ 2 * t)) *
                    Real.exp (-(‖u - z‖ ^ 2 * s)))) := by
                    ring_nf
            _ = _ := by
                    grind [ENNReal.ofReal_mul, mul_nonneg, Real.rpow_nonneg]
        calc
          _ = ∫⁻ u : ℂ, C *
              ENNReal.ofReal (‖u‖ ^ (-2 * a) * ‖u - z‖ ^ (-2 * b)) := by
                symm
                rw [lintegral_const_mul C (by fun_prop)]
          _ = ∫⁻ u : ℂ, ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0, F u t s := by
                apply lintegral_congr_ae
                exact by
                    filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume z] with u hu0 huz
                    have hA := lintegral_laplace_power_mul ha (norm_pos_iff.mpr hu0)
                    have hB := lintegral_laplace_power_mul hb (norm_pos_iff.mpr (sub_ne_zero.mpr huz))
                    calc
                      _ =
                           ENNReal.ofReal (Real.Gamma a) * ENNReal.ofReal (‖u‖ ^ (-2 * a))  *
                            (ENNReal.ofReal (Real.Gamma b) * ENNReal.ofReal (‖u - z‖ ^ (-2 * b))) := by
                              rw [ENNReal.ofReal_mul (by positivity)]
                              ring
                      _ = _ := Eq.trans (by grind) (lintegral_lintegral_mul (by fun_prop) (by fun_prop)).symm
          _ = _ :=  by
            calc
              _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ u : ℂ, ∫⁻ s : ℝ in Ioi 0, F u t s := by
                    rw [lintegral_lintegral_swap (by fun_prop)]
              _ = _ := by
                    apply lintegral_congr_ae
                    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                    rw [lintegral_lintegral_swap (by fun_prop)] 
          _ = _ := by
                rw [show  ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0, ∫⁻ u : ℂ, F u t s  =
              ENNReal.ofReal Real.pi *
                 ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0,
                  ENNReal.ofReal (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
                    Real.exp (-( t * s / (t + s)  * ‖z‖ ^ (2 : ℝ))))  by
                    exact  calc
                      _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0,
                            ENNReal.ofReal (t ^ (a - 1) * s ^ (b - 1)) *
                              ENNReal.ofReal ( Real.pi / (t + s)  *
                                Real.exp (-(t * s / (t + s)) * ‖z‖ ^ 2)) := by
                              apply lintegral_congr_ae
                              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                              apply lintegral_congr_ae
                              filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                              exact (show  ∫⁻ u : ℂ, F ..  =
                                     ∫⁻ u : ℂ, ENNReal.ofReal _ *
                                      ENNReal.ofReal _  by grind).trans (lintegral_laplace_gaussian_product (mem_Ioi.mp ht) (mem_Ioi.mp hs) ..)
                      _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0,
                            ENNReal.ofReal Real.pi * ENNReal.ofReal
                              (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
                                Real.exp (-( t * s / (t + s)  * ‖z‖ ^ (2 : ℝ)))) := by
                              apply lintegral_congr_ae
                              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                              apply lintegral_congr_ae
                              filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                              have hcoef : 0 ≤ t ^ (a - 1) * s ^ (b - 1) :=
                                mul_nonneg (Real.rpow_nonneg (le_of_lt (mem_Ioi.mp ht)) _) (Real.rpow_nonneg (le_of_lt (mem_Ioi.mp hs)) _)
                              calc
                                _ = ENNReal.ofReal
                                    ( t ^ (a - 1) * s ^ (b - 1)  *
                                      ( Real.pi / (t + s)  * Real.exp (-(t * s / (t + s)) * ‖z‖ ^ 2))) := by
                                        simp_all
                                _ = ENNReal.ofReal
                                    (Real.pi * (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
                                      Real.exp (-( t * s / (t + s)  * ‖z‖ ^ 2)))) := by
                                        ring_nf
                                _ = _ := by
                                  simp [← ENNReal.ofReal_mul Real.pi_pos.le]
                      _ = _ :=  by
                        calc
                          _ = ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal Real.pi *  ∫⁻ s : ℝ in Ioi 0,
                              ENNReal.ofReal (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
                                Real.exp (-( t * s / (t + s)  * ‖z‖ ^ (2 : ℝ))))  := by
                                apply lintegral_congr_ae
                                filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                                rw [lintegral_const_mul _ (by fun_prop)]
                          _ = _ := by rw [lintegral_const_mul _ (by fun_prop)]  , laplace_parameter_lintegral ha' hb' hab (norm_pos_iff.mpr hz)] 
      _ = _ := by
            rw [show C = ENNReal.ofReal (Real.Gamma a * Real.Gamma b) by rw [ENNReal.ofReal_mul (by positivity)], ENNReal.ofReal_div_of_pos hCpos, ENNReal.div_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hCpos)
              ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity)]
  grind

include hz hk hβ hβ₂

/-- The positive planar Riesz kernel is integrable exactly in the range needed below. -/
theorem positive_riesz_convolution_integrable :
    Integrable (fun u  => ‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2)) volume := by
  rw [integrableOn_two_point_rpow_iff _ _ hz]
  constructor
  · linarith
  grind

/-- Positive Riesz convolution on the plane, evaluated by Laplace, Gaussian, and beta integrals.
The variables are the source exponents: `|u|^(-β) |u-z|^(k-2)`. -/
theorem positive_riesz_convolution_integral :
     ∫ u , ‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2)  =
      Real.pi * (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
        Real.Gamma ((β - k) / 2) /
          (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
            Real.Gamma (1 + (k - β) / 2))) * ‖z‖ ^ (k - β) := by
  have hInt := positive_riesz_convolution_integrable hk hβ hβ₂ z hz
  have hnonneg : 0 ≤ᵐ[volume]
       fun u  => ‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2)  := by
    filter_upwards [] with u
    positivity
  have ha : 0 < β / 2 := by linarith
  have ha' : β / 2 < 1 := by linarith
  have hb : 0 < 1 - k / 2 := by linarith
  have hb' : 1 - k / 2 < 1 := by linarith
  have hab : 1 < β / 2 + (1 - k / 2) := by linarith
  have hlin := positive_riesz_lintegral_formula ha' ha hb' z hab hz hb
  have hlin' :
       ∫⁻ u , ENNReal.ofReal (‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2))  =
        ENNReal.ofReal (Real.pi *
          (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
            Real.Gamma ((β - k) / 2) /
              (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
                Real.Gamma (1 + (k - β) / 2))) * ‖z‖ ^ (k - β)) := by
    grind
  have hreal : ENNReal.ofReal (∫ u , ‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2)) =
      ENNReal.ofReal (Real.pi * (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
        Real.Gamma ((β - k) / 2) /
          (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
            Real.Gamma (1 + (k - β) / 2))) * ‖z‖ ^ (k - β)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt hnonneg]
    assumption
  have h6 : 0 < 1 + (k - β) / 2 := by linarith
  have hrhs : 0 ≤ Real.pi *
      (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
        Real.Gamma ((β - k) / 2) /
          (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
            Real.Gamma (1 + (k - β) / 2))) * ‖z‖ ^ (k - β) := by
    positivity
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg) hrhs).mp hreal

end DOZZ.Proofs
