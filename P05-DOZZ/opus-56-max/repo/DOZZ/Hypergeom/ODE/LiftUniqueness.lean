module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Complex.Norm
public import DOZZ.Hypergeom.Planar.RadialCriteria
public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public noncomputable section

open Set Metric MeasureTheory
open scoped Topology

namespace DOZZ.Proofs

def segmentNormSq (u z : ℂ) (t : ℝ) : ℝ :=
  Complex.normSq (u - (t : ℂ) * z)

variable {k : ℝ} (u : ℂ) (hk : 0 < k) {β : ℝ} (w : ℂ) (hk₂ : k < 2) (hβ : k < β) (z : ℂ)
  (hw : ‖w‖ ≤ 1 / 2) {t : ℝ} (hβ₂ : β < 2) (ht : t ∈ Icc (0 : ℝ) 1)

theorem segmentNormSq_formula :
    segmentNormSq u z t = ‖u‖ ^ 2 - 2 * t * (z * star u).re + t ^ 2 * ‖z‖ ^ 2 := by
  dsimp [segmentNormSq]
  rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring_nf

theorem segmentNormSq_hasDerivAt :
    HasDerivAt (segmentNormSq u z) (2 * t * ‖z‖ ^ 2 - 2 * (z * star u).re) t := by
  change HasDerivAt (fun s : ℝ => _) _ _
  rw [show (fun s : ℝ => segmentNormSq ..) =
      fun s => ‖u‖ ^ 2 - 2 * s * (z * star u).re + s ^ 2 * ‖z‖ ^ 2 by
      funext s
      exact segmentNormSq_formula ..]
  convert  ((hasDerivAt_const t (‖u‖ ^ 2)).sub
    ((hasDerivAt_id t).const_mul (2 * (z * star u).re))).add
    (((hasDerivAt_id t).pow 2).const_mul (‖z‖ ^ 2))  using 1
  · ext s
    simp
    ring_nf
  grind

def segmentRpow (k : ℝ) (u z : ℂ) (t : ℝ) : ℝ :=
  segmentNormSq u z t ^ (k / 2)

include hw ht in
theorem unitSegment_normSq_bounds :
    1 / 4 ≤ segmentNormSq 1 w t ∧ segmentNormSq 1 w t ≤ 9 / 4 := by
  have hv : ‖t * w‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans hw
  have hlow : 1 / 2 ≤ ‖(1 : ℂ) - t * w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (t * w)
    grind [norm_one]
  have hupp : ‖(1 : ℂ) - t * w‖ ≤ 3 / 2 := by
    grind [norm_sub_le, norm_one]
  rw [show segmentNormSq .. = ‖(1 : ℂ) - t * w‖ ^ 2 by
      simp [segmentNormSq, Complex.normSq_eq_norm_sq]]
  have hlo2 := pow_le_pow_left₀ (by norm_num) hlow 2
  have hup2 := pow_le_pow_left₀ (norm_nonneg _) hupp 2
  grind

def unitTaylorPath (k : ℝ) (w : ℂ) (t : ℝ) : ℝ :=
  segmentRpow k 1 w t - 1 + k * t * w.re

include hw ht hk hk₂

theorem unitTaylorPath_deriv_bound :
    ‖k * ((segmentNormSq 1 w t ^ (k / 2 - 1) - 1) *
      (t * ‖w‖ ^ 2 - w.re) + t * ‖w‖ ^ 2)‖ ≤
       k * (1 +  15 / 4  * ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))  * ‖w‖ ^ 2 := by
  let p  := k / 2 - 1
  let L  :=  -p  * (1 / 4) ^ (p - 1)
  have hp : p < 0 := by grind
  have hL : 0 ≤ L := by
    bound
  have hbounds := unitSegment_normSq_bounds w hw ht
  have hone : (1 : ℝ) ∈ Icc (1 / 4) (9 / 4) := by norm_num
  have hpowdiff : |segmentNormSq 1 w t ^ p - 1| ≤ L * |segmentNormSq 1 w t - 1| := by
    have h := (show LipschitzOnWith  (-p * (1/4 : ℝ) ^ (p - 1)).toNNReal  (fun x : ℝ => x ^ p) _ by
        apply (convex_Icc ..).lipschitzOnWith_of_nnnorm_deriv_le
        · intro x hx
          exact (Real.hasDerivAt_rpow_const
            (Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1)))).differentiableAt
        · intro x hx
          have hpow : x ^ (p - 1) ≤ (1/4) ^ (p - 1) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1 (by linarith)
          apply NNReal.coe_le_coe.mp
          rw [coe_nnnorm, Real.coe_toNNReal _ (by positivity), Real.deriv_rpow_const, Real.norm_eq_abs, abs_mul, abs_of_neg hp,
            abs_of_nonneg (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by norm_num) hx.1)) _)]
          bound).norm_sub_le hbounds hone
    grind [Real.coe_toNNReal, Real.norm_eq_abs, Real.one_rpow]
  have ht₀ : 0 ≤ t := ht.1
  have hRe  := Complex.abs_re_le_norm w
  have hss : ‖w‖ ^ 2 ≤  1 / 2  * ‖w‖ := by
    linarith only [mul_le_mul_of_nonneg_left hw (norm_nonneg w)]
  have hts : t * _ ≤ ‖w‖ ^ 2 := mul_le_of_le_one_left (by positivity) ht.2
  have htw : |t * w.re| ≤ _ := Eq.trans_le (by simp_all) ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hRe)
  have hqdiff : |segmentNormSq 1 w t - 1| ≤  5 / 2  * ‖w‖ := by
    have hqformula : segmentNormSq 1 w t - 1 =
        -(2 * (t * w.re)) + t ^ 2 * ‖w‖ ^ 2 := by
      rw [segmentNormSq_formula]
      simp
      ring
    rw [hqformula]
    calc
      |-(2 * (t * w.re)) + t ^ 2 * ‖w‖ ^ 2| ≤ 2 * |t * w.re| + t ^ 2 * ‖w‖ ^ 2 := (abs_add_le _ _).trans_eq (by simp)
      _ ≤ 2 * ‖w‖ +  1 / 2  * ‖w‖ := by
        nlinarith
      _ =  5 / 2  * ‖w‖ := by ring
  have hlin : |t * ‖w‖ ^ 2 - w.re| ≤  3 / 2  * ‖w‖ := by
    calc
      |t * ‖w‖ ^ 2 - w.re| ≤ t * ‖w‖ ^ 2 + |w.re| := (abs_sub _ _).trans_eq (by simp_all)
      _ ≤  1 / 2  * ‖w‖ + ‖w‖ := by linarith
      _ =  3 / 2  * ‖w‖ := by ring
  have hpowdiff' : |segmentNormSq 1 w t ^ p - 1| ≤  5 / 2  * L * ‖w‖ := by
    nlinarith
  have hlast : |t * ‖w‖ ^ 2| ≤ ‖w‖ ^ 2 := by
    grind [abs_of_nonneg]
  have hmain : |(segmentNormSq 1 w t ^ p - 1) *
      (t * ‖w‖ ^ 2 - w.re) + t * ‖w‖ ^ 2| ≤
        ( 15 / 4  * L + 1) * ‖w‖ ^ 2 := by
    calc
      _ ≤ |segmentNormSq 1 w t ^ p - 1| *
          |t * ‖w‖ ^ 2 - w.re| + |t * ‖w‖ ^ 2| := (abs_add_le _ _).trans_eq (by simp)
      _ = |segmentNormSq 1 w t ^ p - 1| *
          |t * ‖w‖ ^ 2 - w.re| + |t * ‖w‖ ^ 2| := by rfl
      _ ≤   5 / 2  * L * ‖w‖  * ( 3 / 2  * ‖w‖) + ‖w‖ ^ 2 := by
            gcongr
      _ = _ := by ring
  rw [Real.norm_eq_abs]
  have hk_nonneg  := le_of_lt hk
  exact (Eq.trans_le (by grind) (mul_le_mul_of_nonneg_left hmain hk_nonneg)).trans_eq (by grind)

omit ht

/-- The normalized corrected Taylor remainder is quadratically small on the half-unit disk. -/
theorem norm_unit_taylor_remainder_le :
    |‖1 - w‖ ^ k - 1 + k * w.re| ≤
       k * (1 +  15 / 4  * ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))  * ‖w‖ ^ 2 := by
  have hmean := norm_image_sub_le_of_norm_deriv_le_segment' (by
      intro t ht
      exact (show HasDerivAt (unitTaylorPath k w) (k * ((segmentNormSq 1 w t ^ (k / 2 - 1) - 1) * (t * ‖w‖ ^ 2 - w.re) + t * ‖w‖ ^ 2)) t by
          have hbounds := unitSegment_normSq_bounds w hw ht
          have hq : 0 < segmentNormSq 1 w t := lt_of_lt_of_le (by norm_num) hbounds.1
          have hp : HasDerivAt (segmentRpow k (1 : ℂ) w) (k * segmentNormSq (1 : ℂ) w t ^ (k / 2 - 1) * (t * ‖w‖ ^ 2 - (w * star (1 : ℂ)).re)) t := by
              unfold segmentRpow
              change HasDerivAt ((fun x : ℝ => x ^ (k / 2)) ∘ _) _ _
              have hpow := (Real.hasDerivAt_rpow_const (x := segmentNormSq ..)
                (p := k / 2) (Or.inl hq.ne')).comp t (segmentNormSq_hasDerivAt (t := t) ..)
              grind
          have hlinear : HasDerivAt (fun s  => k * s * w.re) (k * w.re) t := by
            convert (hasDerivAt_id t).const_mul (k * w.re) using 1
            · grind
            simp
          unfold unitTaylorPath
          have h := (hp.sub_const 1).add hlinear
          convert h using 1
          grind).hasDerivWithinAt) (by
      intro t ht
      exact unitTaylorPath_deriv_bound hk w hk₂ hw (Ico_subset_Icc_self ht))
    (1 : ℝ) (by simp)
  have hzero : unitTaylorPath k w 0 = 0 := by
    simp [unitTaylorPath, segmentRpow, segmentNormSq]
  have hone : unitTaylorPath k w 1 = ‖(1 : ℂ) - w‖ ^ k - 1 + k * w.re := by
    simp [unitTaylorPath, segmentRpow, segmentNormSq, Complex.normSq_eq_norm_sq]
    calc
      (‖(1 : ℂ) - w‖ ^ 2) ^ (k / 2) = ‖(1 : ℂ) - w‖ ^ ((2 : ℝ) * (k / 2)) := Eq.trans (by simp) (Real.rpow_mul (norm_nonneg _) 2 (k / 2)).symm
      _ = _ := by ring_nf
  simp_all

omit hw hk hk₂

theorem rpow_tail_normalize {r : ℝ} (s : ℝ) (hr : 0 < r) :
    r ^ k * (s / r) ^ 2 / r ^ β = s ^ 2 * r ^ (k - 2 - β) := by
  have hpow1 : r ^ k / r ^ 2 = r ^ (k - 2) := by
    simpa using (Real.rpow_sub hr k (2 : ℝ)).symm
  have hpow2  :=
    (Real.rpow_sub hr (k - 2) β).symm
  grind

theorem measurable_planarTaylorRemainder :
    Measurable (DOZZ.planarTaylorRemainder k β z) := by
  change Measurable fun u : ℂ =>
   (_ +  k / 2  * _ *
     _) / _
  fun_prop

include hk hβ hβ₂ in
/-- The corrected Taylor kernel is absolutely integrable in the convergence window of
`DOZZ.planar_taylor_integral`. -/
theorem integrable_planarTaylorRemainder (hβlin : β < k + 1) :
    ∀ z , Integrable (DOZZ.planarTaylorRemainder k β z) volume := by
  intro z
  by_cases hz : z = 0
  · subst z
    rw [show DOZZ.planarTaylorRemainder k β 0 = fun _  => (0 : ℝ) by
        funext u
        simp [DOZZ.planarTaylorRemainder]]
    fun_prop
  · have hball : IntegrableOn (DOZZ.planarTaylorRemainder k β z) (ball (0 : ℂ) (2 * ‖z‖)) volume := by
        let R  := 2 * ‖z‖
        have hR : 0 < R := by positivity
        apply (((((integrableOn_norm_rpow_ball_iff (-β) R hR).2 (by linarith)).const_mul ((3 * ‖z‖) ^ k)).add ((integrableOn_norm_rpow_ball_iff (k - β) R hR).2 (by linarith))).add (((integrableOn_norm_rpow_ball_iff (k - 1 - β) R hR).2 (by linarith)).const_mul (k * ‖z‖))).mono' (measurable_planarTaylorRemainder   z).aestronglyMeasurable
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with u hu
        rw [Real.norm_eq_abs]
        have hball : ‖u‖ < 2 * ‖z‖ := (by
simp_all [R])
        by_cases hu : u = 0
        · subst u
          simp [DOZZ.planarTaylorRemainder, ne_of_gt (lt_trans hk hβ), ne_of_lt (by linarith : k - β < 0), ne_of_lt (by linarith : k - 1 - β < 0)]
        · have hr  := norm_pos_iff.mpr hu
          have hden  := Real.rpow_pos_of_pos hr β
          have hpow₀ : ‖u‖ ^ (-β) = 1 / ‖u‖ ^ β := Eq.trans (by simp) ((Real.rpow_sub hr 0 β).trans (by simp))
          have hpow₁  :=
            (Real.rpow_sub hr k β).symm
          have hpow₂  := (Real.rpow_sub hr (k - 1) β).symm
          change |(_ +  k / 2  * _ *
            _) / _| ≤ _
          rw [abs_div, abs_of_pos hden]
          calc
            _ ≤ (3 * ‖z‖) ^ k * (1 / ‖u‖ ^ β) +
                ‖u‖ ^ k / ‖u‖ ^ β +
                k * ‖z‖ * (‖u‖ ^ (k - 1) / ‖u‖ ^ β) := (div_le_div_of_nonneg_right (show |‖u - z‖ ^ k - ‖u‖ ^ k +  k / 2  * ‖u‖ ^ k * (z / u + star z / star u).re| ≤ (3 * ‖z‖) ^ k + ‖u‖ ^ k + k * ‖z‖ * ‖u‖ ^ (k - 1) by
              have hshift : ‖u - z‖ ^ k ≤ (3 * ‖z‖) ^ k := by
                have hnorm : ‖u - z‖ ≤ 3 * ‖z‖ := (norm_sub_le ..).trans (by linarith)
                gcongr
              let w  := z / u
              have hlin : |(z / u + star z / star u).re| ≤ 2 * (‖z‖ / ‖u‖) := by
                rw [show star z / star u = star w by
                    dsimp [w]
                    simp]
                calc
                  |(w + star w).re| ≤ 2 * ‖w‖ := (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans_eq (by simp [two_mul]))
                  _ = 2 * (‖z‖ / ‖u‖) := by rw [norm_div]
              have hpow : ‖u‖ ^ (k - 1) = ‖u‖ ^ k / ‖u‖ := by
                simpa using  Real.rpow_sub (norm_pos_iff.mpr hu) k 1 
              have hcounter : |(k / 2) * ‖u‖ ^ k *
                  (z / u + star z / star u).re| ≤ k * ‖z‖ * ‖u‖ ^ (k - 1) := by
                rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤  k / 2  * ‖u‖ ^ k)]
                calc
                   k / 2  * ‖u‖ ^ k * |(z / u + star z / star u).re|
                      ≤  k / 2  * ‖u‖ ^ k * (2 * (‖z‖ / ‖u‖)) := by
                          gcongr
                  _ = k * (‖u‖ ^ k * (‖z‖ / ‖u‖)) := by ring
                  _ = k * ‖z‖ * ‖u‖ ^ (k - 1) := by grind
              grind [Real.rpow_nonneg]) hden.le).trans_eq (by ring)
            _ = (3 * ‖z‖) ^ k * ‖u‖ ^ (-β) +
                ‖u‖ ^ (k - β) + k * ‖z‖ * ‖u‖ ^ (k - 1 - β) := by
                  grind
    have htail : IntegrableOn (DOZZ.planarTaylorRemainder k β z) (ball (0 : ℂ) (2 * ‖z‖))ᶜ volume := by
        apply (((integrableOn_norm_rpow_ball_compl_iff (k - 2 - β) _ (by positivity)).2 (by linarith)).const_mul ( k * (1 +  15 / 4  *
                        ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))  * ‖z‖ ^ 2)).mono' (measurable_planarTaylorRemainder   z).aestronglyMeasurable
        filter_upwards [ae_restrict_mem  Metric.isOpen_ball.measurableSet.compl ] with u hu
        have hk₂  :=  lt_trans hβ hβ₂ 
        have hu : u ≠ 0 := (by
intro hu0
simp_all)
        have hlarge : 2 * ‖z‖ ≤ ‖u‖ :=  by simp_all 
        have hr  := norm_pos_iff.mpr hu
        change |(_ +  k / 2  * _ *
            _) / _| ≤ _
        rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hr β)]
        have htail := div_le_div_of_nonneg_right (show |‖u - z‖ ^ k - ‖u‖ ^ k +  k / 2  * ‖u‖ ^ k * (z / u + star z / star u).re| ≤  k * (1 +  15 / 4  * ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))  * ‖u‖ ^ k * ‖z / u‖ ^ 2 by
            let w  := z / u
            have hfactor : ‖u - z‖ ^ k = ‖u‖ ^ k * ‖(1 : ℂ) - w‖ ^ k := by
              rw [show u - z = u * ((1 : ℂ) - w) by grind, norm_mul, Real.mul_rpow (norm_nonneg u) (by positivity)]
            have hlinear : (z / u + star z / star u).re = 2 * w.re := by
              rw [show star z / star u = star w by
                  dsimp [w]
                  simp]
              simp
              ring
            rw [show ‖u - z‖ ^ k - ‖u‖ ^ k +  k / 2  * ‖u‖ ^ k *
                (z / u + star z / star u).re =
                ‖u‖ ^ k * (‖(1 : ℂ) - w‖ ^ k - 1 + k * w.re) by grind]
            have hnorm  := Real.rpow_nonneg (norm_nonneg u) k
            exact Eq.trans_le (by simp_all) ((mul_le_mul_of_nonneg_left (norm_unit_taylor_remainder_le hk w hk₂ (by
                                                               rw [norm_div]
                                                               apply (div_le_iff₀ (norm_pos_iff.mpr hu)).2
                                                               linarith)) hnorm).trans_eq (by ring))) (Real.rpow_nonneg hr.le β)
        calc
          _ ≤  k * (1 +  15 / 4  * ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))  *
              ‖u‖ ^ k * ‖z / u‖ ^ 2 / ‖u‖ ^ β := by assumption
          _ =  _ := by
            rw [norm_div]
            grind [rpow_tail_normalize]
    rw [← integrableOn_univ, ← Set.union_compl_self (ball (0 : ℂ) (2 * ‖z‖)),
      integrableOn_union]
    grind

theorem measurable_planarDifferenceKernel :
    Measurable (DOZZ.planarDifferenceKernel k β z) := by
  change Measurable fun u : ℂ =>
   _ / _
  fun_prop

include hk hβ

theorem abs_planarDifferenceKernel_local_le (hball : ‖u‖ < 2 * ‖z‖) :
    |DOZZ.planarDifferenceKernel k β z u| ≤
      (3 * ‖z‖) ^ k * ‖u‖ ^ (-β) + ‖u‖ ^ (k - β) := by
  by_cases hu : u = 0
  · subst u
    simp [DOZZ.planarDifferenceKernel, ne_of_gt (lt_trans hk hβ), ne_of_lt (by linarith : k - β < 0)]
  · have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hpow  :=
      Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le ..).trans (by linarith) : ‖u - z‖ ≤ 3 * ‖z‖) hk.le
    have hden  := Real.rpow_pos_of_pos hr β
    have hneg : ‖u‖ ^ (-β) = 1 / ‖u‖ ^ β := by
      rw [show -β = 0 - β by ring, Real.rpow_sub hr, Real.rpow_zero]
    have hsub  :=
      (Real.rpow_sub hr k β).symm
    change |_ / _| ≤ _
    rw [abs_div, abs_of_pos hden]
    calc
      _ ≤ (3 * ‖z‖) ^ k * (1 / ‖u‖ ^ β) +
          ‖u‖ ^ k / ‖u‖ ^ β := (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add
                                                        (by grind [Real.rpow_nonneg])
                                                        (by grind [Real.rpow_nonneg])) : |‖u - z‖ ^ k - ‖u‖ ^ k| ≤
        (3 * ‖z‖) ^ k + ‖u‖ ^ k) hden.le).trans_eq (by ring)
      _ = _ := by grind

include hβ₂

theorem integrable_planarDifferenceKernel (hβtail : k + 1 < β) :
    ∀ z , Integrable (DOZZ.planarDifferenceKernel k β z) volume := by
  intro z
  by_cases hz : z = 0
  · subst z
    rw [show DOZZ.planarDifferenceKernel k β 0 = fun _  => (0 : ℝ) by
        funext u
        simp [DOZZ.planarDifferenceKernel]]
    fun_prop
  · have hball : IntegrableOn (DOZZ.planarDifferenceKernel k β z) (ball (0 : ℂ) (2 * ‖z‖)) volume := by
        let R  := 2 * ‖z‖
        apply ((((integrableOn_norm_rpow_ball_iff (-β) R (by positivity)).2 (by linarith)).const_mul ((3 * ‖z‖) ^ k)).add ((integrableOn_norm_rpow_ball_iff (k - β) R (by positivity)).2 (by linarith))).mono' (measurable_planarDifferenceKernel   z).aestronglyMeasurable
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with u hu
        exact abs_planarDifferenceKernel_local_le u hk hβ z (by
            simp_all [R])
    have htail : IntegrableOn (DOZZ.planarDifferenceKernel k β z) (ball (0 : ℂ) (2 * ‖z‖))ᶜ volume := by
        let R  := 2 * ‖z‖
        let p  := k - 1 - β
        have hR : 0 < R := by positivity
        have hp : p < -2 := by linarith
        apply (((integrableOn_norm_rpow_ball_compl_iff p R hR).2 hp).const_mul ((k +  k * (1 +  15 / 4  *
                                                                              ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))  / 2) * ‖z‖)).mono' (measurable_planarDifferenceKernel   z).aestronglyMeasurable
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with u hu
        have hlarge : 2 * ‖z‖ ≤ ‖u‖ := by
          by_contra h
          exact hu (by simpa using  lt_of_not_ge h )
        have hu : u ≠ 0 := by
          intro hu0
          simp_all
        have hr  := norm_pos_iff.mpr hu
        let w  := z / u
        have hw : ‖w‖ ≤ 1 / 2 := by
          rw [norm_div]
          apply (div_le_iff₀ hr).2
          linarith
        let T  := k * (1 +  15 / 4  *
          ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))
        have hT : 0 ≤ T := by
          bound
        have hRe  := Complex.abs_re_le_norm w
        have hfirst : |‖(1 : ℂ) - w‖ ^ k - 1| ≤ (k + T / 2) * ‖w‖ := by
          calc
            |‖(1 : ℂ) - w‖ ^ k - 1| ≤ |‖(1 : ℂ) - w‖ ^ k - 1 + k * w.re| + |k * w.re| := Eq.trans_le (by simp) (abs_sub _ _)
            _ ≤ T * ‖w‖ ^ 2 + k * ‖w‖ := by
              refine add_le_add (norm_unit_taylor_remainder_le hk w (by linarith) hw) ?_
              simp_all [abs_of_nonneg hk.le]
            _ ≤  T / 2  * ‖w‖ + k * ‖w‖ := by
              have hsq : ‖w‖ ^ 2 ≤  1 / 2  * ‖w‖ := by nlinarith [norm_nonneg w]
              nlinarith
            _ = _ := by ring
        have hfactor : ‖u - z‖ ^ k = ‖u‖ ^ k * ‖(1 : ℂ) - w‖ ^ k := by
          have heq : u - z = u * ((1 : ℂ) - w) := by
            grind
          grind [norm_mul, Real.mul_rpow]
        have hnum : |‖u - z‖ ^ k - ‖u‖ ^ k| ≤
            (k + T / 2) * ‖u‖ ^ k * ‖w‖ := by
          rw [hfactor]
          have hpow  := Real.rpow_nonneg (norm_nonneg u) k
          exact (Eq.trans_le (by
      rw [show ‖u‖ ^ k * ‖(1 : ℂ) - w‖ ^ k - ‖u‖ ^ k =
      ‖u‖ ^ k * (‖(1 : ℂ) - w‖ ^ k - 1) by ring,
      abs_mul, abs_of_nonneg hpow]) (mul_le_mul_of_nonneg_left hfirst hpow)).trans_eq (by ring)
        have hden  := Real.rpow_pos_of_pos hr β
        have hpow₁ : ‖u‖ ^ k / ‖u‖ = ‖u‖ ^ (k - 1) := by
          simpa using (Real.rpow_sub hr k 1).symm
        have hpow₂  :=
          (Real.rpow_sub hr (k - 1) β).symm
        have hwNorm : ‖w‖ = ‖z‖ / ‖u‖ := by dsimp [w]; simp
        change |_ / _| ≤ _
        rw [abs_div, abs_of_pos hden]
        calc
          _ ≤ (k + T / 2) * ‖z‖ *
              (‖u‖ ^ k / ‖u‖) / ‖u‖ ^ β := (div_le_div_of_nonneg_right hnum hden.le).trans_eq (by grind)
          _ ≤ _ := Eq.trans_le (by grind) le_rfl
    rw [← integrableOn_univ, ← Set.union_compl_self (ball (0 : ℂ) (2 * ‖z‖)),
      integrableOn_union]
    grind

end DOZZ.Proofs

section

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

open MeasureTheory Set

open scoped Interval

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

open MeasureTheory Set

open scoped Interval

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

open Set

open scoped NNReal

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

open Set

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

open Set

namespace DOZZ.Proofs

end DOZZ.Proofs

end
