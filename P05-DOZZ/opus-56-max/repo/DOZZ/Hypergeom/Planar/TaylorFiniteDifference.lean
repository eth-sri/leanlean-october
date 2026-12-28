module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Calculus.Taylor
public import DOZZ.Hypergeom.ODE.LiftUniqueness

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DOZZ.Proofs

/-- Mathlib's complex beta integral on real parameters is the cast of the corresponding real
interval integral. -/
theorem betaIntegral_ofReal (x y : ℝ) :
    Complex.betaIntegral x y =
      (↑(∫ t : ℝ in Ioc 0 1, t ^ (x - 1) * (1 - t) ^ (y - 1)) : ℂ) := by
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one]
  exact Eq.trans (by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [show x - 1 = ((x - 1 : ℝ) : ℂ) by simp, show (y : ℂ) - 1 = ((y - 1 : ℝ) : ℂ) by simp, show (1 : ℂ) - (t : ℝ) = ((1 - t : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow (le_of_lt ht.1), ← Complex.ofReal_cpow (by grind)]
          simp) integral_ofReal

theorem beta_change_variables (x y : ℝ) :
     ∫ v : ℝ in Ioi 0, v ^ (x - 1) * (1 + v) ^ (-(x + y))  =
      ∫ t  in Ioc 0 1, t ^ (x - 1) * (1 - t) ^ (y - 1) := by
  let f (v : ℝ) := v / (1 + v)
  have hInj : InjOn f (Ioi (0 : ℝ)) := by
    intro v hv w hw h
    grind
  have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      
    measurableSet_Ioi (by
      intro v hv
      have hvpos  := mem_Ioi.mp hv
      exact (show HasDerivAt _ ((1 + v) ^ 2)⁻¹ v by
convert  (hasDerivAt_id v).div (by
convert (hasDerivAt_id v).const_add 1 using 1
rfl) (show 0 < 1 + v by linarith).ne'  using 1
· rfl
simp).hasDerivWithinAt) hInj fun t  => t ^ (x - 1) * (1 - t) ^ (y - 1)
  rw [show f '' Ioi _ = Ioo 0 1 by
      ext t
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv'  := mem_Ioi.mp hv
        constructor
        · positivity
        · rw [div_lt_one (by linarith)]
          linarith
      · rintro ⟨ht, ht1⟩
        refine ⟨t / (1 - t), div_pos ht (sub_pos.mpr ht1), ?_⟩
        grind, setIntegral_congr_set Ioo_ae_eq_Ioc] at hchange
  exact Eq.trans (by
          symm
          apply setIntegral_congr_fun measurableSet_Ioi
          intro v hv
          have hv0 : 0 < v := hv
          have hd : 0 < 1 + v := by linarith
          change _ *
              _ =
            _ * (1 + v) ^ _
          rw [show 1 - f v = 1 / (1 + v) by grind, abs_of_pos (by positivity), ← Real.rpow_natCast _ 2, Real.div_rpow hv0.le hd.le, Real.div_rpow zero_le_one hd.le, Real.one_rpow, Real.rpow_neg hd.le]
          have hpowers : (1 + v) ^ (2 : ℝ) * (1 + v) ^ (x - 1) * (1 + v) ^ (y - 1) =
              (1 + v) ^ (x + y) := by
            rw [← Real.rpow_add hd, ← Real.rpow_add hd]
            ring_nf
          grind) hchange.symm

variable {f : ℝ → ℝ} {p : ℝ} (k a : ℝ) (hk : 0 < k) {s : Set ℝ} (x : ℂ) (hk₂ : k < 2) (hp : 0 < p)
  (ha : 1 < a) {t : ℝ} (h0 : (0 : ℝ) ∈ s) (hx : x ≠ 0) (ha₂ : a < 2)

include hp

theorem one_sub_rpow_abs_le {v : ℝ} (hv : v ∈ Ioc 0 1) : |(1 + v) ^ (-p) - 1| ≤ p * v := by
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖deriv (fun y : ℝ => (1 + y) ^ (-p)) x‖ ≤ p := by
    intro x hx
    have h := (Real.hasDerivAt_rpow_const (x := 1 + x) (p := -p)
      (Or.inl (by grind))).comp x ((hasDerivAt_id x).const_add 1)
    rw [show deriv .. =
         -p  * (1 + x) ^ (-p - 1) by simpa [Function.comp_def] using h.deriv]
    have hpow : (1 + x) ^ (-p - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by grind) (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp,
      abs_of_nonneg (Real.rpow_nonneg (by grind) _)]
    simp_all
  simpa [abs_of_pos hv.1] using  Convex.norm_image_sub_le_of_norm_deriv_le
                                         (by
                                           intro x hx
                                           exact (Real.hasDerivAt_rpow_const  
                                             (Or.inl (by grind))).differentiableAt.comp x
                                               (by fun_prop)) hderiv (convex_Icc ..) (left_mem_Icc.mpr (by norm_num))
                                          ⟨le_of_lt hv.1, hv.2⟩

include ha ha₂

theorem beta_ibp_derivative_integrable :
    IntegrableOn
      (fun v  =>  -p  * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (1 - a)))
      (Ioi 0) := by
  let c : ℝ := p / (a - 1)
  have hc : 0 < c := div_pos hp (by linarith)
  have hnearPow : IntegrableOn (fun v : ℝ => v ^ (1 - a)) (Ioc 0 1) := by
    rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
  have hnearDom : IntegrableOn (fun v  => c * v ^ (1 - a)) _ := hnearPow.integrable.const_mul c
  have hnear : IntegrableOn
      (fun v : ℝ =>  -p  * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (1 - a)))
      (Ioc 0 1) := by
    apply hnearDom.integrable.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hpow : 0 < v ^ (1 - a) := Real.rpow_pos_of_pos hv.1 _
    have hfactor : 0 < (1 + v) ^ (-p - 1) ∧ (1 + v) ^ (-p - 1) ≤ 1 := ⟨Real.rpow_pos_of_pos (by grind) _, Real.rpow_le_one_of_one_le_of_nonpos (by grind) (by linarith)⟩
    have hnorm :
        ‖ -p  * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (1 - a))‖ =
          p * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (a - 1)) := by
      grind [Real.norm_eq_abs, abs_of_neg]
    rw [hnorm]
    have hnum : p * (1 + v) ^ (-p - 1) * v ^ (1 - a) ≤
        p * v ^ (1 - a) := by
      simp_all
    have hdiv :=  div_le_div_of_nonneg_right hnum (by linarith : 0 ≤ a - 1) 
    grind
  have htailPow : IntegrableOn (fun v : ℝ => v ^ (-p - a)) (Ioi 1) := by
    apply integrableOn_Ioi_rpow_of_lt (c := 1) _ zero_lt_one
    linarith
  have htailDom : IntegrableOn (fun v  => c * v ^ (_ - a)) _ := htailPow.integrable.const_mul c
  have htail : IntegrableOn
      (fun v  =>  -p  * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (1 - a)))
      (Ioi 1) := by
    apply htailDom.integrable.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hvpos  := lt_trans zero_lt_one hv
    have hq : 0 < v ^ (1 - a) := Real.rpow_pos_of_pos hvpos _
    have hpow :
        0 < (1 + v) ^ (-p - 1) ∧ (1 + v) ^ (-p - 1) ≤ v ^ (-p - 1) := by
      constructor
      · positivity
      grind [Real.rpow_le_rpow_of_nonpos]
    have hpowmul : v ^ (-p - 1) * v ^ (1 - a) = v ^ (-p - a) := by
      simp [← Real.rpow_add hvpos]
    rw [show ‖ -p  * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (1 - a))‖ =
          p * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (a - 1)) by
        grind [Real.norm_eq_abs, abs_div, abs_of_neg]]
    have hdiv :=  div_le_div_of_nonneg_right (by
        simpa only using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow.2 hp.le) hq.le) (by linarith : 0 ≤ a - 1) 
    have hconst :
        p * (v ^ (-p - 1) * v ^ (1 - a)) / (a - 1) = c * v ^ (-p - a) := by
      grind
    grind
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  grind

omit hp ha₂ in
theorem beta_primitive_abs {x : ℝ} (hx : 0 < x) :
    |x ^ (1 - a) / (1 - a)| =  1 / (a - 1)  * x ^ (1 - a) := by
  grind [Real.rpow_pos_of_pos, abs_of_neg]

/-- The signed negative-power integral from the one-dimensional identity of [KRV, Lemma 12.6]. -/
theorem beta_negative_power_integral :
    IntegrableOn (fun v : ℝ => ((1 + v) ^ (-p) - 1) * v ^ (-a)) (Ioi 0) ∧
       ∫ v  in Ioi 0, ((1 + v) ^ (-p) - 1) * v ^ (-a)  =
        Real.Gamma (1 - a) * Real.Gamma (p + a - 1) / Real.Gamma p := by
  have hintegrable : IntegrableOn (fun v : ℝ => ((1 + v) ^ (-p) - 1) * v ^ (-a)) (Ioi 0) := by
      have hnearPow : IntegrableOn (fun v : ℝ => v ^ (1 - a)) (Ioc 0 1) := by
        rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm]
        exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
      have hnearDom : IntegrableOn (fun v : ℝ => p * v ^ (1 - a)) (Ioc 0 1) := by
        change Integrable _ _
        exact hnearPow.integrable.const_mul p
      have hnear : IntegrableOn
          (fun v : ℝ => ((1 + v) ^ (-p) - 1) * v ^ (-a)) (Ioc 0 1) := by
        apply hnearDom.integrable.mono' (by fun_prop)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        have hpow : 0 < v ^ (-a) := Real.rpow_pos_of_pos hv.1 _
        have hpowmul : v * v ^ (-a) = v ^ (1 - a) := by
          calc
            v * v ^ (-a) = v ^ (1 : ℝ) * v ^ (-a) := by simp
            _ = v ^ (1 +  -a ) := by rw [← Real.rpow_add hv.1]
            _ = v ^ (1 - a) := by rfl
        calc
          ‖((1 + v) ^ (-p) - 1) * v ^ (-a)‖ ≤ p * (v * v ^ (-a)) := (Eq.trans_le (by simp [abs_of_pos hpow]) (mul_le_mul_of_nonneg_right (one_sub_rpow_abs_le hp hv) hpow.le)).trans_eq (by ring)
          _ = p * v ^ (1 - a) := by grind
      have htailPow : IntegrableOn (fun v : ℝ => v ^ (-a)) _ :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      have htail : IntegrableOn
          (fun v : ℝ => ((1 + v) ^ (-p) - 1) * v ^ (-a)) (Ioi 1) := by
        apply htailPow.integrable.mono' (Measurable.aestronglyMeasurable
          ((((measurable_const.add measurable_id).pow_const _).sub measurable_const).mul
             (measurable_id.pow_const _)))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have hvpos : 0 < v := lt_trans zero_lt_one hv
        have hbase : 0 ≤ (1 + v) ^ (-p) := Real.rpow_nonneg (by positivity) _
        have hle : (1 + v) ^ (-p) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        have hsub : |(1 + v) ^ (-p) - 1| ≤ 1 := by
          grind
        have hpow : 0 ≤ v ^ (-a) := Real.rpow_nonneg hvpos.le _
        calc
          _ =
              |(1 + v) ^ (-p) - 1| * v ^ (-a) := by
                simp_all
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hsub hpow
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
      grind
  refine ⟨hintegrable, ?_⟩
  let g (x : ℝ) := (1 + x) ^ (-p) - 1
  let G (x : ℝ) := x ^ (1 - a) / (1 - a)
  let gp (x : ℝ) := -p  * (1 + x) ^ (-p - 1)
  let Gp (x : ℝ) := x ^ (-a)
  have hleft : IntegrableOn (g * Gp) (Ioi 0) := by
    assumption
  have hright : IntegrableOn (gp * G) _ := beta_ibp_derivative_integrable a hp ha ha₂
  have hlimits : Tendsto (fun x  => ((1 + x) ^ (-p) - 1) * (x ^ (1 - a) / (1 - a))) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun x  => ((1 + x) ^ (-p) - 1) * (x ^ (1 - a) / (1 - a))) atTop (𝓝 0) := by
      let g (x : ℝ) := (1 + x) ^ (-p) - 1
      let G (x : ℝ) := x ^ (1 - a) / (1 - a)
      let c  := p / (a - 1)
      let d  := 1 / (a - 1)
      have hc : 0 < c := div_pos hp (by linarith)
      have hd : 0 < d := by positivity
      have hnearBound : ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖g x * G x‖ ≤ c * x ^ (2 - a) := by
        filter_upwards [eventually_mem_nhdsWithin, ((eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
                                                      nhdsWithin_le_nhds)] with x hx hx1
        have hpowmul : x * x ^ (1 - a) = x ^ (2 - a) := by
          calc
            _ = x ^ (1 : ℝ) * x ^ (1 - a) := by simp
            _ = x ^ (1 + (1 - a)) := by rw [← Real.rpow_add hx]
            _ = _ := by ring_nf
        rw [show ‖g x * G x‖ = |g x| * |G x| by simp, show |G x| = d * x ^ (1 - a) by exact beta_primitive_abs a ha hx]
        exact (mul_le_mul_of_nonneg_right (by exact one_sub_rpow_abs_le hp ⟨hx, le_of_lt hx1⟩)
                (mul_nonneg hd.le (Real.rpow_nonneg hx.le _))).trans_eq (by grind)
      have hnearSqueeze :
          Tendsto (fun x  => g x * G x) (𝓝[>] 0) (𝓝 0) := by
        have htop : Tendsto (fun x  => c * x ^ (2 - a)) (𝓝[>] 0) (𝓝 0) := by
          simpa using (show Tendsto (fun x : ℝ => x ^ (2 - a)) _ (𝓝 0) by
    have hcont := Real.continuousAt_rpow_const 0 (2 - a) (Or.inr (by linarith))
    simpa [ne_of_gt (show 0 < 2 - a by linarith)] using
     hcont.mono_left nhdsWithin_le_nhds).const_mul c
        have hbot : Tendsto (fun x  => -(c * x ^ (2 - a))) (𝓝[>] 0) (𝓝 0) := by
          simpa using htop.neg
        have hbounds : ∀ᶠ x in 𝓝[>] (0 : ℝ),
            -(c * x ^ (2 - a)) ≤ g x * G x ∧ g x * G x ≤ c * x ^ (2 - a) := by
          filter_upwards [hnearBound] with x hx
          have habs : |g x * G x| ≤ c * x ^ (2 - a) := by
            assumption
          grind
        exact Filter.Tendsto.squeeze' hbot htop
          (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
      have htailBound : ∀ᶠ x in atTop, ‖g x * G x‖ ≤ d * x ^ (1 - a) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        have hbase : 0 ≤ (1 + x) ^ (-p) := Real.rpow_nonneg (by linarith) _
        have hle : (1 + x) ^ (-p) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        have hg : |g x| ≤ 1 := by
          grind
        rw [Real.norm_eq_abs, abs_mul, show |G x| = d * x ^ (1 - a) by apply beta_primitive_abs <;> grind]
        simpa using mul_le_mul_of_nonneg_right hg
          (by positivity)
      have htailSqueeze :
          Tendsto (fun x  => g x * G x) atTop (𝓝 0) := by
        have htop : Tendsto (fun x  => d * x ^ (1 - a)) atTop (𝓝 0) := by
          simpa using (show Tendsto (fun x : ℝ => x ^ (1 - a)) atTop (𝓝 0) by simpa using tendsto_rpow_neg_atTop (by linarith : 0 < a - 1)).const_mul d
        have hbot : Tendsto (fun x  => -(d * x ^ (1 - a))) atTop (𝓝 0) := by
          simpa using htop.neg
        have hbounds : ∀ᶠ x in atTop,
            -(d * x ^ (1 - a)) ≤ g x * G x ∧ g x * G x ≤ d * x ^ (1 - a) := by
          filter_upwards [htailBound] with x hx
          have habs : |g x * G x| ≤ d * x ^ (1 - a) := by
            assumption
          grind
        exact Filter.Tendsto.squeeze' hbot htop
          (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
      grind
  have hxpos : 0 < 2 - a := by linarith
  have hypos : 0 < p + a - 1 := by linarith
  have hbetaC := Complex.betaIntegral_eq_Gamma_mul_div
    (2 - a : ℝ) (p + a - 1 : ℝ)
    (by assumption) (by assumption)
  rw [betaIntegral_ofReal] at hbetaC
  have hbetaR :
       ∫ t  in Ioc 0 1, t ^ ( 2 - a  - 1) * (1 - t) ^ ( p + a - 1  - 1)  =
      Real.Gamma (2 - a) * Real.Gamma (p + a - 1) / Real.Gamma (p + 1) := by
    apply Complex.ofReal_injective
    have hbetaC' := hbetaC
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal,
      show  2 - a  + (p + a - 1) = p + 1 by ring] at hbetaC'
    simp_all
  have hparts :
       ∫ v  in Ioi 0, g v * Gp v  =
        -(  -p  / (1 - a)  *
           ∫ v  in Ioi 0, v ^ (1 - a) * (1 + v) ^ (-(p + 1)) ) := by
    rw [integral_Ioi_mul_deriv_eq_deriv_mul
        
(by
        intro x hx
        have hxpos : 0 < x := hx
        have hpow := (Real.hasDerivAt_rpow_const (x := 1 + x) (p := -p)
          (Or.inl (by linarith))).comp x ((hasDerivAt_id x).const_add 1)
        simpa [g, gp] using hpow.sub_const 1) (by
        intro x hx
        have hpow := (Real.hasDerivAt_rpow_const (x := x) (p := 1 - a)
          (Or.inl hx.ne')).div_const (1 - a)
        grind) hleft hright (hlimits.1)
(hlimits.2)]
    have hfun : gp * G = fun v : ℝ =>
          -p  / (1 - a)  * (v ^ (1 - a) * (1 + v) ^ (-(p + 1))) := by
      funext v
      dsimp [gp, G]
      ring_nf
    simp_all [Pi.mul_def, integral_const_mul]
  rw [(show  ∫ v : ℝ in Ioi 0, v ^ (1 - a) * (1 + v) ^ (-(p + 1))  =
           ∫ t : ℝ in Ioc 0 1, t ^ ( 2 - a  - 1) * (1 - t) ^ ( p + a - 1  - 1) by
         have h := beta_change_variables (2 - a) (p + a - 1)
         grind).trans hbetaR] at hparts
  have hfactor : -(  -p  / (1 - a)  *
        (Real.Gamma (2 - a) * Real.Gamma (p + a - 1) / Real.Gamma (p + 1))) =
      Real.Gamma (1 - a) * Real.Gamma (p + a - 1) / Real.Gamma p := by
    rw [show 2 - a =  1 - a  + 1 by ring,
      Real.Gamma_add_one (by linarith : 1 - a ≠ 0), Real.Gamma_add_one hp.ne']
    grind
  grind

omit hp ha ha₂

/-- Squared norm along a real coordinate line through `x`. -/
def radialShiftSq (x : ℂ) (t : ℝ) : ℝ :=
  ‖x‖ ^ 2 + x.re * t * 2 + t ^ 2

/-- First derivative of the `p`-power of `radialShiftSq`. -/
def radialShiftFirstDerivative (p : ℝ) (x : ℂ) (t : ℝ) : ℝ :=
  p * radialShiftSq x t ^ (p - 1) * (2 * x.re + 2 * t)

/-- The coordinate formula for the squared norm in `ℂ`. -/
theorem radialShiftSq_eq_normSq :
    radialShiftSq x t = Complex.normSq (x + t) := by
  rw [Complex.normSq_add]
  simp [radialShiftSq]
  rw [Complex.normSq_eq_norm_sq]
  ring_nf

/-- A norm power is a real power of the squared norm. -/
theorem norm_rpow_eq_norm_sq_rpow :
    ‖x‖ ^ k = (‖x‖ ^ 2) ^ (k / 2) := Eq.trans (by ring_nf) (Real.rpow_natCast_mul (norm_nonneg x) 2 _)

include hx

/-- The second derivative of a radial power along a real coordinate line, at its nonzero center. -/
theorem hasDerivAt_deriv_radialShiftRpow :
    HasDerivAt (fun t  => deriv (fun s => radialShiftSq x s ^ p) t)
      (p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2) * (2 * x.re) ^ 2 +
        p * (‖x‖ ^ 2) ^ (p - 1) * 2) 0 := by
  let q  := radialShiftSq x
  have hq0 : q 0 = ‖x‖ ^ 2 := by simp [q, radialShiftSq]
  have hqpos : 0 < q 0 := by simp_all
  exact (show HasDerivAt (radialShiftFirstDerivative p x) _ 0 by
      let q  := radialShiftSq x
      have hq : HasDerivAt q (2 * x.re) 0 := by
        change HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + x.re * t * 2 + t ^ 2) _ _
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
          convert (hasDerivAt_id (0 : ℝ)).pow 2 using 1
          · rfl
          simp
        convert (hasDerivAt_const (0 : ℝ) (‖x‖ ^ 2)).add ((show HasDerivAt (fun t : ℝ => x.re * t * 2) (2 * x.re) 0 by
            simpa [mul_comm, mul_assoc] using
              (hasDerivAt_id (0 : ℝ)).const_mul (2 * x.re)).add hsq)
          using 1
        · ext t
          simp
          ring
        simp
      have hform : radialShiftFirstDerivative p x =
          fun t => p * q t ^ (p - 1) * (2 * x.re + 2 * t) := by
        rfl
      rw [hform]
      convert  ((show HasDerivAt (fun t : ℝ => q t ^ (p - 1))
          ((p - 1) * q 0 ^ (p - 2) * (2 * x.re)) 0 by
          convert (Real.hasDerivAt_rpow_const (x := q 0) (p := p - 1)
            (Or.inl (by positivity))).comp 0 hq using 1
          · rfl
          ring_nf).mul (by
          convert ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (2 * x.re)
            using 1 <;> norm_num)).const_mul p  using 1
      · ext t
        simp
        ring
      grind).congr_of_eventuallyEq (by
      filter_upwards [ (show Continuous q by
                         change Continuous fun t : ℝ => ‖x‖ ^ 2 + x.re * t * 2 + t ^ 2
                         fun_prop).continuousAt.eventually (isOpen_Ioi.mem_nhds hqpos) ] with t ht
      exact (show HasDerivAt (fun s : ℝ => radialShiftSq .. ^ p) (radialShiftFirstDerivative ..) t by
          exact (Real.hasDerivAt_rpow_const (x := radialShiftSq ..) (p := p)
       (Or.inl ht.ne')).comp t (show HasDerivAt .. by
         change HasDerivAt (fun s : ℝ => ‖x‖ ^ 2 + x.re * s * 2 + s ^ 2) _ _
         have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
           convert (hasDerivAt_id t).pow 2 using 1
           · rfl
           simp
         convert (hasDerivAt_const t (‖x‖ ^ 2)).add ((show HasDerivAt (fun s : ℝ => x.re * s * 2) (2 * x.re) t by
             simpa [mul_comm, mul_assoc] using
               (hasDerivAt_id t).const_mul (2 * x.re)).add hsq) using 1
         · ext s
           simp
           ring
         simp)).deriv)

include hk hk₂

/-- A global second-difference majorant, including increments that reach or cross the origin.
The constant is deliberately explicit so it can be used under an integral. -/
theorem norm_rpow_centered_difference_le_global (y : ℂ) :
    |‖x + y‖ ^ k + ‖x - y‖ ^ k - 2 * ‖x‖ ^ k| ≤
      (2 * (k * (1 +  15 / 4  * ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))) +
        2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k)) * ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by
  let C : ℝ := k * (1 +  15 / 4  *
    ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))
  let B : ℝ := 2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k)
  have hC : 0 ≤ C := by
    bound
  have hB : 0 ≤ B := by
    positivity
  by_cases hsmall : ‖y‖ ≤ ‖x‖ / 2
  · have hlocal : |‖x + y‖ ^ k + ‖x - y‖ ^ k - 2 * ‖x‖ ^ k| ≤  2 * (k * (1 +  15 / 4  * ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2))))  * ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by
        let q  := y / x
        let C  := k * (1 +  15 / 4  *
          ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))
        have hxpos  := norm_pos_iff.mpr hx
        have hqnorm : ‖q‖ = ‖y‖ / ‖x‖ := by simp [q]
        have hq : ‖q‖ ≤ 1 / 2 := by
          rw [hqnorm]
          apply (div_le_iff₀ hxpos).2
          linarith
        have hplusPow : ‖x + y‖ ^ k = ‖x‖ ^ k * ‖1 + q‖ ^ k := by
          rw [show x + y = x * (1 + q) by grind, norm_mul, Real.mul_rpow (norm_nonneg x) (by positivity)]
        have hminusPow : ‖x - y‖ ^ k = ‖x‖ ^ k * ‖1 - q‖ ^ k := by
          rw [show x - y = x * (1 - q) by grind, norm_mul, Real.mul_rpow (norm_nonneg x) (by positivity)]
        have hremMinus := norm_unit_taylor_remainder_le hk q hk₂ hq
        have hremPlus := norm_unit_taylor_remainder_le hk (-q) hk₂ (by simpa using hq)
        have hCnorm' : |‖1 + q‖ ^ k - 1 - k * q.re| ≤ C * ‖q‖ ^ 2 := by
          aesop
        have hpair : ‖x + y‖ ^ k + ‖x - y‖ ^ k - 2 * ‖x‖ ^ k =
            ‖x‖ ^ k * ( ‖1 + q‖ ^ k - 1 - k * q.re  +
              (‖1 - q‖ ^ k - 1 + k * q.re)) := by
          grind
        have hnormx  := Real.rpow_nonneg (norm_nonneg x) k
        calc
          _ = ‖x‖ ^ k * |(‖1 + q‖ ^ k - 1 - k * q.re) +
                (‖1 - q‖ ^ k - 1 + k * q.re)| := by
                  simp_all
          _ ≤ ‖x‖ ^ k * (C * ‖q‖ ^ 2 + C * ‖q‖ ^ 2) := (mul_le_mul_of_nonneg_left (abs_add_le _ _) hnormx).trans (by gcongr)
          _ =  2 * C  * ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by
                rw [hqnorm, div_pow]
                have hpow  :=
                  (Real.rpow_sub hxpos k 2).symm
                rw [← Real.rpow_natCast ‖x‖ 2]
                grind
    have hweight : 0 ≤ ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by positivity
    nlinarith
  · have hxle : ‖x‖ ≤ 2 * ‖y‖ := by linarith
    have hplusPow  :=
      Real.rpow_le_rpow (norm_nonneg _) (by
        calc
          ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
          _ ≤ 3 * ‖y‖ := by linarith) hk.le
    have hminusPow  :=
      Real.rpow_le_rpow (norm_nonneg _) (by
        calc
          ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ 3 * ‖y‖ := by linarith) hk.le
    have hxPow  :=
      Real.rpow_le_rpow (norm_nonneg _) hxle hk.le
    have hmul3 : _ = 3 ^ k * ‖y‖ ^ k :=
      Real.mul_rpow (by norm_num) (norm_nonneg y)
    have hmul2 : _ = 2 ^ k * ‖y‖ ^ k :=
      Real.mul_rpow (by norm_num) (norm_nonneg y)
    have hySplit : ‖y‖ ^ k = ‖y‖ ^ 2 * ‖y‖ ^ (k - 2) := by
      calc
        _ = ‖y‖ ^ ((2 : ℝ) + (k - 2)) := by simp
        _ = ‖y‖ ^ 2 * ‖y‖ ^ (k - 2) := (Real.rpow_add (lt_of_le_of_lt (by positivity) (lt_of_not_ge hsmall)) _ _).trans (congrArg (fun t : ℝ => t * ‖y‖ ^ (k - 2)) (by simp))
    have hhalf : (‖x‖ / 2) ^ (k - 2) =
        2 ^ (2 - k) * ‖x‖ ^ (k - 2) := by
      rw [show ‖x‖ / 2 = ‖x‖ * (1 / 2 : ℝ) by ring,
        Real.mul_rpow (norm_nonneg x) (by positivity),
        show (1 / 2 : ℝ) ^ (k - 2) = 2 ^ (2 - k) by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num), show 2 - k = -(k - 2) by ring,
            ← Real.rpow_neg (by positivity)]]
      ring
    have hdecrease : ‖y‖ ^ (k - 2) ≤ (‖x‖ / 2) ^ (k - 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    calc
      _ ≤ 2 * (3 * ‖y‖) ^ k + 2 * (2 * ‖y‖) ^ k :=  by
        grind [Real.rpow_nonneg] 
      _ = 2 * (3 ^ k + 2 ^ k) * ‖y‖ ^ k := by grind
      _ ≤ (2 * C + B) * (‖y‖ ^ 2 * ‖x‖ ^ (k - 2)) := LE.le.trans (by
            calc
              2 * (3 ^ k + 2 ^ k) * ‖y‖ ^ k ≤
                  2 * (3 ^ k + 2 ^ k) *
                    (‖y‖ ^ 2 * (2 ^ (2 - k) * ‖x‖ ^ (k - 2))) :=
                mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
              _ = B * (‖y‖ ^ 2 * ‖x‖ ^ (k - 2)) := by ring) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = (2 * C + B) * ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by ring

/-- The four-direction discrete Laplacian is dominated by the positive radial kernel, uniformly
in every nonzero step. -/
theorem norm_rpow_discrete_laplacian_le (ht : t ≠ 0) :
    |(‖x + t‖ ^ k + ‖x - t‖ ^ k +
      ‖x + t * Complex.I‖ ^ k + ‖x - t * Complex.I‖ ^ k -
      4 * ‖x‖ ^ k) / t ^ 2| ≤
       2 * (2 * (k * (1 +  15 / 4  *
        ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))) +
        2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k))  * ‖x‖ ^ (k - 2) := by
  let C  := 2 * (k * (1 +  15 / 4  *
    ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))) +
    2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k)
  have hR := norm_rpow_centered_difference_le_global k hk x hk₂ hx t
  have hI := norm_rpow_centered_difference_le_global k hk x hk₂ hx (t * Complex.I)
  have hR' : |‖x + t‖ ^ k + ‖x - t‖ ^ k - 2 * ‖x‖ ^ k| ≤
      C * t ^ 2 * ‖x‖ ^ (k - 2) := by
    aesop
  have hI' : |‖x + t * Complex.I‖ ^ k +
      ‖x - t * Complex.I‖ ^ k - 2 * ‖x‖ ^ k| ≤
      C * t ^ 2 * ‖x‖ ^ (k - 2) := by
    aesop
  have ht2  := sq_pos_of_ne_zero ht
  rw [show ‖x + t‖ ^ k + ‖x - t‖ ^ k +
        ‖x + t * Complex.I‖ ^ k + ‖x - t * Complex.I‖ ^ k -
        4 * ‖x‖ ^ k =
       ‖x + t‖ ^ k + ‖x - t‖ ^ k - 2 * ‖x‖ ^ k  +
        (‖x + t * Complex.I‖ ^ k + ‖x - t * Complex.I‖ ^ k -
          2 * ‖x‖ ^ k) by ring, abs_div, abs_of_pos ht2]
  apply (div_le_iff₀ ht2).2
  grind

omit hx hk hk₂

include h0

/-- Explicit second-order Taylor polynomial at an interior point of an open interval. -/
theorem taylorWithinEval_two_eq (hs : IsOpen s) (_ht : t ∈ s) :
    taylorWithinEval f 2 s 0 t =
      f 0 + t * deriv f 0 +  t ^ 2 / 2  * deriv (deriv f) 0 := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, show iteratedDerivWithin 1 f s 0 = deriv f 0 by
      exact iteratedDerivWithin_of_isOpen_eq_iterate (n := 1) (f := f) hs h0, show iteratedDerivWithin 2 f s 0 = deriv (deriv f) 0 by
      exact iteratedDerivWithin_of_isOpen_eq_iterate (n := 2) (f := f) hs h0,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_zero, Nat.cast_one,
    zero_add, one_mul, inv_one, sub_zero, pow_one]
  ring

/-- For a function that is twice continuously differentiable near zero, the symmetric
second-difference quotient converges to its second derivative. -/
theorem central_second_difference_tendsto (hs : Convex ℝ s) (hso : IsOpen s) (hf : ContDiffOn ℝ 2 f s) :
    Tendsto (fun t  => (f t + f (-t) - 2 * f 0) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (deriv (deriv f) 0)) := by
  let P  :=  taylorWithinEval f 2 s 0 
  have hsNhds  := hso.mem_nhds h0
  have hTaylor : Tendsto (fun t  => (f t - P t) / t ^ 2)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h := Real.taylor_tendsto    hs h0 hf
    rw [hso.nhdsWithin_eq h0] at h
    grind
  have hid : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) _ :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hneg : Tendsto (fun t  => -t) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hid.neg
  have hnegErr : Tendsto (fun t  => (f (-t) - P (-t)) / t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    convert hTaylor.comp hneg using 1
    grind
  have hmem : ∀ᶠ t  in 𝓝[≠] (0 : ℝ), t ∈ s ∧ -t ∈ s := by
    aesop
  exact (show Tendsto
      .. by
      simpa using tendsto_const_nhds.add ((hTaylor.comp hid).add hnegErr)).congr' (show (fun t  => (f t + f _ - 2 * f 0) / t ^ 2) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun t =>  deriv ..  +
        ((f t - P t) / t ^ 2 + (f _ - P _) / t ^ 2) by
      filter_upwards [ by
          filter_upwards [self_mem_nhdsWithin] with t ht
          assumption , hmem] with t ht hmem
      obtain ⟨hts, hnts⟩ := hmem
      grind [taylorWithinEval_two_eq]).symm

omit h0

include hx

/-- The real-coordinate centered difference of `‖x+t‖^k` converges to its second derivative
at every nonzero center. -/
theorem norm_rpow_real_centered_difference_tendsto :
    Tendsto (fun t : ℝ =>
      (‖x + t‖ ^ k + ‖x - t‖ ^ k - 2 * ‖x‖ ^ k) / t ^ 2)
      (𝓝[≠] 0)
      (𝓝 ( k / 2  * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) *
          (2 * x.re) ^ 2 +  k / 2  * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2)) := by
  let ρ  := ‖x‖ / 2
  let s  := Ioo (-ρ) ρ
  let f (t : ℝ) := ‖x + t‖ ^ k
  let q  := radialShiftSq x
  have hρ : 0 < ρ := by positivity
  have h0 : (0 : ℝ) ∈ s := by
    grind
  have hcontQ : ContDiffOn ℝ 2 (fun t => q t ^ (k / 2)) s :=
    (show ContDiff ℝ 2 q by
      change ContDiff ℝ 2
        fun t : ℝ => _ + _ * 2 + _
      fun_prop).contDiffOn.rpow_const_of_ne fun t ht => (show ∀ t ∈ s, q t ≠ 0 by
      intro t ht
      have hnormLower : ‖x‖ - |t| ≤ ‖x + t‖ := by
        have h := norm_sub_norm_le x (-t)
        simp_all
      have hpositive : 0 < ‖x + t‖ := by
        grind
      rw [show q t = ‖x + (t : ℂ)‖ ^ 2 by grind [Complex.normSq_eq_norm_sq, radialShiftSq_eq_normSq]]
      positivity) t ht
  have hfun : f = fun t => q t ^ (k / 2) := by
    simp [f, q, norm_rpow_eq_norm_sq_rpow, ← Complex.normSq_eq_norm_sq, radialShiftSq_eq_normSq]
  have hf : ContDiffOn ℝ 2 f s := by measurability
  have hlimit := central_second_difference_tendsto h0 (convex_Ioo ..) isOpen_Ioo hf
  rw [(show HasDerivAt (fun t : ℝ => deriv ..) ((k / 2) * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) * (2 * x.re) ^ 2 + (k / 2) * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2) 0 by
      grind [hasDerivAt_deriv_radialShiftRpow]).deriv] at hlimit
  simpa [f, sub_eq_add_neg] using hlimit

/-- The symmetric four-direction discrete Laplacian of a radial power converges to its
planar Laplacian away from the origin. -/
theorem norm_rpow_discrete_laplacian_tendsto :
    Tendsto (fun t : ℝ =>
      (‖x + t‖ ^ k + ‖x - t‖ ^ k +
        ‖x + t * Complex.I‖ ^ k + ‖x - t * Complex.I‖ ^ k -
        4 * ‖x‖ ^ k) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (k ^ 2 * ‖x‖ ^ (k - 2))) := by
  let dRe  :=  k / 2  * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) *
    (2 * x.re) ^ 2 +  k / 2  * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2
  let dIm  :=  k / 2  * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) *
    (2 * x.im) ^ 2 +  k / 2  * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2
  have hsum : Tendsto
      (fun t : ℝ =>
        (‖x + (t : ℂ)‖ ^ k + ‖x - (t : ℂ)‖ ^ k - 2 * ‖x‖ ^ k) / t ^ 2 +
        (‖x + (t : ℂ) * Complex.I‖ ^ k + ‖x - (t : ℂ) * Complex.I‖ ^ k -
          2 * ‖x‖ ^ k) / t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dRe + dIm)) := by
    exact (norm_rpow_real_centered_difference_tendsto k x hx).add (by
  let y  := -Complex.I * x
  have hnorm : ‖y‖ = ‖x‖ := by
    dsimp [y]
    simp
  have hRe : y.re = x.im := by
    dsimp [y]
    simp
  have hplus (t : ℝ) : ‖x + t * Complex.I‖ = ‖y + t‖ := by
    have hm :  -Complex.I  * (x + t * Complex.I) = y + t := by
      rw [mul_add]
      congr 1
      calc
        _ = -(t * (Complex.I * Complex.I)) := by
          ring
        _ = t := by simp
    calc
      _ =
          ‖ -Complex.I  * (x + t * Complex.I)‖ := by simp
      _ = _ := by grind
  have hminus (t : ℝ) : ‖x - t * Complex.I‖ = ‖y - t‖ := by
    have hm :  -Complex.I  * (x - t * Complex.I) = y - t := by
      rw [mul_sub]
      congr 1
      calc
        _ = -(t * (Complex.I * Complex.I)) := by
          ring
        _ = t := by simp
    calc
      ‖x - t * Complex.I‖ =
          ‖ -Complex.I  * (x - t * Complex.I)‖ := by simp
      _ = ‖y - t‖ := by grind
  have hreal := norm_rpow_real_centered_difference_tendsto k y (by
      dsimp [y]
      simp_all)
  grind)
  have hcoef :   k / 2  * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) * (2 * x.re) ^ 2 +  k / 2  * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2  + ( k / 2  * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) * (2 * x.im) ^ 2 +  k / 2  * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2) = k ^ 2 * ‖x‖ ^ (k - 2) := by
      let p  := k / 2
      let r  := ‖x‖ ^ 2
      have hcoord : (2 * x.re) ^ 2 + (2 * x.im) ^ 2 = 4 * r := by
        dsimp [r]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have hpow : r ^ (p - 2) * r = r ^ (p - 1) := by
        calc
          r ^ (p - 2) * r = r ^ ( p - 2  + 1) := Eq.trans (by simp) (Real.rpow_add (by positivity) (p - 2) 1).symm
          _ = r ^ (p - 1) := by ring_nf
      have hnormpow : r ^ (p - 1) = ‖x‖ ^ (k - 2) := by
        rw [show k / 2 - 1 = (k - 2) / 2 by ring]
        exact (norm_rpow_eq_norm_sq_rpow ..).symm
      grind
  rw [show dRe + dIm = k ^ 2 * ‖x‖ ^ (k - 2) by assumption] at hsum
  exact hsum.congr' (show (fun t : ℝ =>
      (‖x + (t : ℂ)‖ ^ k + ‖x - (t : ℂ)‖ ^ k +
        ‖x + (t : ℂ) * Complex.I‖ ^ k + ‖x - (t : ℂ) * Complex.I‖ ^ k -
        4 * ‖x‖ ^ k) / t ^ 2) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun t =>
        (‖x + (t : ℂ)‖ ^ k + ‖x - (t : ℂ)‖ ^ k - 2 * ‖x‖ ^ k) / t ^ 2 +
        (‖x + (t : ℂ) * Complex.I‖ ^ k + ‖x - (t : ℂ) * Complex.I‖ ^ k -
          2 * ‖x‖ ^ k) / t ^ 2 by
      filter_upwards [] with t
      ring).symm

end DOZZ.Proofs
