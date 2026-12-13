/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DualMu
public import DOZZ.Upsilon.Malmsten
import DOZZ.Upsilon.IntegralBounds
import DOZZ.Upsilon.IntegralHolomorphy
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # DOZZ Upsilon shifts on the defining strip -/

@[expose] public section

open Complex MeasureTheory Set Filter Topology

namespace DOZZ.Proofs

private noncomputable def upsilonRealIntegrand (γ z t : ℝ) : ℝ :=
  ((Q γ / 2 - z) ^ 2 * Real.exp (-t) -
      Real.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2 /
        (Real.sinh (t * γ / 4) * Real.sinh (t / γ))) / t

private lemma one_sub_exp_neg_ne {x : ℝ} (hx : 0 < x) : 1 - Real.exp (-x) ≠ 0 :=
  (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx))).ne'

private lemma real_sinh_quotient_shift {γ z t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    upsilonRealIntegrand γ (z + γ / 2) t - upsilonRealIntegrand γ z t =
      ((2 * (γ / 2) * z - 1) * Real.exp (-t) +
        (Real.exp (-z * t) - Real.exp (-((γ / 2)⁻¹ - z) * t)) /
          (1 - Real.exp (-t / (γ / 2)))) / t := by
  set b : ℝ := γ / 2
  have hb : 0 < b := by positivity
  have hQ : Q γ = b + b⁻¹ := by unfold Q; dsimp [b]; field_simp [hγ.ne']; ring
  have hP1 : 1 - Real.exp (-b * t) ≠ 0 := by simpa [neg_mul] using one_sub_exp_neg_ne (mul_pos hb ht)
  have hP2 : 1 - Real.exp (-t / b) ≠ 0 := by simpa [neg_div] using one_sub_exp_neg_ne (div_pos ht hb)
  have hS : ∀ w : ℝ, Real.sinh ((Q γ / 2 - w) * (t / 2)) ^ 2 / (Real.sinh (t * γ / 4) * Real.sinh (t / γ)) =
      (Real.exp (-w * t) + Real.exp (-(Q γ - w) * t) - 2 * Real.exp (-(Q γ / 2) * t)) /
        ((1 - Real.exp (-b * t)) * (1 - Real.exp (-t / b))) := fun w => by
    have h1 : Real.sinh (t * γ / 4) = Real.exp (b * t / 2) * (1 - Real.exp (-b * t)) / 2 := by
      rw [show t * γ / 4 = b * t / 2 by dsimp [b]; ring, Real.sinh_eq,
        show -(b * t / 2) = b * t / 2 + -b * t by ring, Real.exp_add]; ring
    have h2 : Real.sinh (t / γ) = Real.exp (t / (2 * b)) * (1 - Real.exp (-t / b)) / 2 := by
      rw [show t / γ = t / (2 * b) by dsimp [b]; field_simp [hγ.ne'], Real.sinh_eq,
        show -(t / (2 * b)) = t / (2 * b) + -t / b by field_simp [hb.ne']; ring, Real.exp_add]; ring
    have hN : Real.sinh ((Q γ / 2 - w) * (t / 2)) ^ 2 =
        Real.exp ((Q γ / 2) * t) * (Real.exp (-w * t) + Real.exp (-(Q γ - w) * t) - 2 * Real.exp (-(Q γ / 2) * t)) / 4 := by
      rw [Real.sinh_eq, sub_div, sub_sq]
      have hsq1 : Real.exp ((Q γ / 2 - w) * (t / 2)) ^ 2 = Real.exp (Q γ / 2 * t) * Real.exp (-w * t) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hsq2 : Real.exp (-((Q γ / 2 - w) * (t / 2))) ^ 2 = Real.exp (Q γ / 2 * t) * Real.exp (-(Q γ - w) * t) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hcr : Real.exp ((Q γ / 2 - w) * (t / 2)) * Real.exp (-((Q γ / 2 - w) * (t / 2))) =
          Real.exp (Q γ / 2 * t) * Real.exp (-(Q γ / 2) * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination hsq1 / 4 + hsq2 / 4 - hcr / 2
    have hD : Real.exp (b * t / 2) * Real.exp (t / (2 * b)) = Real.exp (Q γ / 2 * t) := by
      rw [← Real.exp_add, hQ]; congr 1; field_simp [hb.ne']
    rw [h1, h2, hN]
    have hD' : Real.exp (b * t / 2) * (1 - Real.exp (-b * t)) / 2 *
        (Real.exp (t / (2 * b)) * (1 - Real.exp (-t / b)) / 2) =
        Real.exp (Q γ / 2 * t) * ((1 - Real.exp (-b * t)) * (1 - Real.exp (-t / b))) / 4 := by
      rw [← hD]; ring
    rw [hD']; field_simp [hP1, hP2, Real.exp_ne_zero]
  unfold upsilonRealIntegrand
  rw [hS (z + b), hS z]
  have hA : Real.exp (-(z + b) * t) = Real.exp (-z * t) * Real.exp (-b * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hB : Real.exp (-(Q γ - (z + b)) * t) = Real.exp (-(b⁻¹ - z) * t) := by rw [hQ]; congr 1; ring
  have hC : Real.exp (-(Q γ - z) * t) = Real.exp (-(b⁻¹ - z) * t) * Real.exp (-b * t) := by
    rw [← Real.exp_add, hQ]; congr 1; ring
  rw [hA, hB, hC]
  have hQ2 : (Q γ / 2 - (z + b)) ^ 2 - (Q γ / 2 - z) ^ 2 = 2 * b * z - 1 := by
    rw [hQ]; field_simp [hb.ne']; ring
  have hK : (Real.exp (-z * t) * Real.exp (-b * t) + Real.exp (-(b⁻¹ - z) * t) - 2 * Real.exp (-(Q γ / 2) * t)) /
        ((1 - Real.exp (-b * t)) * (1 - Real.exp (-t / b))) -
      (Real.exp (-z * t) + Real.exp (-(b⁻¹ - z) * t) * Real.exp (-b * t) - 2 * Real.exp (-(Q γ / 2) * t)) /
        ((1 - Real.exp (-b * t)) * (1 - Real.exp (-t / b))) =
      (Real.exp (-(b⁻¹ - z) * t) - Real.exp (-z * t)) / (1 - Real.exp (-t / b)) := by
    rw [div_sub_div_same, show (Real.exp (-z * t) * Real.exp (-b * t) + Real.exp (-(b⁻¹ - z) * t) - 2 * Real.exp (-(Q γ / 2) * t)) -
      (Real.exp (-z * t) + Real.exp (-(b⁻¹ - z) * t) * Real.exp (-b * t) - 2 * Real.exp (-(Q γ / 2) * t)) =
      (1 - Real.exp (-b * t)) * (Real.exp (-(b⁻¹ - z) * t) - Real.exp (-z * t)) by ring,
      mul_div_mul_left _ _ hP1]
  rw [div_sub_div_same]
  congr 1
  linear_combination Real.exp (-t) * hQ2 - hK

private lemma exp_frullani_integrableOn {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u⁻¹ * (Real.exp (-b * u) - Real.exp (-u))) (Ioi 0) := by
  refine ((malmstenRealIntegrand_integrableOn (add_pos hb one_pos)).sub
    (malmstenRealIntegrand_integrableOn hb)).neg.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change -(malmstenRealIntegrand (b + 1) u - malmstenRealIntegrand b u) = _
  rw [malmstenRealIntegrand_add_one_sub hu]; ring

private lemma exp_frullani_integral {b : ℝ} (hb : 0 < b) :
    ∫ u in Ioi (0 : ℝ), u⁻¹ * (Real.exp (-b * u) - Real.exp (-u)) ∂volume = -Real.log b := by
  have hfr := Frullani.integral_Ioi_eq
    ((show Continuous (fun u : ℝ => Real.exp (-u)) by fun_prop).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    hb one_pos
    (by simpa using (show ContinuousAt (fun u : ℝ => Real.exp (-u)) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds)
    Real.tendsto_exp_neg_atTop_nhds_zero
    (by simpa [smul_eq_mul, one_mul] using exp_frullani_integrableOn hb)
  simpa [smul_eq_mul, one_mul, Real.log_div one_ne_zero hb.ne', Real.log_one] using hfr

private lemma exp_upsilonLog_shift_b_real {γ z : ℝ} (hγ : 0 < γ) (hz0 : 0 < z) (hzQ : z < 2 / γ)
    (hI₀ : IntegrableOn (upsilonRealIntegrand γ z) (Ioi 0))
    (hI₁ : IntegrableOn (upsilonRealIntegrand γ (z + γ / 2)) (Ioi 0)) :
    Complex.exp (upsilonLog γ ((z + γ / 2 : ℝ) : ℂ)) =
      lFun ((γ / 2 : ℂ) * (z : ℂ)) * ((γ / 2 : ℝ) : ℂ) ^ ((1 - γ * z : ℝ) : ℂ) *
        Complex.exp (upsilonLog γ (z : ℂ)) := by
  set b : ℝ := γ / 2
  set x : ℝ := b * z
  have hb : 0 < b := by positivity
  have hx0 : 0 < x := mul_pos hb hz0
  have hx1 : 0 < 1 - x := by
    have := mul_lt_mul_of_pos_left hzQ hb
    rw [show b * (2 / γ) = 1 by dsimp [b]; field_simp [hγ.ne']] at this
    linarith
  have hlogR : ∀ w : ℝ, upsilonLog γ (w : ℂ) = ((∫ t in Ioi (0 : ℝ), upsilonRealIntegrand γ w t : ℝ) : ℂ) := fun w => by
    rw [upsilonLog, setIntegral_congr_fun measurableSet_Ioi (g := fun t => (upsilonRealIntegrand γ w t : ℂ))
      (fun t _ => by simp [upsilonLogIntegrand, upsilonRealIntegrand])]
    exact integral_ofReal
  have hIntEq : (∫ t in Ioi (0 : ℝ), upsilonRealIntegrand γ (z + b) t) -
      ∫ t in Ioi (0 : ℝ), upsilonRealIntegrand γ z t =
      malmstenRealH x - malmstenRealH (1 - x) + (1 - 2 * x) * Real.log b := by
    rw [← integral_sub hI₁ hI₀,
      show (∫ t in Ioi (0 : ℝ), upsilonRealIntegrand γ (z + b) t - upsilonRealIntegrand γ z t) =
        ∫ u in Ioi (0 : ℝ), b * (upsilonRealIntegrand γ (z + b) (b * u) - upsilonRealIntegrand γ z (b * u)) by
        rw [integral_const_mul]
        simpa [smul_eq_mul] using (integral_comp_mul_left_Ioi' (fun t => upsilonRealIntegrand γ (z + b) t - upsilonRealIntegrand γ z t) 0 hb).symm]
    have hpt : ∀ u ∈ Ioi (0 : ℝ),
        b * (upsilonRealIntegrand γ (z + b) (b * u) - upsilonRealIntegrand γ z (b * u)) =
          (malmstenRealIntegrand x u - malmstenRealIntegrand (1 - x) u) +
            (2 * x - 1) * (u⁻¹ * (Real.exp (-b * u) - Real.exp (-u))) := fun u hu => by
      have hu0 : 0 < u := hu
      have hden := one_sub_exp_neg_ne hu0
      rw [real_sinh_quotient_shift hγ (mul_pos hb hu0), malmstenRealIntegrand, malmstenRealIntegrand]
      rw [show -z * (b * u) = -(x * u) by dsimp [x]; ring,
        show -(b⁻¹ - z) * (b * u) = -((1 - x) * u) by dsimp [x]; field_simp [hb.ne'],
        show -(b * u) / b = -u by field_simp [hb.ne']]
      dsimp [x]; field_simp [hb.ne', hu0.ne', hden]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt,
      integral_add (f := fun u => malmstenRealIntegrand x u - malmstenRealIntegrand (1 - x) u)
        ((malmstenRealIntegrand_integrableOn hx0).sub (malmstenRealIntegrand_integrableOn hx1))
        ((exp_frullani_integrableOn hb).const_mul _),
      integral_sub (malmstenRealIntegrand_integrableOn hx0) (malmstenRealIntegrand_integrableOn hx1),
      integral_const_mul, exp_frullani_integral hb]
    simp only [malmstenRealH]; ring
  have hRealExp : Real.exp (malmstenRealH x - malmstenRealH (1 - x) + (1 - 2 * x) * Real.log b) =
      Real.Gamma x / Real.Gamma (1 - x) * b ^ (1 - 2 * x) := by
    rw [Real.exp_add, Real.exp_sub, malmstenRealH_exp_eq_Gamma hx0, malmstenRealH_exp_eq_Gamma hx1,
      mul_comm (1 - 2 * x), ← Real.rpow_def_of_pos hb]
  rw [hlogR (z + b), hlogR z, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  rw [show (∫ t in Ioi (0 : ℝ), upsilonRealIntegrand γ (z + b) t) =
      (malmstenRealH x - malmstenRealH (1 - x) + (1 - 2 * x) * Real.log b) +
        ∫ t in Ioi (0 : ℝ), upsilonRealIntegrand γ z t by linarith,
    Real.exp_add, hRealExp, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div]
  congr 1
  rw [lFun, show (γ / 2 : ℂ) * (z : ℂ) = (x : ℂ) by dsimp [x, b]; push_cast; ring,
    show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    show ((1 - γ * z : ℝ) : ℂ) = ((1 - 2 * x : ℝ) : ℂ) by dsimp [x, b]; push_cast; ring,
    ← Complex.ofReal_cpow hb.le]

/-- Forward strip shift from the defining integral, assuming the source integral and its
derivative are available on the full strip. This form also applies to the dual parameter. -/
theorem exp_upsilonLog_shift_b_of_integrable {γ : ℝ} (hγ : 0 < γ)
    (hDiff : DifferentiableOn ℂ (fun z => upsilonLog γ z) {z | 0 < z.re ∧ z.re < Q γ})
    (hInt : ∀ x : ℝ, 0 < x → x < Q γ →
      IntegrableOn (fun t : ℝ => upsilonLogIntegrand γ (x : ℂ) t) (Ioi 0))
    {z : ℂ} (hz0 : 0 < z.re) (hzQ : z.re < 2 / γ) :
    Complex.exp (upsilonLog γ (z + (γ / 2 : ℂ))) =
      lFun ((γ / 2 : ℂ) * z) * ((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * z) *
        Complex.exp (upsilonLog γ z) := by
  let O : Set ℂ := {w | 0 < w.re ∧ w.re < 2 / γ}
  let f : ℂ → ℂ := fun w => Complex.exp (upsilonLog γ (w + (γ / 2 : ℂ)))
  let g : ℂ → ℂ := fun w => lFun ((γ / 2 : ℂ) * w) * ((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * w) * Complex.exp (upsilonLog γ w)
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hOOpen : IsOpen O := (Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt (2 / γ))
  have hOConn : IsPreconnected O := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt (2 / γ))).isPreconnected
  have hf : DifferentiableOn ℂ f O := fun w hw =>
    differentiable_exp.differentiableAt.comp_differentiableWithinAt w
      ((hDiff.fun_comp (by fun_prop) fun v hv => ⟨by simp; linarith [hv.1], by simp [hQ]; linarith [hv.2]⟩) w hw)
  have hg : DifferentiableOn ℂ g O := fun w hw => by
    have hre : 0 < ((γ / 2 : ℂ) * w).re := by simp [Complex.mul_re]; positivity [hw.1]
    have hG : DifferentiableAt ℂ (fun v => Complex.Gamma ((γ / 2 : ℂ) * v)) w :=
      (Complex.differentiableAt_Gamma _ fun n hn => Complex.Gamma_ne_zero_of_re_pos hre (by rw [hn]; exact Complex.Gamma_neg_nat_eq_zero n)).fun_comp' w (by fun_prop)
    have hGi : DifferentiableAt ℂ (fun v => (Complex.Gamma (1 - (γ / 2 : ℂ) * v))⁻¹) w :=
      Complex.differentiable_one_div_Gamma.differentiableAt.fun_comp' w (by fun_prop)
    have hP : DifferentiableAt ℂ (fun v => ((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * v)) w :=
      DifferentiableAt.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.2 (by positivity)))
    have hE := differentiable_exp.differentiableAt.comp_differentiableWithinAt w
      ((hDiff w ⟨hw.1, by linarith [hw.2]⟩).mono fun (v : ℂ) (hv : v ∈ O) => ⟨hv.1, by linarith [hv.2]⟩)
    exact ((hG.mul hGi).mul hP).differentiableWithinAt.mul hE
  have hrealEq : ∀ r : ℝ, 0 < r → r < 2 / γ → f (r : ℂ) = g (r : ℂ) := fun r hr0 hr2 => by
    have hI : ∀ x : ℝ, 0 < x → x < Q γ → IntegrableOn (upsilonRealIntegrand γ x) (Ioi 0) := fun x hx0 hxQ =>
      IntegrableOn.iff_ofReal.2 ((hInt x hx0 hxQ).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _; simp [upsilonLogIntegrand, upsilonRealIntegrand]))
    simpa [f, g] using exp_upsilonLog_shift_b_real hγ hr0 hr2 (hI r hr0 (by linarith)) (hI (r + γ / 2) (by positivity) (by linarith))
  have hw0 : ((1 / γ : ℝ) : ℂ) ∈ O := ⟨by simp; positivity, by rw [Complex.ofReal_re]; exact div_lt_div_of_pos_right one_lt_two hγ⟩
  have hclos : ((1 / γ : ℝ) : ℂ) ∈ closure ({w | f w = g w} \ {((1 / γ : ℝ) : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set d : ℝ := min (ε / 2) (1 / (2 * γ))
    have hd : 0 < d := lt_min (by linarith) (by positivity)
    have hr2 : 1 / γ + d < 2 / γ := by
      have : d ≤ 1 / (2 * γ) := min_le_right _ _
      have : 1 / γ + 1 / (2 * γ) < 2 / γ := by
        rw [show 1 / γ + 1 / (2 * γ) = (3 / 2) / γ by field_simp [hγ.ne']; ring]
        exact div_lt_div_of_pos_right (by norm_num) hγ
      linarith
    refine ⟨((1 / γ + d : ℝ) : ℂ), ⟨hrealEq _ (by positivity) hr2, fun h => hd.ne' (by linarith [Complex.ofReal_inj.1 h])⟩, ?_⟩
    rw [dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show 1 / γ + d - 1 / γ = d by ring, abs_of_pos hd]
    linarith [min_le_left (ε / 2) (1 / (2 * γ))]
  exact (hf.analyticOnNhd hOOpen).eqOn_of_preconnected_of_mem_closure (hg.analyticOnNhd hOOpen) hOConn hw0 hclos ⟨hz0, hzQ⟩

/-- Forward strip shift, using the convergence and holomorphy results for `upsilonLog` on the
defining strip. -/
theorem exp_upsilonLog_shift_b {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {z : ℂ} (hz0 : 0 < z.re) (hzQ : z.re < 2 / γ) :
    Complex.exp (upsilonLog γ (z + (γ / 2 : ℂ))) =
      lFun ((γ / 2 : ℂ) * z) * ((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * z) *
        Complex.exp (upsilonLog γ z) :=
  exp_upsilonLog_shift_b_of_integrable hγ (upsilonLog_differentiableOn hγ hγ2)
    (fun x hx0 hxQ => upsilonLogIntegrand_integrableOn hγ hγ2 (x : ℂ) (by simpa using hx0) (by simpa using hxQ))
    hz0 hzQ

end DOZZ.Proofs
