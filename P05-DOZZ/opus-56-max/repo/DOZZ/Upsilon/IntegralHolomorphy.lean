module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

section

namespace DOZZ.Proofs

noncomputable section

open Set MeasureTheory Filter Topology

def complexDenom (γ : ℝ) (t : ℂ) : ℂ :=
  Complex.sinh (t * (γ : ℂ) / 4) * Complex.sinh (t / (γ : ℂ))

def realDenom (γ : ℝ) (t : ℝ) : ℝ :=
  Real.sinh (t * γ / 4) * Real.sinh (t / γ)

def complexNumerator (γ : ℝ) (z : ℂ) (t : ℂ) : ℂ :=
  ((Q γ : ℂ) / 2 - z) ^ 2 * Complex.exp (-t) * complexDenom γ t -
    Complex.sinh (((Q γ : ℂ) / 2 - z) * (t / 2)) ^ 2

def complexNumeratorDerivative (γ : ℝ) (z : ℂ) (t : ℂ) : ℂ :=
  let w := (Q γ : ℂ) / 2 - z
  w ^ 2 * Complex.exp (-t) *
      ((γ : ℂ) / 4 * Complex.cosh (t * (γ : ℂ) / 4) * Complex.sinh (t / (γ : ℂ)) +
        (γ : ℂ)⁻¹ * Complex.sinh (t * (γ : ℂ) / 4) * Complex.cosh (t / (γ : ℂ)) -
        complexDenom γ t) -
    w * Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2))

def canceledNumerator (γ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  complexNumerator γ z (t : ℂ)

theorem canceledNumerator_eq_source (γ : ℝ) (z : ℂ) (t : ℝ) :
    canceledNumerator γ z t =
      (Q γ / 2 - z) ^ 2 * Real.exp (-t) *
          (Real.sinh (t * γ / 4) * Real.sinh (t / γ)) -
        Complex.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2 := by
  simp [canceledNumerator, complexNumerator, complexDenom]

theorem complexNumerator_contDiff (γ : ℝ) (z : ℂ) :
    ContDiff ℂ 3 (complexNumerator γ z) := by
  change ContDiff ℂ 3 fun t : ℂ =>
   (_ / 2 - z) ^ 2 * _ *
       (Complex.sinh (_ / 4) * _) -
     Complex.sinh ((_ / 2 - z) * (t / 2)) ^ 2
  fun_prop

theorem complexNumerator_deriv_zero (γ : ℝ) (z : ℂ) :
    deriv (complexNumerator γ z) 0 = 0 := by
  change deriv (fun t : ℂ =>
    (_ / 2 - z) ^ 2 * _ *
        (Complex.sinh (_ / 4) * _) -
      Complex.sinh ((_ / 2 - z) * (t / 2)) ^ 2) 0 = 0
  simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_mul, deriv_fun_pow, Nat.add_one_sub_one, pow_one, zero_div, sub_self, mul_zero, zero_add, zero_mul, Complex.sinh_zero]

theorem complexNumerator_deriv_eq (γ : ℝ) (z : ℂ) :
    deriv (complexNumerator γ z) = complexNumeratorDerivative γ z := by
  funext t
  change deriv (fun t : ℂ =>
    (_ / 2 - z) ^ 2 * _ *
        (Complex.sinh (_ / 4) * _) -
      Complex.sinh ((_ / 2 - z) * (t / 2)) ^ 2) t =
    _
  simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_mul, deriv_fun_pow, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, deriv_div_const, deriv_const', zero_div, sub_self, mul_zero,
    zero_mul, deriv_cexp, deriv_neg'', mul_neg, mul_one, zero_add, neg_mul, deriv_csinh,
    deriv_id'', one_mul, add_zero, one_div, complexNumeratorDerivative, complexDenom]
  ring_nf

theorem canceledNumerator_contDiff (γ : ℝ) (z : ℂ) :
    ContDiff ℝ 3 (canceledNumerator γ z) := ((complexNumerator_contDiff γ z).restrict_scalars ℝ).comp
                                        Complex.ofRealCLM.contDiff

theorem deriv_real_restrict (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    deriv (fun t : ℝ => F t) = fun t : ℝ => deriv F t := by
  funext t
  exact (hF t).hasDerivAt.comp_ofReal.deriv

theorem canceledNumerator_taylorWithinEval_zero (γ : ℝ) (z : ℂ)
    (hγ : 0 < γ) (t : ℝ) :
    taylorWithinEval (canceledNumerator γ z) 2 (Icc 0 1) 0 t = 0 := by
  rw [taylor_within_apply]
  simp [Finset.sum_range_succ, show iteratedDerivWithin 0 (canceledNumerator γ z) (Icc 0 1) 0 = 0 by show canceledNumerator .. = 0
                                                                                                     simp only [canceledNumerator, complexNumerator, Complex.ofReal_zero, complexDenom, zero_div, Complex.sinh_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self], show iteratedDerivWithin 1 (canceledNumerator γ z) (Icc 0 1) 0 = 0 by
      have hf : ContDiffAt ℝ 1 (canceledNumerator γ z) 0 :=
        (canceledNumerator_contDiff ..).contDiffAt.of_le (by norm_num)
      have hEq := iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) hf (by simp)
      rw [hEq]
      simpa using  by
          have hF : HasDerivAt (complexNumerator γ z) 0 0 := by
            have hd  :=
              ((complexNumerator_contDiff γ z).differentiable (by norm_num) 0).hasDerivAt
            rwa [complexNumerator_deriv_zero] at hd
          exact hF.comp_ofReal.deriv , show iteratedDerivWithin 2 (canceledNumerator γ z) (Icc 0 1) 0 = 0 by
      have hf : ContDiffAt ℝ 2 (canceledNumerator γ z) 0 :=
        (canceledNumerator_contDiff ..).contDiffAt.of_le (by norm_num)
      have hEq := iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) hf (by simp)
      rw [hEq]
      change iteratedDeriv 2 (fun t : ℝ => complexNumerator ..) 0 = 0
      rw [iteratedDeriv_succ]
      have hF : Differentiable ℂ (complexNumerator γ z) :=
        (complexNumerator_contDiff ..).differentiable (by norm_num)
      rw [show iteratedDeriv 1 _ =
          fun t : ℝ => deriv _ (t : ℂ) by simpa using deriv_real_restrict _ hF]
      exact (((show Differentiable ℂ .. by fun_prop) (0 : ℂ)).hasDerivAt.comp_ofReal.deriv.trans (by
    rw [iteratedDeriv_succ]
    simp)).trans (show iteratedDeriv 2 (complexNumerator γ z) 0 = 0 by
          rw [iteratedDeriv_succ, show iteratedDeriv 1 _ =
              deriv (complexNumerator γ z) by simp, complexNumerator_deriv_eq]
          change deriv (fun t : ℂ =>
            (_ / 2 - z) ^ 2 * _ *
                (_ / 4 * Complex.cosh (_ / 4) * _ +
                  _ * Complex.sinh (_ / 4) * _ -
                   Complex.sinh (_ / 4) * _ ) -
              ((Q γ : ℂ) / 2 - z) *
                Complex.sinh (((Q γ : ℂ) / 2 - z) * (t / 2)) *
                Complex.cosh (((Q γ : ℂ) / 2 - z) * (t / 2))) 0 = 0
          simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_mul, deriv_div_const, zero_div, mul_zero, neg_zero, Complex.exp_zero, mul_one, zero_add, zero_mul, Complex.cosh_zero, Complex.sinh_zero, add_zero, deriv_fun_add, deriv_id'', one_mul, deriv_csinh, one_div, sub_zero]
          have hγC : (γ : ℂ) ≠ 0 := by exact_mod_cast  ne_of_gt hγ 
          grind)]

theorem realDenom_ge_quadratic {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    t ^ 2 / 4 ≤ realDenom γ t := Eq.trans_le (by field_simp) (mul_le_mul ((Real.self_le_sinh_iff).2 (by positivity)) ((Real.self_le_sinh_iff).2 (by positivity)) (by positivity) (by positivity))

theorem realDenom_pos {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    0 < realDenom γ t := by
  unfold realDenom
  positivity

theorem upsilonLogIntegrand_norm_le_of_taylor {γ : ℝ} (hγ : 0 < γ)
    (z : ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ t ∈ Icc 0 1, ‖canceledNumerator γ z t‖ ≤ C * t ^ 3)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖upsilonLogIntegrand γ z t‖ ≤ 4 * C := by
  have hDen  := realDenom_pos hγ ht
  have hDLower := realDenom_ge_quadratic hγ ht
  have hDt : t ^ 3 / 4 ≤ realDenom γ t * t := by
    nlinarith
  have hDtPos  := mul_pos hDen ht
  rw [show upsilonLogIntegrand .. = canceledNumerator γ z t / ( realDenom γ t  * t) by
      rw [upsilonLogIntegrand, canceledNumerator_eq_source]
      have hD  :=
        Complex.ofReal_ne_zero.mpr (realDenom_pos hγ ht).ne'
      have hRD :  realDenom γ t  =
           Real.sinh (t * γ / 4)  * (Real.sinh (t / γ) : ℂ) := by
        simp [realDenom]
      grind, norm_div, show ‖(realDenom .. : ℂ) * (t : ℂ)‖ = realDenom γ t * t by
      simp [abs_of_pos hDen, abs_of_pos ht]]
  exact (div_le_div_of_nonneg_right (hG t ⟨le_of_lt ht, ht1⟩) (le_of_lt hDtPos)).trans ((div_le_iff₀ hDtPos).2 <| by
nlinarith)

def tailConst (γ : ℝ) : ℝ :=
  ((1 - Real.exp (-2 * (γ / 4))) / 2) *
    ((1 - Real.exp (-2 * (1 / γ))) / 2)

theorem tailConst_pos {γ : ℝ} (hγ : 0 < γ) : 0 < tailConst γ := by
  simp_all [tailConst]

theorem real_sinh_ge_exp {a x : ℝ} (hax : a ≤ x) :
     (1 - Real.exp (-2 * a)) / 2  * Real.exp x ≤ Real.sinh x := by
  have hexp : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
    rw [← Real.exp_add]
    ring_nf
  have hmono : Real.exp (-2 * x) ≤ Real.exp (-2 * a) :=
    Real.exp_le_exp.mpr (by linarith)
  have hfactor : 1 - Real.exp (-2 * a) ≤ 1 - Real.exp (-2 * x) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hfactor (le_of_lt (Real.exp_pos x))
  grind [Real.sinh_eq]

theorem realDenom_ge_tail_exp {γ t : ℝ} (hγ : 0 < γ) (ht : 1 ≤ t) :
    tailConst γ * Real.exp (Q γ / 2 * t) ≤ realDenom γ t := by
  have hq : Q γ / 2 * t = t * γ / 4 + t / γ := by
    unfold Q
    ring
  calc
    tailConst γ * Real.exp (Q γ / 2 * t) ≤ Real.sinh (t * γ / 4) * Real.sinh (t / γ) := Eq.trans_le (by
          unfold tailConst
          grind [Real.exp_add]) (mul_le_mul (real_sinh_ge_exp (by linarith only [mul_le_mul_of_nonneg_right ht hγ.le]) :  (1 - Real.exp (-2 * (γ / 4))) / 2  * Real.exp (t * γ / 4) ≤
      Real.sinh (t * γ / 4)) (real_sinh_ge_exp (div_le_div_of_nonneg_right ht (by positivity))) (le_of_lt (mul_pos (by simp_all) (Real.exp_pos _))) (by positivity))
    _ = _ := by rfl

theorem complex_sinh_norm_le_exp_abs_re (w : ℂ) :
    ‖Complex.sinh w‖ ≤ Real.exp |w.re| := by
  rw [Complex.sinh]
  calc
    _ =
        ‖Complex.exp w - Complex.exp (-w)‖ / 2 := by simp
    _ ≤ (‖Complex.exp w‖ + ‖Complex.exp (-w)‖) / 2 := by
      bound
    _ = (Real.exp w.re + Real.exp (-w.re)) / 2 := by
      simp [Complex.norm_exp]
    _ ≤ _ := by
      have h₁ : Real.exp w.re ≤ Real.exp _ :=
        Real.exp_le_exp.mpr (le_abs_self _)
      have h₂ : Real.exp (-w.re) ≤ Real.exp _ :=
        Real.exp_le_exp.mpr (neg_le_abs _)
      linarith

theorem complex_cosh_norm_le_exp_abs_re (w : ℂ) :
    ‖Complex.cosh w‖ ≤ Real.exp |w.re| := by
  rw [Complex.cosh]
  calc
    _ =
        ‖Complex.exp w + Complex.exp (-w)‖ / 2 := by simp
    _ ≤ (‖Complex.exp w‖ + ‖Complex.exp (-w)‖) / 2 := by
      grind [norm_add_le]
    _ = (Real.exp w.re + Real.exp (-w.re)) / 2 := by
      simp [Complex.norm_exp]
    _ ≤ _ := by
      have h₁ : Real.exp w.re ≤ Real.exp _ :=
        Real.exp_le_exp.mpr (le_abs_self _)
      have h₂ : Real.exp (-w.re) ≤ Real.exp _ :=
        Real.exp_le_exp.mpr (neg_le_abs _)
      linarith

theorem upsilonLogIntegrand_norm_le_tail {γ : ℝ} (hγ : 0 < γ)
    (z : ℂ) (hz0 : 0 < z.re) (hzQ : z.re < Q γ) {t : ℝ} (ht : 1 ≤ t) :
    ‖upsilonLogIntegrand γ z t‖ ≤
    ‖ Q γ / 2  - z‖ ^ 2 * Real.exp (-t) +
        (tailConst γ)⁻¹ * Real.exp (-(Q γ / 2 - |Q γ / 2 - z.re|) * t) := by
  let w  :=  Q γ / 2  - z
  let δ  := Q γ / 2 - |w.re|
  have hdenPos := realDenom_pos hγ (by linarith : 0 < t)
  have hK  := tailConst_pos hγ
  have hB :
      ‖Complex.sinh (w * (t / 2)) ^ 2 / (realDenom γ t)‖ ≤
        (tailConst γ)⁻¹ * Real.exp (-δ * t) := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenPos]
    exact (div_le_div_of_nonneg_right (by
        have hre : (w * (t / 2)).re = w.re * (t / 2) := by simp
        have hnorm := complex_sinh_norm_le_exp_abs_re (w * (t / 2))
        have hpow :  Real.exp |(w * (t / 2)).re|  ^ 2 = Real.exp (|w.re| * t) := by
          rw [pow_two, ← Real.exp_add]
          grind
        exact LE.le.trans_eq (by gcongr) hpow) (le_of_lt hdenPos)).trans (by
        apply (div_le_iff₀ hdenPos).2
        have hfactor : 0 ≤ (tailConst γ)⁻¹ * Real.exp (-δ * t) := by positivity
        have hprod := mul_le_mul_of_nonneg_left (realDenom_ge_tail_exp hγ ht) hfactor
        have hEq :
            (tailConst γ)⁻¹ * Real.exp (-δ * t) *
                (tailConst γ * Real.exp (Q γ / 2 * t)) =
              Real.exp (|w.re| * t) := by
          calc
            _ =
                 (tailConst γ)⁻¹ * tailConst γ  *
                  (Real.exp (-δ * t) * Real.exp (Q γ / 2 * t)) := by ring
            _ = _ := by
              rw [inv_mul_cancel₀ hK.ne', ← Real.exp_add]
              grind
        linarith)
  have hbound :
      ‖(w ^ 2 * Complex.exp (-t) -
          Complex.sinh (w * (t / 2)) ^ 2 /  realDenom γ t ) / t‖ ≤
        ‖w‖ ^ 2 * Real.exp (-t) + (tailConst γ)⁻¹ * Real.exp (-δ * t) := by
    rw [norm_div, show ‖(t : ℂ)‖ = t by simp [abs_of_pos (by linarith : 0 < t)]]
    calc
      _ ≤
          (‖w ^ 2 * Complex.exp (-t)‖ +
            ‖Complex.sinh (w * (t / 2)) ^ 2 / (realDenom γ t)‖) / t := by
              bound
      _ ≤ _ := by
            rw [show ‖w ^ 2 * Complex.exp _‖ = ‖w‖ ^ 2 * Real.exp (-t) by simp [Complex.norm_exp]]
            exact (div_le_self
           (by positivity) ht).trans (by linarith)
  simpa [upsilonLogIntegrand, w, δ, realDenom] using hbound

theorem upsilonLogIntegrand_aestronglyMeasurable (γ : ℝ) (z : ℂ) :
    AEStronglyMeasurable (fun t  => upsilonLogIntegrand γ z t) volume := (((show Measurable  _  by fun_prop).sub (by fun_prop)).div (by fun_prop)).aestronglyMeasurable

theorem upsilonLogIntegrand_integrableOn {γ : ℝ} (hγ : 0 < γ)
    (_hγ2 : γ < 2) (z : ℂ) (hz0 : 0 < z.re) (hzQ : z.re < Q γ) :
    IntegrableOn (fun t  => upsilonLogIntegrand γ z t) (Ioi 0) := by
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 by simp, integrableOn_union]
  exact ⟨by
      obtain ⟨C, hC, hG⟩ := (show ∃ C , 0 ≤ C ∧ ∀ t ∈ Icc 0 1, ‖canceledNumerator γ z t‖ ≤ C * t ^ 3 by
          obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound
       
            (by norm_num) (((canceledNumerator_contDiff ..).contDiffOn.mono (Set.subset_univ _)).of_le (by norm_num) : ContDiffOn ℝ (2 + 1) (canceledNumerator γ z) (Icc 0 1))
          refine ⟨C, ?_, ?_⟩
          · have h := hC 1 (by norm_num)
            rw [canceledNumerator_taylorWithinEval_zero γ z hγ 1] at h
            exact (norm_nonneg _).trans (by simpa using h)
          grind [canceledNumerator_taylorWithinEval_zero])
      apply Measure.integrableOn_of_bounded   (by simp) (((show Measurable  fun t  => (Q γ / 2 - z) ^ 2 * Real.exp (-t)  by fun_prop).sub ((show Measurable  fun t : ℝ =>
                                                       Complex.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2  by fun_prop).div (by fun_prop))).div (by fun_prop)).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact upsilonLogIntegrand_norm_le_of_taylor hγ z C hC hG ht.1 ht.2,
    by
      let w  := (Q γ / 2) - z
      let δ  := Q γ / 2 - |w.re|
      let A  := ‖(Q γ / 2) - z‖ ^ 2
      let B  := (tailConst γ)⁻¹
      have hstrip : |w.re| < Q γ / 2 := by
        apply (abs_lt).2
        constructor <;> dsimp [w] <;> simp <;> linarith
      have hmajor  :=
        (show IntegrableOn (fun t  => A * Real.exp (-t)) _ by
          change Integrable _ _
          simpa using (exp_neg_integrableOn_Ioi 1 (b := 1) (by norm_num)).const_mul A).add (by
          change Integrable (fun t : ℝ => B * Real.exp (-δ * t)) (volume.restrict (Ioi 1))
          exact (exp_neg_integrableOn_Ioi 1  (by positivity)).const_mul B)
      apply Integrable.mono' hmajor
        (upsilonLogIntegrand_aestronglyMeasurable ..).restrict
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa [w, δ] using (upsilonLogIntegrand_norm_le_tail hγ z hz0 hzQ ht.le)⟩

end

end DOZZ.Proofs

end

section

namespace DOZZ.Proofs

noncomputable section

open Set MeasureTheory Filter Topology

def zDerivNumComplex (γ : ℝ) (w t : ℂ) : ℂ :=
  -2 * w * Complex.exp (-t) * complexDenom γ t +
    t * Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2))

def zDerivNum (γ : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  zDerivNumComplex γ w (t : ℂ)

def zDerivNumJoint (γ : ℝ) (p : ℂ × ℝ) : ℂ :=
  zDerivNum γ p.1 p.2

theorem zDerivNumComplex_deriv_eq (γ : ℝ) (w : ℂ) :
    deriv (zDerivNumComplex γ w) = fun t =>
      -2 * w * Complex.exp (-t) *
          (γ / 4 * Complex.cosh (t * γ / 4) * Complex.sinh (t / γ) +
            (γ : ℂ)⁻¹ * Complex.sinh (t * γ / 4) * Complex.cosh (t / γ)) +
        2 * w * Complex.exp (-t) * complexDenom γ t +
    Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2)) +
        t * w / 2 * (Complex.cosh (w * (t / 2)) ^ 2 + Complex.sinh (w * (t / 2)) ^ 2) := by
  funext t
  change deriv (fun t : ℂ =>
      -2 * w * _ *
          (Complex.sinh (_ / 4) * _) +
        t * Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2))) t = _
  simp (disch := fun_prop) [complexDenom]
  ring_nf

theorem zDerivNumContDiff (γ : ℝ) (w : ℂ) :
    ContDiff ℝ 3 (zDerivNum γ w) := (show ContDiff ℂ 3 _ by fun_prop [zDerivNumComplex, complexDenom]).restrict_scalars ℝ |>.comp Complex.ofRealCLM.contDiff

def upsilonLogIntegrandDeriv (γ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  zDerivNum γ ((Q γ / 2 : ℂ) - z) t /
    ((realDenom γ t : ℂ) * (t : ℂ))

theorem deriv_upsilonLogIntegrand {γ : ℝ} {t : ℝ}
    (hγ : 0 < γ) (ht : 0 < t) (z : ℂ) :
    deriv (fun z  => upsilonLogIntegrand γ z t) z =
      upsilonLogIntegrandDeriv γ z t := by
  have hS₁ : Complex.sinh (t * γ / 4) ≠ 0 := by
    rw [show (t : ℂ) * (γ : ℂ) / 4 = ((t * γ / 4 : ℝ) : ℂ) by simp, ← Complex.ofReal_sinh]
    apply Complex.ofReal_ne_zero.mpr <;> positivity
  have hS₂ : Complex.sinh (t / γ) ≠ 0 := by
    rw [show (t : ℂ) / (γ : ℂ) = ((t / γ : ℝ) : ℂ) by simp, ← Complex.ofReal_sinh]
    apply Complex.ofReal_ne_zero.mpr <;> positivity
  simp (disch := fun_prop) [upsilonLogIntegrand, upsilonLogIntegrandDeriv, zDerivNum, zDerivNumComplex, realDenom, complexDenom]
  grind

theorem upsilonLogIntegrandDeriv_norm_le_of_taylor {γ : ℝ}
    (hγ : 0 < γ) (z : ℂ) (C : ℝ) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) (_ht1 : t ≤ 1)
    (hTaylor : ‖zDerivNum γ ( Q γ / 2  - z) t‖ ≤ C * t ^ 3) :
    ‖upsilonLogIntegrandDeriv γ z t‖ ≤ 4 * C := by
  have hdenPos := realDenom_pos hγ ht
  have hdenQuad := realDenom_ge_quadratic hγ ht
  have hdenTLower : t ^ 3 / 4 ≤ realDenom γ t * t := by
    nlinarith
  rw [upsilonLogIntegrandDeriv, norm_div, show ‖(realDenom .. : ℂ) * (t : ℂ)‖ = realDenom γ t * t by
      simp [abs_of_pos hdenPos, abs_of_pos ht], div_le_iff₀ (by positivity)]
  nlinarith

theorem upsilonLog_hasDerivAt {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (z₀ : ℂ) (hz₀ : 0 < z₀.re) (hzQ : z₀.re < Q γ) :
    HasDerivAt (fun z  => upsilonLog γ z)
      (∫ t in Ioi 0, upsilonLogIntegrandDeriv γ z₀ t) z₀ := by
  let r  := (min z₀.re (Q γ - z₀.re)) / 2
  let w₀  := (Q γ / 2) - z₀
  let W  := ‖w₀‖ + r
  let B  := (tailConst γ)⁻¹
  have hWnonneg : 0 ≤ W := by positivity
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact le_of_lt (inv_pos.mpr (tailConst_pos hγ))
  obtain ⟨C, hC, hTaylor⟩ := (show ∃ C , 0 ≤ C ∧ ∀ w ∈ Metric.closedBall w₀ r, ∀ t ∈ Icc 0 1, ‖zDerivNum γ w t‖ ≤ C * t ^ 3 by
      obtain ⟨C₀, hC₀⟩ := (show IsCompact (Metric.closedBall w₀ r ×ˢ Icc 0 1 : Set (ℂ × ℝ)) by
          grind [IsCompact.prod, isCompact_closedBall, isCompact_Icc]).bddAbove_image (show Continuous (fun p : ℂ × ℝ => iteratedDeriv 3 (zDerivNum γ p.1) p.2) by
          have hJ : ContDiff ℝ 3 (zDerivNumJoint γ) := by
              have hF'  :=
                (show ContDiff ℂ 3  fun q : ℂ × ℂ => zDerivNumComplex γ q.1 q.2  by fun_prop [zDerivNumComplex, complexDenom]).restrict_scalars ℝ
              have hPair : ContDiff ℝ 3  fun p : ℂ × ℝ => (p.1, (p.2 : ℂ))  := contDiff_fst.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_snd)
              change ContDiff ℝ 3 ((fun q : ℂ × ℂ => zDerivNumComplex γ q.1 q.2) ∘
                fun p : ℂ × ℝ => (p.1, (p.2 : ℂ)))
              fun_prop
          rw [show (fun p : ℂ × ℝ =>
              iteratedDeriv 3 (zDerivNum γ p.1) p.2) =
             fun p : ℂ × ℝ =>
              iteratedFDeriv ℝ 3 (zDerivNumJoint γ) p
                fun _ : Fin 3 => (0, (1 : ℝ)) by
              funext p
              let line (t : ℝ) := (p.1, t)
              have hlineD : deriv line = fun _ => (0, (1 : ℝ)) := by
                funext t
                exact ((hasDerivAt_const t p.1).prodMk (hasDerivAt_id t)).deriv
              have hline2 : iteratedDeriv 2 line p.2 = 0 := by
                rw [iteratedDeriv_succ]
                simp_all
              have hline3 : iteratedDeriv 3 line p.2 = 0 := by
                simp_all [iteratedDeriv_succ]
              have hcomp := iteratedDeriv_vcomp_three
                (hg := hJ.contDiffAt)
                (hf := (by fun_prop : ContDiffAt ℝ 3 line p.2))
              rw [hline2, hline3] at hcomp
              have hcross₁ :
                  iteratedFDeriv ℝ 2 (zDerivNumJoint γ) p ![0, (0, (1 : ℝ))] = 0 := by
                apply ContinuousMultilinearMap.map_coord_zero _ 0
                simp
              have hcross₂ :
                  iteratedFDeriv ℝ 2 (zDerivNumJoint γ) p ![(0, (1 : ℝ)), 0] = 0 := by
                apply ContinuousMultilinearMap.map_coord_zero _ 1
                simp
              simp_all [line, Function.comp_def, zDerivNumJoint]]
          fun_prop).norm.continuousOn
      let C  := max C₀ 0
      refine ⟨C, le_max_right _ _, ?_⟩
      intro w hw t ht
      have hTaylor := taylor_mean_remainder_bound
          (b := 1) (C := C) (x := t) (n := 2)
        (by norm_num) (zDerivNumContDiff γ w).contDiffOn
        ht (by
          intro y hy
          rw [iteratedDerivWithin_eq_iteratedDeriv
     (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
      (zDerivNumContDiff γ w).contDiffAt  hy]
          apply le_trans _ (le_max_left C₀ 0)
          exact hC₀ ⟨(w, y), ⟨hw, hy⟩, rfl⟩)
      rw [show taylorWithinEval (zDerivNum γ w) 2 (Icc 0 1) 0 t = 0 by
          rw [taylor_within_apply]
          simp [Finset.sum_range_succ, show iteratedDerivWithin 0 (zDerivNum γ w) (Icc 0 1) 0 = 0 by simp [zDerivNum, zDerivNumComplex, complexDenom], show iteratedDerivWithin 1 (zDerivNum γ w) (Icc 0 1) 0 = 0 by
              have hf : ContDiffAt ℝ 1 (zDerivNum γ w) 0 :=
                (zDerivNumContDiff γ w).contDiffAt.of_le (by norm_num)
              have hEq := iteratedDerivWithin_eq_iteratedDeriv
                (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) hf (by simp)
              rw [hEq]
              simpa using (by
                  change deriv (fun t : ℝ => zDerivNumComplex γ w (t : ℂ)) 0 = 0
                  rw [deriv_real_restrict _ ((by fun_prop [zDerivNumComplex, complexDenom] : ContDiff ℂ 1 (zDerivNumComplex γ w)).differentiable
                                               (by norm_num))]
                  simp [zDerivNumComplex_deriv_eq, complexDenom]), show iteratedDerivWithin 2 (zDerivNum γ w) (Icc 0 1) 0 = 0 by
              have hf : ContDiffAt ℝ 2 (zDerivNum γ w) 0 :=
                (zDerivNumContDiff γ w).contDiffAt.of_le (by norm_num)
              have hEq := iteratedDerivWithin_eq_iteratedDeriv
                (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) hf (by simp)
              rw [hEq]
              change iteratedDeriv 2 (fun t : ℝ => zDerivNumComplex γ w (t : ℂ)) 0 = 0
              rw [iteratedDeriv_succ]
              have hF : Differentiable ℂ (zDerivNumComplex γ w) :=
                (by fun_prop [zDerivNumComplex, complexDenom] : ContDiff ℂ 1 (zDerivNumComplex γ w)).differentiable
                  (by norm_num)
              rw [show iteratedDeriv 1 (fun t : ℝ => zDerivNumComplex γ w (t : ℂ)) =
                  fun t : ℝ => deriv (zDerivNumComplex γ w) (t : ℂ) by simpa using deriv_real_restrict _ hF]
              exact (((show Differentiable ℂ (deriv (zDerivNumComplex γ w)) by fun_prop) (0 : ℂ)).hasDerivAt.comp_ofReal.deriv.trans (by
            rw [iteratedDeriv_succ]
            simp)).trans (show iteratedDeriv 2 (zDerivNumComplex γ w) 0 = 0 by
                  rw [iteratedDeriv_succ, show iteratedDeriv 1 (zDerivNumComplex γ w) = deriv (zDerivNumComplex γ w) by simp, zDerivNumComplex_deriv_eq]
                  simp (disch := fun_prop) [complexDenom]
                  have hγC : (γ : ℂ) ≠ 0 := by exact_mod_cast  ne_of_gt hγ 
                  grind)]] at hTaylor
      norm_num at hTaylor
      have hnonneg : 0 ≤ C * t ^ 3 := mul_nonneg (le_max_right _ _)
        (pow_nonneg ht.1 _)
      linarith)
  let A  := 4 * C * Real.exp 1 + 2 * W
  let bound (t : ℝ) := A * Real.exp (-t) + B * Real.exp (-r * t)
  have hA_lower : 2 * W ≤ A := by
    bound
  have hz_near (z : ℂ) (hz : z ∈ Metric.ball z₀ r) :
      |z.re - z₀.re| < r := by
    have hre := (Complex.abs_re_le_norm (z - z₀)).trans_lt (by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hz))
    assumption
  have hz_real_bounds (z : ℂ) (hz : z ∈ Metric.ball z₀ r) :
      r < z.re ∧ z.re < Q γ - r := by
    grind
  have hw_re_margin (z : ℂ) (hz : z ∈ Metric.ball z₀ r) :
      |Q γ / 2 - z.re| ≤ Q γ / 2 - r := by
    grind
  have hw_norm_bound z (hz : z ∈ Metric.ball z₀ r) :
      ‖(Q γ / 2) - z‖ ≤ W := by
    have hdist  := Metric.mem_ball.mp hz
    calc
      ‖(Q γ / 2) - z‖ ≤ ‖w₀‖ + ‖z₀ - z‖ := Eq.trans_le (by grind) (norm_add_le _ _)
      _ = ‖w₀‖ + dist z z₀ := by simp [dist_eq_norm, norm_sub_rev]
      _ ≤ ‖w₀‖ + r := by linarith
  have hTaylor_local {z : ℂ} (hz : z ∈ Metric.ball z₀ r)
      {t : ℝ} (ht : t ∈ Icc 0 1) :
      ‖zDerivNum γ ((Q γ / 2) - z) t‖ ≤ C * t ^ 3 := by
    apply hTaylor
    · have hdist : dist ((Q γ / 2) - z) w₀ ≤ r := by
        rw [dist_eq_norm, show ((Q γ / 2) - z) - w₀ = z₀ - z by ring]
        simpa [dist_eq_norm, norm_sub_rev] using (Metric.mem_ball.mp hz).le
      assumption
    assumption
  have hparam_bound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ r,
        ‖upsilonLogIntegrandDeriv γ z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    by_cases ht1 : t ≤ 1
    · have hsmall := upsilonLogIntegrandDeriv_norm_le_of_taylor hγ z C hC ht ht1 (hTaylor_local hz ⟨le_of_lt ht, ht1⟩)
      have hexp : 1 ≤ Real.exp (1 - t) := Real.one_le_exp_iff.mpr (by linarith)
      have hcoeff : 4 * C ≤ A * Real.exp (-t) := by
        have h := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 4 * C)
        rw [show Real.exp (1 - t) = Real.exp 1 * Real.exp (-t) by
            rw [← Real.exp_add]
            congr 1] at h
        linarith only [h, mul_nonneg hWnonneg (Real.exp_pos (-t)).le]
      exact hsmall.trans (hcoeff.trans (by
   apply le_add_of_nonneg_right <;> positivity))
    · have ht'  := le_of_not_ge ht1
      have htail : ‖upsilonLogIntegrandDeriv γ z t‖ ≤ 2 * ‖(Q γ / 2) - z‖ * Real.exp (-t) + (tailConst γ)⁻¹ * Real.exp (-(Q γ / 2 - |Q γ / 2 - z.re|) * t) := by
          let w  :=  Q γ / 2  - z
          let δ  := Q γ / 2 - |w.re|
          have hdenPos := realDenom_pos hγ (by linarith : 0 < t)
          have hK  := tailConst_pos hγ
          have hlinear :
              ‖-2 * w * Complex.exp (-t) * complexDenom γ t /
                  ( realDenom γ t  * t)‖ ≤
                2 * ‖w‖ * Real.exp (-t) := by
            calc
              _ =  2 * ‖w‖ * Real.exp (-t) * realDenom γ t  /
                  (realDenom γ t * t) := by
                    rw [norm_div, show ‖ realDenom γ t  * (t : ℂ)‖ = realDenom γ t * t by
                        grind [norm_mul, Complex.norm_real, Real.norm_eq_abs]]
                    simp [show ‖complexDenom γ t‖ = realDenom γ t by rw [show complexDenom γ t =  realDenom γ t  by simp [complexDenom, realDenom], Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenPos], show ‖Complex.exp (-t)‖ = Real.exp (-t) by simp [Complex.norm_exp]]
              _ ≤ 2 * ‖w‖ * Real.exp (-t) := by
                have hDt : realDenom γ t ≤ realDenom γ t * t := by
                  simpa using mul_le_mul_of_nonneg_left ht' hdenPos.le
                rw [div_le_iff₀ (mul_pos hdenPos (by linarith))]
                gcongr
          have hnonzero  := mul_ne_zero (Complex.ofReal_ne_zero.mpr hdenPos.ne')
                                                           (Complex.ofReal_ne_zero.mpr (by linarith : t ≠ 0))
          have hnonlinear :
              ‖ Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2))  /
                  (realDenom γ t)‖ ≤
                (tailConst γ)⁻¹ * Real.exp (-δ * t) := by
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenPos]
            have hSinh : ‖Complex.sinh (w * (t / 2))‖ ≤ Real.exp (|w.re| * (t / 2)) := (complex_sinh_norm_le_exp_abs_re _).trans_eq (by
                                                                                         have hre : (w * (t / 2)).re = w.re * (t / 2) := by simp
                                                                                         grind)
            have hCosh : ‖Complex.cosh (w * (t / 2))‖ ≤ Real.exp (|w.re| * (t / 2)) := (complex_cosh_norm_le_exp_abs_re _).trans_eq (by
                                                                                         have hre : (w * (t / 2)).re = w.re * (t / 2) := by simp
                                                                                         grind)
            have hden :
                (tailConst γ)⁻¹ * Real.exp (-δ * t) * realDenom γ t ≥
                  Real.exp (|w.re| * t) := by
              calc
                _ ≥ (tailConst γ)⁻¹ * Real.exp (-δ * t) *
                    (tailConst γ * Real.exp (Q γ / 2 * t)) :=
                      mul_le_mul_of_nonneg_left (realDenom_ge_tail_exp hγ ht') (by positivity)
                _ = _ :=  by
                  calc
                    _ =  (tailConst γ)⁻¹ * tailConst γ  *
                        (Real.exp (-δ * t) * Real.exp (Q γ / 2 * t)) := by ring
                    _ = Real.exp (|w.re| * t) := by
                      rw [inv_mul_cancel₀ hK.ne', ← Real.exp_add]
                      grind 
            exact (rfl.trans_le (div_le_div_of_nonneg_right (((norm_mul _ _).trans_le (mul_le_mul hSinh hCosh (norm_nonneg _) (Real.exp_pos _).le)).trans_eq (by
                                                               rw [← Real.exp_add]
                                                               ring_nf)) hdenPos.le)).trans ((div_le_iff₀ hdenPos).2 hden)
          have hsum := norm_add_le
            (-2 * w * Complex.exp (-t) * complexDenom γ t /
              ( realDenom γ t  * t))
            (Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2)) /
               realDenom γ t )
          rw [show upsilonLogIntegrandDeriv γ z t =
               -2 * w * Complex.exp (-t) * complexDenom γ t /
                  ( realDenom γ t  * t)  +
                 Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2)) /
                  (realDenom γ t)  by
              grind [upsilonLogIntegrandDeriv, zDerivNum, zDerivNumComplex]]
          calc
            _ ≤ 2 * ‖w‖ * Real.exp (-t) +
                (tailConst γ)⁻¹ * Real.exp (-δ * t) := by
                  linarith
            _ = _ := by simp [w, δ]
      have hfirst :
          2 * ‖(Q γ / 2 : ℂ) - z‖ * Real.exp (-t) ≤ A * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hw_norm_bound z hz) (by norm_num)).trans hA_lower) (by positivity)
      have hsecond :
          B * Real.exp (-(Q γ / 2 - |Q γ / 2 - z.re|) * t) ≤
            B * Real.exp (-r * t) := by
        grind [mul_le_mul_of_nonneg_left, Real.exp_le_exp.mpr, mul_le_mul_of_nonneg_right]
      grind
  have hBound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) := by
    exact (show IntegrableOn (fun t  => A * Real.exp (-t)) (Ioi (0 : ℝ)) by
        change Integrable (fun t : ℝ => A * Real.exp (-t))
          (volume.restrict (Ioi (0 : ℝ)))
        simpa [mul_comm] using
          (exp_neg_integrableOn_Ioi 0 (b := 1) (by norm_num)).const_mul A).add (by
        change Integrable (fun t : ℝ => B * Real.exp (-r * t))
          (volume.restrict (Ioi (0 : ℝ)))
        simpa [mul_comm] using
          (exp_neg_integrableOn_Ioi 0  (by positivity)).const_mul B)
  obtain ⟨_, hhas⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
     (Metric.ball_mem_nhds z₀ (by positivity)) (by
      filter_upwards [] with z
      exact (upsilonLogIntegrand_aestronglyMeasurable γ z).restrict) ((upsilonLogIntegrand_integrableOn hγ hγ2 z₀ hz₀ hzQ)) (((show Measurable (zDerivNum γ ( Q γ / 2  - z₀)) by fun_prop [zDerivNum, zDerivNumComplex, complexDenom]).div (by fun_prop [realDenom])).aestronglyMeasurable).restrict hparam_bound hBound_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz
      simpa [deriv_upsilonLogIntegrand hγ ht z] using (show DifferentiableAt ℂ (fun z  => upsilonLogIntegrand γ z t) z by fun_prop [upsilonLogIntegrand]).hasDerivAt)
  assumption

/-- The logarithm given by the convergent integral is holomorphic on its defining strip. -/
theorem upsilonLog_differentiableOn {γ : ℝ}
    (hγ : 0 < γ) (_hγ2 : γ < 2) :
    DifferentiableOn ℂ (fun z => upsilonLog γ z)
      {z | 0 < z.re ∧ z.re < Q γ} := fun z hz => (upsilonLog_hasDerivAt hγ _hγ2 z hz.1 hz.2).differentiableAt.differentiableWithinAt

end

end DOZZ.Proofs

end
