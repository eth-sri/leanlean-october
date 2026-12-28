module

public import DOZZ.FourPoint.BPZ.WardTilt
public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The degenerate four-point weight without its factors of `|x|₊`. -/
def bpzTildeWeight (γ χ α₁ α₂ : ℝ) (z x : ℂ) : ℝ :=
  ‖x - z‖ ^ (γ * χ) * ‖x‖ ^ (-(γ * α₁)) * ‖x - 1‖ ^ (-(γ * α₂))

/-- The cutoff-region kernel of the rooted mixed mass. -/
def bpzCutRootKernel (γ r : ℝ) (x y : ℂ) : ℝ :=
  Real.exp (γ ^ 2 * (bpzLam r (x - y) + bpzPin r y))

/-- The limit-region kernel of the rooted mixed mass. -/
def bpzLimRootKernel (γ r : ℝ) (x y : ℂ) : ℝ :=
  Real.exp (γ ^ 2 * (bpzTruncLog r (x - y) + Real.log (normPlus y)))

variable {f : ℝ → ℝ} (γ r : ℝ) {x₀ : ℝ} (hf : AnalyticAt ℝ f x₀) (x : ℂ)

theorem continuous_bpzLam : Continuous (bpzLam r) := by
  refine (LipschitzWith.of_dist_le_mul fun w w' => ?_).continuous (K := Real.toNNReal (Real.exp r))
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact abs_bpzLam_sub_le ..

theorem bpzPin_eq_interval :
    bpzPin r x = (2 * Real.pi)⁻¹ *
      ∫ θ in 0..2 * Real.pi,
        Real.log (normPlus (x + Real.exp (-r) * Complex.exp (θ * Complex.I))) := by
  rw [bpzPin, bpz_integral_circleMeasure_eq (f := fun a => Real.log _) r (Real.measurable_log.comp bpz_measurable_normPlus) x]
  rfl

theorem continuous_bpzPin : Continuous (bpzPin r) := by
  refine (LipschitzWith.of_dist_le_mul fun w w' => ?_).continuous (K := 1)
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  have hcont c : Continuous fun θ : ℝ =>
      Real.log (normPlus (c + Real.exp (-r) * Complex.exp (θ * Complex.I))) := Real.continuousOn_log.comp_continuous (bpz_continuous_normPlus.comp
                                                                          (by fun_prop)) fun θ => (bpz_normPlus_pos _).ne' 
  rw [bpzPin_eq_interval, bpzPin_eq_interval, ← mul_sub,
    ← intervalIntegral.integral_sub ((hcont w).intervalIntegrable _ _)
      ((hcont w').intervalIntegrable _ _)]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpi)]
  have hb : ∀ θ ∈ Set.uIoc 0 (2 * Real.pi),
      ‖Real.log (normPlus (w + Real.exp (-r) * Complex.exp (θ * Complex.I))) -
        Real.log (normPlus (w' + Real.exp (-r) * Complex.exp (θ * Complex.I)))‖ ≤ ‖w - w'‖ := by
    intro θ _
    rw [Real.norm_eq_abs]
    refine (CirclePotential.abs_log_normPlus_sub_le ..).trans (le_of_eq ?_)
    simp
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hpi] at hint
  calc _
      ≤ (2 * Real.pi)⁻¹ * (‖w - w'‖ * (2 * Real.pi)) := by gcongr
    _ = _ := by field_simp

theorem measurable_bpzCutRootDensity :
    Measurable (bpzCutRootDensity γ r x) := by
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.const_mul ?_ _))
  exact (((continuous_bpzLam r).comp (continuous_const.sub continuous_id)).measurable.add
    measurable_const).add (continuous_bpzPin r).measurable

theorem measurable_bpzLimRootDensity :
    Measurable (bpzLimRootDensity γ r x) := by
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.const_mul ?_ _))
  exact (((continuous_bpzTruncLog r).comp (continuous_const.sub continuous_id)).measurable.add
    measurable_const).add (Real.measurable_log.comp bpz_measurable_normPlus)

/-- The complex Gamma function is analytic away from the poles `-m`, `m : ℕ`. -/
theorem bpz_analyticAt_complex_Gamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    AnalyticAt ℂ Complex.Gamma s := by
  simpa using (Complex.differentiable_one_div_Gamma.analyticAt s).fun_inv (inv_ne_zero (Complex.Gamma_ne_zero hs))

/-- The real Gamma function is real analytic away from the poles `-m`, `m : ℕ`. -/
theorem bpz_analyticAt_real_Gamma {x : ℝ} (hx : ∀ m : ℕ, x ≠ -m) :
    AnalyticAt ℝ Real.Gamma x := by
  have hc (m : ℕ) : x ≠ -(m : ℂ) := fun h => hx m (by exact_mod_cast h)
  exact (Complex.reCLM.analyticAt _).comp ((bpz_analyticAt_complex_Gamma hc).restrictScalars.comp (Complex.ofRealCLM.analyticAt x))

include hf in
/-- `Real.Gamma ∘ f` is real analytic at a point where `f` is analytic with positive value. -/
theorem bpzGA_analyticAt_real_Gamma_comp (h : 0 < f x₀) : AnalyticAt ℝ (fun x => Real.Gamma (f x)) x₀ :=
  (bpz_analyticAt_real_Gamma fun m =>
    (lt_of_le_of_lt (by linarith) h).ne').fun_comp hf

/-- The Gauss coefficient ratio is real analytic in the parameters where all ten Gamma arguments
are positive. -/
theorem bpz_analyticAt_gaussCoefficientRatio {a b c : ℝ → ℝ} (ha : AnalyticAt ℝ a x₀) (hb : AnalyticAt ℝ b x₀) (hc : AnalyticAt ℝ c x₀) (h1 : 0 < c x₀) (h2 : 0 < 1 - a x₀) (h3 : 0 < 1 - b x₀) (h4 : 0 < a x₀ - c x₀ + 1) (h5 : 0 < b x₀ - c x₀ + 1) (h6 : 0 < 2 - c x₀) (h7 : 0 < c x₀ - a x₀) (h8 : 0 < c x₀ - b x₀) (h9 : 0 < a x₀) (h10 : 0 < b x₀) :
    AnalyticAt ℝ (fun x => gaussCoefficientRatio (a x) (b x) (c x)) x₀ := by
  have k1 := bpzGA_analyticAt_real_Gamma_comp hc h1
  have k2 := bpzGA_analyticAt_real_Gamma_comp (analyticAt_const.fun_sub ha) h2
  have k3 := bpzGA_analyticAt_real_Gamma_comp (analyticAt_const.fun_sub hb) h3
  have k4 := bpzGA_analyticAt_real_Gamma_comp
    ((ha.fun_sub hc).fun_add  analyticAt_const ) h4
  have k5 := bpzGA_analyticAt_real_Gamma_comp
    ((hb.fun_sub hc).fun_add  analyticAt_const ) h5
  have k6 := bpzGA_analyticAt_real_Gamma_comp (analyticAt_const.fun_sub hc) h6
  have k7 := bpzGA_analyticAt_real_Gamma_comp (hc.fun_sub ha) h7
  have k8 := bpzGA_analyticAt_real_Gamma_comp (hc.fun_sub hb) h8
  have k9 := bpzGA_analyticAt_real_Gamma_comp ha h9
  have k10 := bpzGA_analyticAt_real_Gamma_comp hb h10
  have hden  :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (Real.Gamma_pos_of_pos h6).ne') (Real.Gamma_pos_of_pos h7).ne')
      (Real.Gamma_pos_of_pos h8).ne') (Real.Gamma_pos_of_pos h9).ne')
      (Real.Gamma_pos_of_pos h10).ne'
  unfold gaussCoefficientRatio
  fun_prop

/-- A real number that is not an integer is not a pole `-m` of `Γ`. -/
theorem bpzGA_ne_neg_nat {y : ℝ} (h : ∀ n : ℤ, y ≠ n) (m : ℕ) : (y : ℂ) ≠ -m :=
  fun hm => h _ (by exact_mod_cast hm)

/-- For a real number `y` that is not an integer, `1 - y` is not a pole `-m` of `Γ`. -/
theorem bpzGA_one_sub_ne_neg_nat {y : ℝ} (h : ∀ n : ℤ, y ≠ n) (m : ℕ) :
    1 - (y : ℂ) ≠ -m := fun hm =>
  h _ (by
    have : y = 1 + (m : ℂ) := by grind
    exact_mod_cast this)

/-- `lFun` is nonzero at a real point that is not an integer. -/
theorem bpzGA_lFun_ne_zero {y : ℝ} (h : ∀ n : ℤ, y ≠ n) : lFun y ≠ 0 :=
  div_ne_zero (Complex.Gamma_ne_zero (bpzGA_ne_neg_nat h))
    (Complex.Gamma_ne_zero (bpzGA_one_sub_ne_neg_nat h))

/-- `Complex.Gamma ∘ g` is real analytic where `g : ℝ → ℂ` is real analytic and avoids the
poles of `Γ`. -/
theorem bpzGA_analyticAt_Gamma_comp {g : ℝ → ℂ} (hg : AnalyticAt ℝ g x₀) (h : ∀ m : ℕ, g x₀ ≠ -m) : AnalyticAt ℝ (fun x => Complex.Gamma (g x)) x₀ :=
  (bpz_analyticAt_complex_Gamma h).restrictScalars.fun_comp hg

include hf in
/-- `x ↦ lFun (f x)` is real analytic where `f` is real analytic and avoids the integers. -/
theorem bpzGA_analyticAt_lFun (h : ∀ n : ℤ, f x₀ ≠ n) : AnalyticAt ℝ (fun x => lFun (f x)) x₀ := by
  have hg  := (Complex.ofRealCLM.analyticAt _).comp hf
  exact (bpzGA_analyticAt_Gamma_comp hg (bpzGA_ne_neg_nat h)).fun_div (bpzGA_analyticAt_Gamma_comp (analyticAt_const.fun_sub hg) (bpzGA_one_sub_ne_neg_nat h)) (Complex.Gamma_ne_zero (bpzGA_one_sub_ne_neg_nat h))

/-- The real part of the planar Gauss constant is real analytic in the parameters where the three
arguments of `lFun` avoid the integers. -/
theorem bpz_analyticAt_re_planarGaussConstant {k β : ℝ → ℝ} (hk : AnalyticAt ℝ k x₀) (hβ : AnalyticAt ℝ β x₀) (h1 : ∀ n : ℤ, β x₀ / 2 ≠ n) (h2 : ∀ n : ℤ, -k x₀ / 2 ≠ n) (h3 : ∀ n : ℤ, 2 - β x₀ / 2 + k x₀ / 2 ≠ n) :
    AnalyticAt ℝ (fun x => (planarGaussConstant (k x) (β x)).re) x₀ := by
  have a1 : AnalyticAt ℝ (fun x => lFun (_ / 2 : ℝ)) x₀ :=
    bpzGA_analyticAt_lFun (by fun_prop) h1
  have a2 : AnalyticAt ℝ (fun x => lFun (-_ / 2 : ℝ)) x₀ :=
    bpzGA_analyticAt_lFun (by fun_prop) h2
  have a3 : AnalyticAt ℝ (fun x => lFun (2 - _ / 2 + _ / 2 : ℝ)) x₀ :=
    bpzGA_analyticAt_lFun (by fun_prop) h3
  exact (Complex.reCLM.analyticAt _).comp (analyticAt_const.fun_div (by fun_prop) (mul_ne_zero (mul_ne_zero (bpzGA_lFun_ne_zero h1) (bpzGA_lFun_ne_zero h2))
                                                                                     (bpzGA_lFun_ne_zero h3)))

end DOZZ.Proofs
