module

public import OAI.NumberTheory.DirichletL.Foundation

@[expose] public section

namespace OAI.SevenEighths.HeckeDetectorProfiles

open scoped ContDiff

noncomputable section

def expNeg (x : ℝ)  := Complex.exp (- x)

lemma expNeg_smooth : ContDiff ℝ ∞ expNeg := Complex.ofRealCLM.contDiff.neg.cexp

section
variable (n : ℕ)

lemma iteratedDeriv_expNeg :
    iteratedDeriv n expNeg = fun x => (-1)^n*expNeg x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [deriv_const_mul_field, (show HasDerivAt expNeg (-expNeg x) x by
        convert! ((Complex.ofRealCLM.hasDerivAt (x := x)).neg).cexp using 1
        simp [expNeg]).deriv, pow_succ]
    ring

lemma expNeg_derivative_norm (x) :
    ‖iteratedFDeriv ℝ n expNeg x‖ = Real.exp (-x) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expNeg]
  simp [expNeg, norm_pow, Complex.norm_exp]

end

variable (Ω V T : ℝ → ℂ)

def logSourceFun (A B C y)  :=
  Ω y*(1-V (A*Real.exp y))*expNeg (B*Real.exp y)*T (C*Real.exp y)

def logSource (hΩc : HasCompactSupport Ω)
    (hΩ : ContDiff ℝ ∞ Ω) (hV : ContDiff ℝ ∞ V) (hT : ContDiff ℝ ∞ T)
    (A B C : ℝ) : SchwartzMap ℝ ℂ :=
  (((hΩc.mul_right).mul_right).mul_right).toSchwartzMap (show ContDiff ℝ ∞ (logSourceFun Ω V T A B C) by
      unfold logSourceFun
      have hE := expNeg_smooth
      fun_prop)
