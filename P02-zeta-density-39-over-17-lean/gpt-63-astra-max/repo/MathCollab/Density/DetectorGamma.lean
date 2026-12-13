module
public import MathCollab.Density.GammaStrip
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory
open scoped Topology

set_option autoImplicit false

noncomputable section
namespace MathCollab.Density

/-- Exponential decay on the whole horizontal contour strip up to the initial line 2. -/
theorem norm_Gamma_contour_strip {a t : ℝ} (ha : -(1/2 : ℝ) ≤ a) (ha' : a ≤ 2)
    (ht : 1 ≤ |t|) :
    ‖Complex.Gamma ((a : ℂ)+(t : ℂ)*Complex.I)‖ ≤
      12*(1+|t|)^2*Real.exp (-|t|) := by
  have hbase : 0 ≤ 12*(1+|t|)*Real.exp (-|t|) := by positivity
  have hup : 12*(1+|t|)*Real.exp (-|t|) ≤
      12*(1+|t|)^2*Real.exp (-|t|) := by
    nlinarith [mul_nonneg hbase (abs_nonneg t)]
  by_cases hlow : a ≤ 1/2
  · have h : ‖Complex.Gamma ((a : ℂ)+(t : ℂ)*Complex.I)‖ ≤
        12*(1+|t|)*Real.exp (-|t|) := by
      simpa [GammaBounds.stripPoint] using GammaBounds.norm_Gamma_compactStrip_le_exp ha hlow ht
    exact h.trans hup
  · by_cases hmid : a ≤ 3/2
    · exact (GammaBounds.norm_Gamma_positive_strip_le_exp (by linarith) hmid).trans hup
    · let z : ℂ := ((a-1 : ℝ) : ℂ)+(t : ℂ)*Complex.I
      have hz : z ≠ 0 := by
        intro he
        have hr := congrArg Complex.re he
        simp [z] at hr
        linarith
      have he : (a : ℂ)+(t : ℂ)*Complex.I = z+1 := by
        dsimp [z]
        push_cast
        ring
      have hn : ‖z‖ ≤ 1+|t| := by
        have h := Complex.norm_le_abs_re_add_abs_im z
        have hp : 0 < a-1 := by linarith
        simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero,
          sub_self, add_zero, Complex.add_im, Complex.mul_im, mul_one,
          zero_add, abs_of_pos hp] at h
        linarith
      have hg := GammaBounds.norm_Gamma_positive_strip_le_exp
        (s := a-1) (t := t) (by linarith) (by linarith)
      rw [he, Complex.Gamma_add_one z hz, norm_mul]
      calc
        _ ≤ (1+|t|)*(12*(1+|t|)*Real.exp (-|t|)) :=
          mul_le_mul hn hg (norm_nonneg _) (by positivity)
        _ = _ := by ring

end MathCollab.Density
