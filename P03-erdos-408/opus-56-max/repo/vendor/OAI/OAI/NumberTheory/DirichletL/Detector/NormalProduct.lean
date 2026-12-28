module

public import OAI.NumberTheory.DirichletL.Detector.CorrectionBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Exp

public section

namespace OAI.SevenEighths.ProbeEuler

section
variable (a : ℂ) (ha : ‖a-1‖ ≤ 1/2)
include ha

lemma factor_ne_zero_of_defect : a ≠ 0 := by
  intro h
  rw [h] at ha
  norm_num at ha

lemma norm_log_le_defect :
    ‖Complex.log a‖ ≤ 3/2 *‖a-1‖ := by
  simpa  using Complex.norm_log_one_add_half_le_self ha

end

lemma log_summable_of_defect {ι } (F : ι → ℂ) (b)
    (hb : Summable b) (hF : ∀ i, ‖F i-1‖ ≤ b i) (hhalf : ∀ i, b i ≤ 1/2) :
    Summable (fun i => ‖Complex.log (F i)‖) := by
  apply (hb.mul_left (3/2)).of_nonneg_of_le (fun _ => norm_nonneg _)
  grind [norm_log_le_defect]

lemma product_eq_exp_log {ι } (F : ι → ℂ) (b)
    (hb : Summable b) (hF : ∀ i, ‖F i-1‖ ≤ b i) (hhalf : ∀ i, b i ≤ 1/2) :
    ∏' i, F i = Complex.exp (∑' i, Complex.log (F i)) := by
  apply HasProd.tprod_eq
  apply ((log_summable_of_defect F b hb hF hhalf).of_norm.hasSum.cexp).congr
  intro s
  apply Finset.prod_congr rfl
  intro i hi
  exact Complex.exp_log (factor_ne_zero_of_defect _ ((hF i).trans (hhalf i)))

theorem product_defect_le {ι } (F : ι → ℂ) (b)
    (hb : Summable b) (hF : ∀ i, ‖F i-1‖ ≤ b i) (hhalf : ∀ i, b i ≤ 1/2)
    (hsmall : ∑' i, b i ≤ 1/6) : ‖ ∏' i, F i -1‖ ≤ 1/2 := by
  have hlog := by
      have hs := log_summable_of_defect F b hb hF hhalf
      calc
        _ ≤ _ := norm_tsum_le_tsum_norm hs
        _ ≤ _ := Summable.tsum_le_tsum
          (fun i => (norm_log_le_defect _ ((hF i).trans (hhalf i))).trans
            (mul_le_mul_of_nonneg_left (hF i) (by norm_num))) hs (hb.mul_left _)
        _ = _ := tsum_mul_left
  rw [product_eq_exp_log F b hb hF hhalf]
  exact (Complex.norm_exp_sub_one_le (by linarith)).trans (by linarith)

theorem normalProduct_analytic {ι } (F : ι → ℂ → ℂ) (b)
    (U) (hU : IsOpen U) (hb : Summable b)
    (hF : ∀ i, AnalyticOnNhd ℂ (F i) U)
    (hbound : ∀ i s, s ∈ U → ‖F i s-1‖ ≤ b i)
    (hhalf : ∀ i, b i ≤ 1/2) :
    AnalyticOnNhd ℂ (fun s => ∏' i, F i s) U := by
  have hd := Complex.differentiableOn_tsum_of_summable_norm (hb.mul_left (3/2)) (by
      intro i
      apply (hF i).differentiableOn.clog
      intro s hs
      simpa  using Complex.mem_slitPlane_of_norm_lt_one (show ‖F i s-1‖ < 1 by grind)) hU
    (fun i s hs => (norm_log_le_defect _ ((hbound i s hs).trans (hhalf i))).trans
      (mul_le_mul_of_nonneg_left (hbound i s hs) (by norm_num)))
  apply DifferentiableOn.analyticOnNhd _ hU
  apply hd.cexp.congr
  grind [product_eq_exp_log]
