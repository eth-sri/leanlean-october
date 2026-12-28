module

public import DOZZ.FourPoint.BPZ.WardDeroot
public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable (γ r : ℝ) {w : ℂ} (x y : ℂ)

theorem norm_bpzLamDeriv_le_exp : ‖bpzLamDeriv r w‖ ≤ Real.exp r := by
  have hpt (θ : ℝ) : ‖bpzTruncLogDeriv r (w + Real.exp (-r) * Complex.exp (θ * Complex.I))‖ ≤
_ := (norm_bpzTruncLogDeriv_le ..).1
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * Real.pi) fun θ (_ : θ ∈ Set.uIoc 0 _) => hpt θ
  rw [sub_zero, abs_of_pos (by positivity)] at hint
  unfold bpzLamDeriv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc _
      ≤ (2 * Real.pi)⁻¹ * (Real.exp r * (2 * Real.pi)) := by gcongr
    _ = _ := by field_simp

theorem bpzLam_le : bpzLam r w ≤ r := by
  rw [bpzLam_eq_interval]
  have hle : ∫ θ in _.._,
      bpzTruncLog r (w + Real.exp (-r) * Complex.exp (θ * Complex.I)) ≤
        _ :=
    intervalIntegral.integral_mono_on (show 0 < 2 * Real.pi by positivity).le (((continuous_bpzTruncLog r).comp (by fun_prop)).intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ => bpzTruncLog_le ..
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp)

theorem bpz_abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · grind [max_comm]
  rw [max_eq_right hab, abs_of_nonpos (by linarith [Real.exp_le_exp.mpr hab]),
    abs_of_nonpos (by linarith)]
  have h := Real.add_one_le_exp (a - b)
  rw [show Real.exp a = Real.exp b * Real.exp (a - b) by simp [← Real.exp_add]]
  have hb := Real.exp_pos b
  nlinarith

theorem bpzTruncLog_eq_of_le (hw : Real.exp (-r) ≤ ‖w‖) :
    bpzTruncLog r w = -Real.log ‖w‖ := by
  simp [bpzTruncLog, max_eq_right hw]

/-- Upper bound of the limit-region kernel on a separated bounded region. -/
theorem bpzLimRootKernel_le {δ R : ℝ} (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ) (hx : ‖x‖ ≤ R) (hxy : δ ≤ ‖x - y‖) :
    bpzLimRootKernel γ r x y ≤ (1 + (1 + R) / δ) ^  γ ^ 2  := by
  have hpos  := lt_of_lt_of_le hδ hxy
  rw [show bpzLimRootKernel γ r x y = (normPlus y / ‖x - y‖) ^  γ ^ 2  by
      have hxy :=  le_trans hδr hxy 
      have hpos  := lt_of_lt_of_le (Real.exp_pos _) hxy
      unfold bpzLimRootKernel
      rw [bpzTruncLog_eq_of_le r hxy, Real.rpow_def_of_pos (div_pos (bpz_normPlus_pos y) hpos),
        Real.log_div (bpz_normPlus_pos y).ne' hpos.ne']
      ring_nf]
  have hR  := le_trans (norm_nonneg x) hx
  have hny : normPlus y ≤ 1 + R + ‖x - y‖ := by
    unfold normPlus
    have := norm_le_norm_add_norm_sub' y x
    grind [norm_sub_rev]
  exact Real.rpow_le_rpow (div_nonneg (bpz_normPlus_pos y).le hpos.le) (by
      rw [div_le_iff₀ hpos]
      have h1 :  1 + R  ≤ (1 + R) / δ * ‖x - y‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        gcongr
      nlinarith) (sq_nonneg γ)

theorem bpzCutRootKernel_pos : 0 < bpzCutRootKernel γ r x y :=
  Real.exp_pos _

theorem bpzLimRootKernel_pos : 0 < bpzLimRootKernel γ r x y :=
  Real.exp_pos _

end DOZZ.Proofs
