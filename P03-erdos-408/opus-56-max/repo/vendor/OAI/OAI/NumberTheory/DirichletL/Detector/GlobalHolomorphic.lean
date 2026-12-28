module

public import OAI.NumberTheory.DirichletL.Detector.GlobalRegion
public import OAI.NumberTheory.DirichletL.Detector.EulerHolomorphic

public section

namespace OAI.SevenEighths.ProbeEuler

variable (Q : ℝ)

section
variable (hQ : 0<Q)
include hQ

lemma coordV_differentiable : Differentiable ℂ (coordV Q) := by
  unfold coordV
  exact (differentiable_id.const_mul (-6)).const_cpow (Or.inl (by exact_mod_cast hQ.ne'))

lemma coordW_differentiable (v) : Differentiable ℂ (coordW Q v) := by
  unfold coordW
  exact (differentiable_id.neg.const_cpow (Or.inl (by exact_mod_cast hQ.ne'))).const_mul v

lemma coordR_z_differentiable (A x) :
    Differentiable ℂ (fun z=>coordR Q A x z) := by
  unfold coordR
  exact (((differentiable_id.const_mul 6).const_sub (4-6*x)).const_cpow (Or.inl (by exact_mod_cast hQ.ne'))).const_mul A

lemma coordK_w_differentiable (eta x) :
    Differentiable ℂ (fun w=>coordK Q eta x w) := by
  unfold coordK
  exact ((differentiable_id.const_sub (-x)).const_cpow (Or.inl (by exact_mod_cast hQ.ne'))).const_mul (eta*(Q-1))

section
variable (A eta v x w z : ℂ)

lemma unramifiedClosed_differentiableAt_w
    (_hR : 1-coordR Q A x z≠0) (_hV : 1-coordV Q z≠0) (_hD : 1-coordD Q eta v x≠0) :
    DifferentiableAt ℂ (fun t=>unramifiedClosed Q A eta v x t z) w := by
  have hw := coordW_differentiable Q hQ v
  have hk := coordK_w_differentiable Q hQ eta x
  have hp : DifferentiableAt ℂ (fun t=>
      markedFactor (coordR Q A x z) (coordV Q z) Q⁻¹
        (coordK Q eta x t) (-coordD Q eta v x+coordW Q v t*coordR Q A x z) 1) w := by
    unfold markedFactor
    fun_prop
  unfold unramifiedClosed ProbeLocal.continuedCorrection
  dsimp only
  fun_prop

lemma unramifiedClosed_differentiableAt_z
    (hR : 1-coordR Q A x z≠0) (hV : 1-coordV Q z≠0) (_hD : 1-coordD Q eta v x≠0) :
    DifferentiableAt ℂ (fun t=>unramifiedClosed Q A eta v x w t) z := by
  have hv := coordV_differentiable Q hQ
  have hr := coordR_z_differentiable Q hQ A x
  have hp : DifferentiableAt ℂ (fun t=>
      markedFactor (coordR Q A x t) (coordV Q t) Q⁻¹
        (coordK Q eta x w) (-coordD Q eta v x+coordW Q v w*coordR Q A x t) 1) z := by
    unfold markedFactor
    fun_prop
  unfold unramifiedClosed ProbeLocal.continuedCorrection
  dsimp only
  fun_prop

end

end

variable (A eta v : ℂ)

lemma open_region_denominators (x z)
    (hQ : 4≤Q) (hA : ‖A‖≤1) (he : ‖eta‖≤1) (hv : ‖v‖≤1)
    (hx : 7/8≤x.re) (hz : 4/25≤z.re) :
    1-coordR Q A x z≠0 ∧ 1-coordV Q z≠0 ∧ 1-coordD Q eta v x≠0 := by
  have hQ0 : 0<Q := by linarith
  exact ⟨ProbeLocal.one_sub_ne_zero_of_norm_le_half _ (by
      apply (coordR_norm_le Q hQ0 A x z hA).trans
      apply rpow_le_half Q _ hQ
      linarith),
    ProbeLocal.one_sub_ne_zero_of_norm_le_half _ (by
        rw [coordV_norm Q hQ0]
        apply rpow_le_half Q _ hQ
        linarith),ProbeLocal.one_sub_ne_zero_of_norm_le_half _ (by
        apply (coordD_norm_le Q hQ0 eta v x he hv).trans
        apply rpow_le_half Q _ hQ
        linarith)⟩

theorem unramifiedClosed_analytic_x (w z)
    (hQ : 4≤Q) (hA : ‖A‖≤1) (he : ‖eta‖≤1) (hv : ‖v‖≤1) (hz : 4/25≤z.re) :
    AnalyticOnNhd ℂ (fun x=>unramifiedClosed Q A eta v x w z) {x : ℂ|7/8<x.re} := by
  apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt _)
  intro x hx
  have hd := open_region_denominators Q A eta v x z hQ hA he hv hx.le hz
  exact (unramifiedClosed_differentiableAt Q (by linarith) A eta v x w z hd.1 hd.2.1 hd.2.2).differentiableWithinAt

theorem unramifiedClosed_analytic_w (x z)
    (hQ : 4≤Q) (hA : ‖A‖≤1) (he : ‖eta‖≤1) (hv : ‖v‖≤1)
    (hx : 7/8≤x.re) (hz : 4/25≤z.re) :
    AnalyticOnNhd ℂ (fun w=>unramifiedClosed Q A eta v x w z) {w : ℂ|9/10<w.re} := by
  apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt _)
  intro w hw
  have hd := open_region_denominators Q A eta v x z hQ hA he hv hx hz
  exact (unramifiedClosed_differentiableAt_w Q (by linarith) A eta v x w z hd.1 hd.2.1 hd.2.2).differentiableWithinAt

theorem unramifiedClosed_analytic_z (x w)
    (hQ : 4≤Q) (hA : ‖A‖≤1) (he : ‖eta‖≤1) (hv : ‖v‖≤1) (hx : 7/8≤x.re) :
    AnalyticOnNhd ℂ (fun z=>unramifiedClosed Q A eta v x w z) {z : ℂ|4/25<z.re} := by
  apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt _)
  intro z hz
  have hd := open_region_denominators Q A eta v x z hQ hA he hv hx hz.le
  exact (unramifiedClosed_differentiableAt_z Q (by linarith) A eta v x w z hd.1 hd.2.1 hd.2.2).differentiableWithinAt
