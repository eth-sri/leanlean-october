module

public import OAI.NumberTheory.DirichletL.Detector.EulerRegion

public section

namespace OAI.SevenEighths.ProbeEuler

variable (Q : ℝ) (hQ : 0 < Q)
include hQ

lemma coordR_differentiable (A z) :
    Differentiable ℂ (fun x => coordR Q A x z) := by
  unfold coordR
  exact (((differentiable_const 4).sub (differentiable_id.const_mul 6)).sub_const (6*z)).const_cpow
    (Or.inl (by exact_mod_cast hQ.ne')) |>.const_mul A

lemma coordD_differentiable (eta v) :
    Differentiable ℂ (fun x => coordD Q eta v x) := by
  unfold coordD
  exact (differentiable_id.neg.const_cpow (Or.inl (by exact_mod_cast hQ.ne'))).const_mul (eta*star v)

lemma coordK_differentiable (eta w) :
    Differentiable ℂ (fun x => coordK Q eta x w) := by
  unfold coordK
  exact ((differentiable_id.neg.sub_const w).const_cpow (Or.inl (by exact_mod_cast hQ.ne'))).const_mul (eta*(Q-1))

lemma unramifiedClosed_differentiableAt (A eta v x w z)
    (hR : 1-coordR Q A x z ≠ 0) (_hV : 1-coordV Q z ≠ 0)
    (hD : 1-coordD Q eta v x ≠ 0) :
    DifferentiableAt ℂ (fun s => unramifiedClosed Q A eta v s w z) x := by
  have hr := coordR_differentiable Q hQ A z
  have hd := coordD_differentiable Q hQ eta v
  have hk := coordK_differentiable Q hQ eta w
  have hp : DifferentiableAt ℂ (fun s =>
      markedFactor (coordR Q A s z) (coordV Q z) Q⁻¹
        (coordK Q eta s w) (-coordD Q eta v s + coordW Q v w*coordR Q A s z) 1) x := by
    unfold markedFactor
    fun_prop
  unfold unramifiedClosed ProbeLocal.continuedCorrection
  dsimp only
  fun_prop
