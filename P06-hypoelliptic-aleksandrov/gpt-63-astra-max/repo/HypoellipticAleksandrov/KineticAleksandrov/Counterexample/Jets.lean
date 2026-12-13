module

public import HypoellipticAleksandrov.KineticAleksandrov.Counterexample.Gauge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # The stationary operator and its covariance -/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Counterexample

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : E →L[ℝ] F}
  {x : E} {H : F → ℝ} (hf : ∀ z, HasFDerivAt f L z)
include hf

theorem affine_first (h : DifferentiableAt ℝ H (f x)) (u : E) :
    fderiv ℝ (H ∘ f) x u = fderiv ℝ H (f x) (L u) := by
  rw [(h.hasFDerivAt.comp x (hf x)).fderiv]; rfl

theorem affine_second (h : ContDiffAt ℝ (⊤ : ℕ∞) H (f x)) (u w : E) :
    fderiv ℝ (fun y => fderiv ℝ (H ∘ f) y w) x u =
      fderiv ℝ (fderiv ℝ H) (f x) (L u) (L w) := by
  have he : (fun y => fderiv ℝ (H ∘ f) y w) =ᶠ[𝓝 x]
      ((fun z => fderiv ℝ H z (L w)) ∘ f) := by
    filter_upwards [(hf x).continuousAt.eventually ((h.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually
      (by simp))] with y hy
    exact affine_first hf (hy.differentiableAt (by simp)) w
  have hd := (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  rw [he.fderiv_eq, affine_first hf (hd.clm_apply (differentiableAt_const _)),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp

end

variable {d : ℕ} (H : XV d → ℝ) (q : XV d) (A : PDE.Mat d)

/-- Kinetic transport minus diffusion at one point. -/
def stat : ℝ := fderiv ℝ H q (q.2, 0) - matrixContraction A (dvv H q)

theorem dvv_eq (h : ContDiffAt ℝ (⊤ : ℕ∞) H q) i k :
    dvv H q i k = fderiv ℝ (fderiv ℝ H) q (0, Pi.single i 1) (0, Pi.single k 1) := by
  unfold dvv dv
  rw [fderiv_clm_apply ((h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp))
    (differentiableAt_const _)]
  simp

theorem stat_smul (c : ℝ) : stat (c • H) q A = c * stat H q A := by
  have he : dvv (c • H) q = c • dvv H q := by
    ext i k
    unfold dvv dv
    simp only [fderiv_const_smul_field, Pi.smul_apply, smul_apply]
    exact congrArg (fun g : XV d → XV d →L[ℝ] ℝ => g q (0, Pi.single i 1))
      (fderiv_const_smul_field (f := fun z => fderiv ℝ H z (0, Pi.single k 1)) c)
  rw [stat, he, matrixContraction_smul_right, stat, fderiv_const_smul_field]
  simp [mul_sub]

theorem stat_dilate r (h : ContDiffAt ℝ (⊤ : ℕ∞) H (dilate r q)) :
    stat (H ∘ dilate r) q A = r ^ 2 * stat H (dilate r q) A := by
  have he : dvv (H ∘ dilate r) q = r ^ 2 • dvv H (dilate r q) := by
    ext i k
    rw [Matrix.smul_apply, dvv_eq _ _ h]
    unfold dvv dv
    rw [affine_second (hasFDerivAt_dilate r) h]
    have e (i : Fin d) : dilationLinearMap d r (0, Pi.single i 1) =
        r • ((0, Pi.single i 1) : XV d) := by simp [dilationLinearMap_apply, dilate]

    rw [e, e, map_smul, map_smul, smul_apply]
    simp [sq, mul_assoc]
  have e : dilationLinearMap d r (q.2, 0) = r ^ 2 • ((dilate r q).2, (0 : PDE.Vec d)) := by
    simp [dilationLinearMap_apply, dilate, smul_smul, pow_succ]
  rw [stat, he, matrixContraction_smul_right, affine_first (hasFDerivAt_dilate r)
    (h.differentiableAt (by simp)), e, map_smul, stat, mul_sub, smul_eq_mul]

theorem stat_congr {G : XV d → ℝ} (h : H =ᶠ[𝓝 q] G) : stat H q A = stat G q A := by
  have he : dvv H q = dvv G q := by
    ext i k
    exact congrArg (fun L : XV d →L[ℝ] ℝ => L (0, Pi.single i 1))
      (show (fun z => dv H z k) =ᶠ[𝓝 q] (fun z => dv G z k) from by
        filter_upwards [show fderiv ℝ H =ᶠ[𝓝 q] fderiv ℝ G from h.fderiv] with z hz
        simp [dv, hz]).fderiv_eq
  rw [stat, he, h.fderiv_eq, stat]

end HypoellipticAleksandrov.KineticAleksandrov.Counterexample
