module

public import RequestProject.LocalDirichletFlattenedEquation
public import RequestProject.RiemannMappingEnergy
public import RequestProject.LpBoundedMultiplier
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolyaNeumann

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff

theorem dirichlet_normal_dirD_add {a b : ℂ → ℂ} {z : ℂ} (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (v : ℂ) :
    dirD (fun w => a w + b w) v z = dirD a v z + dirD b v z := by
  change fderiv ℝ (fun w => a w + b w) z v = _; rw [fderiv_fun_add ha hb]; rfl

theorem dirichlet_normal_dirD_sub {a b : ℂ → ℂ} {z : ℂ} (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (v : ℂ) :
    dirD (fun w => a w - b w) v z = dirD a v z - dirD b v z := by
  change fderiv ℝ (fun w => a w - b w) z v = _; rw [fderiv_fun_sub ha hb]; rfl

theorem dirichlet_normal_dirD_mul {a b : ℂ → ℂ} {z : ℂ} (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (v : ℂ) :
    dirD (fun w => a w * b w) v z = dirD a v z * b z + a z * dirD b v z := by
  change fderiv ℝ (fun w => a w * b w) z v = _; rw [fderiv_fun_mul ha hb]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change a z * dirD b v z + b z * dirD a v z = _; ring

def dirichletGraphCurvature (f : ℝ → ℝ) (z : ℂ) : ℂ := ((deriv (deriv f) z.re : ℝ) : ℂ)

theorem dirichlet_normal_dirD_comm {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    {z : ℂ} (hz : z ∈ U) (v w : ℂ) : dirD (dirD u v) w z = dirD (dirD u w) v z :=
  dirichlet_dirD_comm hU hu hz v w

def dirichletNormalCoefficientInverse (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.ofReal ((1 + (deriv f z.re) ^ 2 : ℝ)⁻¹)

theorem dirichlet_normal_derivative_recovery {U : Set ℂ} (hU : IsOpen U) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {u G : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (hstrong : ∀ z ∈ U, dirichletFlattenedDivergence f u z = -G z)
    {z : ℂ} (hz : z ∈ U) :
    dirD (dirD u Complex.I) Complex.I z = dirichletNormalCoefficientInverse f z *
      (-G z + dirichletGraphCurvature f z * dirD u Complex.I z +
        2 * dirichletGraphSlope f z * dirD (dirD u 1) Complex.I z - dirD (dirD u 1) 1 z) := by
  let d := dirichletGraphSlope f; let x := dirD u 1; let y := dirD u Complex.I
  have hd := (dirichletGraphSlope_contDiff hf).differentiable (by simp) z
  have hx := ((dirichlet_contDiffOn_dirD hU hu 1).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  have hy := ((dirichlet_contDiffOn_dirD hU hu Complex.I).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  have hdx : dirD d 1 z = dirichletGraphCurvature f z := by
    have hs := Complex.ofRealCLM.hasFDerivAt.comp z
      ((((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)) z.re).hasDerivAt.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt)
    change fderiv ℝ (Complex.ofRealCLM ∘ (deriv f ∘ Complex.re)) z 1 = _; rw [hs.fderiv]; simp [dirichletGraphCurvature]
  have hdy : dirD d Complex.I z = 0 := dirD_dirichletGraphSlope_I hf z
  have haI : dirD (fun w => (1 : ℂ) + d w ^ 2) Complex.I z = 0 := by
    rw [show (fun w => (1 : ℂ) + d w ^ 2) = fun w => 1 + d w * d w from funext fun _ => by ring,
      dirichlet_normal_dirD_add (a := fun _ => (1 : ℂ)) (b := fun w => d w * d w) (differentiableAt_const 1) (hd.mul hd),
      dirichlet_normal_dirD_mul (a := d) (b := d) hd hd, hdy]; simp [dirD]
  have hf0 : dirD (dirichletFlattenedFlux f u 0) 1 z = dirD x 1 z - (dirichletGraphCurvature f z * y z + d z * dirD y 1 z) := by
    change dirD (fun w => x w - d w * y w) 1 z = _
    rw [dirichlet_normal_dirD_sub (a := x) (b := fun w => d w * y w) hx (hd.mul hy),
      dirichlet_normal_dirD_mul (a := d) (b := y) hd hy, hdx]
  have hf1 : dirD (dirichletFlattenedFlux f u 1) Complex.I z = -d z * dirD x Complex.I z + (1 + d z ^ 2) * dirD y Complex.I z := by
    rw [show dirichletFlattenedFlux f u 1 = fun w => (1 + d w ^ 2) * y w - d w * x w from funext fun _ => by change -d _ * x _ + _ = _; ring,
      dirichlet_normal_dirD_sub (a := fun w => (1 + d w ^ 2) * y w) (b := fun w => d w * x w)
        (((differentiableAt_const (1 : ℂ)).add (hd.pow 2)).mul hy) (hd.mul hx),
      dirichlet_normal_dirD_mul (a := fun w => 1 + d w ^ 2) (b := y) ((differentiableAt_const 1).add (hd.pow 2)) hy,
      dirichlet_normal_dirD_mul (a := d) (b := x) hd hx, haI, hdy]; ring
  have he : -G z = dirD (dirD u 1) 1 z - dirichletGraphCurvature f z * dirD u Complex.I z -
      2 * d z * dirD (dirD u 1) Complex.I z + (1 + d z ^ 2) * dirD (dirD u Complex.I) Complex.I z := by
    rw [← hstrong z hz, dirichletFlattenedDivergence, hf0, hf1]
    change dirD (dirD u 1) 1 z - (dirichletGraphCurvature f z * dirD u Complex.I z + d z * dirD (dirD u Complex.I) 1 z) +
      (-d z * dirD (dirD u 1) Complex.I z + (1 + d z ^ 2) * dirD (dirD u Complex.I) Complex.I z) = _
    rw [dirichlet_dirD_comm hU hu hz Complex.I 1]; ring
  have hmul : dirichletNormalCoefficientInverse f z * (1 + d z ^ 2) = 1 := by
    rw [show (1 + d z ^ 2 : ℂ) = ((1 + (deriv f z.re) ^ 2 : ℝ) : ℂ) by simp [d, dirichletGraphSlope],
      dirichletNormalCoefficientInverse, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  rw [show -G z + dirichletGraphCurvature f z * dirD u Complex.I z + 2 * d z * dirD (dirD u 1) Complex.I z - dirD (dirD u 1) 1 z =
      (1 + d z ^ 2) * dirD (dirD u Complex.I) Complex.I z by linear_combination he, ← mul_assoc, hmul, one_mul]

end PolyaNeumann
end
