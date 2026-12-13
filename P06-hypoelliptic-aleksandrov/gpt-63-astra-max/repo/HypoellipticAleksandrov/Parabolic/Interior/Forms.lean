module
public import HypoellipticAleksandrov.Parabolic.Interior.Classical
public import HypoellipticAleksandrov.Parabolic.KrylovEstimate.Assembly

/-! # A common second-order form for the parabolic operator and its adjoint -/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.Parabolic.Interior
open Set KrylovEstimate
open scoped MatrixOrder Matrix.Norms.Elementwise

variable {d : ℕ} {f g : TimeVelocity d → ℝ} {A : CoefficientField d}
  {b : ℝ → PDE.Vec d → PDE.Vec d}

def form (s : ℝ) (a : PDE.Mat d) (v : PDE.Vec d) (c : ℝ) (f : TimeVelocity d → ℝ)
    (z : TimeVelocity d) :=
  s * timeDerivative f z + (∑ i, ∑ j, D j (D i f) z * a i j) + (∑ i, D i f z * v i) + f z * c

private theorem D_add (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) i z :
    D i (fun x => f x + g x) z = D i f z + D i g z := by
  simp only [D, fderiv_fun_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z), add_apply]

section
variable (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (s) (a : PDE.Mat d) (v c) (z : TimeVelocity d)

include hf hg in
theorem form_sub : form s a v c (fun x => f x - g x) z = form s a v c f z - form s a v c g z := by
  have he i : D i (fun x => f x - g x) = fun x => D i f x - D i g x := funext (D_sub hf hg i)
  simp only [form, he, D_sub (smoothD hf _) (smoothD hg _), timeDerivative,
    fderiv_fun_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z),
    sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

include hf in
theorem form_const_mul (r) :
    form s a v c (fun x => r * f x) z = r * form s a v c f z := by
  have he (i) : D i (fun x => r * f x) = fun x => r * D i f x := by
    ext x
    simp [D, fderiv_const_mul (hf.differentiable (by simp) x)]
  have hh i j : D j (fun x => r * D i f x) z = r * D j (D i f) z := by
    change fderiv ℝ (fun x => r * D i f x) z (0, PDE.basisVec j) = _
    rw [fderiv_const_mul ((smoothD hf i).differentiable (by simp) z)]; rfl
  simp only [form, he, hh, timeDerivative,
    fderiv_const_mul (hf.differentiable (by simp) z),
    smul_apply,
    smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]
  ring

include hf hg in
theorem form_add : form s a v c (fun x => f x + g x) z = form s a v c f z + form s a v c g z := by
  have he i : D i (fun x => f x + g x) = fun x => D i f x + D i g x := funext (D_add hf hg i)
  simp only [form, he, D_add (smoothD hf _) (smoothD hg _), timeDerivative,
    fderiv_fun_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z),
    add_apply, add_mul, Finset.sum_add_distrib]
  ring

include hf in
theorem primal_form (A : CoefficientField d) b :
    scalarParabolicOperator A b f z = form 1 (A z.1 z.2) (b z.1 z.2) 0 f z := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have he (i j) : D j (D i f) z = scalarSpatialHessian f z i j := by
    rw [(scalarSpatialHessian_isSymm_of_c12 (isScalarC12On_of_contDiff_two hf2 univ)
        (mem_univ z)).apply, scalarSpatialHessian_eq_velocityHessian _ hf2]
    unfold D
    rw [fderiv_clm_apply (((hf.fderiv_right (m := 1) (by simp)).differentiable
        (by norm_num)) z) (differentiableAt_const (c := (0, PDE.basisVec i)))]
    simp [velocityHessian, PDE.basisVec]
  simp only [form, he]
  simp only [scalarParabolicOperator, scalarTimeDerivative_eq_timeDerivative _ hf2,
    scalarSpatialGradient_eq_velocityGradient _ hf2, one_mul, mul_zero, add_zero,
    matrixContraction, PDE.vecDot, D, velocityGradient, PDE.basisVec, mul_comm]

end

def adjDrift (A : CoefficientField d) (b : ℝ → PDE.Vec d → PDE.Vec d)
    (z : TimeVelocity d) (i : Fin d) :=
  (∑ j, (D j (fun p => A p.1 p.2 i j) z + D j (fun p => A p.1 p.2 j i) z)) - b z.1 z.2 i

def adjPotential (A : CoefficientField d) (b : ℝ → PDE.Vec d → PDE.Vec d)
    (z : TimeVelocity d) :=
  ∑ j, ((∑ i, D j (D i (fun p => A p.1 p.2 i j)) z) - D j (fun p => b p.1 p.2 j) z)

section
variable (hA : IsSmoothCoefficient A)
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
include hA hb

theorem continuous_adjPotential : Continuous (adjPotential A b) :=
  (ContDiff.sum fun j _ => (ContDiff.sum fun i _ => smoothD (smoothD (smoothEntry hA i j) i) j).sub
    (smoothD ((contDiff_apply ℝ ℝ j).comp hb) j)).continuous

theorem adj_form (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : TimeVelocity d) :
    adj A b f z = form (-1) (A z.1 z.2) (adjDrift A b z) (adjPotential A b z) f z := by
  let a := fun i j (p : TimeVelocity d) => A p.1 p.2 i j
  let v := fun j (p : TimeVelocity d) => b p.1 p.2 j
  have ha i j : ContDiff ℝ (⊤ : ℕ∞) (a i j) := smoothEntry hA i j
  have hv j : ContDiff ℝ (⊤ : ℕ∞) (v j) := (contDiff_apply ℝ ℝ j).comp hb
  have hd i j : D i (fun p => f p * a i j p) = fun x => D i f x * a i j x + f x * D i (a i j) x :=
    funext (D_mul hf (ha i j) i)
  have he j : D j (flux A b f j) z =
      (∑ i, ((D j (D i f) z * a i j z + D i f z * D j (a i j) z) +
        (D j f z * D i (a i j) z + f z * D j (D i (a i j)) z))) -
          (D j f z * v j z + f z * D j (v j) z) := by
    change D j (fun x => (∑ i, D i (fun p => f p * a i j p) x) - f x * v j x) z = _
    rw [D_sub (ContDiff.sum fun i _ => smoothD (hf.mul (ha i j)) i) (hf.mul (hv j)),
      D_sum (fun i => smoothD (hf.mul (ha i j)) i), D_mul hf (hv j)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hd, D_add ((smoothD hf i).mul (ha i j)) (hf.mul (smoothD (ha i j) i)),
      D_mul (smoothD hf i) (ha i j), D_mul hf (smoothD (ha i j) i)]
  simp only [adj, he, form, adjDrift, adjPotential, mul_sub, mul_add, Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i => D j (D i f) z * a i j z),
      Finset.sum_comm (f := fun j i => D i f z * D j (a i j) z)]
  dsimp [a, v]
  ring

end
end HypoellipticAleksandrov.Parabolic.Interior
