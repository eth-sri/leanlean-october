module
public import HypoellipticAleksandrov.Parabolic.Interior.Forms

/-! # The smooth absolute value and a chain inequality -/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.Parabolic.Interior
open Set
open scoped MatrixOrder Matrix.Norms.Elementwise

def radius (ε x : ℝ) := Real.sqrt (x^2 + ε^2)
def reg (ε x : ℝ) := radius ε x - ε
def slope (ε x : ℝ) := x / radius ε x

variable {ε : ℝ} (he : 0 < ε)
include he

private theorem radius_pos (x) : 0 < radius ε x := by unfold radius; positivity

theorem smooth_reg : ContDiff ℝ (⊤ : ℕ∞) (reg ε) := by
  unfold reg radius
  exact ((contDiff_id.pow 2).add contDiff_const).sqrt (fun x => by dsimp; positivity) |>.sub contDiff_const

theorem reg_zero : reg ε 0 = 0 := by simp [reg, radius, Real.sqrt_sq he.le]

theorem reg_bound (x) : 0 ≤ reg ε x ∧ |x| - ε ≤ reg ε x ∧ reg ε x ≤ |x| := by
  have hs : radius ε x ^ 2 = x^2 + ε^2 := Real.sq_sqrt (by positivity)
  have h := radius_pos he x
  unfold reg
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_abs x, abs_nonneg x, mul_nonneg (abs_nonneg x) he.le]

theorem slope_le (x) : |slope ε x| ≤ 1 := by
  rw [slope, abs_div, abs_of_pos (radius_pos he x), div_le_iff₀ (radius_pos he x)]
  simpa [reg] using (reg_bound he x).2.1

theorem reg_remainder (x) : |reg ε x - slope ε x * x| ≤ ε := by
  have hx := radius_pos he x
  have h : radius ε x ^ 2 = x^2 + ε^2 := Real.sq_sqrt (by positivity)
  have hε : ε ≤ radius ε x := sub_nonneg.mp (reg_bound he x).1
  rw [abs_le, reg, slope]
  constructor <;> field_simp <;> nlinarith [mul_le_mul_of_nonneg_left hε he.le]

private theorem deriv_radius (x) : HasDerivAt (radius ε) (slope ε x) x := by
  have h := (((hasDerivAt_id' x).pow 2).add_const (ε^2)).sqrt (by dsimp; positivity)
  unfold radius slope
  convert h using 1
  simp [radius]
  field_simp

private theorem deriv_slope (x) : HasDerivAt (slope ε) (ε^2 / radius ε x ^ 3) x := by
  have hx := radius_pos he x
  convert (hasDerivAt_id' x).div (deriv_radius he x) hx.ne' using 1
  · rfl
  unfold slope
  field_simp
  nlinarith [show radius ε x ^ 2 = x^2 + ε^2 from Real.sq_sqrt (by positivity)]

/-- The diffusion part contributes a nonnegative quadratic form. -/
theorem form_reg {d : ℕ} {a : PDE.Mat d} (ha : a.PosSemidef) s v c
    {f : TimeVelocity d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : TimeVelocity d) :
    slope ε (f z) * form s a v c f z + (reg ε (f z) - slope ε (f z) * f z) * c ≤
      form s a v c (reg ε ∘ f) z := by
  have hd := hf.differentiable (by simp)
  have h₁ x : fderiv ℝ (reg ε ∘ f) x = slope ε (f x) • fderiv ℝ f x :=
    (((deriv_radius he _).sub_const ε).comp_hasFDerivAt x (hd x).hasFDerivAt).fderiv
  have h₂ : fderiv ℝ (slope ε ∘ f) z = (ε^2 / radius ε (f z)^3) • fderiv ℝ f z :=
    ((deriv_slope he _).comp_hasFDerivAt z (hd z).hasFDerivAt).fderiv
  have hs : ContDiff ℝ (⊤ : ℕ∞) (slope ε ∘ f) :=
    (contDiff_id.div (((contDiff_id.pow 2).add contDiff_const).sqrt
      (fun x => by dsimp; positivity)) (fun x => (radius_pos he x).ne')).comp hf
  have hD i : D i (reg ε ∘ f) = fun x => (slope ε ∘ f) x * D i f x := by
    funext x; unfold D; rw [h₁]; rfl
  have hDD j : D j (slope ε ∘ f) z = (ε^2 / radius ε (f z)^3) * D j f z := by
    unfold D; rw [h₂]; rfl
  have hpos := mul_nonneg
    (show 0 ≤ ε^2 / radius ε (f z)^3 by have := radius_pos he (f z); positivity)
    (ha.dotProduct_mulVec_nonneg (fun i => D i f z))
  simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum] at hpos
  apply sub_nonneg.mp
  convert hpos using 1
  simp only [form, timeDerivative, h₁, smul_apply, smul_eq_mul, hD, D_mul hs (smoothD hf _), hDD]
  simp only [
    Function.comp_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc,
    mul_left_comm, mul_comm]
  ring

end HypoellipticAleksandrov.Parabolic.Interior
