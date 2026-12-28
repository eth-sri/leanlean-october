module

public import OAI.NumberTheory.DirichletL.RowCompletion.CubicReopening
public import OAI.NumberTheory.DirichletL.RowCompletion.CompletedEnergy

public section

namespace OAI

open ActualEisensteinCubic Ideal NumberField

namespace QuadraticAllOddCRT

open QuadraticGaussRay hiding O

open ActualEisensteinCoordinates hiding O

open FiniteGaussPhase hiding O

theorem quadratic_ray_cross (a b : ActualEisensteinCubic.O) (ha : a≠0) (hb : b≠0)
    [(Ideal.span {a}).IsMaximal] [(Ideal.span {b}).IsMaximal]
    (hab : IsCoprime (Ideal.span {a}) (Ideal.span {b}))
    (hca : ringChar (ActualEisensteinCubic.O⧸Ideal.span {a})≠2)
    (hcb : ringChar (ActualEisensteinCubic.O⧸Ideal.span {b})≠2) :
    quadraticRayValue (residue (a*b))=
      character (Ideal.span {a}) (Ideal.Quotient.mk (Ideal.span {a}) b)*
      character (Ideal.span {b}) (Ideal.Quotient.mk (Ideal.span {b}) a)*
      quadraticRayValue (residue a)*quadraticRayValue (residue b) := by
  let p : Bool→ActualEisensteinCubic.O:=fun i=>if i then a else b
  let (i : Bool) : (Ideal.span {p i}).IsMaximal := by
    grind
  have h:=quadraticGamma_product p (by grind) (by
      intro i j hij
      cases i <;> cases j <;> simp_all [p,Function.onFun,isCoprime_comm]) (by
      intro i
      cases i
      · exact hcb
      · exact hca)
  simp only [quadraticGammaO_eq_rayValue] at h
  simp only [Fintype.prod_bool,show cofactor p true=b by
      apply mul_left_cancel₀ ha
      simpa [p] using prime_mul_cofactor p true,show cofactor p false=a by
          apply mul_left_cancel₀ hb
          simpa [p,mul_comm] using prime_mul_cofactor p false] at h
  simpa [p,mul_comm,mul_left_comm,mul_assoc] using h

theorem quadraticRayValue_ne_zero_of_odd (r)
    (hr : EisensteinEPrimaryPhase.odd r) : quadraticRayValue r≠0 := by
  rcases r with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [EisensteinEPrimaryPhase.odd,quadraticRayValue,breveGaussianFourTerms_formula,
      zpow_neg,Complex.I_sq,Complex.I_pow_three,Complex.inv_I,ZMod.val] at * <;>
      intro h <;> solve | (have hh:=congrArg Complex.re h; norm_num at hh) | (have hh:=congrArg Complex.im h; norm_num at hh)
