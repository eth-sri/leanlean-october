module

public import OAI.NumberTheory.DirichletL.RowCompletion.CubicReopening
public import OAI.NumberTheory.DirichletL.RowCompletion.CompletedEnergy

@[expose] public noncomputable section

namespace OAI.QuadraticAllOddCRT
open scoped Topology Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff
open QuadraticGaussRay hiding O
open ActualEisensteinCoordinates hiding O
open FiniteGaussPhase hiding O

theorem quadratic_ray_cross (a b : ActualEisensteinCubic.O) (ha : a≠0) (hb : b≠0)
    [⟮a⟯.IsMaximal] [⟮b⟯.IsMaximal]
    (hab : IsCoprime ⟮a⟯ ⟮b⟯)
    (hca : ringChar (ActualEisensteinCubic.O⧸⟮a⟯)≠2)
    (hcb : ringChar (ActualEisensteinCubic.O⧸⟮b⟯)≠2) :
    quadraticRayValue (residue <| a*b)=
      character ⟮a⟯ (Ideal.Quotient.mk ⟮a⟯ b)*
      character ⟮b⟯ (Ideal.Quotient.mk ⟮b⟯ a)*
      quadraticRayValue (residue a)*quadraticRayValue (residue b) := by
  let p : Bool→ActualEisensteinCubic.O:=fun i=>if i then a else b
  have hp : ∀i,p i≠0:=by
    intro i
    cases i
    · exact hb
    · exact ha
  let (i : Bool) : ⟮p i⟯.IsMaximal := by
    cases i <;> dsimp [p] <;> infer_instance
  have hcop : Pairwise (Function.onFun IsCoprime (⟮p ·⟯)) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [p,Function.onFun,isCoprime_comm]
  have h:=quadraticGamma_product p hp hcop (by
    intro i
    cases i
    · exact hcb
    · exact hca)
  simp only [quadraticGammaO_eq_rayValue] at h
  have ht : cofactor p true=b:=by
    apply mul_left_cancel₀ ha
    simpa [p] using prime_mul_cofactor p true
  simp only [Fintype.prod_bool,ht,show cofactor p false=a by
    apply mul_left_cancel₀ hb
    simpa [p,mul_comm] using prime_mul_cofactor p false] at h
  simpa [p,mul_comm,mul_left_comm,mul_assoc] using h

theorem quadraticRayValue_ne_zero_of_odd (r : EisensteinEPrimaryPhase.Coord)
    (hr : EisensteinEPrimaryPhase.odd r) : quadraticRayValue r≠0 := by
  rcases r with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [EisensteinEPrimaryPhase.odd,quadraticRayValue,breveGaussianFourTerms_formula,
      zpow_neg,Complex.I_sq,Complex.I_pow_three,Complex.inv_I,ZMod.val] at * <;>
      intro h <;> solve | (grind) | (have hh:=congrArg Complex.im h; norm_num at hh)

end OAI.QuadraticAllOddCRT
