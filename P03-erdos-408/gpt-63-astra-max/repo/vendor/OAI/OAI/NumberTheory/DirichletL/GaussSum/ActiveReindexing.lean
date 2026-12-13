module

public import OAI.NumberTheory.DirichletL.RowCompletion.RowAmplitudes

@[expose] public noncomputable section

namespace OAI.CubicEisenstein
open scoped Topology Classical
open ActualEisensteinCubic
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff
open CompletedGauss LocalReflectionBrackets

noncomputable local instance inactiveField (P:EisIdeal) [P.IsMaximal] : Field <| Eis⧸P :=
  Ideal.Quotient.field P

noncomputable local instance inactiveFintype (P:EisIdeal) [P.IsMaximal] : Fintype <| Eis⧸P :=
  Fintype.ofFinite _

lemma finiteAdditiveFourierCoeff_zero {R:Type*} [Field R] [Fintype R]
    (ψ:AddChar R ℂ) (χ:MulChar R ℂ) (j:ℕ) :
    finiteAdditiveFourierCoeff ψ ((χ^j) ·) 0=zeroFourierCoefficient χ j := by
  simp only [finiteAdditiveFourierCoeff,zeroFourierCoefficient,neg_zero,zero_mul,
    AddChar.map_zero_eq_one,mul_one,div_eq_mul_inv]
  ring

lemma prime_zeroFourier_norm_formula (p:Eis) [⟮p⟯.IsMaximal]
    (hp:p≠0) (hg:lambda∉⟮p⟯) (hodd:ringChar (Eis⧸⟮p⟯)≠2)
    (j:ℕ) (hj:j<6) :
    finiteAdditiveFourierCoeff (quotientTrace p hp)
      ((actualSextic ⟮p⟯ hg^j) ·) 0=
      if j=0 then 1-(Ideal.absNorm ⟮p⟯:ℂ)⁻¹ else 0 := by
  rw [finiteAdditiveFourierCoeff_zero]
  have he:=canonical_zeroFourierCoefficient ⟮p⟯ hg hodd j hj
  convert he using 1
  exact congrArg (fun n:ℕ=>(if j=0 then 1-(n:ℂ)⁻¹ else 0)) <| by rw [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]

end OAI.CubicEisenstein
