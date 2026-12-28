module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsPrime

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

open CompletedGauss ConcretePrimeRowBridge ProbePrimePower

local notation "O" => ActualEisensteinCubic.O

variable (p : O) (hp : Prime p) [(Ideal.span {p}:Ideal O).IsMaximal]
  (hg : goodLambda∉Ideal.span {p})

def rowZeroIndexTerm (χ : MulChar (O ⧸ Ideal.span {p}) ℂ) (W V) (j k m)  :=
  (if k=0 then 1 else (χ^k) (Ideal.Quotient.mk _ (p^(j+6*m))))*W^k*V^m

theorem sourceRowTerm_zero (eta a rho x w z) (j k m) :
    sourceRowTerm p hp hg eta a rho x w z j 0 0 k m=
      rowZeroIndexTerm p (actualSextic (Ideal.span {p}) hg)
        (rho* Ideal.absNorm (Ideal.span {p}) ^(-w))
        (coordV (Ideal.absNorm (Ideal.span {p})) z) j k m := by
  unfold sourceRowTerm
  rw [sourceWeightedScalar_actual p hp hg]
  simp only [rowZeroIndexTerm,sourceScalar,weightedScalar,localCubePhase,
    coordV,Complex.ofReal_natCast,mul_zero,add_zero,pow_zero,one_mul,mul_one,
    zero_mul,Nat.choose_zero_succ,ite_true,div_one,mul_pow]
  ring

include hp in
theorem rowZeroIndex_pos_ramified (χ) (W V)
    (j k m) (hj : j≠0) (hk : k≠0) : rowZeroIndexTerm p χ W V j k m=0 := by
  rw [rowZeroIndexTerm,ite_eq_right hk,zero_index_scalar p hp χ k (j+6*m) hk,
    ite_eq_right (by omega),zero_mul,zero_mul]
