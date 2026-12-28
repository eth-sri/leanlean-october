module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsWeights
public import OAI.NumberTheory.DirichletL.Detector.HighRowsRecurrence
public import OAI.NumberTheory.DirichletL.Detector.LocalSeries

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

open CompletedGauss ConcretePrimeRowBridge ProbePrimePower

local notation "O" => ActualEisensteinCubic.O

variable (p : O) (hp : Prime p) [(Ideal.span {p} : Ideal O).IsMaximal] (hg : goodLambda ∉ Ideal.span {p})

variable (eta a X W V rho : ℂ) (j e l k m : ℕ)

def rowMarkedTerm  :=
  if e+3*l=0 then 0 else
    rowWeightedScalar (Ideal.absNorm (Ideal.span {p})) eta a
      (primeGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg) 1)
      (star (localGamma p hp.ne_zero hg 3)) (actualSextic (Ideal.span {p}) hg (-1)) X W V rho
      (positiveScalar p hp.ne_zero (actualSextic (Ideal.span {p}) hg) (e+3*l-1) k (j+6*m)) e l k m

theorem rowMarkedTerm_higher_outer :
    rowMarkedTerm p hp hg eta a X W V rho j e l (k+2) m=0 := by
  unfold rowMarkedTerm
  split_ifs
  · rfl
  · rw [positiveScalar_kge_two p hp,rowWeightedScalar_zero]
