module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsWeights
public import OAI.NumberTheory.DirichletL.Detector.HighRowsRecurrence
public import OAI.NumberTheory.DirichletL.Detector.PrincipalEulerIdentity

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge ProbePrimePower
variable (p : Eis) (hp : Prime p) [(⟮p⟯ : EisIdeal).IsMaximal]
  (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)

variable (eta a X W V rho : ℂ)

def rowMarkedTerm (j e l k m : ℕ) : ℂ :=
  if e+3*l=0 then 0 else
    rowWeightedScalar (Ideal.absNorm ⟮p⟯) eta a
      (primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg) 1)
      (star <| localGamma p hp.ne_zero hg 3) (actualSextic ⟮p⟯ hg <| -1) X W V rho
      (positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) (e+3*l-1) k <| j+6*m) e l k m

include hc in
theorem rowMarkedTerm_step (hρ : rho^6=1)
    (j e l k m : ℕ) (ht : 0<e+3*l) :
    rowMarkedTerm p hp hg eta a X W V rho j e (l+2) k (m+1)=
      evenRatio (Ideal.absNorm ⟮p⟯) a X V *
        rowMarkedTerm p hp hg eta a X W V rho j e l k m := by
  unfold rowMarkedTerm
  rw [ite_eq_right <| by omega,ite_eq_right <| by omega,
    show e+3*(l+2)-1=e+3*l-1+6 by omega,
    show j+6*(m+1)=j+6*m+6 by omega,
    positiveScalar_step_six p hp hg hc]
  exact rowWeightedScalar_step_two _ _ _ _ _ _ _ _ _ _ _ (primeNorm_ne_zero p hp)
    (localGamma_conjugate_three_sq p hp hg hc) (actualSextic_neg_one_sq _ hg) hρ e l k m

theorem rowMarkedTerm_higher_outer (j e l k m : ℕ) :
    rowMarkedTerm p hp hg eta a X W V rho j e l (k+2) m=0 := by
  unfold rowMarkedTerm
  split_ifs
  · rfl
  · rw [positiveScalar_kge_two p hp,rowWeightedScalar_zero]

end OAI.SevenEighths.ProbeEuler
