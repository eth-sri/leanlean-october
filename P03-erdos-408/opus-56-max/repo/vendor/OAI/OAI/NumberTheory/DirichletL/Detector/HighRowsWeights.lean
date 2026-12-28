module

public import OAI.NumberTheory.DirichletL.Detector.LocalWeights

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

lemma localCubePhase_step_two (C omega) (hC : C^2=omega) (ho : omega^2=1)
    (e l k) : localCubePhase C omega e (l+2) k=localCubePhase C omega e l k := by
  unfold localCubePhase
  rw [pow_add C l 2,hC,show (l+2).choose 2=l.choose 2+2*l+1 by
      rw [show l+2= l+1 +1 by omega,Nat.choose_succ_succ,Nat.choose_one_right,
        Nat.choose_succ_succ,Nat.choose_one_right]
      grind, show (e+3*(l+2))*k+e*(l+2)+(l.choose 2+2*l+1)= (e+3*l)*k+e*l+l.choose 2 +(2*(3*k+e+l)+1) by ring,pow_add omega _ (2*(3*k+e+l)+1),show omega^(2*(3*k+e+l)+1)=omega by rw [pow_add,pow_mul omega 2,ho,one_pow,pow_one,one_mul]]
  grind

section
variable (Q eta a G1 C omega X W V : ℂ)

theorem weightedScalar_step_two (scalar)
    (hQ : Q≠0) (hC : C^2=omega) (ho : omega^2=1) (e l k m) :
    weightedScalar Q eta a G1 C omega X W V (Q^6*scalar) e (l+2) k (m+1)=
      evenRatio Q a X V*weightedScalar Q eta a G1 C omega X W V scalar e l k m := by
  unfold weightedScalar evenRatio
  grind [localCubePhase_step_two]

def rowWeightedScalar (rho scalar) (e l k m)  :=
  rho^k/rho^(e+3*l) *weightedScalar Q eta a G1 C omega X W V scalar e l k m

lemma rowWeightedScalar_zero (rho) (e l k m) :
    rowWeightedScalar Q eta a G1 C omega X W V rho 0 e l k m=0 := by
  rw [rowWeightedScalar,weightedScalar_zero,mul_zero]

theorem rowWeightedScalar_parameters (rho scalar)
    (e l k m) :
    rowWeightedScalar Q eta a G1 C omega X W V rho scalar e l k m=
      weightedScalar Q (eta/rho) (a/rho^3) G1 C omega X (rho*W) V scalar e l k m := by
  unfold rowWeightedScalar weightedScalar
  ring

end

theorem evenRatio_unit (Q a X V rho) (hρ : rho^6=1) :
    evenRatio Q (a/rho^3) X V=evenRatio Q a X V := by
  unfold evenRatio
  grind
