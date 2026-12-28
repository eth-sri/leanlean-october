module

public import OAI.NumberTheory.DirichletL.Descent.ActualDepthBudget
public import OAI.NumberTheory.DirichletL.Descent.FirstTwoPassLowerRank

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

variable (F eta : ℝ)

def firstPassEpsilon :=eta/(10*F+32)

def sourceMassEpsilon :=2*eta/(20*(3*F+16)+30)

theorem actual_step_parameters (r ell epsChild)
    (hF:0≤F)(heta:0<eta)(heta1:eta≤1)(hr:r≤F)(hell:ell≤F)(heps:0≤epsChild):
    0<firstPassEpsilon F eta ∧ 0<sourceMassEpsilon F eta ∧
    6*eta≤8*eta ∧
    sourceMassEpsilon F eta*(20*(3*F+16)+30)≤ 8*eta /4 ∧
    48*eta+eta+8*eta+epsChild+eta≤epsChild+58*eta ∧
    3*eta+firstPassEpsilon F eta*(5*ell+2*r+7*eta)≤epsChild+60*eta ∧
    epsChild+58*eta +(2*F+15*eta+eta)*firstPassEpsilon F eta+firstPassEpsilon F eta≤epsChild+60*eta :=by
  have heq:firstPassEpsilon F eta*(10*F+32)=eta:=by unfold firstPassEpsilon;field_simp
  have heq':sourceMassEpsilon F eta*(20*(3*F+16)+30)=2*eta:=by unfold sourceMassEpsilon;field_simp
  refine ⟨div_pos heta (by positivity),div_pos (by positivity) (by positivity),by linarith,by linarith,by ring_nf;linarith,?_,?_⟩
  · nlinarith
  nlinarith
