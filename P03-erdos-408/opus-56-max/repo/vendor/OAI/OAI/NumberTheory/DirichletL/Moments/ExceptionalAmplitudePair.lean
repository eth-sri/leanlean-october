module

public import OAI.NumberTheory.DirichletL.Moments.AllocatedDetectorAmplitude
public import OAI.NumberTheory.DirichletL.Moments.ExceptionalAllocationShell

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair

open CenteredMomentEligibleEnergy

universe u

section
variable {ι : Type u} [Fintype ι] (s : Data ι)

def volume :=s.X₁*s.X₂*∏i,s.P i

lemma volume_pos:0<volume s:=
  mul_pos (mul_pos s.X₁_pos s.X₂_pos) (Finset.prod_pos (fun i _=>s.P_pos i))

end

lemma norm_le_of_squared (x:ℂ) (H V d M) (hH:0≤H) (hV:0≤V) (hd:0<d) (hM:0<M)
    (hb:‖x‖^2≤H^2*V/(d^2*M^2)):
    ‖x‖≤H*Real.sqrt V/(d*M) :=by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  convert hb using 1
  grind
