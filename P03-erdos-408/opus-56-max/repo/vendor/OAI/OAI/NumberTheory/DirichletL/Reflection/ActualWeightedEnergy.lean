module

public import OAI.NumberTheory.DirichletL.Reflection.WeightedEnergy

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein InverseMoment

noncomputable section

variable {φ σ : Type*} [Fintype φ] [Fintype σ] {a c : Eis} {mode : Bool}

def weightedReflectedBranchHybridRow (F) (jF) (e : φ → Fin 3)
    (S : Ideal Eis → PrimeFamily σ)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))
    (κ) (A : Ideal Eis → Ideal Eis → ℂ)
    (r aw : Ideal Eis → ℂ) (w : Ideal Eis → Ideal Eis → ℂ) (u) (m)
    (Pset nset bset) (K)  :=
  (-1)^ Fintype.card σ *actualFrozenPhase F jF κ s u m*
    actualRowPhaseExtension F jF s u m K*r K *
    hybridRow Pset nset bset (fun P => actualSlotPhase F (S P) jF s u m*aw P)
      (frozenBranchColumn F jF e (fun n b => A n b*w n b)) K
