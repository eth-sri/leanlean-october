module

public import OAI.NumberTheory.DirichletL.Detector.DetectorMomentData
public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawFiberSource
public import OAI.NumberTheory.DirichletL.Hecke.DetectorBatch
public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedElement

@[expose] public noncomputable section

namespace OAI

open Filter

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily InverseInitialDetectorSource

variable (M:Ideal O)[NeZero M]

local instance:Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

local instance:Fintype (Sum Bool (RayQuotient.Characters M H)):=Fintype.ofFinite _

def sourceMomentConductorBound (S:Finset (Ideal O))(hS:∀P∈S,Prime P)(η) :=
  1+∑j:Sum Bool (RayQuotient.Characters M H),
    ((baseCharacter (sourceMomentData M H hH S hS η j)).modulus.absNorm:ℝ)

theorem sourceMomentConductor_le (S)(hS:∀P∈S,Prime P)(η)
    (j:Sum Bool (RayQuotient.Characters M H)):
    (baseCharacter (sourceMomentData M H hH S hS η j)).modulus.absNorm <
      sourceMomentConductorBound M H hH S hS η :=by
  unfold sourceMomentConductorBound
  linarith [Finset.single_le_sum (fun k _=> (Nat.cast_nonneg (α:=ℝ) (baseCharacter (sourceMomentData M H hH S hS η k)).modulus.absNorm)) (Finset.mem_univ j)]
