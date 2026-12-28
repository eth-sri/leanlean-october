module

public import OAI.NumberTheory.DirichletL.PrimeRows.NonfloorMoments
public import OAI.NumberTheory.DirichletL.PrimeRows.NonfloorExponent

public section

namespace OAI.SevenEighths.ProbeHighRowFamily

open ProbeRaySlots

local notation "O" => HeckeFamily.O

variable (M : Ideal O) [NeZero M]

variable (H : Subgroup (O ⧸ M)ˣ)

omit [NeZero M] in
lemma nonfloorPoolOutside (S) (N) (c b) (Y : Fin N→ℝ) :
    ∀j P,P∈pool (RayQuotient.identityClass M H) S c b (Y j) → P.val∉S :=
  by simp
