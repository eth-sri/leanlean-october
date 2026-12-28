module

public import OAI.NumberTheory.DirichletL.Moments.WholeSlotDeletion
public import OAI.NumberTheory.DirichletL.Moments.RayNonprincipal

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentPrimeSlot

open HeckePrimeAnnular

local notation "O" => HeckeFamily.O

def primePool (M) (H) (b D)  :=
  (annulusSet b D).filter (fun I=>Prime I ∧ I∈RayQuotient.identityClass M H)

lemma sqrt_inverse_cpow (D) (hD:0<D) :
    (Real.sqrt D:ℂ)⁻¹= D ^(-(1/2:ℂ)) := by
  rw [Complex.cpow_neg,Real.sqrt_eq_rpow]
  congr 1
  simpa using Complex.ofReal_cpow hD.le (1/2)
