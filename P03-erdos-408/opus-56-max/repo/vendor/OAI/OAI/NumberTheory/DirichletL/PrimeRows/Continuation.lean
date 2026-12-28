module

public import OAI.NumberTheory.DirichletL.PrimeRows.Product
public import OAI.NumberTheory.DirichletL.Detector.HighRowsHolomorphic

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler

lemma actualACube_norm_le (η) (p : O) : ‖actualACube η p‖≤1 := by
  have h := actualAPhase_norm_le_one η p
  rw [←actualACube_sq,norm_pow] at h
  nlinarith

variable (S : Finset (Ideal O)) (hS : SourceExclusions S) (η : Character) (u : FreeRow) (x w z : ℂ)

def ramifiedProduct  :=
  ∏ P∈(ramifiedPrimes S u).attach,ramifiedCorrection η u P.val
    (outside_prime_supported S hS.bad P.val (Finset.mem_filter.mp P.property).2) x w z

def continuedCorrection  :=
  ramifiedProduct S hS η u x w z*unramifiedProduct S η u x w z
