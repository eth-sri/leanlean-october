module

public import OAI.NumberTheory.DirichletL.PrimeRows.CanonicalTails

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical CompletedGauss

local notation "O" => HeckeFamily.O

def principalPhysicalPool {K : ℕ} (η : Character) (S : Finset (Ideal O))
    (T : Fin K→Finset PrimeIdeal) (W : Fin K→ℝ→ℂ) (Yp : Fin K→ℝ)
    (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) : ℂ :=
  ∑P : ∀i,T i,(∏i,W i ((Ideal.absNorm (P i).val.val:ℝ)/Yp i))*
    principalRowIntegral η S (fun i=>primaryGenerator (P i).val.val) W0 W1 X Y Z
