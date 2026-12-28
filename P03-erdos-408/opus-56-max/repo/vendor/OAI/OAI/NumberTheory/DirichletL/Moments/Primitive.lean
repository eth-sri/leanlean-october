module

public import OAI.NumberTheory.DirichletL.Moments.Active

@[expose] public noncomputable section

namespace OAI

local notation "O" => ActualEisensteinCubic.O

namespace SevenEighths.CenteredMomentPrimitive

open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge ConcreteTraceCRT CenteredMomentCorrelation CenteredMomentCommonSupport

section
variable {ι : Type*} [Fintype ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal] (hcop : Pairwise (Function.onFun IsCoprime P)) (hg : ∀ i, goodLambda ∉ P i) (j : ι → ℕ)

def primitiveCharacter :
    MulChar (Residue (finitePrimeModulus P)) ℂ :=
  crtCharacter ((Ideal.quotEquivOfEq (span_finitePrimeModulus P)).trans
    (IdealGaussCRT.quotientProdEquivPi P hcop)) (fun i => actualSextic (P i) (hg i) ^ j i)

@[simp] theorem primitiveCharacter_mk (x : O) :
    primitiveCharacter P hcop hg j (Ideal.Quotient.mk _ x) =
      finiteSexticRow P hg j x := (rfl).trans
    (principalSexticRow_mk P hcop hg j (finitePrimeModulus P) (span_finitePrimeModulus P) x)

end

lemma sqrt_absNorm (r : O) :
    Real.sqrt (Ideal.absNorm (Ideal.span {r}) : ℝ) = ‖eisEmbedding r‖ := by
  rw [← eisEmbedding_norm_sq_eq_absNorm_span, Real.sqrt_sq (norm_nonneg _)]
