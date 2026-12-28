module

public import OAI.NumberTheory.DirichletL.Moments.SecondSourceSeededPowerDescent
public import OAI.NumberTheory.DirichletL.Moments.SecondNonexceptionalScalar

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentSecondReferenceNormalization

open HeckeFamily CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalNonunit CenteredMomentSecondNonexceptionalScalar CenteredMomentSecondRadicalBudget CenteredMomentSectorLocalization CenteredMomentSecondSourcePowerDescent CenteredMomentSecondSourceSeededPowerDescent

def referenceEnvelope (qref)(C D:Ideal O)(U)(n:Fin 4→ℤ) :=
  fixedFactor *qref*(∏P∈U,P.val).absNorm*
    (Ideal.span {nonunitFrequencyGenerator C D U}).absNorm*dyadicScale (n 1)

lemma envelope_rescale (η)(qref E)(C D)
    (U)(n):
    qref/ η.modulus.absNorm *E *childEnvelope η C D U n=
      E*referenceEnvelope qref C D U n :=by
  have hq:η.modulus.absNorm≠0:=by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr η.modulus_ne_bot
  unfold childEnvelope referenceEnvelope
  field_simp

lemma paired_rescale (q qref E₁ E₂)(hq:0<q)(hr:0≤qref):
    q*Real.sqrt (qref/q*E₁ *(qref/q*E₂))=qref*Real.sqrt (E₁*E₂) :=by
  rw [show qref/q*E₁ *(qref/q*E₂)=(qref/q)^2*(E₁*E₂) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_nonneg hr hq.le)]
  field_simp

lemma seededFactors_rescale (Cmain Cexc Cdiag Ctail Z ε δ θ B saving K t q qref E₁ E₂ r
    loProduct wlo seed)(J₁ J₂)(SΦ)(W)
    (hq:0<q)(hr:0≤qref):
    seededFactors Cmain Cexc Cdiag Ctail Z ε δ θ B saving K t q
      (qref/q*E₁) (qref/q*E₂) r loProduct wlo seed J₁ J₂ SΦ W=
    seededFactors Cmain Cexc Cdiag Ctail Z ε δ θ B saving K t qref
      E₁ E₂ r loProduct wlo seed J₁ J₂ SΦ W :=by
  unfold seededFactors
  rw [show physicalFactors Cmain Cexc Cdiag Ctail Z ε δ θ B saving K t q (qref/q*E₁) (qref/q*E₂) r loProduct wlo J₁ J₂ SΦ W= physicalFactors Cmain Cexc Cdiag Ctail Z ε δ θ B saving K t qref E₁ E₂ r loProduct wlo J₁ J₂ SΦ W by
      funext j
      fin_cases j
      · dsimp [physicalFactors]
        grind [paired_rescale]
      all_goals rfl]
