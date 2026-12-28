module

public import OAI.NumberTheory.DirichletL.Moments.SecondReducedPredicate

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentNonprincipalGate

open HeckeFamily HeckeRowClosure CenteredExceptionalProfile CanonicalRowCompletion ConcretePrimeRowBridge

local notation "O" => HeckeFamily.O

def unitCharacter : Character := Character.ofResidue ⊤ top_ne_bot 1 (by
  intro u
  exact MulChar.one_apply (IsUnit.map (Ideal.Quotient.mk ⊤) u.isUnit))

variable (η χ : Character) (Q : Ideal O) (m A z : O) (hrow : ∀n:O,elementCoeff χ n=rowTwist (elementHom η) m 1 (A*z) n)
include hrow

theorem principal_row_fixed
    (hχ:χ.residue=1) : FixedInducingRow η Q m A z :=
  ⟨χ,unitCharacter,by
      change FiniteFourier.IsPrimitiveOnIdeals (1:MulChar (O⧸ ⊤) ℂ)
      intro I hI
      exact (hI (Subsingleton.elim _ _)).elim,by
      intro I
      by_cases hI:I=0
      · grind
      · rw [show idealCoeff unitCharacter I=1 by
          rw [←span_idealGenerator I,idealCoeff_span _ (idealGenerator_ne_zero I hI)]
          change (1:MulChar (O⧸ ⊤) ℂ) (Ideal.Quotient.mk _ (idealGenerator I))=1
          rw [show Ideal.Quotient.mk (⊤) (idealGenerator I)=1 from Subsingleton.elim _ _]
          exact map_one _, ←span_idealGenerator I,idealCoeff_span χ (idealGenerator_ne_zero I hI)]
        change χ.residue (Ideal.Quotient.mk χ.modulus (idealGenerator I))=_
        rw [hχ]
        by_cases hc:IsCoprime (Ideal.span {idealGenerator I}) χ.modulus
        · rw [ite_eq_left hc]
          exact MulChar.one_apply ((IdealCharacter.isUnit_mk_iff_isCoprime _ _).mpr hc)
        · rw [ite_eq_right hc]
          exact MulChar.map_nonunit _ (fun h=>hc ((IdealCharacter.isUnit_mk_iff_isCoprime _ _).mp h)),le_top,hrow⟩

theorem actual_row_nonprincipal
    (hex:¬FixedInducingRow η Q m A z) : χ.residue≠1 :=
  by grind [principal_row_fixed]
