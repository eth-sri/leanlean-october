module

public import OAI.NumberTheory.DirichletL.Moments.SecondRadicalColumns
public import OAI.NumberTheory.DirichletL.Moments.SecondFamilyTransport
public import OAI.NumberTheory.DirichletL.Moments.FixedRowMask

public section

namespace OAI.SevenEighths.CenteredMomentSecondReducedPredicate

open scoped Classical

open HeckeFamily HeckeRowClosure CanonicalQuadraticSieve CanonicalRowCompletion CenteredExceptionalProfile CenteredMomentFixedRowMask CenteredMomentSecondFamilyTransport CenteredMomentSecondHeightFamily CenteredMomentChildRows CenteredMomentSecondCanonical CenteredMomentSecondCanonicalNonunit CenteredMomentSecondSixthReduction CenteredMomentCanonicalFirst RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

theorem actual_reduced_inducing_iff (η τ) (χ)
    (C D : Ideal O) (hC:Supported C) (U)
    (hτ:∀n:O,elementCoeff τ n=rowTwist (elementHom (childCharacter η χ))
      fixedBadMask 1 (reducedNumerator C D U) n)
    (Q:Ideal O) (m z:O) (hm:m≠0) (hz:z≠0)
    (hmLam:ConcretePrimeRowBridge.goodLambda∣m) (hm2:(2:O)∣m) :
    FixedInducingRow (childCharacter η χ) Q m
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z ↔
      FixedInducingRow τ Q fixedBadMask 1 z := by
  rw [(show FixedInducingRow (OAI.SevenEighths.CenteredMomentChildRows.childCharacter η χ) Q m (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z ↔ FixedInducingRow (OAI.SevenEighths.CenteredMomentChildRows.childCharacter η χ) Q (m*sixthFactor C D U) (reducedNumerator C D U) z by
        unfold FixedInducingRow
        simp only [fixed_sixth_row]).trans (fixedInducingRow_mul_mask_iff (OAI.SevenEighths.CenteredMomentChildRows.childCharacter η χ) Q m (sixthFactor C D U)
      (reducedNumerator C D U) z hm (Finset.prod_ne_zero_iff.mpr (fun P _=>pow_ne_zero _
          (OAI.SevenEighths.CenteredMomentSupportedCorrelation.supported_element_ne_zero _ (commonPrime_supported C D hC P))))
      (reducedNumerator_ne_zero C D hC U) hz hmLam hm2)]
  exact (show FixedInducingRow (OAI.SevenEighths.CenteredMomentChildRows.childCharacter η χ) Q m (OAI.SevenEighths.CenteredMomentSecondSixthReduction.reducedNumerator C D U) z ↔ FixedInducingRow (OAI.SevenEighths.CenteredMomentChildRows.childCharacter η χ) Q fixedBadMask (OAI.SevenEighths.CenteredMomentSecondSixthReduction.reducedNumerator C D U) z by
      have hn := fixedBadMask_ne_zero
      have hA := (reducedNumerator_ne_zero C D hC U)
      have h2:=fixedInducingRow_mul_mask_iff (OAI.SevenEighths.CenteredMomentChildRows.childCharacter η χ) Q fixedBadMask m (OAI.SevenEighths.CenteredMomentSecondSixthReduction.reducedNumerator C D U) z hn hm hA hz (dvd_mul_right _ _) (dvd_mul_left _ _)
      rw [mul_comm fixedBadMask m] at h2
      exact (fixedInducingRow_mul_mask_iff (OAI.SevenEighths.CenteredMomentChildRows.childCharacter η χ) Q m fixedBadMask (OAI.SevenEighths.CenteredMomentSecondSixthReduction.reducedNumerator C D U) z hm hn hA hz hmLam hm2).symm.trans h2).trans
      (show FixedInducingRow τ Q fixedBadMask 1 z ↔ FixedInducingRow (childCharacter η χ) Q fixedBadMask (OAI.SevenEighths.CenteredMomentSecondSixthReduction.reducedNumerator C D U) z by
          unfold FixedInducingRow
          simp only [one_mul,row_presentation_twist η τ χ (OAI.SevenEighths.CenteredMomentSecondSixthReduction.reducedNumerator C D U) hτ]).symm
