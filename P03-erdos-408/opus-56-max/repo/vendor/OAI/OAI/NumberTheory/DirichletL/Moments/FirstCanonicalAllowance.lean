module

public import OAI.NumberTheory.DirichletL.Moments.CommonAllowance
public import OAI.NumberTheory.DirichletL.Moments.SecondCanonical
public import OAI.NumberTheory.DirichletL.Moments.FirstCanonicalFamily

public section

namespace OAI.SevenEighths.CenteredMomentFirstCanonicalAllowance

open ActualEisensteinCubic CenteredMomentActive CenteredMomentCanonicalFirst CenteredMomentCompleteCommon CenteredMomentRankinRadical

local notation "O" => ActualEisensteinCubic.O

variable (I J : Ideal O)

theorem activeConductor_span_product :
    Ideal.span {activeConductor I J} =
      ∏ P ∈ activeSupport Finset.univ
        (leftExponent I J) (rightExponent I J), P.val := by
  rw [activeConductor, span_finitePrimeModulus]
  exact Finset.prod_coe_sort (s := ActiveIndex I J)
    (f := fun P => P.val)

theorem common_ideal_product :
    ∏ P : CommonIndex I J, P.val = commonRadical I J := Finset.prod_coe_sort (s := commonSupport I J) (f := fun P => P)

theorem activeConductor_span_filter :
    Ideal.span {activeConductor I J} =
      ∏ P ∈ (commonSupport I J).filter (fun P =>
        netExponent (CenteredExceptionalCount.valuation I P)
          (CenteredExceptionalCount.valuation J P) ≠ 0), P := by
  rw [activeConductor_span_product]
  simp only [CenteredMomentActive.activeSupport, Finset.prod_filter]
  exact Finset.prod_coe_sort (s := commonSupport I J)
    (f := fun P => if netExponent (CenteredExceptionalCount.valuation I P)
      (CenteredExceptionalCount.valuation J P) ≠ 0 then P else 1)
