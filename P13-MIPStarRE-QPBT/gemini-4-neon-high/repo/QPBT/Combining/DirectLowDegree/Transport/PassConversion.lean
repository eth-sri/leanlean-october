module

public import QPBT.Combining.DirectLowDegree.Transport.DiagonalRecursion

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum

noncomputable section

theorem directCoordinate_passes
    (D : DirectLdParams) (S : Strategy (directLdGame D))
    (hS : S.IsProjective) (r : Fin D.k) (ε : ℝ) (hwin : 1 - ε ≤ S.value) :
    letI := D.toLDTFieldModel
    (directCoordinateProjStrat D S hS r).PassesLowIndividualDegreeTest (3 * ε) := by
  letI := D.toLDTFieldModel
  refine ⟨?_⟩
  rw [ProjStrat.lowIndividualDegreeFailureProbability_eq_role_averages]
  unfold ProjStrat.axisParallelRoleAverage ProjStrat.diagonalRoleAverage
  have h1 := directCoordinate_axis_line_point_le D S hS r
  have h2 := directCoordinate_axis_point_line_le D S hS r
  have h3 := directCoordinate_point_agreement_le D S hS r
  have h4 := directCoordinate_diagonal_line_point_le D S hS r
  have h5 := directCoordinate_diagonal_point_line_le D S hS r
  have hrej : directLdRejectionProbability D S ≤ ε := by
    rw [directLdRejectionProbability_eq_one_sub_value]; linarith
  have hsum : directLdRejectionProbability D S =
      (∑ types : LdType × LdType, directLdBranchRejectionProbability D S types) / 9 := by
    unfold directLdRejectionProbability
    rw [avgOver_uniform_eq_inv_card_mul_sum, Fintype.card_prod,
      show Fintype.card LdType = 3 by decide, div_eq_inv_mul]; norm_num
  rw [hsum, Fintype.sum_prod_type] at hrej
  simp only [sum_ldType] at hrej
  have hn := directLdBranchRejectionProbability_nonneg D S
  linarith [hn (.point, .point), hn (.point, .aline), hn (.point, .dline),
    hn (.aline, .point), hn (.aline, .aline), hn (.aline, .dline),
    hn (.dline, .point), hn (.dline, .aline), hn (.dline, .dline)]

end

end MIPStarRE.QPBT
