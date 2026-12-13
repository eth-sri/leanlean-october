module

public import QPBT.Combining.Defs
public import QPBT.Combining.DirectLowDegree.Transport.Combining.Parameters

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.LDT.Preliminaries

noncomputable section

theorem directCoefficientCollision_avg_le (D : DirectLdParams) (degree : ℕ)
    (a b : DirectDegPoly D degree) (hne : a ≠ b) :
    avgOver (uniformDistribution (DirectScalarQ D))
        (fun t => if evalCoefficient a t = evalCoefficient b t then (1 : ℝ) else 0) ≤
      (degree : ℝ) / (D.q : ℝ) := by
  classical
  have hcard : (Finset.univ.filter fun t => evalCoefficient a t = evalCoefficient b t).card ≤ degree :=
    evalCoefficient_collision_card_le a b hne
  have heq : avgOver (uniformDistribution (DirectScalarQ D))
      (fun t => if evalCoefficient a t = evalCoefficient b t then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun t => evalCoefficient a t = evalCoefficient b t).card : ℝ) /
        Fintype.card (DirectScalarQ D) := by
    rw [avgOver_uniform_eq_inv_card_mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one, mul_comm, div_eq_mul_inv]
  rw [heq, card_directScalarQ]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end

end MIPStarRE.QPBT
