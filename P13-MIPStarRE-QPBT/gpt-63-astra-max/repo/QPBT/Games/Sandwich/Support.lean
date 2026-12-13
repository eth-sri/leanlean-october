module

public import QPBT.Games.Sandwich.Defs

/-! # Quantitative support for sandwiched measurements

This module develops the consistency and operator-distance estimates used
in the quantitative sandwich argument.

## References

Blueprint `lem:ld-sandwich` and `lem:ld-sandwich-measurement`; paper
`references/qpbt-paper/06_nonlocal_games_and_mipstar.tex:465-501`.
-/

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum
open DistanceCalculus

section
variable {α β γ ιA ιB : Type*} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

end

namespace SandwichProduct

/-- Coarsening the outcomes of a projective measurement preserves
projectivity. This is the formalization-only fact
`lem:sandwich-postprocess-projective` used in the palindromic construction of
`lem:ld-sandwich`; detailed source argument
`references/neexp-paper/05_quantum_preliminaries.tex:930-946`. -/
theorem postprocess_isProjective {α β ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι]
    (M : Measurement α ι) (hM : MIPStarRE.QPBT.Measurement.IsProjective M)
    (f : α → β) : MIPStarRE.QPBT.Measurement.IsProjective (M.postprocess f) := by
  classical
  intro b
  refine { isIdempotentElem := ?_, isSelfAdjoint := ?_ }
  · change (M.postprocess f).effect b * (M.postprocess f).effect b =
      (M.postprocess f).effect b
    simp only [MIPStarRE.Quantum.Measurement.postprocess_effect]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    trans ∑ a ∈ Finset.univ.filter (fun a => f a = b),
        ∑ a' ∈ Finset.univ.filter (fun a' => f a' = b),
          if a' = a then M.effect a else 0
    · apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro a' _
      by_cases haa' : a' = a
      · subst a'
        simp [(hM a).isIdempotentElem.eq]
      · rw [if_neg haa']
        exact DistanceCalculus.projective_effect_mul_effect_eq_zero
          M hM (Ne.symm haa')
    simp_all
  · exact
      (Matrix.nonneg_iff_posSemidef.mp ((M.postprocess f).pos b)).isHermitian.eq

end SandwichProduct

open SandwichProduct
section
variable {α β γ ιA ιB : Type*} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

variable {X : Type*} [Fintype X] [DecidableEq X]

end
end MIPStarRE.QPBT
