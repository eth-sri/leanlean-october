module

public import PottsDiscontinuity.SixVertex.InfinityCover
public import PottsDiscontinuity.SixVertex.InfinityEigenvector
public import PottsDiscontinuity.SixVertex.InfinityPerron

/-! # The exact largest eigenvalue at negative infinity (Lemma 3.2) -/

@[expose] public section

open Finset Matrix
open PottsDiscontinuity.PerronFrobenius

namespace PottsDiscontinuity.SixVertex

variable {N n r : ℕ}

/-- The centered free-fermion product is the Perron root of the independent-state
restriction, identified by its strictly positive sine-product eigenvector. -/
theorem pfRoot_infinityRestriction_centered (hn : 0 < n) (hN : N = 2 * (n + r)) :
    pfRoot (infinityRestriction N n) = centeredCosineProduct r (N + 2 * r) := by
  classical
  let : Nonempty (IndependentState N n) := ⟨independentPacked (by omega)⟩
  grind [pfRoot_eq_of_strictly_positive_eigenvector, infinityRestriction_isHermitian, infinityRestriction_nonneg, defectGroundWeight_pos, infinityRestriction_defectGroundWeight_eigen]

/-- The exact value of the largest eigenvalue of the full limiting block. This
strengthens (3.2) to the equality used in Corollary 3.4, including half filling. -/
theorem pfRoot_infinityBlock_value (hn : 0 < n) (hN : N = 2 * (n + r)) :
    pfRoot (infinityBlock N n) =
      2 ^ r * ∏ j ∈ range r,
        (1 + Real.cos (Real.pi * (2 * j + 1) / (n + 2 * r))) := by
  rw [pfRoot_infinityBlock_eq_restriction hn (by omega),
    pfRoot_infinityRestriction_centered hn hN]
  have hL : N + 2 * r = 2 * ((n : ℝ) + 2 * r) := by
    rw [hN]
    push_cast
    ring
  grind [centeredCosineProduct_source]

end PottsDiscontinuity.SixVertex
