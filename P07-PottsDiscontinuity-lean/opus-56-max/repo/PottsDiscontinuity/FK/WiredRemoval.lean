/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import PottsDiscontinuity.FK.ComponentSupermodular

/-!
# Removing finitely many prewired edges

For a finite set `R` of original graph edges, configurations split uniquely
into the open edges outside `R` and those inside `R`. If each edge of `R` has
boundary-identified endpoints, the latter choices do not affect the component
count. Consequently the full FK weight factors into the FK weight on the
remaining sampled edges and an ordinary Bernoulli weight on `R`.
-/

@[expose] public section

namespace PottsDiscontinuity.FK

open scoped BigOperators

variable {V : Type*} (G : SimpleGraph V)

/-- Configurations on the original edges that remain sampled after removing `R`. -/
abbrev RemainingConfiguration (R : Configuration G) :=
  {A : Configuration G // Disjoint A R}

/-- Configurations of the edges in `R`. -/
abbrev RemovedConfiguration (R : Configuration G) :=
  {B : Configuration G // B ⊆ R}

instance remainingConfiguration_nonempty (R : Configuration G) :
    Nonempty (RemainingConfiguration G R) := ⟨⟨∅, R.disjoint_empty_left⟩⟩

instance removedConfiguration_nonempty (R : Configuration G) :
    Nonempty (RemovedConfiguration G R) := ⟨⟨∅, R.empty_subset⟩⟩

instance remainingConfiguration_finite [Finite V] (R : Configuration G) :
    Finite (RemainingConfiguration G R) := by
  let : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  infer_instance

instance removedConfiguration_finite [Finite V] (R : Configuration G) :
    Finite (RemovedConfiguration G R) := by
  let : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  infer_instance

variable [DecidableEq G.edgeSet]

/-- Splitting a full configuration into its open edges outside and inside `R`. -/
def configurationSplitEquiv (R : Configuration G) :
    Configuration G ≃ RemainingConfiguration G R × RemovedConfiguration G R where
  toFun C := (⟨C \ R, Finset.sdiff_disjoint⟩, ⟨C ∩ R, Finset.inter_subset_right⟩)
  invFun P := P.1.val ∪ P.2.val
  left_inv C := C.sdiff_union_inter R
  right_inv P := by
    rcases P with ⟨A, B⟩
    apply Prod.ext
    · apply Subtype.ext
      change (A.val ∪ B.val) \ R = A.val
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr B.property,
        Finset.union_empty]
      exact sdiff_eq_left.mpr A.property
    apply Subtype.ext
    change (A.val ∪ B.val) ∩ R = B.val
    rw [Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp A.property, Finset.empty_union]
    grind

@[simp] theorem configurationSplitEquiv_symm_apply (R : Configuration G)
    (A : RemainingConfiguration G R) (B : RemovedConfiguration G R) :
    (configurationSplitEquiv G R).symm (A, B) = A.val ∪ B.val := rfl

theorem remaining_card_add_removedSet_card_le [Finite V] (R : Configuration G)
    (A : RemainingConfiguration G R) : A.val.card + R.card ≤ Nat.card G.edgeSet := by
  let : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [← Finset.card_union_of_disjoint A.property, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

omit [DecidableEq G.edgeSet] in
theorem removed_card_le (R : Configuration G) (B : RemovedConfiguration G R) :
    B.val.card ≤ R.card := Finset.card_le_card B.property

/-- The FK weight with only edges outside `R` sampled. The component count is
still taken on all original vertices with the same boundary partition. -/
noncomputable def remainingWeight [Finite V] (q : Parameters)
    (ξ : BoundaryCondition V) (R : Configuration G) (A : RemainingConfiguration G R) : ℝ :=
  edgeParameter q ^ A.val.card *
    (1 - edgeParameter q) ^ (Nat.card G.edgeSet - R.card - A.val.card) *
    q.val ^ componentCount G ξ A.val

/-- The ordinary Bernoulli weight of the open subset of the removed edge set. -/
noncomputable def removedWeight (q : Parameters) (R : Configuration G)
    (B : RemovedConfiguration G R) : ℝ :=
  edgeParameter q ^ B.val.card * (1 - edgeParameter q) ^ (R.card - B.val.card)

omit [DecidableEq G.edgeSet] in
theorem remainingWeight_pos [Finite V] (q : Parameters) (ξ : BoundaryCondition V)
    (R : Configuration G) (A : RemainingConfiguration G R) :
    0 < remainingWeight G q ξ R A :=
  mul_pos
    (by grind [mul_pos, pow_pos, edgeParameter_pos, one_sub_edgeParameter_pos])
    (pow_pos (clusterWeight_pos q) _)

omit [DecidableEq G.edgeSet] in
theorem removedWeight_pos (q : Parameters) (R : Configuration G)
    (B : RemovedConfiguration G R) : 0 < removedWeight G q R B :=
  mul_pos (pow_pos (edgeParameter_pos q) _) (pow_pos (one_sub_edgeParameter_pos q) _)

/-- The closed-edge exponents split without any truncated-subtraction artifact. -/
theorem closed_edge_count_split [Finite V] (R : Configuration G)
    (A : RemainingConfiguration G R) (B : RemovedConfiguration G R) :
    Nat.card G.edgeSet - (A.val.card + B.val.card) =
      (Nat.card G.edgeSet - R.card - A.val.card) + (R.card - B.val.card) := by
  have hA := remaining_card_add_removedSet_card_le G R A
  have hB := removed_card_le G R B
  omega

end PottsDiscontinuity.FK
