module
public import ImprovedExponents.Batch.Rate
public import ImprovedExponents.Pipeline.Solved
public import ImprovedExponents.AllEdges.Pairs.TimeBound
public import ThreeSumApsp.Statements.Exponents

@[expose] public section

namespace ImprovedExponents
open ThreeSumApsp ThreeSumApsp.WordRam AllEdges Light Light.Sec3

theorem decision : ExplicitFrom lightModel 0.002091 5 := by
  obtain ⟨n, K, T, ⟨-, hs⟩, hb⟩ := saved
  exact ⟨n, K, T, hs, hb⟩

/-- 3SUM in O(n^1.99896) steps. -/
theorem threeSum_pruned : EndStatement.ThreeSum.SolvedInTime 1.99896 :=
  SolvedInTime.endStatement (threeSumDirect decision (by norm_num) (by norm_num)) rfl (by norm_num)

/-- Exact Triangle in O(n^2.99791) steps. -/
theorem exactTriangle_pruned : EndStatement.ExactTriangle.SolvedInTime 2.99791 :=
  SolvedInTime.endStatement (exactTriangle_of_explicitFrom decision (by norm_num)) rfl (by norm_num)

/-- The (min,+)-product in O(n^2.99791) steps. -/
theorem minPlus_allEdges_pruned : EndStatement.MinPlusProduct.SolvedInTime 2.99791 :=
  SolvedInTime.endStatement ((minPlus_polylog_of_explicitFrom CA_nonneg pairsFromAllEdges
    (by norm_num) saved).solvedInTime (by norm_num)) rfl (by norm_num)

/-- APSP in O(n^2.99791) steps. -/
theorem apsp_allEdges_pruned : EndStatement.APSP.SolvedInTime 2.99791 :=
  SolvedInTime.endStatement ((apsp_polylog_of_explicitFrom CA_nonneg pairsFromAllEdges
    (by norm_num) saved).solvedInTime (by norm_num)) rfl (by norm_num)

end ImprovedExponents
