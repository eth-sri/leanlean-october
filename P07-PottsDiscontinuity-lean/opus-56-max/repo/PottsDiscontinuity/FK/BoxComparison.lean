/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
module

public import PottsDiscontinuity.FK.BoxCylinders
public import PottsDiscontinuity.FK.IncreasingEvents
public import PottsDiscontinuity.FK.SubgraphComparison

/-!
# Monotonicity of free box all-open cylinder probabilities

The comparison is on the actual induced graphs. A smaller box configuration is
read from the larger sample along the vertex embedding, preserving the original
lattice edges and their states.
-/

@[expose] public section

namespace PottsDiscontinuity.FK

open MeasureTheory FiniteProbability
noncomputable section

local instance boxComparisonSmallEdgeFintype (c : LatticeVertex) (r : ℕ) :
    Fintype (boxGraph c r).edgeSet := Fintype.ofFinite _
local instance boxComparisonLargeEdgeFintype (c : LatticeVertex) (r : ℕ) :
    Fintype (boxGraph c r).edgeSet := Fintype.ofFinite _
local instance boxComparisonSmallEdgeDecidableEq (c : LatticeVertex) (r : ℕ) :
    DecidableEq (boxGraph c r).edgeSet := Classical.decEq _

/-- The actual inclusion of vertex carriers induced by containment of boxes. -/
def boxVertexEmbedding {c d : LatticeVertex} {r s : ℕ}
    (hbox : latticeBox c r ⊆ latticeBox d s) : BoxVertex c r ↪ BoxVertex d s where
  toFun v := ⟨v.val, hbox v.property⟩
  inj' := by
    intro u v h
    grind

/-- The induced small graph maps into the actual induced large graph. -/
theorem boxGraph_map_boxVertexEmbedding {c d : LatticeVertex} {r s : ℕ}
    (hbox : latticeBox c r ⊆ latticeBox d s) :
    (boxGraph c r).map (boxVertexEmbedding hbox) ≤ boxGraph d s := by
  intro x y hxy
  rw [SimpleGraph.map_adj] at hxy
  rcases hxy with ⟨u, v, huv, rfl, rfl⟩
  assumption

def boxCylinderEvent (c : LatticeVertex) (r : ℕ)
    (F : Finset squareLattice.edgeSet) : Set (Configuration (boxGraph c r)) :=
  {A | F ⊆ A.map (boxEdgeEmbedding c r)}

private theorem boxCylinderEvent_indicator_nonneg (c : LatticeVertex) (r : ℕ)
    (F : Finset squareLattice.edgeSet) :
    ∀ A, 0 ≤ (boxCylinderEvent c r F).indicator (fun _ => (1 : ℝ)) A := by
  grind [Set.indicator]

private theorem boxCylinderEvent_indicator_mono (c : LatticeVertex) (r : ℕ)
    (F : Finset squareLattice.edgeSet) :
    Monotone ((boxCylinderEvent c r F).indicator (fun _ => (1 : ℝ))) := by
  intro A B hAB
  grind [boxCylinderEvent, Set.indicator]

private theorem boxEdgeEmbedding_compatible {c d : LatticeVertex} {r s : ℕ}
    (hbox : latticeBox c r ⊆ latticeBox d s)
    (hGH : (boxGraph c r).map (boxVertexEmbedding hbox) ≤ boxGraph d s)
    (e : (boxGraph c r).edgeSet) :
    boxEdgeEmbedding d s (embeddedEdgeEmbedding (boxGraph c r) (boxGraph d s)
      (boxVertexEmbedding hbox) hGH e) = boxEdgeEmbedding c r e := by
  apply Subtype.ext
  change Sym2.map _
      (Sym2.map _ e.val) =
    Sym2.map _ e.val
  rw [Sym2.map_map]
  congr 1

private theorem boxCylinderEvent_restrict_iff {c d : LatticeVertex} {r s : ℕ}
    (hbox : latticeBox c r ⊆ latticeBox d s)
    (hGH : (boxGraph c r).map (boxVertexEmbedding hbox) ≤ boxGraph d s)
    (F : Finset squareLattice.edgeSet)
    (hF : ∀ e ∈ F, e ∈ Set.range (boxEdgeEmbedding c r))
    (A : Configuration (boxGraph d s)) :
    A ∈ boxCylinderEvent d s F ↔
      embeddedConfigurationRestriction (boxGraph c r) (boxGraph d s)
        (boxVertexEmbedding hbox) hGH A ∈ boxCylinderEvent c r F := by
  constructor
  · intro hA e he
    obtain ⟨x, hx⟩ := Set.mem_range.mp (hF e he)
    have heOpen  := hA he
    grind [boxEdgeEmbedding_compatible, mem_embeddedConfigurationRestriction]
  intro hA e he
  obtain ⟨x, hx⟩ := Set.mem_range.mp (hF e he)
  have heOpen  := hA he
  grind [mem_embeddedConfigurationRestriction, boxEdgeEmbedding_compatible]

private theorem boxCylinder_toReal_eq_expectation (q : Parameters)
    (c : LatticeVertex) (r : ℕ) (F : Finset squareLattice.edgeSet) :
    ((boxProbabilityMeasure q c r : Measure LatticeConfiguration)
        (LatticeConfiguration.allOpen F)).toReal =
      expectation (law (boxGraph c r) q (BoundaryCondition.free ∅))
        ((boxCylinderEvent c r F).indicator (fun _ => 1)) := by
  rw [boxProbabilityMeasure_allOpen, measure_toReal_eq_indicator_sum] 
  apply Finset.sum_congr rfl
  intro A hA
  simp only [law_apply, ENNReal.toReal_ofReal (configurationProbability_pos _ q _ A).le]
  rfl

/-- Free FK all-open cylinder probabilities increase under containment of the
actual induced square boxes. The finite edge set may extend outside the smaller
box, in which case its smaller-box probability is zero. -/
theorem boxProbabilityMeasure_allOpen_mono (q : Parameters)
    (c d : LatticeVertex) (r s : ℕ)
    (hbox : latticeBox c r ⊆ latticeBox d s)
    (F : Finset squareLattice.edgeSet) :
    (boxProbabilityMeasure q c r : Measure LatticeConfiguration)
        (LatticeConfiguration.allOpen F) ≤
      (boxProbabilityMeasure q d s : Measure LatticeConfiguration)
        (LatticeConfiguration.allOpen F) := by
  classical
  let f := boxVertexEmbedding hbox
  have hGH  := boxGraph_map_boxVertexEmbedding hbox
  by_cases hF : ∀ e ∈ F, e ∈ Set.range (boxEdgeEmbedding c r)
  · have hcmp := embedded_free_expectation_le _ _ f hGH q
      ∅ ∅ _
      (boxCylinderEvent_indicator_nonneg c r F) (boxCylinderEvent_indicator_mono c r F)
    have hleft := boxCylinder_toReal_eq_expectation q c r F
    have hright := boxCylinder_toReal_eq_expectation q d s F
    have hlarge :
        expectation (law _ q (BoundaryCondition.free ∅))
          (fun A => (boxCylinderEvent c r F).indicator (fun _ => 1)
            (embeddedConfigurationRestriction _ _ f hGH A)) =
          expectation (law _ q (BoundaryCondition.free ∅))
            ((boxCylinderEvent d s F).indicator fun _ => (1 : ℝ)) := by
      unfold expectation
      grind [boxCylinderEvent_restrict_iff, Set.indicator]
    grind [ENNReal.toReal_le_toReal, measure_ne_top]

  · push Not at hF
    obtain ⟨e, heF, heRange⟩ := hF
    have hempty : boxCylinderEvent c r F = ∅ := by
      ext A
      constructor
      · intro hA
        have heMap  := hA heF
        grind
      simp
    rw [boxProbabilityMeasure_allOpen q c r F]
    change measure _ q _
      (boxCylinderEvent c r F) ≤ _
    simp_all 

end
end PottsDiscontinuity.FK
