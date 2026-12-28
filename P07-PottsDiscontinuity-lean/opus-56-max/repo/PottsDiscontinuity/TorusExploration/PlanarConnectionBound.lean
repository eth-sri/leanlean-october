module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Path
public import PottsDiscontinuity.TorusExploration.FiniteFreeComparison
public import PottsDiscontinuity.RC.Adapter

/-! A uniform diagonal bound for a finite free FK connection in any planar
unrolling, independent of the horizontal displacement of its endpoints. -/

@[expose] public section

namespace PottsDiscontinuity.TorusExploration
open FK CorrLength MeasureTheory
variable {V : Type*} [Finite V] (G : SimpleGraph V)
noncomputable section
local instance planarConnectionBoundEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _

lemma rotatedVertexEquiv_sum (v : RotatedVertex) :
    (rotatedVertexEquiv v).1+(rotatedVertexEquiv v).2=v.val.2 := congrArg (fun w  => w.val.2) (squareToRotated_rotatedToSquare v)

/-- The free connection cost between endpoints of vertical separation k in
any embedded finite rotated graph is at most the square root of the diagonal
probability at the exact frozen index 2k. -/
theorem finiteFree_connectivity_sq_le_diagonal (θ : Parameters)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ)
    (f : V ↪ RotatedVertex) (hG : G.map f ≤ rotatedLattice)
    (u v : V) (k : ℕ) (hk : (f v).val.2-(f u).val.2=k) :
    (measure G θ (BoundaryCondition.free ∅) (connectivityEvent G u v)).toReal ^ 2 ≤
      μ.real (CorrLength.connectionEvent (0,0) (diagonalSite (2*k))) := by
  let g : V ↪ LatticeVertex := f.trans rotatedVertexEquiv.toEmbedding
  have hc := finiteFree_connectivity_le_freeLimit G θ μ hμ g (by
      intro a b hab
      obtain ⟨c,d,hcd,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 hab
      exact (rotatedLattice_adj_iff_square _ _).1
        (hG (by grind))) u v
  let x : LatticeVertex := g v-g u
  have heq : μ.real (CorrLength.connectionEvent (g u) (g v)) = μ.real (CorrLength.connectionEvent (0,0) x) := by
    have h := RC.connection_translate hμ (-(g u)) (g u) (g v)
    rw [add_neg_cancel, ← sub_eq_add_neg] at h
    exact h.symm
  rw [heq] at hc
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hc 2).trans
    (RC.connection_sq_le hμ x (k := k) (by
      have hu := rotatedVertexEquiv_sum (f u)
      have hv := rotatedVertexEquiv_sum (f v)
      change ((rotatedVertexEquiv _).1-(rotatedVertexEquiv _).1)+
        ((rotatedVertexEquiv _).2-(rotatedVertexEquiv _).2)=_
      omega))

end
end PottsDiscontinuity.TorusExploration
