module

public import PottsDiscontinuity.CorrLength.ConnectionEvents

/-! # Actual connectivity under closed extension and embedded restriction -/

@[expose] public section

namespace PottsDiscontinuity.TorusRC

open CorrLength FK

noncomputable section

/-- Mapping a finite edge configuration retains exactly its open graph. -/
theorem openGraph_map_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (A : Configuration G) :
    openGraph H (A.map f.mapEdgeSet) = (openGraph G A).map f.toEmbedding := by
  apply SimpleGraph.edgeSet_injective
  rw [openGraph_edgeSet,SimpleGraph.edgeSet_map,openGraph_edgeSet]
  simp only [openEdges,Finset.coe_map,Set.image_image]
  rfl

/-- The infinite-carrier finite-witness event under closed extension is
exactly connectivity by the sampled finite edge set. -/
theorem boxConfiguration_connection_iff (c : LatticeVertex) (r : ℕ)
    (A : Configuration (boxGraph c r)) (u v : BoxVertex c r) :
    boxConfiguration c r A ∈ connectionEvent u.val v.val ↔
      ActualConnected (boxGraph c r) A u v := by
  classical
  have hw : boxConfiguration c r A ∈ connectionEvent u.val v.val ↔
      ActualConnected squareLattice (A.map (boxEdgeEmbedding c r)) u.val v.val := by
    constructor
    · rintro ⟨F,hF,hopen⟩
      apply actualConnected_mono (fun e he => (boxConfiguration_open_iff c r A e).mp (hopen e he)) hF
    · intro h
      refine ⟨A.map (boxEdgeEmbedding c r),h,?_⟩
      intro e he
      exact (boxConfiguration_open_iff c r A e).mpr he
  rw [hw]
  change (openGraph FK.squareLattice (A.map (boxGraphEmbedding c r).mapEdgeSet)).Reachable
    ((boxGraphEmbedding c r).toEmbedding u) ((boxGraphEmbedding c r).toEmbedding v) ↔ _
  rw [openGraph_map_embedding,reachable_isolatedExtension_apply]
  rfl

end
end PottsDiscontinuity.TorusRC
