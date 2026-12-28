module

public import PottsDiscontinuity.TorusTopology.CylinderCrossing
public import PottsDiscontinuity.TorusTopology.LiftedPotentials
public import PottsDiscontinuity.TorusTopology.PhaseFlux

/-! Each nonzero modular phase flux forces a genuine bottom-to-top cylinder
component. Distinct phases cannot belong to the same seam-closed cluster. -/

@[expose] public section

open Finset PottsDiscontinuity.SixVertex
namespace PottsDiscontinuity.TorusTopology
open Torus TorusRC
variable {N M b : ℕ}
noncomputable section

/-- The seam-closed cylinder is a subgraph of the original primal graph. -/
theorem seamClosed_graph_le (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    diamondOpenGraph hN hM true (torusRCSeamClosed A) ≤ diamondOpenGraph hN hM true A := by
  intro u v huv
  rw [diamondOpenGraph,SimpleGraph.fromEdgeSet_adj] at huv ⊢
  obtain ⟨⟨e,he,hep⟩,hne⟩ := huv
  grind [torusRCSeamClosed]

/-- A winding phase is constant along an actual seam-closed component. -/
theorem winding_phase_eq_of_cylinder_reachable
    (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent)
    (g : FaceVertex N M true → ZMod b)
    (hg : ∀ e : OpenDiamondEdge A, diamondEdgeCluster hN hM A e=c →
      g (faceEndpoint hN hM true e.val true)-g (faceEndpoint hN hM true e.val false) =
        if e.val.2.val=0 then -1 else 0)
    {u v : FaceVertex N M true}
    (hu : (diamondOpenGraph hN hM true A).connectedComponentMk u=c)
    (hr : (diamondOpenGraph hN hM true (torusRCSeamClosed A)).Reachable u v) : g u=g v := by
  have hadj {w z : FaceVertex N M true}
      (hw : (diamondOpenGraph hN hM true A).connectedComponentMk w=c)
      (h : (diamondOpenGraph hN hM true (torusRCSeamClosed A)).Adj w z) : g w=g z := by
    rw [diamondOpenGraph,SimpleGraph.fromEdgeSet_adj] at h
    obtain ⟨⟨e,he,hep⟩,_⟩ := h
    have hy : e.2.val ≠ 0 := by grind [torusRCSeamClosed]
    have hAe : A e=true := by grind [torusRCSeamClosed]
    rcases Sym2.eq_iff.1 hep with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hv := hg ⟨e,hAe⟩ hw
      grind
    have hc : diamondEdgeCluster hN hM A ⟨e,hAe⟩=c :=
      (SimpleGraph.ConnectedComponent.sound (diamond_endpoints_reachable hN hM A e hAe)).trans hw
    grind
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | @tail w z hr hwz ih =>
    have hreach  :=
      ((SimpleGraph.reachable_iff_reflTransGen u w).2 hr).mono (seamClosed_graph_le hN hM A)
    grind [SimpleGraph.ConnectedComponent.sound]

/-- Every phase of a chain with winding b has a bottom-to-top cylinder cluster
inside its original primal component. -/
theorem exists_cylinder_crossing_at_each_phase
    (hN : Even N) (hM : Even M) (hMp : 0 < M) (A : RCConfig N M) (hb : 0 < b)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent)
    (g : FaceVertex N M true → ZMod b)
    (hg : ∀ e : OpenDiamondEdge A, diamondEdgeCluster hN hM A e=c →
      g (faceEndpoint hN hM true e.val true)-g (faceEndpoint hN hM true e.val false) =
        if e.val.2.val=0 then -1 else 0)
    (f : diamondCycleSpace hN hM A) (hs : SupportedOnDiamondCluster hN hM A c f)
    (hw : diamondWindingY A f.val = b) (k : ZMod b) :
    ∃ u : FaceVertex N M true, u.val.2.val=0 ∧
      (diamondOpenGraph hN hM true A).connectedComponentMk u=c ∧
        g u=k ∧ cylinderReachesTop hN hM A u := by
  classical
  by_contra hn
  let P : FaceVertex N M true → ℚ := fun u =>
    if g u=k ∧ cylinderReachesTop hN hM A u then 1 else 0
  have hp := diamondBoundary_pairing hN hM A P f.val
  rw [f.property] at hp
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero] at hp
  have hterm (e : OpenDiamondEdge A) :
      diamondCoboundary hN hM A P e * f.val e =
        if e.val.2.val=0 ∧ g (faceEndpoint hN hM true e.val false)=k+1 then f.val e else 0 := by
    by_cases hc : diamondEdgeCluster hN hM A e=c
    · have he := hg e hc
      by_cases hy : e.val.2.val=0
      · simp  [hy,ite_true] at he
        have hty : (faceEndpoint hN hM true e.val true).val.2.val+1=M := by
          obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hMp.ne'
          grind [faceEndpoint, faceEndpointRaw, prv_zero]
        have ht : cylinderReachesTop hN hM A _ :=
          ⟨_,hty,SimpleGraph.Reachable.refl _⟩
        have hfalse : P (faceEndpoint hN hM true e.val false)=0 := by
          dsimp [P]
          split_ifs with h
          · exact (hn ⟨_,by
                grind [faceEndpoint_false_y],hc,h.1,h.2⟩).elim
          rfl
        grind [diamondCoboundary_apply]
      · simp  [hy,ite_false] at he
        have hg0 := sub_eq_zero.1 he
        have hr := diamond_endpoints_reachable hN hM (torusRCSeamClosed A) e.val (by grind [torusRCSeamClosed])
        have htop : cylinderReachesTop hN hM A (faceEndpoint hN hM true e.val true) ↔
            cylinderReachesTop hN hM A (faceEndpoint hN hM true e.val false) := by
          constructor
          · rintro ⟨v,hv,hvR⟩; exact ⟨v,hv,hr.trans hvR⟩
          rintro ⟨v,hv,hvR⟩; exact ⟨v,hv,hr.symm.trans hvR⟩
        grind [diamondCoboundary_apply]
    rw [hs e hc]
    simp
  have hz : phaseFlux hN hM A g (k+1) f.val=0 := by
    grind [phaseFlux, Finset.sum_filter]
  grind [phaseFlux_eq_neg_one]

end
end PottsDiscontinuity.TorusTopology
