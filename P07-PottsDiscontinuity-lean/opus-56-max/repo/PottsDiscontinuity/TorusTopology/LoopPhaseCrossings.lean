module

public import PottsDiscontinuity.TorusTopology.PhaseCrossings
public import PottsDiscontinuity.TorusTopology.PositiveLoops
public import PottsDiscontinuity.TorusTopology.WindingPhase

/-! A loop of positive vertical winding b gives b distinct crossing clusters
in the seam-closed cylinder, all within its original incident primal cluster. -/

@[expose] public section

open PottsDiscontinuity.SixVertex
namespace PottsDiscontinuity.TorusTopology
open Torus TorusRC TorusLoops
variable {N M : ℕ}
noncomputable section

/-- All phases of one positive-winding loop yield distinct actual cylinder
clusters. This is the multiplicity step in the proof that `U ≥ r` gives `r` distinct
bottom-to-top clusters after the seam row is closed (`hUr_proved`). -/
theorem cylinder_crossings_of_positive_vertical_loop
    (hN : Even N) (hM : Even M) (hMp : 0 < M) (j : Fin M) (A : RCConfig N M)
    (q : Loop hN hM (rcSmoothing A))
    (hq : 0 < loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q) :
    ∃ x : Fin (loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q).toNat →
        FaceVertex N M true,
      (∀ i, (x i).val.2.val=0 ∧
        (diamondOpenGraph hN hM true A).connectedComponentMk (x i)=loopPrimalCluster hN hM A q ∧
        cylinderReachesTop hN hM A (x i)) ∧
      ∀ i k, i ≠ k → ¬ (diamondOpenGraph hN hM true (torusRCSeamClosed A)).Reachable (x i) (x k) := by
  classical
  let b := (loopVertical _ _ (by grind) j q).toNat
  let c := loopPrimalCluster hN hM A q
  obtain ⟨g,hg⟩ := exists_winding_phase_of_integral_divisor hN hM A c b (by
      intro f hs hint
      obtain ⟨z,hz⟩ := incident_vertical_winding_divides_integral_cycle hN hM
        ⟨0,width_pos_of_loop hN hM A q⟩ j A q hq.ne' f hs hint
      grind)
  have hex (i : Fin b) : ∃ u : FaceVertex N M true, u.val.2.val=0 ∧
      (diamondOpenGraph hN hM true A).connectedComponentMk u=c ∧
        g u=i.val ∧ cylinderReachesTop hN hM A u :=
    exists_cylinder_crossing_at_each_phase hN hM hMp A (by omega) c g hg
      _ (loopBoundaryCycle_supported hN hM A q) (by
      rw [loopBoundaryCycle_windingY hN hM hMp j A q]
      exact_mod_cast (Int.toNat_of_nonneg hq.le).symm) i.val
  choose x hx using hex
  refine ⟨x,by grind,?_⟩
  intro i k hik hr
  have he := winding_phase_eq_of_cylinder_reachable hN hM A c g hg (hx i).2.1 hr
  have hlabel : i.val=(k.val : ZMod b) :=
    by grind
  have hv := congrArg ZMod.val hlabel
  have hi  := i.isLt
  have hk  := k.isLt
  simp  at hv
  grind [Nat.mod_eq_of_lt]

end
end PottsDiscontinuity.TorusTopology
