module

public import PottsDiscontinuity.Torus.LoopStatistics
public import PottsDiscontinuity.TorusRC.LiftedPaths

/-! # Barrier and seam-closed cylinder events for Lemma 3.15 -/

@[expose] public section

namespace PottsDiscontinuity.TorusRC

open Torus CorrLength

variable {N M : ℕ}

/-- Closing all indexed edges in the seam row cuts the vertical torus into a
cylinder with distinct bottom and top rows. -/
def torusRCSeamClosed (A : RCConfig N M) : RCConfig N M :=
  fun e => if e.2.val = 0 then false else A e

/-- The clean cylinder crossing event used in the premise `hUr` below: there are `r` different
open primal clusters of the seam-closed configuration, each joining row zero
to the top row. The vertices are existential, so the event handles every
horizontal location and both checkerboard parities. -/
def torusRCSeamClosedCylinderCrossings (hN : Even N) (hM : Even M)
    (r : ℕ) (A : RCConfig N M) : Prop :=
  ∃ x : Fin r → FaceVertex N M true,
    (∀ i, (x i).val.2.val = 0) ∧
      (∀ i, ∃ y : FaceVertex N M true,
        y.val.2.val + 1 = M ∧
          (diamondOpenGraph hN hM true A).Reachable (x i) y) ∧
      ∀ i j, i ≠ j →
        ¬ (diamondOpenGraph hN hM true A).Reachable (x i) (x j)

/-- Exact topological premise that `U ≥ r` forces `r` distinct bottom-to-top clusters
after the seam row is closed. It is discharged by `TorusTopology.hUr_proved` in
`TorusTopology/CylinderCount.lean`. -/
def hUr (hN : Even N) (hM : Even M) (hMpos : 0 < M) (r : ℕ) : Prop :=
  ∀ A : RCConfig N M,
    r ≤ rcVerticalWinding hN hM ⟨0, hMpos⟩ A →
      torusRCSeamClosedCylinderCrossings hN hM r (torusRCSeamClosed A)

end PottsDiscontinuity.TorusRC
