module

public import PottsDiscontinuity.Torus.DiamondClusterProjection

/-!
# Intersection localizes to one open cluster

Corner primitives and edge coefficients restrict with the cluster of their vertex.
Hence the global intersection is the sum of pairings within individual clusters.
-/

@[expose] public section

open Finset PottsDiscontinuity.SixVertex

namespace PottsDiscontinuity.Torus

variable {N M : ℕ}

/-- A conserved flow is carried entirely by the specified actual open cluster. -/
def SupportedOnDiamondCluster (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) (f : diamondCycleSpace hN hM A) : Prop :=
  ∀ e : OpenDiamondEdge A, diamondEdgeCluster hN hM A e ≠ c → f.val e = 0

end PottsDiscontinuity.Torus
