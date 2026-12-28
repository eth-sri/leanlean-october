module

public import PottsDiscontinuity.SixVertex.InfinityDescent
public import PottsDiscontinuity.TorusRC.LiftedPaths

/-! Explicit integer lifts of indexed diamond endpoints and vertical deck
translations. These retain the actual open-edge indices, including small periods. -/

@[expose] public section

open PottsDiscontinuity.SixVertex
namespace PottsDiscontinuity.TorusTopology
open Torus TorusRC CorrLength
variable {N M : ℕ}

lemma periodicCoordinate_nat (hN : 0 < N) (i : Fin N) :
    periodicCoordinate hN i.val = i := by
  apply Fin.ext
  change (i.val % (N : ℤ)).toNat = i.val
  simp_all [Int.emod_eq_of_lt]

lemma periodicCoordinate_sub_one (hN : 0 < N) (z : ℤ) :
    periodicCoordinate hN (z-1) = prv (periodicCoordinate hN z) := by
  apply Fin.ext
  apply Int.ofNat.inj
  simp_all [Fin.coe_int_sub_eq_mod, periodicCoordinate_val]

/-- Canonical integer endpoint coordinates of an indexed primal diamond edge. -/
def edgeLiftRaw (e : Fin N × Fin M) (b : Bool) : ℤ × ℤ :=
  if b then
    (if checker e then e.1.val-1 else e.1.val, e.2.val-1)
  else (if checker e then e.1.val else e.1.val-1, e.2.val)

lemma edgeLiftRaw_even (e : Fin N × Fin M) (b : Bool) :
    Even ((edgeLiftRaw e b).1 + (edgeLiftRaw e b).2) := by
  grind [checker, edgeLiftRaw]

/-- A canonical lift of one endpoint, with no choice of path or representative. -/
def edgeLift (e : Fin N × Fin M) (b : Bool) : RotatedVertex :=
  ⟨edgeLiftRaw e b,edgeLiftRaw_even e b⟩

theorem edgeLift_adj (e : Fin N × Fin M) :
    rotatedLattice.Adj (edgeLift e false) (edgeLift e true) := by
  grind [rotatedLattice, edgeLift, edgeLiftRaw]

theorem edgeLift_index (hNp : 0 < N) (hMp : 0 < M) (e : Fin N × Fin M) :
    liftedEdgeIndex hNp hMp (edgeLift e false) (edgeLift e true) = e := by
  grind [liftedEdgeIndex, edgeLift, edgeLiftRaw, periodicCoordinate_nat]

theorem edgeLift_projects (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (e : Fin N × Fin M) (b : Bool) :
    liftedFaceVertex hN hM hNp hMp (edgeLift e b) = faceEndpoint hN hM true e b := by
  grind [liftedFaceVertex, edgeLift, edgeLiftRaw, faceEndpoint, faceEndpointRaw, periodicCoordinate_sub_one, periodicCoordinate_nat]

end PottsDiscontinuity.TorusTopology
