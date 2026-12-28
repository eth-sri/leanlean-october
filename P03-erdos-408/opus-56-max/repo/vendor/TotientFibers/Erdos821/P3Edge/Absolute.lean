module

public import Erdos821.P3Edge.CoeffBound
public import Erdos821.P3Edge.NormOsc
public import Erdos821.P3Edge.LargeX

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (r : MemoryParameters F) (z : P.MemoryState (J + F.ell))

lemma memoryWeight_pos :
    0 < P.memoryWeight r.v z := by
  unfold PrimeGroups.memoryWeight
  exact pow_pos (lt_trans zero_lt_one r.v_gt) _

lemma memoryWeight_nonneg :
    0 ≤ P.memoryWeight r.v z :=
  (memoryWeight_pos r z).le

end

lemma norm_cast_absolute (A : Model F P J m) (n) (rho theta)
    (i) (s t) :
    ‖(absoluteMemoryEdgeKernel A n rho theta i .all s t : ℂ)‖ =
      absoluteMemoryEdgeKernel A n rho theta i .all s t := by
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by
        unfold absoluteMemoryEdgeKernel
        apply mul_nonneg (edgeSymmetryFactor_nonneg P _)
        positivity)]
