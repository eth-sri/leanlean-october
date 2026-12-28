module

public import PottsDiscontinuity.Torus.LoopTurnDivisibility
public import PottsDiscontinuity.TorusTopology.LoopLiftProjection

/-! A lattice embedding of the lifted smoothed loops. Rotating edge midpoints
through minus 45 degrees gives ordinary integer square-lattice vertices. -/

@[expose] public section

open PottsDiscontinuity.SixVertex
namespace PottsDiscontinuity.TorusTopology
open Torus TorusLoops TorusRC
variable {N M : ℕ}

/-- Unit vector along a port in the original medial coordinates. -/
def portVector : Port → ℤ × ℤ
  | .west => (-1,0)
  | .east => (1,0)
  | .south => (0,-1)
  | .north => (0,1)

/-- Integer coordinates of an edge midpoint after rotation and rescaling.
The fixed translation removes the half-integer offsets. -/
def rotatedMidpoint (z : ℤ × ℤ) : Port → ℤ × ℤ
  | .west => (z.1+z.2-1,z.2-z.1+1)
  | .east => (z.1+z.2,z.2-z.1)
  | .south => (z.1+z.2-1,z.2-z.1)
  | .north => (z.1+z.2,z.2-z.1+1)

/-- Midpoints identify precisely the two orientations of a geometric edge. -/
lemma rotatedMidpoint_eq_iff (z w : ℤ × ℤ) (p r : Port) :
    rotatedMidpoint z p = rotatedMidpoint w r ↔
      (z = w ∧ p = r) ∨ (w = z + portVector p ∧ r = oppositePort p) := by
  rcases z with ⟨x,y⟩
  rcases w with ⟨a,b⟩
  cases p <;> cases r <;>
    simp [rotatedMidpoint,portVector,oppositePort,Prod.ext_iff] <;> omega

/-- Direction of the segment joining consecutive edge midpoints. -/
def midpointStepPort : Bool → Port → Port
  | false,.east | false,.north => .east
  | false,.west | false,.south => .west
  | true,.east | true,.south => .south
  | true,.west | true,.north => .north

lemma rotatedMidpoint_step (z : ℤ × ℤ) (p : Port) (b : Bool) :
    rotatedMidpoint (z + portVector p) (pairedPort b (oppositePort p)) =
      rotatedMidpoint z p + portVector (midpointStepPort b p) := by
  rcases z with ⟨x,y⟩
  cases p <;> cases b <;>
    simp [rotatedMidpoint,portVector,pairedPort,oppositePort,midpointStepPort,Prod.ext_iff] <;>
    omega

/-- The actual lifted midpoint at time n in the actual directed orbit. -/
noncomputable def loopMidpointPosition (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) (n : ℕ) : ℤ × ℤ :=
  rotatedMidpoint (loopLiftPosition ω s h d n) ((directedStep ω s h)^[n] d).val.2

end PottsDiscontinuity.TorusTopology
