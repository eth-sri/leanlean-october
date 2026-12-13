module

public import HypoellipticAleksandrov.KineticAleksandrov.Geometry
public import HypoellipticAleksandrov.KineticAleksandrov.MovingKernel
public import HypoellipticAleksandrov.Parabolic.Geometry
public import HypoellipticAleksandrov.Geometry.KineticPointMeasure
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE Real
open Set

section
open MeasureTheory Parabolic
section
variable {d : ℕ} (a T : ℝ) (v₀ : Vec d) (R : ℝ)

/-- The open time strip with velocity constrained to a Euclidean ball. -/
def localStrip :
    Set (KineticPoint d) :=
  {P | a < P.time ∧ P.time < T ∧ P.velocity ∈ euclideanBall v₀ R}

/-- The closed time strip with velocity constrained to the closed ball. -/
def localClosedStrip :
    Set (KineticPoint d) :=
  {P | a ≤ P.time ∧ P.time ≤ T ∧ P.velocity ∈ closure (euclideanBall v₀ R)}

/-- Terminal and lateral velocity faces, including their common corner. -/
def localTrace :
    Set (KineticPoint d) :=
  {P | (P.time = T ∧ P.velocity ∈ closure (euclideanBall v₀ R)) ∨
    (a ≤ P.time ∧ P.time ≤ T ∧ P.velocity ∈ frontier (euclideanBall v₀ R))}

end

/-- A physical starting point whose velocity is valid for the ball evolution. -/
abbrev LocalBallStart {d : ℕ} (v₀ : Vec d) (R : ℝ) :=
  {P : KineticPoint d // P.velocity ∈ euclideanBall v₀ R}

section
variable {d : ℕ}

/-- The physical position slice through a spacetime point. -/
def physicalPositionSlice (u : KineticPoint d → ℝ) (P : KineticPoint d) :
    Vec d → ℝ := fun x => u ⟨P.time, x, P.velocity⟩

/-- The source kinetic increment based at the center velocity. -/
def kineticIncrement (P₀ P Q : KineticPoint d) : ℝ :=
  |P.time - Q.time| ^ (1 / 2 : ℝ) + vecEuclideanNorm (P.velocity - Q.velocity) +
    vecEuclideanNorm
      (P.position - Q.position - (P.time - Q.time) • P₀.velocity) ^ (1 / 3 : ℝ)

/-- Position displacement in the centered free-transport frame, with absolute exit data. -/
def exitCoordinates (P : KineticPoint d) (v₀ : Vec d)
    (Q : KineticPoint d) : Vec d × TimeVelocity d :=
  (Q.position - P.position - (Q.time - P.time) • v₀, (Q.time, Q.velocity))

/-- Fourier phase of the centered position coordinate, retaining exit time and velocity. -/
def exitPhase (ξ : Vec d) (Q : Vec d × TimeVelocity d) : ℂ :=
  Complex.exp (-Complex.I * (vecDot ξ Q.1 : ℂ))

/-- Parabolic time--velocity distance, with Euclidean velocity norm. -/
def parabolicDistance (z z' : TimeVelocity d) : ℝ :=
  |z.1 - z'.1| ^ (1 / 2 : ℝ) + vecEuclideanNorm (z.2 - z'.2)

/-- The open strip is open in the ordinary spacetime topology. -/
theorem isOpen_localStrip (a T : ℝ) (v₀ : Vec d) (R : ℝ) :
    IsOpen (localStrip a T v₀ R) :=
  (isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      ((isOpen_euclideanBall v₀ R).preimage continuous_velocity))

/-- The closed strip is closed in the ordinary spacetime topology. -/
theorem isClosed_localClosedStrip (a T : ℝ) (v₀ : Vec d) (R : ℝ) :
    IsClosed (localClosedStrip a T v₀ R) :=
  (isClosed_le continuous_const continuous_time).inter
    ((isClosed_le continuous_time continuous_const).inter
      (isClosed_closure.preimage continuous_velocity))

/-- The terminal/lateral trace is closed, including the terminal velocity corner. -/
theorem isClosed_localTrace (a T : ℝ) (v₀ : Vec d) (R : ℝ) :
    IsClosed (localTrace a T v₀ R) :=
  ((isClosed_eq continuous_time continuous_const).inter
    (isClosed_closure.preimage continuous_velocity)).union
    ((isClosed_le continuous_const continuous_time).inter
      ((isClosed_le continuous_time continuous_const).inter
        (isClosed_frontier.preimage continuous_velocity)))

/-- The source strip is a Borel set. -/
theorem measurableSet_localStrip (a T : ℝ) (v₀ : Vec d) (R : ℝ) :
    MeasurableSet (localStrip a T v₀ R) := (isOpen_localStrip a T v₀ R).measurableSet

/-- The exit trace is a Borel set. -/
theorem measurableSet_localTrace (a T : ℝ) (v₀ : Vec d) (R : ℝ) :
    MeasurableSet (localTrace a T v₀ R) := (isClosed_localTrace a T v₀ R).measurableSet

/-- Every open-strip point belongs to the closed strip. -/
theorem localStrip_subset_closed (a T : ℝ) (v₀ : Vec d) (R : ℝ) :
    localStrip a T v₀ R ⊆ localClosedStrip a T v₀ R := by
  intro P hP
  exact ⟨hP.1.le, hP.2.1.le, subset_closure hP.2.2⟩

/-- With ordered endpoints, both exit faces belong to the closed strip. -/
theorem localTrace_subset_closed {a T : ℝ} (haT : a ≤ T)
    (v₀ : Vec d) (R : ℝ) :
    localTrace a T v₀ R ⊆ localClosedStrip a T v₀ R := by
  intro P hP
  rcases hP with hP | hP
  · exact ⟨hP.1.symm ▸ haT, hP.1.le, hP.2⟩
  · exact ⟨hP.1, hP.2.1, frontier_subset_closure hP.2.2⟩

/-- A stationary moving domain is the original velocity ball. -/
@[simp] theorem movingDomain_ball_zero (v₀ : Vec d) (R t : ℝ) :
    movingDomain (euclideanBall v₀ R) (fun _ => 0) t = euclideanBall v₀ R :=
  translateSet_zero _

/-- Physical starting coordinates give a valid evolution state. -/
theorem ball_start_state_mem {v₀ : Vec d} {R : ℝ}
    (P : LocalBallStart v₀ R) :
    (P.1.velocity, P.1.position) ∈
      evolutionStateSet (euclideanBall v₀ R) (fun _ => 0) P.1.time := by
  exact ⟨(movingDomain_ball_zero v₀ R P.1.time).symm ▸ P.2, mem_univ _⟩

/-- A valid evolution state's first coordinate is its physical velocity. -/
theorem ball_state_velocity_mem {v₀ : Vec d} {R : ℝ} (t : ℝ)
    (w : EvolutionState (euclideanBall v₀ R) (fun _ => 0) t) :
    w.1.1 ∈ euclideanBall v₀ R := by
  have hw := w.2.1
  rw [movingDomain_ball_zero] at hw
  exact hw

/-- Convert a physical ball start to its (velocity, position) evolution state. -/
def ballStartState {v₀ : Vec d} {R : ℝ} (P : LocalBallStart v₀ R) :
    EvolutionState (euclideanBall v₀ R) (fun _ => 0) P.1.time :=
  ⟨(P.1.velocity, P.1.position), ball_start_state_mem P⟩

/-- Convert an evolution state at t to a physical point with valid velocity. -/
def ballStateStart {v₀ : Vec d} {R : ℝ} (t : ℝ)
    (w : EvolutionState (euclideanBall v₀ R) (fun _ => 0) t) :
    LocalBallStart v₀ R :=
  ⟨⟨t, w.1.2, w.1.1⟩, ball_state_velocity_mem t w⟩

/-- Exit coordinates depend continuously on the physical exit point. -/
theorem continuous_exitCoordinates (P : KineticPoint d) (v₀ : Vec d) :
    Continuous (exitCoordinates P v₀) :=
  ((continuous_position.sub continuous_const).sub
    ((continuous_time.sub continuous_const).smul continuous_const)).prodMk
    (continuous_time.prodMk continuous_velocity)
end

end

section
open HypoellipticAleksandrov
/-- Lateral velocities are at Euclidean distance at least one quarter radius
from every velocity in the inner three-quarter ball. -/
theorem ballExit_lateral_distance {d : ℕ} {R : ℝ} (hR : 0 < R)
    (v₀ v w : Vec d) (hv : v ∈ euclideanBall v₀ (3 * R / 4))
    (hw : w ∈ frontier (euclideanBall v₀ R)) :
    R / 4 ≤ vecEuclideanNorm (w - v) := by
  have hvn := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hv
  have hwn : R ≤ vecEuclideanNorm (w - v₀) := by
    apply le_of_not_gt
    intro h
    rw [(isOpen_euclideanBall v₀ R).frontier_eq] at hw
    exact hw.2 ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr h)
  have ht := vecEuclideanNorm_add_le (w - v) (v - v₀)
  rw [sub_add_sub_cancel] at ht
  linarith

/-- Some signed coordinate accounts for the Euclidean lateral distance. -/
theorem ballExit_lateral_coordinate {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (v₀ v w : Vec d) (hv : v ∈ euclideanBall v₀ (3 * R / 4))
    (hw : w ∈ frontier (euclideanBall v₀ R)) :
    ∃ i : Fin d, R / (4 * sqrt d) ≤ |w i - v i| := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hs := sqrt_pos.mpr hdR
  have hδ : 0 < R / (4 * sqrt d) := div_pos hR (by positivity)
  by_contra h
  push Not at h
  have hn : ‖w - v‖ < R / (4 * sqrt d) := by
    apply (pi_norm_lt_iff hδ).mpr
    intro i
    simpa using h i
  have he := vecEuclideanNorm_le_sqrt_natCast_mul_norm (w - v)
  have hm := mul_lt_mul_of_pos_left hn hs
  have hc : sqrt d * (R / (4 * sqrt d)) = R / 4 := by
    field_simp
  rw [hc] at hm
  exact (not_lt_of_ge (ballExit_lateral_distance hR v₀ v w hv hw)) (he.trans_lt hm)
end

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
