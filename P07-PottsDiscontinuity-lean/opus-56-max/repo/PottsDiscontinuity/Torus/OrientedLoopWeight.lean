module

public import PottsDiscontinuity.Torus.CorrectedRCWeight
public import PottsDiscontinuity.Torus.LoopRotationNumber
public import PottsDiscontinuity.Torus.OrientationEquiv
public import PottsDiscontinuity.Torus.Parameters
public import PottsDiscontinuity.TorusLoops.WindingClusterCount
public import PottsDiscontinuity.TorusTopology.LoopTurning

/-!
# Turning weights of oriented loop configurations

The source weight is the exponential of the sum of oriented loop turns. The two
homological turning classifications are explicit premises here; they are proved in
`TorusTopology/ZeroWindingTurning.lean` and `TorusTopology/NonzeroWindingTurning.lean`
and discharged in `Torus/Corollary313Final.lean`. No theorem in this file claims them.
-/

@[expose] public section

open Finset PottsDiscontinuity.SixVertex
open PottsDiscontinuity.TorusLoops
open Classical

namespace PottsDiscontinuity.Torus

variable {N M : ℕ}

/-- Product of the exponential full-turn weights of all oriented loops. -/
noncomputable def orientedLoopWeight (lam : ℝ) (ω : ArrowConfig N M)
    (s : Smoothing N M) (h : CompatibleConfig ω s) : ℝ :=
  ∏ q : DirectedLoop ω s h, Real.exp (lam * (loopRotationNumber ω s h q : ℤ))

/-- Loop-factor product for an explicit Boolean choice of each canonical loop direction. -/
noncomputable def chosenLoopWeight (lam : ℝ) (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (F : Loop hN hM (rcSmoothing A) → Bool) : ℝ :=
  ∏ q : Loop hN hM (rcSmoothing A),
    Real.exp (lam * (if F q then
      loopRotationNumber (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM (rcSmoothing A)) q else
      -loopRotationNumber (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM (rcSmoothing A)) q : ℤ))

/-- The exponential loop weight agrees with the local turn product. -/
theorem orientedLoopWeight_eq_smoothingWeight (lam : ℝ) (ω : ArrowConfig N M)
    (s : Smoothing N M) (h : CompatibleConfig ω s) :
    orientedLoopWeight lam ω s h = smoothingWeight lam ω s := by
  unfold orientedLoopWeight
  rw [← Real.exp_sum]
  have hsum :
      (∑ q : DirectedLoop ω s h,
        lam * (loopRotationNumber ω s h q : ℤ)) =
      lam / 4 * (∑ q : DirectedLoop ω s h, (loopTurn ω s h q : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [loopTurn_eq_four_mul_rotationNumber]
    push_cast
    ring
  rw [hsum]
  have hturn :
      (∑ q : DirectedLoop ω s h, (loopTurn ω s h q : ℤ) : ℝ) =
        (totalQuarterTurn ω s : ℝ) := by
    exact_mod_cast (sum_loopTurn ω s h)
  rw [hturn]
  exact (smoothingWeight_eq_exp h lam).symm

/-- Reorientation identifies the cyclic-loop weight with the Boolean loop-factor product. -/
theorem orientedLoopWeight_eq_chosenLoopWeight (lam : ℝ) (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (ω : ArrowConfig N M)
    (h : CompatibleConfig ω (rcSmoothing A)) :
    orientedLoopWeight lam ω (rcSmoothing A) h =
      chosenLoopWeight lam hN hM A
        (loopOrientation (checkerArrows N M) (rcSmoothing A)
          (checkerArrows_compatible hN hM (rcSmoothing A)) ω h) := by
  classical
  let e := loopReorientEquiv (checkerArrows N M) ω (rcSmoothing A)
    (checkerArrows_compatible hN hM (rcSmoothing A)) h
  unfold orientedLoopWeight chosenLoopWeight
  rw [← e.prod_comp]
  apply Finset.prod_congr rfl
  intro q _
  rw [loopRotationNumber_reorient]

/-- A failed compatibility condition forces a zero local product because one vertex
has no allowed smoothing. -/
theorem smoothingWeight_eq_zero_of_not_compatible (lam : ℝ) (ω : ArrowConfig N M)
    (s : Smoothing N M) (h : ¬ CompatibleConfig ω s) : smoothingWeight lam ω s = 0 := by
  classical
  obtain ⟨v, hv⟩ := not_forall.mp h
  unfold smoothingWeight
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  simp [turnWeight, hv]

/-- A smoothing contributes the sum of its compatible oriented-loop weights to the
six-vertex smoothing expansion. Incompatible arrow/smoothing pairs have zero local weight. -/
theorem sum_compatibleOrientedLoopWeight_eq_sum_smoothingWeight (lam : ℝ)
    (s : Smoothing N M) :
    (∑ x : {ω : ArrowConfig N M // CompatibleConfig ω s},
      orientedLoopWeight lam x.val s x.property) =
      ∑ ω : ArrowConfig N M, smoothingWeight lam ω s := by
  classical
  have hsub :
      (∑ x : {ω : ArrowConfig N M // CompatibleConfig ω s}, smoothingWeight lam x.val s) =
        ∑ ω : ArrowConfig N M, smoothingWeight lam ω s := by
    rw [← Finset.sum_subtype
      (Finset.univ.filter fun ω : ArrowConfig N M => CompatibleConfig ω s)
      (by intro ω; simp) (fun ω => smoothingWeight lam ω s)]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hc : CompatibleConfig ω s
    · simp [hc]
    · simp [hc, smoothingWeight_eq_zero_of_not_compatible lam ω s hc]
  calc
    _ = ∑ x : {ω : ArrowConfig N M // CompatibleConfig ω s}, smoothingWeight lam x.val s := by
      apply Fintype.sum_congr
      intro x
      exact orientedLoopWeight_eq_smoothingWeight lam x.val s x.property
    _ = _ := hsub

end PottsDiscontinuity.Torus
