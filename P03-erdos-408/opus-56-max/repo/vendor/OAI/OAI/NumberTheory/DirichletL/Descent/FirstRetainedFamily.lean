module

public import OAI.NumberTheory.DirichletL.Descent.FirstPhysicalFamily

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open SecondPassArithmetic

open scoped Classical

noncomputable section

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]

section
variable (p : ι→O) (labels : Finset (Ideal O)) (b : CubeCoordinates ι) (Y : ℝ)

def firstRetainedSource  :=
  labels.biUnion (fun f=> (nonzeroChildFrequencyBall
    (firstPhysicalMultiplier p b.support b.leftExponent b.rightExponent b.leftBit b.rightBit f) Y).image
      (fun h=>(f,h)))

theorem mem_firstRetainedSource
    (x) :
    x∈firstRetainedSource p labels b Y ↔ x.1∈labels ∧ x.2∈nonzeroChildFrequencyBall
      (firstPhysicalMultiplier p b.support b.leftExponent b.rightExponent b.leftBit b.rightBit x.1) Y := by
  rcases x with ⟨f,h⟩
  simp [firstRetainedSource]

end

theorem sum_firstRetainedSource {A } [AddCommMonoid A]
    (p) (labels) (b : CubeCoordinates ι) (Y) (H : Ideal O×O→A) :
    ∑ x∈firstRetainedSource p labels b Y,H x =
    ∑ f∈labels,∑ h∈nonzeroChildFrequencyBall
      (firstPhysicalMultiplier p b.support b.leftExponent b.rightExponent b.leftBit b.rightBit f) Y,H (f,h) := by
  unfold firstRetainedSource
  rw [Finset.sum_biUnion]
  · simp
  · intro f hf g hg hfg
    apply Finset.disjoint_left.mpr
    grind
