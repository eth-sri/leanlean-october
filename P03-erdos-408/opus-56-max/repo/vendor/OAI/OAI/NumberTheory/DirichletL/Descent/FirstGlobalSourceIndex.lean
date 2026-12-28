module

public import OAI.NumberTheory.DirichletL.Descent.ReopenedPhysicalSplit
public import OAI.NumberTheory.DirichletL.Descent.FirstGlobalPush

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

open FirstPassCubeLabels SecondPassArithmetic

open scoped Classical

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]

abbrev FirstOriginalOuter (ι) := Σ _ : CubeCoordinates ι,Σ _ : Finset ι,Finset ι

section
variable (pool : Finset ι) (Q : Finset (ι→₀ℕ))

def firstOriginalOuter : Finset (FirstOriginalOuter ι) :=
  (reopenedCubeFamily Q).sigma (fun b=>(pool\b.support).powerset.sigma
    (fun C=>(C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit).powerset))

lemma mem_firstOriginalOuter (k) :
    k∈firstOriginalOuter pool Q ↔ k.1∈reopenedCubeFamily Q ∧ k.2.1∈(pool\k.1.support).powerset ∧
      k.2.2∈(k.2.1∪cubePrincipalSupport k.1.support k.1.leftExponent k.1.rightExponent k.1.leftBit k.1.rightBit).powerset := by
  simp [firstOriginalOuter]

end

lemma retained_cutoff_enlargement (E) (hE : E≠0) (R Y) (hRY : R≤Y) (f : O→ℂ) :
    ∑h∈(childFrequencyBall E R).erase 0,f h =
      ∑h∈nonzeroChildFrequencyBall E Y,(if h∈childFrequencyBall E R then (1:ℂ) else 0)*f h := by
  calc
    _=∑h∈(childFrequencyBall E R).erase 0,(if h∈childFrequencyBall E R then 1 else 0)*f h := by
      simp
    _=_ := Finset.sum_subset (by
        intro h hh
        rcases Finset.mem_erase.mp hh with ⟨hn,hm⟩
        exact Finset.mem_erase.mpr ⟨hn,(mem_childFrequencyBall E hE Y h).mpr
          (((mem_childFrequencyBall E hE R h).mp hm).trans hRY)⟩) (by
      intro h hh hn
      have hne := (Finset.mem_erase.mp hh).1
      grind)

variable (p : ι→O) [∀i,(Ideal.span {p i}).IsMaximal]

def firstOriginalWeight (β)
    (R : CubeCoordinates ι→Finset ι→Ideal O→Finset ι→ℝ)
    (k : FirstOriginalOuter ι) (x : Ideal O×O)  :=
  reopenedPairCoefficient β k.1 k.2.1 x.1 *
    UniqueFactorizationMonoid.moebius (∏i∈k.2.2,Ideal.span {p i}) *
    if x.2∈reopenedPhysicalCutoff p k.1 x.1 (R k.1 k.2.1 x.1) k.2.2 then 1 else 0
