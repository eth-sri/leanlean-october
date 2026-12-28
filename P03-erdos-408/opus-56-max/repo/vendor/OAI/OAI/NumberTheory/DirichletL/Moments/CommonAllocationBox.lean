module

public import OAI.NumberTheory.DirichletL.Moments.CommonAllocation
public import OAI.NumberTheory.DirichletL.Moments.FirstSectors

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentCommonAllocationBox

open CenteredMomentSupport CenteredMomentCommonSectors CenteredMomentFirstSectors IdealMobiusDivisorSum

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

variable (S : ι → Finset (Ideal O))

section
variable (C : Ideal O) (B : ι → Ideal O)

def sourceFiber  :=
  (Fintype.piFinset S).filter (fun v => ∀ i,supportExtract (v i) (primeSupport C)=B i)

def residualBoxes
    (hB : ∀ i,B i≠0)  :=
  Fintype.piFinset (fun i => (residualPool (B i) (hB i) (S i)).filter (IsCoprime C))

end

theorem sourceFiber_sum
    (hS : ∀ i,∀ I∈S i,I≠0) (C : Ideal O) (hC : C≠0)
    (B) (hB : ∀ i,B i≠0)
    (hBs : ∀ i,primeSupport (B i)⊆primeSupport C) (F : (ι → Ideal O) → ℂ) :
    ∑ v∈sourceFiber S C B,F v =
      ∑ u∈residualBoxes S C B hB,F (fun i => B i*u i) := by
  rw [← show (residualBoxes S C B hB).image (fun v i => B i*v i)=sourceFiber S C B by
      ext v
      constructor
      · intro hv
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
        have hui := Fintype.mem_piFinset.mp hu
        apply Finset.mem_filter.mpr
        constructor
        · apply Fintype.mem_piFinset.mpr
          intro i
          exact (mem_residualPool (B i) (hB i) (S i) _).mp (Finset.mem_filter.mp (hui i)).1
        · intro i
          have hp := Finset.mem_filter.mp (hui i)
          have hsrc := (mem_residualPool (B i) (hB i) (S i) _).mp hp.1
          have hu0 : u i≠0 := by grind
          rw [supportExtract_mul _ _ (hB i) hu0,supportExtract_of_subset _ (hB i) _ (hBs i),
            supportExtract_of_disjoint _ _ ((IdealCoprimeSieveOperator.primeSupport_disjoint_iff hC hu0).mpr hp.2).symm,mul_one]
      · intro hv
        obtain ⟨hv,hvB⟩ := Finset.mem_filter.mp hv
        have hvi := Fintype.mem_piFinset.mp hv
        let u := fun i => supportResidual (v i) (primeSupport C)
        have hi (i : ι) : B i*u i=v i := by
          rw [← hvB i]
          exact support_reconstruct _ (hS i _ (hvi i)) _
        refine Finset.mem_image.mpr ⟨u,?_,funext hi⟩
        apply Fintype.mem_piFinset.mpr
        intro i
        apply Finset.mem_filter.mpr
        constructor
        · apply (mem_residualPool (B i) (hB i) (S i) _).mpr
          grind
        · have hh := extracted_residual_coprime C (v i) (primeSupport C)
          rwa [supportExtract_of_subset C hC _ (Finset.Subset.refl _)] at hh,Finset.sum_image]
  intro u hu v hv he
  funext i
  exact mul_left_cancel₀ (hB i) (congrFun he i)
