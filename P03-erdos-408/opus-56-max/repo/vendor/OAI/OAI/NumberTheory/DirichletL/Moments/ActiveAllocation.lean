module

public import OAI.NumberTheory.DirichletL.Moments.DivisorRetained
public import OAI.NumberTheory.DirichletL.Moments.DivisorActualBoundary

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentActiveAllocation

open HeckeFamily CenteredMomentDivisorAllocation CenteredMomentDivisorRows CenteredMomentDivisorRaw CenteredMomentSlotRatios CenteredMomentDivisorActualBoundary

local notation "O" => ActualEisensteinCubic.O

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

variable (η : Character) (m A : O) (t : ℝ)

section
variable (S : ι→Finset (Ideal O)) (β : ι→Ideal O→ℂ) (D : Ideal O) (W₁ W₂ : ℝ→ℂ) (X₁ X₂ Y₁ Y₂ : ℝ)

def activeAllocations  :=
  Finset.univ.filter (fun a=>∃z,allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂≠0)

theorem inactive_zero
    (a)
    (ha:a∉activeAllocations η m A t S β D W₁ W₂ X₁ X₂ Y₁ Y₂) (z) :
    allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂=0 := by
  by_contra hn
  exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hn⟩)

end

theorem active_formal_boundary
    (S) (hS : ∀ i,∀ I∈S i,Prime I)
    (ν : ι → Ideal O → ℂ) (W : ι → ℝ → ℂ) (lo hi P : ι → ℝ)
    (hlo : ∀ i,0 < lo i) (hP : ∀ i,0 < P i)
    (hW : ∀ i,Function.support (W i) ⊆ Set.Icc (lo i) (hi i))
    (D) (hD : Squarefree D)
    (a)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂ Z) (hZ : 1 < Z)
    (hactive : a∈activeAllocations η m A t S
      (fun i I => ν i I*W i ((Ideal.absNorm I:ℝ)/P i)) D W₁ W₂ X₁ X₂ Y₁ Y₂) :
    Real.logb Z (Ideal.absNorm D:ℝ) ≤ Real.logb Z (formalReductionFactor D a P)+
      (∑ i,logWindow (lo i) (hi i))/Real.log Z := by
  obtain ⟨z,hz⟩:=(Finset.mem_filter.mp hactive).2
  obtain ⟨v,I,J,ha,hβ,hrect⟩ := OAI.SevenEighths.CenteredMomentDivisorWitness.allocated_nonzero_witness η m A z t S (fun _i _I => ν _i _I * W _i (↑(Ideal.absNorm _I) / P _i)) D a
    W₁ W₂ X₁ X₂ Y₁ Y₂ hz
  have hv (i : ι) : (v i:Ideal O) ≠ 0 := (hS i (v i) (v i).property).ne_zero
  have hl := Real.logb_le_logb_of_le hZ (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD.ne_zero)) (OAI.SevenEighths.CenteredMomentDivisorWitness.actualExtracted_norm_boundary D hD a (fun i => v i) hv I J ha)
  rw [selected_log_identity D a _ hv P hP Z] at hl
  have hr : |∑ i∈frozenIndices D a,Real.logb Z (Ideal.absNorm (v i:Ideal O) /P i)| ≤
      (∑ i,logWindow (lo i) (hi i))/Real.log Z := by
    apply frozen_subset_ratio_bound (ι := ι) Finset.univ (frozenIndices D a) (Finset.subset_univ _)
      W lo hi P (fun i => (v i)) Z hZ
    · grind
    · grind
    grind
  grind
