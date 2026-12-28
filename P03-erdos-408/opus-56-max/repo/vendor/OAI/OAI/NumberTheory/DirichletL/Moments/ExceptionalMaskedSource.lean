module

public import OAI.NumberTheory.DirichletL.Moments.ExceptionalWholeSource
public import OAI.NumberTheory.DirichletL.Moments.SourceRectangleEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentExceptionalMaskedSource

open CenteredMomentEligibleEnergy CenteredMomentDivisorRowEnergy CenteredMomentActiveAllocation CenteredMomentAllocatedDetectorAmplitude

local notation "O" => HeckeFamily.O

universe u

variable {ι κ:Type u} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (s : Data ι)

section
variable (D : Ideal O)

def maskedAmplitude(z:O) :=
  (Real.sqrt (s.X₁*s.X₂*∏i,s.P i):ℂ)⁻¹*
    maskedRectangle s.η s.m s.A z s.t s.slots s.coefficient D s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂

theorem maskedAmplitude_eq(hD:Squarefree D)(z):
    maskedAmplitude s D z=∑a∈s.toSource.active D,amplitude s D a z :=by
  unfold maskedAmplitude
  rw [show maskedRectangle s.η s.m s.A z s.t s.slots s.coefficient D s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂= ∑a∈activeAllocations s.η s.m s.A s.t s.slots s.coefficient D s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂, OAI.SevenEighths.CenteredMomentDivisorRows.allocatedRectangle s.η s.m s.A z s.t s.slots s.coefficient D a s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ by
      unfold maskedRectangle
      rw [CenteredMomentDivisorFullMask.full_mask_eq_allocated_rectangles s.η s.m s.A z s.t s.slots s.coefficient D hD
        s.W₁ s.W₂ s.b₁ s.b₂ s.X₁ s.X₂ s.Y₁ s.Y₂ s.support₁ s.support₂ s.X₁_pos s.X₂_pos s.Y₁_pos s.Y₂_pos]
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun a _ ha=>inactive_zero s.η s.m s.A s.t s.slots s.coefficient D
        s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ a ha z),Finset.mul_sum]
  rfl

end

theorem paired_masked_le(v:Data κ)(D)(hD:Squarefree D)(rows):
    ∑z∈rows,‖maskedAmplitude s D z‖*‖maskedAmplitude v D z‖ ≤
      ∑a∈s.toSource.active D,∑b∈v.toSource.active D,
        ∑z∈rows,‖amplitude s D a z‖*‖amplitude v D b z‖ :=by
  calc
    _≤∑z∈rows,(∑a∈s.toSource.active D,‖amplitude s D a z‖)*
        ∑b∈v.toSource.active D,‖amplitude v D b z‖ :=by
      apply Finset.sum_le_sum
      intro z hz
      rw [maskedAmplitude_eq s D hD,maskedAmplitude_eq v D hD]
      exact mul_le_mul (norm_sum_le _ _) (norm_sum_le _ _) (norm_nonneg _)
        (Finset.sum_nonneg (fun a _=>norm_nonneg _))
    _=_:=by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s:=rows) (t:=s.toSource.active D)]
      exact Finset.sum_comm
