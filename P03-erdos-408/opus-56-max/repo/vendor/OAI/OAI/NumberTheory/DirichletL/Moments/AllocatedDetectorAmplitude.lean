module

public import OAI.NumberTheory.DirichletL.Moments.AllocatedDetectorCapped
public import OAI.NumberTheory.DirichletL.Moments.EligibleEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude

open CenteredMomentEligibleEnergy CenteredMomentDivisorAllocation CenteredMomentDivisorRows

local notation "O" => HeckeFamily.O

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

variable (s : Data ι)

def amplitude (D:Ideal O)
    (a) (z:O) :=
  (Real.sqrt (s.X₁*s.X₂*∏i,s.P i):ℂ)⁻¹*
    allocatedRectangle s.η s.m s.A z s.t s.slots s.coefficient D a s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂

def slotControl :=
  (∏i,s.M i)* ∏i,max 1 (128*max 0 (s.hi i)*s.M i)

omit [DecidableEq ι] in
lemma slotControl_nonneg:0≤slotControl s:=by
  unfold slotControl
  exact mul_nonneg (Finset.prod_nonneg (fun i _=>(zero_le_one.trans (s.M_ge_one i))))
    (Finset.prod_nonneg (fun i _=>zero_le_one.trans (le_max_left _ _)))

omit [DecidableEq ι] in
lemma coefficient_support (i) (I:Ideal O) (hI:s.coefficient i I≠0):
    (Ideal.absNorm I:ℝ)≤max 0 (s.hi i)*s.P i :=(div_le_iff₀ (s.P_pos i)).mp ((s.support i (right_ne_zero_of_mul hI)).2.trans (le_max_right _ _))
