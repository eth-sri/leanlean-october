module

public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedCapacityRadius
public import OAI.NumberTheory.DirichletL.Moments.SecondCapacitySourceShift
public import OAI.NumberTheory.DirichletL.Moments.AmplificationChildSourceCaps
public import OAI.NumberTheory.DirichletL.Energy.InputParentCapacity

public section

namespace OAI.SevenEighths.CenteredMomentFirstAmplifiedCapacitySource

open CenteredMomentSourceLiveColumn CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentCommonRawScale CenteredMomentAmplificationChildSourceCaps

local notation "O"=>HeckeFamily.O

variable {ι:Type*}[Fintype ι]

theorem frozen_reduction_log (s:Input ι)(C R:Ideal O)(B:actualAllocations s.pools C)
    (Z)(hZ:1<Z)(hne:frozenCoefficient B.val C R s.ν s.W s.P≠0):
    Real.logb Z (rawReduction B.val s.P)-Real.logb Z (C.absNorm:ℝ)≤
      - Fintype.card ι *Real.logb Z (min 1 s.lower) := by
  have hr:=rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos
  have ha := lt_min zero_lt_one s.lower_pos
  have hl:=Real.logb_le_logb_of_le hZ (mul_pos (pow_pos ha _) hr) ((actual_reduction_norm B.val (alloc_ne s C B) C R (allocation_product s C B)
        s.ν s.W s.P s.P_pos s.lower s.upper s.lower_pos s.slot_support hne).1)
  rw [Real.logb_mul (pow_pos ha _).ne' hr.ne',Real.logb_pow] at hl
  nlinarith
