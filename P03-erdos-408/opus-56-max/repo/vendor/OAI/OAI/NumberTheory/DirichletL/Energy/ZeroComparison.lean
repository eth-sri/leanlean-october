module

public import OAI.NumberTheory.DirichletL.Energy.OriginalSource
public import OAI.NumberTheory.DirichletL.Moments.RetainedProfile

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentEnergyZeroComparison

open CenteredMomentCommonRadialData CenteredMomentEnergyOriginalSource CenteredMomentRetainedProfile CenteredMomentRetainedEnergy CenteredMomentAmplificationChildInput ConcretePrimeRowBridge CenteredMomentSecondHeightFamily CenteredMomentHeckeHeight

local notation "O" => HeckeFamily.O

variable {ι:Type*}[Fintype ι][DecidableEq ι]

section
variable (b : ℝ)

def smallScale :=1/(2*max 1 b)

lemma smallScale_pos:0<smallScale b:=by unfold smallScale;positivity

end

variable (s : Input ι)

def zeroData:CenteredMomentEligibleEnergy.Data ι := { s.toData with
  Y₁ := smallScale s.b₁
  Y₂ := s.X₁*s.X₂/smallScale s.b₁
  Y₁_pos := smallScale_pos _
  Y₂_pos := div_pos (mul_pos s.X₁_pos s.X₂_pos) (smallScale_pos _)
  same_product := by field_simp [ne_of_gt (smallScale_pos s.b₁)] }

variable (hz₁ : s.W₁ 0=0) (hz₂ : s.W₂ 0=0)

def zeroInput :=
  completeInput (zeroData s) hz₁ hz₂ s.ν_bound s.W_bound s.lower s.upper
    s.lower_pos s.lower_le s.upper_ge

omit [DecidableEq ι] in
@[simp] lemma zeroInput_volume:
    volume (zeroInput s hz₁ hz₂)=volume s:=rfl

omit [DecidableEq ι] in
lemma comparison_row_zero
    (R:Ideal O)(z:O):
    positiveSlotRow s.η (fixedBadMask*idealGenerator R) 1 z s.W₁ s.W₂ s.slots
      s.toData.coefficient s.P s.t (zeroInput s hz₁ hz₂).Y₁ (zeroInput s hz₁ hz₂).Y₂=0:=by
  unfold positiveSlotRow
  change _*(rowTwistedSum s.η (fixedBadMask*idealGenerator R) 1 z s.W₁ s.t (smallScale s.b₁)*_*_)=0
  rw [strict_subunit_rowTwistedSum_zero s.η (fixedBadMask*idealGenerator R) 1 z
    s.W₁ s.b₁ s.t (smallScale s.b₁) (smallScale_pos _) s.support₁ (by
        have hm:0<max 1 s.b₁:=zero_lt_one.trans_le (le_max_left _ _)
        unfold smallScale
        have hb:=le_max_right 1 s.b₁
        rw [div_mul_eq_mul_div,one_mul]
        exact (div_lt_iff₀ (mul_pos (by norm_num) hm)).mpr (by linarith))]
  simp
