module

public import OAI.NumberTheory.DirichletL.Moments.SecondSourceFrequency

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSecondRetainedRows

open HeckeFamily CanonicalQuadraticSieve ConcretePrimeRowBridge CenteredMomentSecondSectorFrequency CenteredMomentSecondSectorRetained CenteredMomentSectorLocalization CenteredMomentSecondCanonical CenteredMomentSecondCanonicalFrequency CenteredMomentSecondCanonicalNonunit CenteredMomentCanonicalFirst

local notation "O" => ActualEisensteinCubic.O

section
variable (R : ℝ) (A : O)

def retainedRows : Finset O := rowNormDisk (Nat.ceil (4*R/normValue A))

theorem retained_mem_rows (h : O) (hA : A≠0)
    (hh : retainedWeight R (normValue (A*h))≠0) : h∈retainedRows R A := by
  have he := retainedWeight_enclosure R _ hh
  apply mem_rowNormDisk.mpr
  constructor
  · have hn := normValue_pos h (right_ne_zero_of_mul (show A*h≠0 by
          intro hz
          have hn : normValue (A*h)=0 := by simp [hz,normValue]
          grind))
    unfold normValue at hn
    exact_mod_cast hn
  · have hb := (show normValue h≤4*R/normValue A by
        apply (le_div_iff₀ (normValue_pos A hA)).mpr
        simpa only [normValue_mul,mul_comm] using he.2).trans (Nat.le_ceil (4*R/normValue A))
    unfold normValue at hb
    exact_mod_cast hb

end

variable (η : Character) (t : ℝ) (S : Finset (Ideal O)) (β : Ideal O→ℂ) (C D : Ideal O) (hC : Supported C) (hD : Supported D)

theorem physical_sector_zero_of_weight
    (W) (K R) (j)
    (hj : retainedWeight R (normValue j)=0) :
    sectorFrequency η t S β C D hC hD (physicalKernel C D W K R) j=0 := by
  simp only [sectorFrequency,physicalKernel,hj,Complex.ofReal_zero,mul_zero,zero_mul,Finset.sum_const_zero]

theorem actual_GV_finite_rows
    (U) (W) (K R) :
    let A := commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
    (∑' h : O,if canonicalPartition C D U (nonunitFrequencyGenerator C D U*h) then
      sectorFrequency η t S β C D hC hD (physicalKernel C D W K R) (A*h) else 0)=
      ∑ h∈retainedRows R A,if canonicalPartition C D U (nonunitFrequencyGenerator C D U*h) then
        sectorFrequency η t S β C D hC hD (physicalKernel C D W K R) (A*h) else 0 := by
  dsimp only
  have hA := (mul_ne_zero (commonFrequencyGenerator_ne_zero C D hC) (nonunitFrequencyGenerator_ne_zero C D hC U))
  apply tsum_eq_sum
  grind [physical_sector_zero_of_weight, retained_mem_rows]
