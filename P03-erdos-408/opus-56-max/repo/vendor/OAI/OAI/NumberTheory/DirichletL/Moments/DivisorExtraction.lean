module

public import OAI.NumberTheory.DirichletL.Moments.DivisorAllocation

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentDivisorExtraction

open IdealMobiusDivisorSum CenteredMomentDivisorAllocation

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]

variable (D : Ideal O) (s : Finset ι)

section
variable (a : Allocation D s) (i : ι)

def selectedPrimes  := Finset.univ.filter (fun P => i ∈ (a P).val)

def selectedDivisor : Ideal O :=
  ∏ P ∈ selectedPrimes D s a i, P

end

theorem selected_divides_factor (v)
    (a) (hn : allocationTerm D s v a ≠ 0)
    (P) (i) (hi : i ∈ (a P).val) : (P:Ideal O)∣v i := by
  have hfactor := (Finset.prod_ne_zero_iff.mp ((mul_ne_zero_iff.mp ((Finset.prod_ne_zero_iff.mp hn) P (Finset.mem_univ P))).2)) i hi
  grind

theorem selectedDivisor_ne_zero (a) (i) :
    selectedDivisor D s a i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun P _ => (support_prime P.property).ne_zero)
