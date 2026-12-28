module

public import OAI.NumberTheory.DirichletL.Moments.DivisorWitness

public section

namespace OAI.SevenEighths.CenteredMomentDivisorActualBoundary

open CenteredMomentDivisorAllocation CenteredMomentDivisorRaw

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem selected_log_identity (D)
    (a)
    (v : ι → Ideal O) (hv : ∀ i,v i ≠ 0) (P) (hP : ∀ i,0 < P i) (Z) :
    Real.logb Z (selectedNorm D a*∏ i∈frozenIndices D a,(Ideal.absNorm (v i):ℝ)) =
      Real.logb Z (formalReductionFactor D a P)+
        ∑ i∈frozenIndices D a,Real.logb Z (Ideal.absNorm (v i) /P i) := by
  have hn (i : ι) : (Ideal.absNorm (v i):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (hv i))
  unfold formalReductionFactor
  rw [Real.logb_mul (selectedNorm_pos D a).ne' (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)),
    Real.logb_mul (selectedNorm_pos D a).ne' (Finset.prod_ne_zero_iff.mpr (fun i _ => (hP i).ne')),
    Real.logb_prod _ _ (fun i _ => hn i),Real.logb_prod _ _ (fun i _ => (hP i).ne')]
  simp_rw [Real.logb_div (hn _) (hP _).ne']
  simp
