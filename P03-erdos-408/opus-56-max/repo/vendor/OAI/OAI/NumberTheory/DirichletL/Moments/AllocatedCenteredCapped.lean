module

public import OAI.NumberTheory.DirichletL.Moments.RadialCenteredEnergy
public import OAI.NumberTheory.DirichletL.Moments.ExceptionalCappedAmplitude

public section

namespace OAI.SevenEighths.CenteredMomentAllocatedCenteredCapped

open CenteredMomentDivisorAllocation CenteredMomentDivisorRaw CenteredMomentDivisorExtraction CenteredMomentDivisorRectangle

local notation "O" => ActualEisensteinCubic.O

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

lemma allocated_lower (L:Ideal O) (a:Allocation L (Finset.univ:Finset (ι⊕Fin 2)))
    (P) (hP:∀i,1≤P i) (Z r X:ℝ) (hZ:0<Z) (hX:Z^r≤X) (j):
    Z^r/formalReductionFactor L a P≤X/(Ideal.absNorm (selectedPlain L a j):ℝ) :=by
  have hn:(0:ℝ)<Ideal.absNorm (selectedPlain L a j):=by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (selectedDivisor_ne_zero L Finset.univ a (Sum.inr j)))
  exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hZ.le _) hn
    (by
        have hN (k:Fin 2):(1:ℝ)≤Ideal.absNorm (selectedPlain L a k):=by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
            (selectedDivisor_ne_zero L Finset.univ a (Sum.inr k)))
        exact (show Ideal.absNorm (selectedPlain L a j) ≤selectedNorm L a by
            fin_cases j
            · exact le_mul_of_one_le_right (by positivity) (hN 1)
            · exact le_mul_of_one_le_left (by positivity) (hN 0)).trans (le_mul_of_one_le_right (selectedNorm_pos L a).le
          (Finset.one_le_prod₀ (fun i _=>hP i))))).trans (div_le_div_of_nonneg_right hX hn.le)
