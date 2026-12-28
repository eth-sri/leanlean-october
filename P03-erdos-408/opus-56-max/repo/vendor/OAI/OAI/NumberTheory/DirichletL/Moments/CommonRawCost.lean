module

public import OAI.NumberTheory.DirichletL.Moments.CommonRawScale

public section

namespace OAI.SevenEighths.CenteredMomentCommonRawCost

open CenteredMomentCommonRawScale CenteredMomentAllocationCost CenteredMomentSourceLiveColumn CenteredMomentAddedZeroUniform

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

theorem frozen_normalized_cost (B) (hB : ∀ i,B i≠0) (C R) (hC : C≠0)
    (hprod : finiteTupleProduct B=C) (ν)
    (Wslot) (P M : ι → ℝ) (hP : ∀ i,0<P i)
    (hν : ∀ i I,‖ν i I‖≤1) (hWnorm : ∀ i x,‖Wslot i x‖≤M i) (hM : ∀ i,1≤M i)
    (a b) (ha : 0<a) (hW : ∀ i,Function.support (Wslot i)⊆Set.Icc a b) :
    ‖frozenCoefficient B C R ν Wslot P‖^2/rawReduction B P≤
      (∏ i,M i)^2* max 1 b ^Fintype.card ι /(Ideal.absNorm C:ℝ) := by
  have hR := rawReduction_pos B hB P hP
  by_cases hz : frozenCoefficient B C R ν Wslot P=0
  · rw [hz,norm_zero,zero_pow (by decide),zero_div]
    positivity
  · have hh := (actual_reduction_norm B hB C R hprod ν Wslot P hP a b ha hW hz).2
    calc
      _ ≤ _ :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (frozenCoefficient_norm B C R ν Wslot P M hν hWnorm hM) _) hR.le
      _ = _ := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (show 1/rawReduction B P≤ max 1 b ^Fintype.card ι/ Ideal.absNorm C by
            apply (div_le_div_iff₀ hR (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hC))).mpr
            linarith) (sq_nonneg _)
      _ = _ := by ring
