module

public import OAI.NumberTheory.DirichletL.Moments.SourceLiveColumn

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentAllocationCost

open CenteredMomentCommonAllocationSum CenteredMomentSourceLiveColumn CenteredMomentAddedZeroUniform

local notation "O" => ActualEisensteinCubic.O

theorem actualAllocations_uniform_small_power (N) (ε : ℝ) (hε : 0<ε) :
    ∃ D : ℝ,0<D ∧ ∀ {ι : Type*} [Fintype ι],Fintype.card ι≤N →
      ∀ (S : ι → Finset (Ideal O)) (C : Ideal O),C≠0 →
        (actualAllocations S C).card ≤D* Ideal.absNorm C ^ε := by
  let δ := ε/(N+1)
  have hδ : 0<δ := by positivity
  obtain ⟨D,hD,hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power δ hδ
  refine ⟨(1+D)^(N+1),by positivity,?_⟩
  intro ι _ hn S C hC
  have hd : δ*(N+1:ℕ)=ε := by
    grind
  calc
    _ ≤ ((IdealMobiusDivisorSum.idealDivisors C).card:ℝ)^Fintype.card ι := by
      exact_mod_cast actualAllocations_card S C hC
    _ ≤ ((1+D)*(Ideal.absNorm C:ℝ)^δ)^Fintype.card ι := by
      apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ _
      exact (hdiv C hC).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ ≤ ((1+D)*(Ideal.absNorm C:ℝ)^δ)^(N+1) := pow_le_pow_right₀ (by nlinarith [Real.one_le_rpow (show (1:ℝ)≤Ideal.absNorm C by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hC)) hδ.le]) (by omega)
    _ = _ := by rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg _),hd]

theorem frozenCoefficient_norm {ι } [Fintype ι]
    (B) (C R) (ν)
    (Wslot) (P M : ι → ℝ)
    (hν : ∀ i I,‖ν i I‖≤1) (hW : ∀ i x,‖Wslot i x‖≤M i)
    (hM : ∀ i,1≤M i) :
    ‖frozenCoefficient B C R ν Wslot P‖≤∏ i,M i := by
  unfold frozenCoefficient
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (by split_ifs <;> simp)).trans
  rw [norm_prod]
  calc
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
      intro i hi
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hν i _)).trans (hW i _)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun i _ => zero_le_one.trans (hM i)) (fun i _ _ => hM i)
