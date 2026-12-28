module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationAllocationCost
public import OAI.NumberTheory.DirichletL.Moments.CommonRawScale

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentAmplificationAllocationScale

open CenteredMomentAmplificationAllocationCost CenteredMomentCommonAllocationSum CenteredMomentCommonProfile CenteredMomentSourceLiveColumn CenteredMomentCommonRawScale CenteredMomentAddedZeroUniform

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

variable (S : (ι ⊕ Fin 2) → Finset (Ideal O)) (P : Ideal O) (hP : P≠0) (k : ℕ) (hslot : ∀ i,∀ I∈S (Sum.inl i),I≠0 ∧ IsCoprime P I) (B : actualAllocations S (P^k))
include hP hslot

theorem all_slots_live : liveIndices (B : Tuple ι)=Finset.univ := by
  apply Finset.filter_eq_self.mpr
  intro i hi
  exact allocation_slot_one S P hP k hslot B i

theorem frozenCoefficient_norm_le (R : Ideal O)
    (ν : ι → Ideal O → ℂ) (Wslot) (scale) :
    ‖frozenCoefficient B (P^k) R ν Wslot scale‖≤1 := by
  rw [show frozenCoefficient B (P^k) R ν Wslot scale= if IsCoprime (P^k) R then 1 else 0 by
      unfold frozenCoefficient
      have he : Finset.univ.filter (fun i => B.val (Sum.inl i)≠1)=∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i hi
        exact not_not_intro (allocation_slot_one S P hP k hslot B i)
      grind]
  split_ifs <;> simp

theorem remainingRaw_exact (scale : ι → ℝ) (Traw : ℝ) :
    remainingRaw B Traw scale=(Traw*∏ i,scale i)/(Ideal.absNorm P:ℝ)^k := by
  have he := raw_scale_identity B ((allocation_data S (P^k) B (Finset.mem_filter.mp B.property).1).1) Traw scale
  rw [show rawReduction B scale=(Ideal.absNorm P:ℝ)^k by
      unfold rawReduction plainNorm frozenScale
      simp only [allocation_slot_one S P hP k hslot B,ite_true,Finset.prod_const_one,mul_one]
      rw [← Nat.cast_mul,← map_mul,allocation_plain_product S P hP k hslot B,map_pow,Nat.cast_pow]] at he
  exact (eq_div_iff (pow_ne_zero k (by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr hP))).mpr he
