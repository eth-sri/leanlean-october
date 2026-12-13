module

public import OAI.NumberTheory.DirichletL.Moments.SourceAllocationEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAllocationCost
open scoped Classical
open CenteredMomentCommonAllocationSum CenteredMomentSourceLiveColumn
open CenteredMomentAddedZeroUniform

theorem actualAllocations_uniform_small_power (N : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ D : ℝ,0<D ∧ ∀ {ι : Type*} [Fintype ι],Fintype.card ι≤N →
      ∀ (S : ι → EisIdeals) (C : EisIdeal),C≠0 →
        (actualAllocations S C |>.card:ℝ)≤D*𝒩 C^ε := by
  let δ := ε/(N+1:ℕ)
  have hδ : 0<δ := by dsimp [δ];positivity
  obtain ⟨D,hD,hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power δ hδ
  refine ⟨(1+D)^(N+1),by positivity,?_⟩
  intro ι _ hn S C hC
  have hNC : (1:ℝ)≤Ideal.absNorm C := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hC
  have hb : 1≤(1+D)*𝒩 C^δ := by
    nlinarith [Real.one_le_rpow hNC hδ.le]
  have hd : δ*(N+1:ℕ)=ε := by
    dsimp only [δ]
    field_simp
  calc
    _ ≤ (IdealMobiusDivisorSum.idealDivisors C |>.card:ℝ)^Fintype.card ι := by
      exact_mod_cast actualAllocations_card S C hC
    _ ≤ ((1+D)*𝒩 C^δ)^(N+1) :=
      le_trans (by
      apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ _
      exact hdiv C hC |>.trans <| mul_le_mul_of_nonneg_right (by linarith) <| by positivity) <| pow_le_pow_right₀ hb <| by omega
    _ = _ := by rw [mul_pow,←Real.rpow_mul_natCast <| Nat.cast_nonneg _,hd]

theorem frozenCoefficient_norm {ι : Type*} [Fintype ι]
    (B : Tuple ι) (C R : EisIdeal) (ν : ι → EisIdeal → ℂ)
    (Wslot : ι → ℝ → ℂ) (P M : ι → ℝ)
    (hν : ∀ i I,‖ν i I‖≤1) (hW : ∀ i x,‖Wslot i x‖≤M i)
    (hM : ∀ i,1≤M i) :
    ‖frozenCoefficient B C R ν Wslot P‖≤∏ i,M i := by
  unfold frozenCoefficient
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _) (by split_ifs <;> simp) |>.trans
  rw [norm_prod]
  exact le_trans (by
      apply Finset.prod_le_prod₀ fun i _ => norm_nonneg _
      intro i hi
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hν i _) |>.trans <| hW i _)
    <| Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun i _ => zero_le_one.trans <| hM i) fun i _ _ => hM i

end OAI.SevenEighths.CenteredMomentAllocationCost

namespace OAI.SevenEighths.CenteredMomentCommonRawScale
open scoped Classical
open CenteredMomentCommonProfile CenteredMomentSourceLiveColumn CenteredMomentAddedZeroUniform
variable {ι : Type*} [Fintype ι]

variable (B : Tuple ι)

def frozenScale (P : ι → ℝ) (i : ι) : ℝ :=
  if B (Sum.inl i)=1 then 1 else P i

def plainNorm : ℝ :=
  𝒩 (B <| Sum.inr 0)*Ideal.absNorm (B <| Sum.inr 1)

def rawReduction (P : ι → ℝ) : ℝ := plainNorm B*∏ i,frozenScale B P i

def remainingRaw (T : ℝ) (P : ι → ℝ) : ℝ :=
  T/plainNorm B*∏ i : liveIndices B,P i

omit [Fintype ι] in
theorem plainNorm_pos (hB : ∀ i,B i≠0) : 0<plainNorm B := by
  unfold plainNorm
  apply mul_pos <;> exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| hB _

section
variable (hB : ∀ i,B i≠0) (P : ι → ℝ) (hP : ∀ i,0<P i)
include hP

omit [Fintype ι] in
theorem frozenScale_pos (i : ι) :
    0<frozenScale B P i := by
  unfold frozenScale
  split_ifs
  · exact zero_lt_one
  · exact hP i

include hB in
theorem rawReduction_pos :
    0<rawReduction B P := mul_pos (plainNorm_pos B hB) <| Finset.prod_pos fun i _ => frozenScale_pos B P hP i

end

theorem slot_scale_split (P : ι → ℝ) :
    (∏ i,frozenScale B P i)*(∏ i : liveIndices B,P i)=∏ i,P i := by
  rw [Finset.prod_coe_sort (liveIndices B) P,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => B (Sum.inl i)=1) P]
  unfold frozenScale liveIndices
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one,one_mul]
  ring

theorem raw_scale_identity (hB : ∀ i,B i≠0) (T : ℝ) (P : ι → ℝ) :
    remainingRaw B T P*rawReduction B P=T*∏ i,P i := by
  unfold remainingRaw rawReduction
  trans T*((∏ i,frozenScale B P i)*(∏ i : liveIndices B,P i))
  · field_simp [plainNorm_pos B hB |>.ne']
  · rw [slot_scale_split B P]

theorem remainingRaw_source (_hB : ∀ i,B i≠0)
    (B₁ B₂ : EisIdeal) (_hB₁ : B₁≠0) (_hB₂ : B₂≠0) (T : ℝ) (P : ι → ℝ) :
    remainingRaw B (T/(𝒩 B₁*Ideal.absNorm B₂)) P=
      T/(𝒩 (B₁*B (Sum.inr 0))*Ideal.absNorm (B₂*B (Sum.inr 1)))*
        ∏ i : liveIndices B,P i := by
  unfold remainingRaw plainNorm
  simp only [map_mul,Nat.cast_mul]
  ring

theorem product_norm :
    𝒩 (finiteTupleProduct B)=plainNorm B*∏ i,𝒩 (B <| Sum.inl i) := by
  simp only [finiteTupleProduct,Fintype.prod_sum_type,Fin.prod_univ_two,map_mul,map_prod,
    Nat.cast_mul,Nat.cast_prod,plainNorm]
  ring

variable (hB : ∀ i,B i≠0) (C R : EisIdeal) (hprod : finiteTupleProduct B=C) (ν : ι → EisIdeal → ℂ)
  (Wslot : ι → ℝ → ℂ) (P : ι → ℝ) (hP : ∀ i,0<P i) (a b : ℝ) (ha : 0<a)
  (hW : ∀ i,Function.support (Wslot i)⊆Set.Icc a b) (hne : frozenCoefficient B C R ν Wslot P≠0)
include hne

theorem frozen_window_ne_zero (i : ι) (hi : B (Sum.inl i)≠1) :
    Wslot i (𝒩 (B <| Sum.inl i)/P i)≠0 := by
  have hx := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1 i <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  exact mul_ne_zero_iff.mp hx |>.2

include hB hprod hP ha hW in
theorem actual_reduction_norm :
    min 1 a^Fintype.card ι*rawReduction B P≤𝒩 C ∧
      𝒩 C≤max 1 b^Fintype.card ι*rawReduction B P := by
  have hi (i : ι) : min 1 a*frozenScale B P i≤𝒩 (B <| Sum.inl i) ∧
      𝒩 (B <| Sum.inl i)≤max 1 b*frozenScale B P i := by
    by_cases h : B (Sum.inl i)=1
    · simp only [frozenScale,h,ite_true,map_one,Nat.cast_one,mul_one]
      simp
    · have hs := hW i <| frozen_window_ne_zero B C R ν Wslot P hne i h
      rw [frozenScale,ite_eq_right h]
      exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hP i).le)
          <| le_div_iff₀ (hP i) |>.mp hs.1,
        le_trans (div_le_iff₀ (hP i) |>.mp hs.2)
          <| mul_le_mul_of_nonneg_right (le_max_right _ _) (hP i).le⟩
  rw [←hprod,product_norm]
  constructor
  · have hh := Finset.prod_le_prod₀ (s:=Finset.univ)
      (fun i _ => mul_nonneg (le_of_lt <| lt_min zero_lt_one ha) (frozenScale_pos B P hP i).le)
      fun i _ => hi i |>.1
    simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] at hh
    simpa only [rawReduction,mul_left_comm,mul_assoc] using (mul_le_mul_of_nonneg_left hh (plainNorm_pos B hB).le)
  · have hh := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => Nat.cast_nonneg <| Ideal.absNorm <| B <| Sum.inl i)
      fun i _ => hi i |>.2
    simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] at hh
    simpa only [rawReduction,mul_left_comm,mul_assoc] using (mul_le_mul_of_nonneg_left hh (plainNorm_pos B hB).le)

end OAI.SevenEighths.CenteredMomentCommonRawScale

namespace OAI.SevenEighths.CenteredMomentCommonRawCost
open scoped Classical
open CenteredMomentCommonRawScale CenteredMomentAllocationCost CenteredMomentSourceLiveColumn
open CenteredMomentAddedZeroUniform
variable {ι : Type*} [Fintype ι]

theorem frozen_normalized_cost (B : Tuple ι) (hB : ∀ i,B i≠0) (C R : EisIdeal) (hC : C≠0)
    (hprod : finiteTupleProduct B=C) (ν : ι → EisIdeal → ℂ)
    (Wslot : ι → ℝ → ℂ) (P M : ι → ℝ) (hP : ∀ i,0<P i)
    (hν : ∀ i I,‖ν i I‖≤1) (hWnorm : ∀ i x,‖Wslot i x‖≤M i) (hM : ∀ i,1≤M i)
    (a b : ℝ) (ha : 0<a) (hW : ∀ i,Function.support (Wslot i)⊆Set.Icc a b) :
    ‖frozenCoefficient B C R ν Wslot P‖^2/rawReduction B P≤
      (∏ i,M i)^2*max 1 b^Fintype.card ι/𝒩 C := by
  have hN : (0:ℝ)<Ideal.absNorm C := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hC
  have hR := rawReduction_pos B hB P hP
  by_cases hz : frozenCoefficient B C R ν Wslot P=0
  · rw [hz,norm_zero,zero_pow (by decide : 2≠0),zero_div]
    positivity
  · have hm := frozenCoefficient_norm B C R ν Wslot P M hν hWnorm hM
    have hi : (1:ℝ)/rawReduction B P≤max 1 b^Fintype.card ι/𝒩 C := by
      apply div_le_div_iff₀ hR hN |>.mpr
      simpa only [one_mul] using actual_reduction_norm B hB C R hprod ν Wslot P hP a b ha hW hz |>.2
    calc
      _ ≤ (∏ i,M i)^2*(1/rawReduction B P) :=
        le_of_le_of_eq (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm _) hR.le) <| by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hi <| sq_nonneg _
      _ = _ := by ring

end OAI.SevenEighths.CenteredMomentCommonRawCost
