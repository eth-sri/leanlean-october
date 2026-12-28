module

public import OAI.NumberTheory.DirichletL.Moments.AllocationCost

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentCommonRawScale

open CenteredMomentCommonProfile CenteredMomentSourceLiveColumn CenteredMomentAddedZeroUniform

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

variable (B : Tuple ι)

def frozenScale (P : ι → ℝ) (i)  :=
  if B (Sum.inl i)=1 then 1 else P i

def plainNorm  :=
  (Ideal.absNorm (B (Sum.inr 0)):ℝ)*Ideal.absNorm (B (Sum.inr 1))

def rawReduction (P)  := plainNorm B*∏ i,frozenScale B P i

def remainingRaw (T) (P : ι → ℝ)  :=
  T/plainNorm B *∏ i : liveIndices B,P i

omit [Fintype ι] in
theorem plainNorm_pos (hB : ∀ i,B i≠0) : 0<plainNorm B := by
  unfold plainNorm
  apply mul_pos <;> exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hB _))

omit [Fintype ι] in
theorem frozenScale_pos (P) (hP : ∀ i,0<P i) (i) :
    0<frozenScale B P i := by
  unfold frozenScale
  grind

theorem rawReduction_pos (hB : ∀ i,B i≠0) (P) (hP : ∀ i,0<P i) :
    0<rawReduction B P := mul_pos (plainNorm_pos B hB) (Finset.prod_pos (fun i _ => frozenScale_pos B P hP i))

theorem slot_scale_split (P) :
    (∏ i,frozenScale B P i)* ∏ i : liveIndices B,P i =∏ i,P i := by
  rw [Finset.prod_coe_sort (liveIndices B) P, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => B _=1) P]
  unfold frozenScale liveIndices
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one,one_mul]
  ring

theorem raw_scale_identity (hB : ∀ i,B i≠0) (T) (P) :
    remainingRaw B T P*rawReduction B P=T*∏ i,P i := by
  unfold remainingRaw rawReduction
  grind [slot_scale_split, plainNorm_pos]

theorem product_norm :
    Ideal.absNorm (finiteTupleProduct B) =plainNorm B*∏ i,(Ideal.absNorm (B (Sum.inl i)):ℝ) := by
  simp only [finiteTupleProduct,Fintype.prod_sum_type,Fin.prod_univ_two,map_mul,map_prod,
    Nat.cast_mul,Nat.cast_prod,plainNorm]
  ring

theorem actual_reduction_norm (hB : ∀ i,B i≠0) (C R)
    (hprod : finiteTupleProduct B=C) (ν)
    (Wslot) (P) (hP : ∀ i,0<P i)
    (a b) (ha : 0<a) (hW : ∀ i,Function.support (Wslot i)⊆Set.Icc a b)
    (hne : frozenCoefficient B C R ν Wslot P≠0) :
    min 1 a ^Fintype.card ι*rawReduction B P≤ Ideal.absNorm C ∧
      Ideal.absNorm C ≤ max 1 b ^Fintype.card ι*rawReduction B P := by
  have hi (i : ι) : min 1 a*frozenScale B P i≤ Ideal.absNorm (B (Sum.inl i)) ∧
      Ideal.absNorm (B (Sum.inl i)) ≤max 1 b*frozenScale B P i := by
    by_cases h : B (Sum.inl i)=1
    · simp only [frozenScale,h,ite_true,map_one,Nat.cast_one,mul_one]
      simp
    · have hs := hW i (show Wslot i ((Ideal.absNorm (B (Sum.inl i)):ℝ)/P i)≠0 by
        have hx := Finset.prod_ne_zero_iff.mp ((mul_ne_zero_iff.mp hne).1) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        grind)
      rw [frozenScale,ite_eq_right h]
      exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hP i).le)
          ((le_div_iff₀ (hP i)).mp hs.1),
        le_trans ((div_le_iff₀ (hP i)).mp hs.2)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (hP i).le)⟩
  rw [←hprod,product_norm]
  constructor
  · have hh := Finset.prod_le_prod₀ (s:=Finset.univ)
      (fun i _ => mul_nonneg (le_of_lt (lt_min zero_lt_one ha)) (frozenScale_pos B P hP i).le)
      (fun i _ => (hi i).1)
    simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (plainNorm_pos B hB).le
    simpa only [rawReduction,mul_left_comm,mul_assoc] using hh'
  · have hh := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => Nat.cast_nonneg (Ideal.absNorm (B (Sum.inl i))))
      (fun i _ => (hi i).2)
    simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (plainNorm_pos B hB).le
    simpa only [rawReduction,mul_left_comm,mul_assoc] using hh'
