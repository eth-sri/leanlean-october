module

public import OAI.NumberTheory.DirichletL.Moments.SupportedCorrelation

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentMobiusRegroup

open IdealMobiusDivisorSum UniqueFactorizationMonoid CenteredMomentMask

local notation "O" => ActualEisensteinCubic.O

def divisorPool {β } (T : Finset β) (B : β → Ideal O) : Finset (Ideal O) :=
  T.biUnion (fun j => idealDivisors (B j))

theorem finite_pair_mobius {α β } (S) (T : Finset β)
    (A : α → Ideal O) (B) (hB : ∀ j ∈ T, B j ≠ 0)
    (F : α → β → ℂ) :
    (∑ i ∈ S, ∑ j ∈ T, if IsCoprime (A i) (B j) then F i j else 0) =
      ∑ D ∈ divisorPool T B, (moebius D : ℂ) *
        ∑ i ∈ S, ∑ j ∈ T, if D ∣ A i ∧ D ∣ B j then F i j else 0 := by
  have ht (i : α) (j : β) (hj : j ∈ T) :
      (if IsCoprime (A i) (B j) then F i j else 0) =
        ∑ D ∈ divisorPool T B, (moebius D : ℂ) *
          if D ∣ A i ∧ D ∣ B j then F i j else 0 := by
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_mul, mul_ite, mul_zero] using congrArg (fun z : ℂ => z * F i j) (show (if IsCoprime (A i) (B j) then (1 : ℂ) else 0) = ∑ D ∈ divisorPool T B, if D ∣ A i ∧ D ∣ B j then (moebius D : ℂ) else 0 by
        rw [ideal_coprime_mobius (A i) (B j) (hB j hj)]
        calc
          _ = _ := by
            apply Finset.sum_congr rfl
            intro D hD
            simp only [(mem_idealDivisors (hB j hj)).mp hD, and_true]
          _ = _ := Finset.sum_subset (fun D hD => Finset.mem_biUnion.mpr ⟨j,hj,hD⟩) (by
            intro D hD hn
            have hnd : ¬ D ∣ B j := fun hd => hn ((mem_idealDivisors (hB j hj)).mpr hd)
            grind))
  calc
    _ = ∑ i ∈ S, ∑ j ∈ T, ∑ D ∈ divisorPool T B, (moebius D : ℂ) *
        if D ∣ A i ∧ D ∣ B j then F i j else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      grind
    _ = _ := by
      simp_rw [Finset.sum_comm (s := T) (t := divisorPool T B)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro D hD
      simp only [Finset.mul_sum]
