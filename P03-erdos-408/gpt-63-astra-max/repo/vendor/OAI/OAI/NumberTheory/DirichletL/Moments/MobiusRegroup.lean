module

public import OAI.NumberTheory.DirichletL.Moments.Support

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentMobiusRegroup
open scoped Classical
open IdealMobiusDivisorSum UniqueFactorizationMonoid CenteredMomentMask

section
variable {β : Type*} (T : Finset β) (B : β → EisIdeal)

def divisorPool : EisIdeals :=
  T.biUnion fun j => idealDivisors <| B j

theorem mobius_on_pool
    (hB : ∀ j ∈ T, B j ≠ 0) (j : β) (hj : j ∈ T) (I : EisIdeal) :
    (if IsCoprime I <| B j then (1 : ℂ) else 0) =
      ∑ D ∈ divisorPool T B, if D ∣ I ∧ D ∣ B j then (moebius D : ℂ) else 0 := by
  rw [ideal_coprime_mobius I (B j) <| hB j hj]
  have hsub : idealDivisors (B j) ⊆ divisorPool T B :=
    fun D hD => Finset.mem_biUnion.mpr ⟨j,hj,hD⟩
  calc
    _ = ∑ D ∈ idealDivisors <| B j, if D ∣ I ∧ D ∣ B j then (moebius D : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro D hD
      simp only [mem_idealDivisors (hB j hj) |>.mp hD, and_true]
    _ = _ := Finset.sum_subset hsub <| by
      intro D hD hn
      have hnd : ¬ D ∣ B j := fun hd => hn <| mem_idealDivisors (hB j hj) |>.mpr hd
      simp only [hnd, and_false, ite_false]

end

theorem finite_pair_mobius {α β : Type*} (S : Finset α) (T : Finset β)
    (A : α → EisIdeal) (B : β → EisIdeal) (hB : ∀ j ∈ T, B j ≠ 0)
    (F : α → β → ℂ) :
    (∑ i ∈ S, ∑ j ∈ T, if IsCoprime (A i) <| B j then F i j else 0) =
      ∑ D ∈ divisorPool T B, (moebius D : ℂ) *
        ∑ i ∈ S, ∑ j ∈ T, if D ∣ A i ∧ D ∣ B j then F i j else 0 := by
  have ht (i : α) (j : β) (hj : j ∈ T) :
      (if IsCoprime (A i) <| B j then F i j else 0) =
        ∑ D ∈ divisorPool T B, (moebius D : ℂ) *
          (if D ∣ A i ∧ D ∣ B j then F i j else 0) := by
    have hm := congrArg (· * F i j) <| mobius_on_pool T B hB j hj <| A i
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_mul, mul_ite, mul_zero] using hm
  calc
    _ = ∑ i ∈ S, ∑ j ∈ T, ∑ D ∈ divisorPool T B, (moebius D : ℂ) *
        (if D ∣ A i ∧ D ∣ B j then F i j else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact ht i j hj
    _ = _ := by
      simp_rw [Finset.sum_comm (s := T) (t := divisorPool T B)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro D hD
      simp only [Finset.mul_sum]

open CanonicalQuadraticSieve CenteredMomentSupportedCorrelation

theorem finite_correlation_mobius {α β : Type*} (S : Finset α) (T : Finset β)
    (D E : Eis) (a : α → Eis) (b : β → Eis)
    (hD : Supported ⟮D⟯) (hE : Supported ⟮E⟯)
    (ha : ∀ i, Supported ⟮a i⟯) (hb : ∀ j, Supported ⟮b j⟯)
    (hpD : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ D - 1)
    (hpE : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ E - 1)
    (hpa : ∀ i, ConcretePrimeRowBridge.goodLambda ^ 2 ∣ a i - 1)
    (hpb : ∀ j, ConcretePrimeRowBridge.goodLambda ^ 2 ∣ b j - 1)
    (hcopA : ∀ i, IsCoprime (D * E) <| a i) (hcopB : ∀ j, IsCoprime (D * E) <| b j)
    (h : Eis) (c : α → ℂ) (d : β → ℂ) (K : α → β → ℂ) :
    (∑ i ∈ S, ∑ j ∈ T,
      (if IsCoprime (a i) <| b j then
        actualCorrelation (D * a i) (E * b j)
          (supported_mul_elements _ _ hD <| ha i) (supported_mul_elements _ _ hE <| hb j) h
       else 0) * (c i * star (d j)) * K i j) =
      ∑ L ∈ divisorPool T <| spans b, (moebius L : ℂ) *
        ∑ i ∈ S, ∑ j ∈ T,
          if L ∣ ⟮a i⟯ ∧ L ∣ ⟮b j⟯ then
            completeSupportExtension D E hD hE h (a i) (b j) * (c i * star (d j)) * K i j
          else 0 := by
  have he (i : α) (j : β) :
      (if IsCoprime (a i) <| b j then
        actualCorrelation (D * a i) (E * b j)
          (supported_mul_elements _ _ hD <| ha i) (supported_mul_elements _ _ hE <| hb j) h
       else 0) * (c i * star (d j)) * K i j =
      if IsCoprime ⟮a i⟯ ⟮b j⟯ then
        completeSupportExtension D E hD hE h (a i) (b j) * (c i * star (d j)) * K i j else 0 := by
    rw [Ideal.isCoprime_span_singleton_iff]
    by_cases hab : IsCoprime (a i) (b j)
    · rw [ite_eq_left hab, ite_eq_left hab, actual_complete_common_support D E (a i) (b j)
        hD hE (ha i) (hb j) hpD hpE (hpa i) (hpb j) (hcopA i) (hcopB j) hab]
    · simp only [ite_eq_right hab, zero_mul]
  simp_rw [he]
  exact finite_pair_mobius S T (spans a) (spans b)
    (fun j _ => hb j |>.1) _

end OAI.SevenEighths.CenteredMomentMobiusRegroup
