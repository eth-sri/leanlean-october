module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.Moments.Basic

public section

namespace OAI

open scoped Classical

local notation "O" => ActualEisensteinCubic.O

namespace SevenEighths.CenteredMomentMask

open IdealMobiusDivisorSum UniqueFactorizationMonoid

theorem ideal_coprime_mobius (I R : Ideal O) (hR : R ≠ 0) :
    (if IsCoprime I R then 1 else 0) =
      ∑ D ∈ idealDivisors R, if D ∣ I then (moebius D : ℂ) else 0 := by
  let G : Ideal O := R ⊔ I
  have hG : G ≠ 0 := by
    intro hz
    apply hR
    apply le_antisymm _ bot_le
    exact le_sup_left.trans_eq hz
  rw [← Finset.sum_filter, show (idealDivisors R).filter (fun D => D ∣ I) = idealDivisors G by
      ext D
      simp only [Finset.mem_filter, mem_idealDivisors hR, mem_idealDivisors hG,
        Ideal.dvd_iff_le, G, sup_le_iff], sum_moebius_divisors G hG]
  simp only [Ideal.isCoprime_iff_sup_eq, G, sup_comm]

theorem tsum_ideal_divisible (D) (hD : D ≠ 0) (f : Ideal O → ℂ) :
    (∑' I : Ideal O, if D ∣ I then f I else 0) =
      ∑' J : Ideal O, f (D * J) := by
  let F : Ideal O → ℂ := fun I => if D ∣ I then f I else 0
  have ht := (mul_right_injective₀ hD).tsum_eq (show Function.support F ⊆ Set.range (fun J : Ideal O => D * J) by
      intro I hI
      have hd : D ∣ I := by
        by_contra hn
        exact hI (by grind)
      obtain ⟨J, hJ⟩ := hd
      grind)
  calc
    _ = _ := ht.symm
    _ = _ := by
      apply tsum_congr
      intro J
      simp only [F, dvd_mul_right, ite_true]

theorem masked_ideal_sum_eq (R) (hR : R ≠ 0)
    (f : Ideal O → ℂ) (hf : Summable f) :
    ∑' I : Ideal O, (if IsCoprime I R then 1 else 0) * f I =
      ∑ D ∈ idealDivisors R, moebius D * ∑' J : Ideal O, f (D * J) := by
  have hterm (I : Ideal O) : (if IsCoprime I R then (1 : ℂ) else 0) * f I =
      ∑ D ∈ idealDivisors R, (moebius D : ℂ) * if D ∣ I then f I else 0 := by
    rw [ideal_coprime_mobius I R hR, Finset.sum_mul]
    simp
  have hsum (D : Ideal O) :
      Summable (fun I : Ideal O => (moebius D : ℂ) * if D ∣ I then f I else 0) := by
    have h := (hf.indicator {I : Ideal O | D ∣ I}).mul_left (moebius D : ℂ)
    simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using h
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun D _ => hsum D)]
  apply Finset.sum_congr rfl
  intro D hD
  rw [tsum_mul_left, tsum_ideal_divisible D (ne_zero_of_dvd_ne_zero hR
    ((mem_idealDivisors hR).mp hD))]

theorem annular_ideal_sum_summable (χ : Ideal O → ℂ) (W)
    (b X) (hX : 0 < X) (hs : Function.support W ⊆ Set.Iic b) :
    Summable (fun I : Ideal O => χ I * W ((Ideal.absNorm I : ℝ) / X)) := by
  apply summable_of_hasFiniteSupport
  apply (Ideal.finite_setOfPred_absNorm_le (S := O) (Nat.ceil (b * X))).subset
  intro I hI
  have hn : Ideal.absNorm I ≤ b * X := (div_le_iff₀ hX).mp (hs (by
      intro hz
      exact hI (by grind)))
  exact_mod_cast hn.trans (Nat.le_ceil (b * X))
