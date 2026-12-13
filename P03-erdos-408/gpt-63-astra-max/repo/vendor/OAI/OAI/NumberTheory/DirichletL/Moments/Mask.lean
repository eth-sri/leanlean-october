module

public import OAI.NumberTheory.DirichletL.GaussSum.ActiveReindexing
public import OAI.NumberTheory.DirichletL.Moments.Basic

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentMask
open scoped Classical ContDiff
open ActualEisensteinCubic IdealMobiusDivisorSum UniqueFactorizationMonoid

theorem ideal_coprime_mobius (I R : EisIdeal) (hR : R ≠ 0) :
    (if IsCoprime I R then (1 : ℂ) else 0) =
      ∑ D ∈ idealDivisors R, if D ∣ I then (moebius D : ℂ) else 0 := by
  let G := R ⊔ I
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

theorem tsum_ideal_divisible (D : EisIdeal) (hD : D ≠ 0) (f : EisIdeal → ℂ) :
    (∑' I : EisIdeal, if D ∣ I then f I else 0) =
      ∑' J : EisIdeal, f (D * J) := by
  let F := fun I => if D ∣ I then f I else 0
  have hrange : Function.support F ⊆ Set.range (D * ·) := by
    intro I hI
    have hd : D ∣ I := by
      by_contra hn
      exact hI <| by simp only [F, ite_eq_right hn]
    obtain ⟨J, hJ⟩ := hd
    exact ⟨J, hJ.symm⟩
  exact Eq.trans (mul_right_injective₀ hD |>.tsum_eq hrange).symm <| by
      simp only [F, dvd_mul_right, ite_true]

theorem masked_ideal_sum_eq (R : EisIdeal) (hR : R ≠ 0)
    (f : EisIdeal → ℂ) (hf : Summable f) :
    (∑' I : EisIdeal, (if IsCoprime I R then (1 : ℂ) else 0) * f I) =
      ∑ D ∈ idealDivisors R, (moebius D : ℂ) * ∑' J : EisIdeal, f (D * J) := by
  have hterm (I : EisIdeal) : (if IsCoprime I R then (1 : ℂ) else 0) * f I =
      ∑ D ∈ idealDivisors R, (moebius D : ℂ) * (if D ∣ I then f I else 0) := by
    rw [ideal_coprime_mobius I R hR, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro D _
    by_cases h : D ∣ I <;> simp only [h, ite_true, ite_false, zero_mul, mul_zero]
  have hsum (D : EisIdeal) :
      Summable fun I : EisIdeal => (moebius D : ℂ) * (if D ∣ I then f I else 0) := by
    simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using (hf.indicator {I : EisIdeal | D ∣ I} |>.mul_left (moebius D : ℂ))
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun D _ => hsum D]
  apply Finset.sum_congr rfl
  intro D hD
  rw [tsum_mul_left, tsum_ideal_divisible D <| ne_zero_of_dvd_ne_zero hR
    <| mem_idealDivisors hR |>.mp hD]

theorem annular_ideal_sum_summable (χ : EisIdeal → ℂ) (W : ℝ → ℂ)
    (b X : ℝ) (hX : 0 < X) (hs : Function.support W ⊆ Set.Iic b) :
    Summable fun I : EisIdeal => χ I * W (𝒩 I / X) := by
  apply summable_of_hasFiniteSupport
  apply Ideal.finite_setOfPred_absNorm_le (S := Eis) (Nat.ceil <| b * X) |>.subset
  intro I hI
  have hw : W (𝒩 I / X) ≠ 0 := fun hz => hI <| by simp only [hz, mul_zero]
  exact_mod_cast div_le_iff₀ hX |>.mp (hs hw) |>.trans <| Nat.le_ceil <| b * X

theorem masked_plain_ideal_sum (R : EisIdeal) (hR : R ≠ 0)
    (χ : EisIdeal →* ℂ) (W : ℝ → ℂ) (b X : ℝ) (hX : 0 < X)
    (hs : Function.support W ⊆ Set.Iic b) :
    (∑' I : EisIdeal, (if IsCoprime I R then (1 : ℂ) else 0) *
        (χ I * W (𝒩 I / X))) =
      ∑ D ∈ idealDivisors R, (moebius D : ℂ) * χ D *
        ∑' J : EisIdeal, χ J * W (𝒩 J / (X / Ideal.absNorm D)) := by
  rw [masked_ideal_sum_eq R hR _ <| annular_ideal_sum_summable χ W b X hX hs]
  apply Finset.sum_congr rfl
  intro D hD
  have hnD : 𝒩 D ≠ 0 := by
    exact_mod_cast (show Ideal.absNorm D ≠ 0 by
      intro hz
      exact (ne_zero_of_dvd_ne_zero hR <| (mem_idealDivisors hR).mp hD) <| Ideal.absNorm_eq_zero_iff.mp hz)
  have hterms (J : EisIdeal) :
      χ (D * J) * W (𝒩 (D * J) / X) =
        χ D * (χ J * W (𝒩 J / (X / Ideal.absNorm D))) := by
    rw [map_mul, map_mul, Nat.cast_mul]
    rw [show 𝒩 D * Ideal.absNorm J / X =
        𝒩 J / (X / Ideal.absNorm D) by field_simp]
    ring
  simp_rw [hterms]
  rw [tsum_mul_left]
  ring

theorem polynomial_mask_divisor_bound (ε B : ℝ) (hε : 0 < ε) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 1 ≤ Z → ∀ R : EisIdeal, R ≠ 0 →
      𝒩 R ≤ Z ^ B →
      (idealDivisors R |>.card : ℝ) ≤ C * Z ^ ε := by
  let δ := ε / (B + 1)
  have hden : 0 < B + 1 := by linarith
  have hδ := div_pos hε hden
  obtain ⟨C, hC, hcount⟩ := IdealDivisorBound.ideal_divisor_small_power δ hδ
  refine ⟨C, hC, ?_⟩
  intro Z hZ R hR hnorm
  have hexp : B * δ ≤ ε := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    apply div_le_iff₀ hden |>.mpr
    nlinarith
  exact le_trans
    (le_trans (hcount R hR) <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hnorm hδ.le) hC.le)
    <| le_of_eq_of_le
      (by rw [← Real.rpow_mul (by linarith : 0 ≤ Z)])
      <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ hexp) hC.le

end OAI.SevenEighths.CenteredMomentMask
