module

public import OAI.NumberTheory.DirichletL.Moments.Primary
public import OAI.NumberTheory.DirichletL.Moments.Mask

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCounting
open scoped Classical

theorem norm_tsum_ideal_ball (f : EisIdeal → ℂ) (H M : ℝ)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hzero : f ⊥ = 0)
    (hbound : ∀ I, ‖f I‖ ≤ M)
    (hsupport : ∀ I, f I ≠ 0 → 𝒩 I ≤ H) :
    ‖∑' I : EisIdeal, f I‖ ≤ 128 * M * H := by
  classical
  have hfinite : Function.support f |>.Finite := by
    apply Ideal.finite_setOfPred_absNorm_le (S := Eis) (Nat.ceil H) |>.subset
    intro I hI
    exact_mod_cast hsupport I hI |>.trans <| Nat.le_ceil H
  let S := hfinite.toFinset
  have hmem (I : EisIdeal) : I ∈ S ↔ f I ≠ 0 := hfinite.mem_toFinset
  rw [show (∑' I : EisIdeal, f I) = ∑ I ∈ S, f I by
    exact tsum_eq_sum fun I hI => not_ne_iff.mp <| mt (hmem I).mpr hI]
  by_cases hS : S.Nonempty
  · obtain ⟨I, hI⟩ := hS
    have hI0 : I ≠ ⊥ := fun h => hmem I |>.mp hI <| h ▸ hzero
    have hn : 1 ≤ 𝒩 I := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        fun hz => hI0 <| Ideal.absNorm_eq_zero_iff.mp hz
    have hcount := DescentFiberCost.finite_ideal_count_real S H (hn.trans <| hsupport I <| hmem I |>.mp hI)
      (fun J hJ hz => hmem J |>.mp hJ <| hz ▸ hzero)
      fun J hJ => hsupport J <| hmem J |>.mp hJ
    exact le_trans (le_trans (norm_sum_le _ _) <| Finset.sum_le_sum fun I _ => hbound I) <| le_of_eq_of_le (by simp) <| le_of_le_of_eq (mul_le_mul_of_nonneg_right hcount hM) <| by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp only [Finset.sum_empty, norm_zero]
    positivity

theorem norm_linear_coefficient_le (S : ℝ → ℂ) (v : ℂ) (C E : ℝ) (hE : 0 ≤ E)
    (herror : ∀ X : ℝ, 0 < X → ‖S X - (X : ℂ) * v‖ ≤ E)
    (habsolute : ∀ X : ℝ, 0 < X → ‖S X‖ ≤ C * X) : ‖v‖ ≤ C := by
  by_contra hn
  have hδ := sub_pos.mpr <| lt_of_not_ge hn
  let X := (E + 1) / (‖v‖ - C)
  have hX : 0 < X := div_pos (by linarith) hδ
  have heq : X * (‖v‖ - C) = E + 1 := div_mul_cancel₀ _ hδ.ne'
  have h := norm_le_norm_sub_add ((X : ℂ) * v) <| S X
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hX.le, norm_sub_rev] at h
  have ha := habsolute X hX
  have hb := herror X hX
  nlinarith

end OAI.SevenEighths.CenteredMomentCounting

namespace OAI.SevenEighths.CenteredMomentTwist
open scoped Classical ContDiff
open CenteredMomentLattice

section
variable (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hs : Function.support W ⊆ Set.Icc a b)
  (hW : ContDiff ℝ ∞ W)

lemma normPowerProfile_support (t : ℝ) :
    Function.support (normPowerProfile W a b ha hs hW t : ℝ → ℂ) ⊆ Function.support W := fun x hx hz => hx <| by rw [normPowerProfile_apply, hz, mul_zero]

lemma normPowerProfile_norm (t x : ℝ) :
    ‖normPowerProfile W a b ha hs hW t x‖ = ‖W x‖ := by
  rw [normPowerProfile, CompletedHeight.uniformTwistedSchwartz_apply,
    CompletedHeight.normTwistedSource, norm_mul, FourierBridge.logPhase_norm, one_mul]

end

lemma norm_real_imaginary_power (X t : ℝ) (hX : 0 < X) :
    ‖(X : ℂ) ^ (Complex.I * t)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
  simp

end OAI.SevenEighths.CenteredMomentTwist

namespace OAI.SevenEighths.CenteredMomentHeight
open scoped Classical ContDiff

lemma normalized_height_le (t : ℝ) : ‖t / (2 * Real.pi)‖ ≤ ‖t‖ := by
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  exact div_le_self (norm_nonneg _) <| by linarith [Real.pi_gt_three]

end OAI.SevenEighths.CenteredMomentHeight
