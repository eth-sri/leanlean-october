module

public import OAI.NumberTheory.DirichletL.Moments.Cancellation

public section

namespace OAI

local notation "O" => ActualEisensteinCubic.O

namespace SevenEighths.CenteredMomentCounting

theorem norm_tsum_ideal_ball (f : Ideal O → ℂ) (H M)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hzero : f ⊥ = 0)
    (hbound : ∀ I, ‖f I‖ ≤ M)
    (hsupport : ∀ I, f I ≠ 0 → (Ideal.absNorm I : ℝ) ≤ H) :
    ‖∑' I : Ideal O, f I‖ ≤ 128 * M * H := by
  classical
  have hfinite : (Function.support f).Finite := by
    apply (Ideal.finite_setOfPred_absNorm_le (S := O) (Nat.ceil H)).subset
    intro I hI
    exact_mod_cast (hsupport I hI).trans (Nat.le_ceil H)
  let S := hfinite.toFinset
  have hmem (I : Ideal O) : I ∈ S ↔ f I ≠ 0 := hfinite.mem_toFinset
  rw [show ∑' I : Ideal O, f I = ∑ I ∈ S, f I by exact tsum_eq_sum (fun I hI => not_ne_iff.mp (mt (hmem I).mpr hI))]
  by_cases hS : S.Nonempty
  · obtain ⟨I, hI⟩ := hS
    have hI0 : I ≠ ⊥ := by grind
    have hn : 1 ≤ (Ideal.absNorm I : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (fun hz => hI0 (Ideal.absNorm_eq_zero_iff.mp hz))
    have hH1 : 1 ≤ H := by grind
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum (fun I _ => hbound I)
      _ = _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (DescentFiberCost.finite_ideal_count_real S H hH1
            (fun J hJ hz => (hmem J).mp hJ (hz ▸ hzero))
            (fun J hJ => hsupport J ((hmem J).mp hJ))) hM
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp only [Finset.sum_empty, norm_zero]
    positivity

theorem norm_linear_coefficient_le (S : ℝ → ℂ) (v) (C E) (hE : 0 ≤ E)
    (herror : ∀ X : ℝ, 0 < X → ‖S X - (X : ℂ) * v‖ ≤ E)
    (habsolute : ∀ X : ℝ, 0 < X → ‖S X‖ ≤ C * X) : ‖v‖ ≤ C := by
  by_contra hn
  have hδ : 0 < ‖v‖ - C := by linarith
  let X := (E + 1) / (‖v‖ - C)
  have hX : 0 < X := by positivity
  have heq : X * (‖v‖ - C) = E + 1 := div_mul_cancel₀ _ hδ.ne'
  have h := norm_le_norm_sub_add (X * v) (S X)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hX.le, norm_sub_rev] at h
  grind
