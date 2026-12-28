module

public import OAI.NumberTheory.DirichletL.GaussSum.LocalProductAssembly

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace TraceLambdaPhase

open EisensteinEmbedding ConcreteTraceCRT

theorem eisLam_sq : eisLam ^ 2 = -3 := by
  change (1 + 2 * omega3) ^ 2 = -3
  linear_combination 4 * omega3_sq

theorem exp_minus_four_pi_div_three :
    Complex.exp (- 4 * Real.pi * Complex.I / 3) = omega3 := by
  rw [show Complex.exp (-4 * Real.pi * Complex.I / 3) = Complex.exp (2 * Real.pi * Complex.I / 3) by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨-1, ?_⟩
      push_cast
      ring, show 2 * Real.pi * Complex.I / 3 = (2 * Real.pi / 3 : ℝ) * Complex.I by
      push_cast
      ring, Complex.exp_ofReal_mul_I, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  unfold omega3
  push_cast
  ring

end TraceLambdaPhase

namespace ActualEisensteinCubic

section
variable {ι : Type*} (P : ι → Ideal O) [∀ i, (P i).IsMaximal] (hgood : ∀ i, lambda ∉ P i) (S : Finset ι)

noncomputable def finiteSquarefreeRow (u)  :=
  ∏ i ∈ S, canonicalSextic (P i) (hgood i) (Ideal.Quotient.mk (P i) u)

theorem finiteSquarefreeRow_sixth_power (a) :
    finiteSquarefreeRow P hgood S (a ^ 6) =
      if ∃ i ∈ S, a ∈ P i then 0 else 1 := by
  classical
  by_cases hex : ∃ i ∈ S, a ∈ P i
  · obtain ⟨i, hi, hai⟩ := hex
    rw [ite_eq_left ⟨i, hi, hai⟩]
    apply Finset.prod_eq_zero hi
    rw [canonicalSextic_sixth_power_mask]
    grind
  · rw [ite_eq_right hex]
    apply Finset.prod_eq_one
    intro i hi
    rw [canonicalSextic_sixth_power_mask]
    grind

end

open EisensteinEmbedding ConcreteTraceCRT

variable (a b : ℤ)

theorem breveE_quarter_trace :
    ShortDraftTrace.breveE
      ((a + b * omega3) / eisLam / 4) =
      Complex.I ^ b := by
  have htrace := ShortDraftTrace.trace_div_lam omega3 omega3_sq
    ShortDraftTrace.omega_conj a b
  have hconj : ∀ z : ℂ, star (z / 4) = star z / 4 := by
    intro z
    simp
  change Complex.exp (2 * Real.pi * Complex.I *
    (((a : ℂ) + (b : ℂ) * omega3) / eisLam / 4 +
      star (((a : ℂ) + (b : ℂ) * omega3) / eisLam / 4))) = _
  rw [hconj]
  have hL : ((a : ℂ) + (b : ℂ) * omega3) / eisLam +
      star (((a : ℂ) + (b : ℂ) * omega3) / eisLam) = (b : ℂ) := by
    simpa only [eisLam, Complex.star_def] using htrace
  rw [show 2 * Real.pi * Complex.I * (((a : ℂ) + (b : ℂ) * omega3) / eisLam / 4 + star (((a : ℂ) + (b : ℂ) * omega3) / eisLam) / 4) = (b : ℂ) * (Real.pi / 2 * Complex.I) by grind, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]

noncomputable def breveGaussianFourTerms  :=
  let c : ℂ := a + b * omega3
  (ShortDraftTrace.breveE 0 +
      ShortDraftTrace.breveE (-c / eisLam / 4) +
      ShortDraftTrace.breveE (-c * omega3 ^ 2 / eisLam / 4) +
      ShortDraftTrace.breveE (-c * (1 + omega3) ^ 2 / eisLam / 4)) / 2

theorem breveGaussianFourTerms_formula :
    breveGaussianFourTerms a b =
      (1 + Complex.I ^ (-b) + Complex.I ^ a + Complex.I ^ (b-a)) / 2 := by
  let c : ℂ := a + b * omega3
  dsimp [breveGaussianFourTerms]
  rw [show ShortDraftTrace.breveE (-c / eisLam / 4) = Complex.I ^ (-b) by
      rw [show -c = (-a : ℤ) + (-b : ℤ) * omega3 by grind]
      exact breveE_quarter_trace _ _, show ShortDraftTrace.breveE (-c * omega3 ^ 2 / eisLam / 4) = Complex.I ^ a by
      rw [show -c * omega3 ^ 2 = (a-b : ℤ) + a * omega3 by
          push_cast
          linear_combination -a * omega3_sq -
            b * (omega3 - 1) * omega3_sq]
      exact breveE_quarter_trace _ a, show ShortDraftTrace.breveE (-c * (1 + omega3) ^ 2 / eisLam / 4) = Complex.I ^ (b-a) by
      have hω : (1 + omega3) ^ 2 = omega3 := by
        linear_combination omega3_sq
      rw [show -c * (1 + omega3) ^ 2 = b + (b-a : ℤ) * omega3 by grind]
      exact breveE_quarter_trace b _]
  simp
