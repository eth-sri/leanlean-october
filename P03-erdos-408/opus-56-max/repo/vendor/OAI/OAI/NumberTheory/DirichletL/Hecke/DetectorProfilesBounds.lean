module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorProfiles

public section

namespace OAI.SevenEighths.HeckeDetectorProfiles

open scoped ContDiff

noncomputable section

theorem scaled_derivatives_of_decay (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F)
    (L) (hL : 0 ≤ L) (K) (CF) (hCF : 0 ≤ CF)
    (hdecay : ∀ i ≤ K, ∀ u, 0 ≤ u →
      (1+u)^K*‖iteratedFDeriv ℝ i F u‖ ≤ CF) :
    ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → ∀ j ≤ K, ∀ y, |y| ≤ L →
      ‖iteratedFDeriv ℝ j (fun z => F (R*Real.exp z)) y‖ ≤ C := by
  let m := Real.exp (-L)
  let H := Real.exp L
  let S : ℝ := ∑ j ∈ Finset.range (K+1), (j.factorial : ℝ)*CF*(H^2)^j
  have hm : 0 < m := Real.exp_pos _
  have hH : 1 ≤ H := Real.one_le_exp_iff.mpr hL
  have hS : 0 ≤ S := by positivity
  refine ⟨S/m^K,by positivity,?_⟩
  intro R hR j hj y hy
  have hh := by
      have hm1 : m ≤ 1 := (Real.exp_le_one_iff.mpr (by linarith))
      have ha : |1| ≤ H := (by simpa using hH)
      have hexpLower : m ≤ Real.exp (1 * y) := (Real.exp_le_exp.mpr (by grind))
      have hexpUpper : Real.exp (1 * y) ≤ H := (Real.exp_le_exp.mpr (by grind))
      have hFdecay : ∀ i ≤ K, ∀ u, 0 ≤ u → (1 + u) ^ (0 + K) * ‖iteratedFDeriv ℝ i F u‖ ≤ CF := (by simpa using hdecay)
      have hcomp := show ‖iteratedFDeriv ℝ j (fun z : ℝ => F (R * Real.exp (1 * z))) y‖ ≤ j.factorial * (CF / (1 + R * Real.exp (1 * y)) ^ (0 + K)) * (H ^ 2 * (1 + R)) ^ j by
          have hu : 0 ≤ R * Real.exp (1 * y) := by positivity
          apply norm_iteratedFDeriv_comp_le hF (by fun_prop) (by simp) y
          · intro i hi
            apply (le_div_iff₀ (by positivity)).mpr
            grind
          grind [OAI.FourierBridge.exp_argument_derivative_bound]
      exact (mul_le_mul_of_nonneg_left hcomp (by positivity)).trans
        (OAI.FourierBridge.derivative_scale_absorption R _ m H CF 0 K j
          hR hm (by linarith) hCF (by positivity) (by nlinarith) hj)
  simp only [zero_add, pow_zero, mul_one, one_mul] at hh
  have hs : j.factorial*CF*(H^2)^j ≤ S := by
    dsimp only [S]
    apply Finset.single_le_sum (s := Finset.range (K+1))
      (f := fun i => i.factorial*CF*(H^2)^i) (a := j)
    · intro i hi; positivity
    grind
  exact (le_div_iff₀ (pow_pos hm K)).mpr (by linarith)

theorem scaled_schwartz_derivatives (F : SchwartzMap ℝ ℂ)
    (L) (hL : 0 ≤ L) (K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ∀ j ≤ K, ∀ y : ℝ, |y| ≤ L →
      ‖iteratedFDeriv ℝ j (fun z => F (R*Real.exp z)) y‖ ≤ C := by
  apply scaled_derivatives_of_decay F (F.smooth ⊤) L hL K
    (FourierBridge.schwartzDerivativeDecayConstant F K K)
    (FourierBridge.schwartzDerivativeDecayConstant_nonneg F K K)
  intro i hi u hu
  simpa using FourierBridge.schwartz_derivative_decay_finite F 0 K K i u le_rfl hi hu

lemma product_derivative_bound (F G : ℝ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (CF CG) (hCF : 0 ≤ CF) (hCG : 0 ≤ CG)
    (K j) (hj : j ≤ K) (y)
    (hFb : ∀ i ≤ K, ‖iteratedFDeriv ℝ i F y‖ ≤ CF)
    (hGb : ∀ i ≤ K, ‖iteratedFDeriv ℝ i G y‖ ≤ CG) :
    ‖iteratedFDeriv ℝ j (fun z => F z*G z) y‖ ≤ (2 : ℝ)^K*CF*CG := by
  apply (norm_iteratedFDeriv_mul_le hF hG y (n := j) (by simp)).trans
  calc
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hFb i ((show i ≤ j by grind).trans hj)) (by positivity))
        (hGb _ ((Nat.sub_le j i).trans hj)) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hCF) hCG
