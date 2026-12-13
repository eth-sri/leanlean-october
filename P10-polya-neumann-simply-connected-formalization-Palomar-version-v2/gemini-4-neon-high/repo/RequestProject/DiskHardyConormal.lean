module

public import RequestProject.LocalConformalHardyExtension
public import RequestProject.LocalConformalGradient
public import RequestProject.ConormalNormalization

@[expose] public section

noncomputable section

namespace PolyaNeumann

open Set Metric
open scoped Real InnerProductSpace ComplexConjugate

theorem normalizedConormalPrincipal_single (n : ℤ) :
    normalizedConormalPrincipal (stdBasisZ n) =
      ((|(n : ℝ)| / (1 + |(n : ℝ)|) : ℝ) : ℂ) • stdBasisZ n := by
  apply lp.ext; funext k
  rw [normalizedConormal_principal_apply]
  by_cases hkn : k = n <;> simp [stdBasisZ_apply, lp.single_apply, hkn]

theorem diskAntiholomorphicH1Test_principal_conormal (m : ℕ)
    (w : NeumannH1 (ball (0 : ℂ) 1)) :
    (∑ i : Fin 2, ⟪h1Gradient (ball (0 : ℂ) 1) i w,
      h1Gradient (ball (0 : ℂ) 1) i (diskAntiholomorphicH1Test m)⟫_ℂ) =
      ⟪diskHalfTrace w, normalizedConormalPrincipal (diskHalfTrace (diskAntiholomorphicH1Test m))⟫_ℂ := by
  have hg := congrArg conj (disk_gradient_form_antiholomorphicTest m w)
  simp only [map_sum, inner_conj_symm, map_mul, Complex.conj_ofReal, Complex.conj_natCast, map_ofNat] at hg
  rw [hg, diskHalfTrace_antiholomorphicTest, map_smul, normalizedConormalPrincipal_single, smul_smul,
    inner_smul_right, stdBasisZ_apply, lp.inner_single_right, diskHalfTrace_apply, boundaryFourier_apply]
  simp only [RCLike.inner_apply, one_mul, Int.cast_neg, Int.cast_natCast, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m), map_mul, Complex.conj_ofReal]
  have hr : diskHardyTraceScale m ^ 2 * ((m : ℝ) / (1 + m)) = 2 * π * m := by
    rw [diskHardyTraceScale_sq m]; push_cast; field_simp; ring
  calc _ = ((2 * π * (m : ℝ) : ℝ) : ℂ) * conj (fourierCoeffOn Real.two_pi_pos (diskH1Trace w : ℝ → ℂ) (-(m : ℤ))) := by
        push_cast; ring
    _ = ((diskHardyTraceScale m ^ 2 * ((m : ℝ) / (1 + m)) : ℝ) : ℂ) *
          conj (fourierCoeffOn Real.two_pi_pos (diskH1Trace w : ℝ → ℂ) (-(m : ℤ))) := by rw [hr]
    _ = _ := by
        simp only [diskHardyTraceScale, sobWeight, Int.cast_neg, Int.cast_natCast, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m), Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_pow]
        ring

def h1GradientPairRight (Ω : Set ℂ) (w : NeumannH1 Ω) : NeumannH1 Ω →L[ℂ] ℂ :=
  (innerSL ℂ (h1GradientVector Ω w)).comp (h1GradientVector Ω)

theorem h1GradientPairRight_apply (Ω : Set ℂ) (w u : NeumannH1 Ω) :
    h1GradientPairRight Ω w u = ∑ i : Fin 2, ⟪h1Gradient Ω i w, h1Gradient Ω i u⟫_ℂ := by
  change ⟪h1GradientVector Ω w, h1GradientVector Ω u⟫_ℂ = _
  simp only [PiLp.inner_apply, h1GradientVector_apply]

theorem diskHardyExtension_principal_conormal (b : L2Z) (w : NeumannH1 (ball (0 : ℂ) 1)) :
    (∑ i : Fin 2, ⟪h1Gradient (ball (0 : ℂ) 1) i w, h1Gradient (ball (0 : ℂ) 1) i (diskHardyExtension b)⟫_ℂ) =
      ⟪diskHalfTrace w, normalizedConormalPrincipal ((1 - posProj) b)⟫_ℂ := by
  let A := h1GradientPairRight (ball (0 : ℂ) 1) w
  let B := (innerSL ℂ (diskHalfTrace w)).comp (normalizedConormalPrincipal.comp diskHalfTrace)
  have hA := A.hasSum (diskHardyExtension_hasSum b)
  rw [show (fun m : ℕ => A ((b (-(m : ℤ)) / (diskHardyTraceScale m : ℂ)) • diskAntiholomorphicH1Test m)) =
      (fun m : ℕ => B ((b (-(m : ℤ)) / (diskHardyTraceScale m : ℂ)) • diskAntiholomorphicH1Test m)) from
    funext fun m => by
      simp only [map_smul]; congr 1
      change h1GradientPairRight (ball (0 : ℂ) 1) w (diskAntiholomorphicH1Test m) =
        ⟪diskHalfTrace w, normalizedConormalPrincipal (diskHalfTrace (diskAntiholomorphicH1Test m))⟫_ℂ
      rw [h1GradientPairRight_apply]
      exact diskAntiholomorphicH1Test_principal_conormal m w] at hA
  have h := hA.unique (B.hasSum (diskHardyExtension_hasSum b))
  change h1GradientPairRight (ball (0 : ℂ) 1) w (diskHardyExtension b) =
    ⟪diskHalfTrace w, normalizedConormalPrincipal (diskHalfTrace (diskHardyExtension b))⟫_ℂ at h
  simpa only [h1GradientPairRight_apply, diskHalfTrace_diskHardyExtension] using h

theorem localConformalHardyH1Extension_principal_conormal (D : ConformalChart) (b : L2Z)
    (w : NeumannH1 D.Ω) :
    (∑ i : Fin 2, ⟪h1Gradient D.Ω i w, h1Gradient D.Ω i (localConformalHardyH1Extension D b)⟫_ℂ) =
      ⟪localConformalDiskHalfTrace D.hR D.F D.hFs D.hL w, normalizedConormalPrincipal ((1 - posProj) b)⟫_ℂ := by
  rw [← localConformalH1Pullback_gradient_inner D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC,
    localConformalH1Pullback_hardyExtension]
  exact diskHardyExtension_principal_conormal b (D.pull w)

end PolyaNeumann

end
