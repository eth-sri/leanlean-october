module

public import OAI.NumberTheory.DirichletL.Descent.FirstBlocks
public import OAI.NumberTheory.DirichletL.Descent.FirstProfileUniform

public section

namespace OAI.SevenEighths.InverseMoment

open JointLogSeparation MeasureTheory

open scoped SchwartzMap

noncomputable section

theorem first_fresh_physical_profile
    (W₁ W₂ ω₁ ω₂ : ℝ → ℂ) (Φ) (V)
    (s q) (hspos : ∀ i, 0 < s i) (hq : ∀ i, 0 < q i) (K)
    (density : Frequency × (Fin 9 → ℝ) → ℂ) (normalization)
    (he : ∀ y : Fin 9 → ℝ, normalization * firstPoissonProfile W₁ W₂ Φ V
        (K*s 6/(s 3*s 4* s 5 ^2*s 7*s 8)) y =
      ∫ z : Frequency × (Fin 9 → ℝ),density z *
        pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope y z.1 z.2)
    (hω₁ : W₁ (q 0*q 2*q 5*q 7/(s 0*s 2*s 5*s 7)) ≠ 0 → ω₁ (q 7/s 7) = 1)
    (hω₂ : W₂ (q 1*q 2*q 5*q 8/(s 1*s 2*s 5*s 8)) ≠ 0 → ω₂ (q 8/s 8) = 1)
    (hcut : ω₁ (q 7/s 7) ≠ 0 → ω₂ (q 8/s 8) ≠ 0 → ∀ i, V i (firstRelativeLog q s i) = 1) :
    normalization * firstNormProfile (fun x => W₁ (x/(s 0*s 2*s 5*s 7)))
      (fun x => W₂ (x/(s 1*s 2*s 5*s 8))) Φ (fun _ _ => 1) K q =
    (firstRootScale s:ℂ)⁻¹*(ω₁ (q 7/s 7)*ω₂ (q 8/s 8))*
      ∫ z : Frequency × (Fin 9 → ℝ),density z *
        pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope (firstRelativeLog q s) z.1 z.2 := by
  by_cases hw₁ : ω₁ (q 7/s 7) = 0
  · simp only [firstNormProfile,show W₁ (q 0*q 2*q 5*q 7/(s 0*s 2*s 5*s 7)) = 0 by grind,hw₁,mul_zero,zero_mul,zero_div]
  by_cases hw₂ : ω₂ (q 8/s 8) = 0
  · simp only [firstNormProfile,show W₂ (q 1*q 2*q 5*q 8/(s 1*s 2*s 5*s 8)) = 0 by grind,hw₂,mul_zero,zero_mul,zero_div]
  have hcut' := hcut hw₁ hw₂
  have hnom := show firstNormProfile (fun x => W₁ (x/(s 0*s 2*s 5*s 7))) (fun x => W₂ (x/(s 1*s 2*s 5*s 8))) Φ (fun i y => (fun _ _ => 1) i (y-Real.log (s i))) K q = ((firstRootScale s : ℝ):ℂ)⁻¹ * firstNormProfile W₁ W₂ Φ (fun _ _ => 1) (K*s 6/(s 3*s 4* s 5 ^2*s 7*s 8)) (fun i => q i/s i) by
      have hd : q 3/s 3 *Real.sqrt (q 4/s 4)*(q 5/s 5)*
          Real.sqrt (q 7/s 7)*Real.sqrt (q 8/s 8) =
          q 3*Real.sqrt (q 4)*q 5*Real.sqrt (q 7)*Real.sqrt (q 8) /firstRootScale s := by
        rw [Real.sqrt_div (hq 4).le,Real.sqrt_div (hq 7).le,Real.sqrt_div (hq 8).le]
        unfold firstRootScale
        ring
      unfold firstNormProfile
      simp only [Real.log_div (hq _).ne' (hspos _).ne']
      rw [show q 0/s 0 *(q 2/s 2)*(q 5/s 5)*(q 7/s 7) = q 0*q 2*q 5*q 7/(s 0*s 2*s 5*s 7) by ring,show q 1/s 1 *(q 2/s 2)*(q 5/s 5)*(q 8/s 8) = q 1*q 2*q 5*q 8/(s 1*s 2*s 5*s 8) by ring,show K*s 6/(s 3*s 4* s 5 ^2*s 7*s 8) *(q 6/s 6)/ (q 3/s 3 *(q 4/s 4)*(q 5/s 5)^2*(q 7/s 7)*(q 8/s 8)) = K*q 6/(q 3*q 4* q 5 ^2*q 7*q 8) by field_simp [(hspos 3).ne', (hspos 4).ne', (hspos 5).ne', (hspos 6).ne', (hspos 7).ne', (hspos 8).ne'], show (↑(q 3/s 3):ℂ)*↑(Real.sqrt (q 4/s 4))*↑(q 5/s 5)* ↑(Real.sqrt (q 7/s 7))*↑(Real.sqrt (q 8/s 8)) = q 3 *↑(Real.sqrt (q 4))* q 5 *↑(Real.sqrt (q 7))*↑(Real.sqrt (q 8)) / firstRootScale s by exact_mod_cast hd]
      have hDc : (firstRootScale s:ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (firstRootScale_pos s hspos).ne'
      grind
  have hfull : normalization * firstNormProfile W₁ W₂ Φ (fun _ _ => 1)
      (K*s 6/(s 3*s 4* s 5 ^2*s 7*s 8)) (fun i => q i/s i) =
      ∫ z : Frequency × (Fin 9 → ℝ), density z *
        pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope (firstRelativeLog q s) z.1 z.2 := by
    have hp := firstPoissonProfile_log W₁ W₂ Φ V
      (K*s 6/(s 3*s 4* s 5 ^2*s 7*s 8)) (fun i => q i/s i)
      (fun i => div_pos (hq i) (hspos i))
    have hc : firstPoissonProfile W₁ W₂ Φ V
        (K*s 6/(s 3*s 4* s 5 ^2*s 7*s 8)) (firstRelativeLog q s) =
        firstNormProfile W₁ W₂ Φ (fun _ _ => 1)
          (K*s 6/(s 3*s 4* s 5 ^2*s 7*s 8)) (fun i => q i/s i) := by
      unfold firstRelativeLog
      rw [hp]
      simp only [firstRelativeLog] at hcut'
      simp only [firstNormProfile,hcut',Finset.prod_const_one]
    grind
  have hm : firstNormProfile (fun x => W₁ (x/(s 0*s 2*s 5*s 7)))
      (fun x => W₂ (x/(s 1*s 2*s 5*s 8))) Φ (fun _ _ => 1) K q =
      ω₁ (q 7/s 7)*ω₂ (q 8/s 8) *
      firstNormProfile (fun x => W₁ (x/(s 0*s 2*s 5*s 7)))
        (fun x => W₂ (x/(s 1*s 2*s 5*s 8))) Φ (fun _ _ => 1) K q := by
    by_cases h1 : W₁ (q 0*q 2*q 5*q 7/(s 0*s 2*s 5*s 7)) = 0
    · simp only [firstNormProfile,h1,mul_zero,zero_mul,zero_div]
    by_cases h2 : W₂ (q 1*q 2*q 5*q 8/(s 1*s 2*s 5*s 8)) = 0
    · simp only [firstNormProfile,h2,mul_zero,zero_mul,zero_div]
    grind
  grind
