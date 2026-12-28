module

public import OAI.NumberTheory.DirichletL.Inversion.ClippingProfiles
public import OAI.NumberTheory.DirichletL.Descent.SecondFreshMeasure
public import OAI.NumberTheory.DirichletL.Descent.ProfileIntegral

@[expose] public noncomputable section

namespace OAI

open MeasureTheory FourierBridge JointLogSeparation EisensteinSchwartzPoisson SevenEighths.InverseMoment

open scoped SchwartzMap FourierTransform ContDiff

namespace SevenEighths.InverseInitialProfile

section
variable (g : 𝓢(ℝ, ℂ))

section
variable (c θ : ℝ)

def clippedTwist  :=
  frequencyTwist (SchwartzMap.compSubConstCLM ℂ (-Real.log c) g) θ

@[simp] theorem clippedTwist_apply (y : ℝ) :
    clippedTwist g c θ y = logPhase θ y * g (y + Real.log c) := by
  simp [clippedTwist]

section
variable (t : ℝ)

def sourceDensity  :=
  logPhase (t-θ) (Real.log c) * (𝓕 g) (t-θ)

theorem fourier_clippedTwist :
    (𝓕 (clippedTwist g c θ)) t = sourceDensity g c θ t := by
  rw [SchwartzMap.fourier_coe, show (clippedTwist g c θ : ℝ → ℂ) = fun y => logPhase θ y * g (y + Real.log c) by
      ext y
      simp, InverseClippingProfiles.fourier_translated_twist]
  rfl

theorem sourceDensity_norm :
    ‖sourceDensity g c θ t‖ = ‖(𝓕 g) (t-θ)‖ := by
  simp [sourceDensity, logPhase_norm]

end

end

theorem sourceDensity_moment_uniform (J) :
    ∃ C, 0 ≤ C ∧ ∀ c θ,
      Integrable (fun t => (1+‖t‖)^J * ‖sourceDensity g c θ t‖) ∧
      ∫ t : ℝ, (1+‖t‖)^J * ‖sourceDensity g c θ t‖ ≤
        C*(1+‖θ‖)^ InverseClippingProfiles.momentOrder J := by
  obtain ⟨C, hC, hb⟩ := show ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ θ : ℝ, Integrable (fun t : ℝ => (1+‖t‖)^J * ‖(𝓕 (fun y => logPhase θ y * g (y+ρ))) t‖) ∧ ∫ t : ℝ, (1+‖t‖)^J * ‖(𝓕 (fun y => logPhase θ y * g (y+ρ))) t‖ ≤ C*(1+‖θ‖)^ OAI.SevenEighths.InverseClippingProfiles.momentOrder J by
      obtain ⟨C, hC, hb⟩ := InverseMoment.frequencyTwist_fourier_moment J g
      refine ⟨C, hC, ?_⟩
      intro ρ θ
      have he (t : ℝ) : ‖(𝓕 (fun y => logPhase θ y * g (y+ρ))) t‖ =
          ‖(𝓕 (frequencyTwist g θ)) t‖ := by
        rw [OAI.SevenEighths.InverseClippingProfiles.norm_fourier_translated_twist, congrFun (SchwartzMap.fourier_coe _) t, show frequencyTwist g θ = fun y => logPhase θ y * g y by
            funext y
            simp, OAI.SevenEighths.InverseClippingProfiles.fourier_phase_shift]
      simp_rw [he]
      exact ⟨AnalyticBridge.schwartz_fourier_one_plus_integrable _ _, hb θ⟩
  refine ⟨C, hC, ?_⟩
  intro c θ
  simpa only [InverseClippingProfiles.fourier_translated_twist, sourceDensity,
    SchwartzMap.fourier_coe] using hb _ θ

end

section
variable (W : ℝ → ℂ)

def clippedSource (c θ x)  :=
  logPhase θ (Real.log x) * W (c*x)

theorem clipped_log_source (a b) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    {c } (hc : 0 < c) (θ y) :
    clippedTwist (CubicReflectionKernel.logSchwartz W a b ha hs hW) c θ y =
      clippedSource W c θ (Real.exp y) := by
  simp only [clippedTwist_apply, CubicReflectionKernel.logSchwartz_apply,
    clippedSource, Real.log_exp, Real.exp_add, Real.exp_log hc]
  ring

end

def normalizedProfile (W₁ W₂) (Φ)
    (V) (R L) (y)  :=
  Real.exp (-3*L) * secondPoissonProfile W₁ W₂ Φ V R y

section
variable (g : Fin 6 → 𝓢(ℝ, ℂ)) (g₁ g₂ b₃ : 𝓢(ℝ, ℂ)) (c₁ c₂ θ₁ θ₂ L : ℝ)

def familyDensity (p)  :=
  Real.exp (-3*L) * fullProfileDensity g
    (𝓕 (clippedTwist g₁ c₁ θ₁)) (𝓕 (clippedTwist g₂ c₂ θ₂)) b₃ p

section
variable (J : ℕ)

theorem familyDensity_weighted_integrable :
    Integrable (fun p =>
      tripleHeight J p.1 * coordinateHeight J p.2 *
        ‖familyDensity g g₁ g₂ b₃ c₁ c₂ θ₁ θ₂ L p‖) := by
  convert (InverseMoment.fullProfileDensity_weighted_integrable g
    (𝓕 (clippedTwist g₁ c₁ θ₁)) (𝓕 (clippedTwist g₂ c₂ θ₂)) b₃ J).const_mul
      (Real.exp (-3*L)) using 1
  funext p
  simp only [familyDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  ring

theorem familyDensity_weighted_integral :
    ∫ p : Frequency × (Fin 6 → ℝ),
      tripleHeight J p.1 * coordinateHeight J p.2 *
        ‖familyDensity g g₁ g₂ b₃ c₁ c₂ θ₁ θ₂ L p‖ =
    Real.exp (-3*L) *
      (∫ t : ℝ, (1+‖t‖)^J * ‖sourceDensity g₁ c₁ θ₁ t‖) *
      (∫ t : ℝ, (1+‖t‖)^J * ‖sourceDensity g₂ c₂ θ₂ t‖) *
      (∫ t : ℝ, (1+‖t‖)^J * ‖b₃ t‖) *
      ∏ i, ∫ u : ℝ, (1+‖u‖)^J * ‖(𝓕 (g i)) u‖ := by
  have he (p : Frequency × (Fin 6 → ℝ)) :
      tripleHeight J p.1 * coordinateHeight J p.2 *
        ‖familyDensity g g₁ g₂ b₃ c₁ c₂ θ₁ θ₂ L p‖ =
      Real.exp (-3*L) * (tripleHeight J p.1 * coordinateHeight J p.2 *
        ‖fullProfileDensity g (𝓕 (clippedTwist g₁ c₁ θ₁))
          (𝓕 (clippedTwist g₂ c₂ θ₂)) b₃ p‖) := by
    simp only [familyDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    ring
  simp_rw [he]
  rw [integral_const_mul, InverseMoment.fullProfileDensity_weighted_integral]
  simp only [tripleHeight]
  rw [tripleCoefficient_weighted_integral]
  simp only [fourier_clippedTwist]
  ring

end

end

section
variable (g₁ g₂ Φ : 𝓢(ℝ, ℂ)) (V : Fin 6 → ℝ → ℂ)

def logFamilyProfile (c₁ c₂ θ₁ θ₂ R L) (y : Fin 6 → ℝ)  :=
  Real.exp (-3*L) *
    ((∏ i, secondRootWindows V i (y i)) *
      clippedTwist g₁ c₁ θ₁ (∑ i, secondLeftSlope i*y i) *
      clippedTwist g₂ c₂ θ₂ (∑ i, secondRightSlope i*y i) *
      paperRadialFourier Φ (R*Real.exp (∑ i, secondKernelSlope i*y i)))

theorem family_common_measure (M : Fin 6 → ℝ)
    (hV : ∀ i, ContDiff ℝ ∞ (V i)) (hS : ∀ i, HasCompactSupport (V i))
    (hM : ∀ i, 0 ≤ M i) (hbox : ∀ i y, V i y ≠ 0 → |y| ≤ M i) (A J) :
    ∃ C, 0 ≤ C ∧ ∀ R, 0 < R → ∃ b₃,
      ∀ c₁ c₂ θ₁ θ₂ L, 0 ≤ L →
      (∀ y,
        logFamilyProfile g₁ g₂ Φ V c₁ c₂ θ₁ θ₂ R L y =
          ∫ p : Frequency × (Fin 6 → ℝ),
            familyDensity (secondRootSchwartz V hV hS) g₁ g₂ b₃ c₁ c₂ θ₁ θ₂ L p *
              pureProfileMode secondLeftSlope secondRightSlope secondKernelSlope y p.1 p.2) ∧
      Integrable (fun p =>
        tripleHeight J p.1 * coordinateHeight J p.2 *
          ‖familyDensity (secondRootSchwartz V hV hS) g₁ g₂ b₃ c₁ c₂ θ₁ θ₂ L p‖) ∧
      (1+R)^A * ∫ p : Frequency × (Fin 6 → ℝ),
        tripleHeight J p.1 * coordinateHeight J p.2 *
          ‖familyDensity (secondRootSchwartz V hV hS) g₁ g₂ b₃ c₁ c₂ θ₁ θ₂ L p‖ ≤
        C * ((1+‖θ₁‖)^ InverseClippingProfiles.momentOrder J *
          (1+‖θ₂‖)^ InverseClippingProfiles.momentOrder J) := by
  obtain ⟨C₃, hC₃, hsep⟩ := paperRadialFourier_log_separation_envelope
    Φ (secondRootWindows V) secondKernelSlope M hM (by
        intro i y hy
        fin_cases i <;> apply hbox _ y
        all_goals first | exact hy | exact (div_ne_zero_iff.mp hy).1) A J
  obtain ⟨C₁, hC₁, h₁⟩ := sourceDensity_moment_uniform g₁ J
  obtain ⟨C₂, hC₂, h₂⟩ := sourceDensity_moment_uniform g₂ J
  let D : ℝ := ∏ i, ∫ u : ℝ, (1+‖u‖)^J *
    ‖(𝓕 (secondRootSchwartz V hV hS i)) u‖
  refine ⟨C₁*C₂*C₃*D, by positivity, ?_⟩
  intro R hR
  obtain ⟨b₃, he, _, hm, _⟩ := hsep R hR
  refine ⟨b₃, ?_⟩
  intro c₁ c₂ θ₁ θ₂ L hL
  refine ⟨?_, familyDensity_weighted_integrable _ _ _ _ _ _ _ _ _ _, ?_⟩
  · intro y
    have hid := descent_profile_identity (clippedTwist g₁ c₁ θ₁) (clippedTwist g₂ c₂ θ₂)
      Φ (secondRootWindows V) secondLeftSlope secondRightSlope secondKernelSlope R b₃ he y
    have habs := profile_integral_coordinate_absorption (secondRootSchwartz V hV hS)
      (𝓕 (clippedTwist g₁ c₁ θ₁)) (𝓕 (clippedTwist g₂ c₂ θ₂)) b₃
      secondLeftSlope secondRightSlope secondKernelSlope y
    rw [show logFamilyProfile g₁ g₂ Φ V c₁ c₂ θ₁ θ₂ R L y = (Real.exp (-3*L) : ℂ) * ∫ p : Frequency × (Fin 6 → ℝ), fullProfileDensity (secondRootSchwartz V hV hS) (𝓕 (clippedTwist g₁ c₁ θ₁)) (𝓕 (clippedTwist g₂ c₂ θ₂)) b₃ p * pureProfileMode secondLeftSlope secondRightSlope secondKernelSlope y p.1 p.2 by
        unfold logFamilyProfile
        rw [hid]
        congr 1
        rw [full_density_mode_fubini]
        simpa only [profileMode, secondRootSchwartz, rootSchwartz_apply] using habs, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    unfold familyDensity
    ring
  · rw [familyDensity_weighted_integral]
    have hnorm : Real.exp (-3*L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have heq : (1+R)^A * (Real.exp (-3*L) *
        (∫ t : ℝ, (1+‖t‖)^J * ‖sourceDensity g₁ c₁ θ₁ t‖) *
        (∫ t : ℝ, (1+‖t‖)^J * ‖sourceDensity g₂ c₂ θ₂ t‖) *
        (∫ t : ℝ, (1+‖t‖)^J * ‖b₃ t‖) * D) =
      Real.exp (-3*L) * ((∫ t : ℝ, (1+‖t‖)^J * ‖sourceDensity g₁ c₁ θ₁ t‖) *
        (∫ t : ℝ, (1+‖t‖)^J * ‖sourceDensity g₂ c₂ θ₂ t‖) *
        ((1+R)^A * ∫ t : ℝ, (1+‖t‖)^J * ‖b₃ t‖) * D) := by ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul ((h₁ c₁ θ₁).2) ((h₂ c₂ θ₂).2) (integral_nonneg (fun _ => by positivity))
                  (mul_nonneg hC₁ (by positivity))) hm (by positivity) (by positivity)) (show 0 ≤ D by positivity)) (Real.exp_pos _).le).trans
      ((mul_le_of_le_one_left (by positivity) hnorm).trans_eq (by ring))

end

theorem clippedSource_conjugate (W) (c θ x) :
    star (clippedSource W c θ x) = clippedSource (fun x => star (W x)) c (-θ) x := by
  simp only [clippedSource, star_mul, SecondPassIntegration.logPhase_conjugate]
  ring

def columnCenter (D B v : ℝ)  := D-B-v

def prefactorCenter (m D B θ : ℝ)  := m-2*D+B-θ

def radialCenter (m H θ D B : ℝ)  := m+H-θ-2*(D-B)

theorem initial_normalization_scalar {Z } (hZ : 0 < Z) (κ η) :
    Z^(κ+3*η) * Real.exp (-3*(η*Real.log Z)) = Z^κ := by
  rw [show Real.exp (-3*(η*Real.log Z)) = Z^(-3*η) by
      rw [Real.rpow_def_of_pos hZ]
      congr 1
      ring, ← Real.rpow_add hZ]
  congr 1
  ring

section
variable (W₁ W₂ : ℝ → ℂ)

section
variable (Φ : 𝓢(ℝ, ℂ))

def physicalKernel
    (Z D m : ℝ) (q : Fin 6 → ℝ)  :=
  (Z^(-D)*Z^m/(q 1*q 2*Real.sqrt (q 4*q 5)) : ℝ) *
    W₁ (q 0*q 2*q 4/Z^D) * W₂ (q 0*q 2*q 5/Z^D) *
      paperRadialFourier Φ (Z^m*q 3/(q 1* q 2 ^2*q 4*q 5))

theorem physicalKernel_nominal
    {Z } (hZ : 0 < Z) (D B v m θ H)
    (q) (hq : ∀ i, 0 < q i) :
    physicalKernel W₁ W₂ Φ Z D m q =
      (Z^ prefactorCenter m D B θ : ℝ) *
        secondNormProfile W₁ W₂ Φ (fun _ _ => 1) (Z^ radialCenter m H θ D B)
          (secondRelativeNorm q (Z^B) (Z^θ) (Z^v) (Z^H) (Z^ columnCenter D B v)) := by
  have hn := secondNormProfile_nominal W₁ W₂ Φ
    (Z^B) (Z^θ) (Z^v) (Z^H) (Z^ columnCenter D B v) (Z^m)
    (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _)
    (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _)
    (Real.rpow_pos_of_pos hZ _) q hq
  rw [show Z^B * Z^v * Z^ columnCenter D B v = Z^D by
      rw [← Real.rpow_add hZ, ← Real.rpow_add hZ]
      congr 1
      unfold columnCenter
      ring, show Z^m * Z^H / (Z^θ * (Z^v)^2 * (Z^ columnCenter D B v)^2) = Z^ radialCenter m H θ D B by
      simp only [pow_two]
      rw [← Real.rpow_add hZ, ← Real.rpow_add hZ, ← Real.rpow_add hZ,
        ← Real.rpow_add hZ, ← Real.rpow_add hZ, ← Real.rpow_sub hZ]
      congr 1
      unfold columnCenter radialCenter
      ring] at hn
  rw [show physicalKernel W₁ W₂ Φ Z D m q = ((Z^(-D)*Z^m : ℝ) : ℂ) * secondNormProfile (fun x => W₁ (x/Z^D)) (fun x => W₂ (x/Z^D)) Φ (fun _ _ => 1) (Z^m) q by
      unfold physicalKernel secondNormProfile
      rw [Real.sqrt_mul (hq 4).le]
      simp only [Finset.prod_const_one, one_mul, Complex.ofReal_div, Complex.ofReal_mul]
      ring, hn]
  rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    ← div_eq_mul_inv, show Z^(-D) * Z^m / (Z^θ * Z^v * Z^ columnCenter D B v) = Z^ prefactorCenter m D B θ by
        rw [← Real.rpow_add hZ, ← Real.rpow_add hZ, ← Real.rpow_add hZ,
          ← Real.rpow_sub hZ]
        congr 1
        unfold columnCenter prefactorCenter
        ring]
  rfl

end

theorem normalizedProfile_eq_family (a b) (ha : 0 < a)
    (hs₁ : Function.support W₁ ⊆ Set.Icc a b) (hs₂ : Function.support W₂ ⊆ Set.Icc a b)
    (hW₁ : ContDiff ℝ ∞ W₁) (hW₂ : ContDiff ℝ ∞ W₂)
    (Φ) (V)
    {c₁ c₂ } (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (θ₁ θ₂ R L)
    (y) :
    normalizedProfile (clippedSource W₁ c₁ θ₁) (clippedSource W₂ c₂ θ₂) Φ V R L y =
      logFamilyProfile (CubicReflectionKernel.logSchwartz W₁ a b ha hs₁ hW₁)
        (CubicReflectionKernel.logSchwartz W₂ a b ha hs₂ hW₂)
        Φ V c₁ c₂ θ₁ θ₂ R L y := by
  unfold normalizedProfile logFamilyProfile secondPoissonProfile
  grind [clipped_log_source]

theorem fresh_profile_restore (w₁ w₂ : ℝ → ℂ) (Φ)
    (V) (R L) (x) (hx : ∀ i, 0 < x i)
    (hw₁ : W₁ (x 0*x 2*x 4) ≠ 0 → w₁ (x 4) = 1)
    (hw₂ : W₂ (x 0*x 2*x 5) ≠ 0 → w₂ (x 5) = 1)
    (hV : w₁ (x 4) ≠ 0 → w₂ (x 5) ≠ 0 → ∀ i, V i (Real.log (x i)) = 1) :
    (Real.exp (-3*L) : ℂ) * secondNormProfile W₁ W₂ Φ (fun _ _ => 1) R x =
      w₁ (x 4)*w₂ (x 5) * normalizedProfile W₁ W₂ Φ V R L (fun i => Real.log (x i)) := by
  unfold normalizedProfile
  rw [secondPoissonProfile_log W₁ W₂ Φ V R x hx]
  by_cases h1 : W₁ (x 0*x 2*x 4) = 0
  · simp only [secondNormProfile, h1, mul_zero, zero_mul, zero_div]
  by_cases h2 : W₂ (x 0*x 2*x 5) = 0
  · simp only [secondNormProfile, h2, mul_zero, zero_mul, zero_div]
  simp only [secondNormProfile, hV (by grind) (by grind), hw₁ h1, hw₂ h2, Finset.prod_const_one, one_mul]

end

section
variable (q : Fin 6 → ℝ)

section
variable (Z D B v θ H : ℝ)

def relativeNorm  :=
  secondRelativeNorm q (Z^B) (Z^θ) (Z^v) (Z^H) (Z^ columnCenter D B v)

def relativeLog (i)  :=
  Real.log (relativeNorm q Z D B v θ H i)

end

theorem relativeNorm_pos (hq : ∀ i, 0 < q i)
    {Z } (hZ : 0 < Z) (D B v θ H) :
    ∀ i, 0 < relativeNorm q Z D B v θ H i :=
  secondRelativeNorm_pos q hq _ _ _ _ _
    (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _)
    (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _)
    (Real.rpow_pos_of_pos hZ _)

end

variable (W₁ W₂ : ℝ → ℂ)

def PhysicalIdentityAt (Φ)
    (V : Fin 6 → ℝ → ℂ) (g) (g₁ g₂ b₃)
    (Z D B v m θ H η c₁ c₂ θ₁ θ₂)  :=
  ∀ (w₁ w₂ : ℝ → ℂ) (q : Fin 6 → ℝ), (∀ i, 0 < q i) →
    (clippedSource W₁ c₁ θ₁
      (relativeNorm q Z D B v θ H 0 * relativeNorm q Z D B v θ H 2 *
        relativeNorm q Z D B v θ H 4) ≠ 0 → w₁ (relativeNorm q Z D B v θ H 4) = 1) →
    (clippedSource W₂ c₂ θ₂
      (relativeNorm q Z D B v θ H 0 * relativeNorm q Z D B v θ H 2 *
        relativeNorm q Z D B v θ H 5) ≠ 0 → w₂ (relativeNorm q Z D B v θ H 5) = 1) →
    (w₁ (relativeNorm q Z D B v θ H 4) ≠ 0 →
      w₂ (relativeNorm q Z D B v θ H 5) ≠ 0 →
      ∀ i, V i (relativeLog q Z D B v θ H i) = 1) →
    physicalKernel (clippedSource W₁ c₁ θ₁) (clippedSource W₂ c₂ θ₂) Φ Z D m q =
      (Z^(prefactorCenter m D B θ + 3*η) : ℝ) *
        (w₁ (relativeNorm q Z D B v θ H 4)*w₂ (relativeNorm q Z D B v θ H 5)) *
        ∫ p : Frequency × (Fin 6 → ℝ),
          familyDensity g g₁ g₂ b₃ c₁ c₂ θ₁ θ₂ (η*Real.log Z) p *
            pureProfileMode secondLeftSlope secondRightSlope secondKernelSlope
              (relativeLog q Z D B v θ H) p.1 p.2

theorem initial_physical_family_common_measure (a b) (ha : 0 < a)
    (hs₁ : Function.support W₁ ⊆ Set.Icc a b) (hs₂ : Function.support W₂ ⊆ Set.Icc a b)
    (hW₁ : ContDiff ℝ ∞ W₁) (hW₂ : ContDiff ℝ ∞ W₂)
    (Φ) (V) (M : Fin 6 → ℝ)
    (hV : ∀ i, ContDiff ℝ ∞ (V i)) (hS : ∀ i, HasCompactSupport (V i))
    (hM : ∀ i, 0 ≤ M i) (hbox : ∀ i y, V i y ≠ 0 → |y| ≤ M i) (A J) :
    let g := secondRootSchwartz V hV hS
    let g₁ := CubicReflectionKernel.logSchwartz W₁ a b ha hs₁ hW₁
    let g₂ := CubicReflectionKernel.logSchwartz W₂ a b ha hs₂ hW₂
    ∃ C, 0 ≤ C ∧ ∀ Z D B v m θ H η, 0 < Z → 0 ≤ η*Real.log Z →
      ∃ b₃, ∀ c₁ c₂ θ₁ θ₂, 0 < c₁ → 0 < c₂ →
      PhysicalIdentityAt W₁ W₂ Φ V g g₁ g₂ b₃ Z D B v m θ H η c₁ c₂ θ₁ θ₂ ∧
      Integrable (fun p =>
        tripleHeight J p.1 * coordinateHeight J p.2 *
          ‖familyDensity g g₁ g₂ b₃ c₁ c₂ θ₁ θ₂ (η*Real.log Z) p‖) ∧
      (1+Z^ radialCenter m H θ D B)^A * ∫ p : Frequency × (Fin 6 → ℝ),
        tripleHeight J p.1 * coordinateHeight J p.2 *
          ‖familyDensity g g₁ g₂ b₃ c₁ c₂ θ₁ θ₂ (η*Real.log Z) p‖ ≤
        C * ((1+‖θ₁‖)^ InverseClippingProfiles.momentOrder J *
          (1+‖θ₂‖)^ InverseClippingProfiles.momentOrder J) := by
  dsimp only
  obtain ⟨C, hC, hsep⟩ := family_common_measure
    _
    _
    Φ V M hV hS hM hbox A J
  refine ⟨C, hC, ?_⟩
  intro Z D B v m θ H η hZ hL
  obtain ⟨b₃, hb₃⟩ := hsep _ (Real.rpow_pos_of_pos hZ _)
  refine ⟨b₃, ?_⟩
  intro c₁ c₂ θ₁ θ₂ hc₁ hc₂
  obtain ⟨he, hi, hbound⟩ := hb₃ c₁ c₂ θ₁ θ₂ _ hL
  refine ⟨?_, hi, hbound⟩
  intro w₁ w₂ q hq hw₁ hw₂ hcut
  rw [show physicalKernel (OAI.SevenEighths.InverseInitialProfile.clippedSource W₁ c₁ θ₁) (OAI.SevenEighths.InverseInitialProfile.clippedSource W₂ c₂ θ₂) Φ Z D m q = (Z^(prefactorCenter m D B θ + 3*η) : ℝ) * (w₁ (relativeNorm q Z D B v θ H 4)*w₂ (relativeNorm q Z D B v θ H 5)) * normalizedProfile (OAI.SevenEighths.InverseInitialProfile.clippedSource W₁ c₁ θ₁) (OAI.SevenEighths.InverseInitialProfile.clippedSource W₂ c₂ θ₂) Φ V (Z^ radialCenter m H θ D B) (η*Real.log Z) (relativeLog q Z D B v θ H) by
      rw [physicalKernel_nominal (OAI.SevenEighths.InverseInitialProfile.clippedSource W₁ c₁ θ₁) (OAI.SevenEighths.InverseInitialProfile.clippedSource W₂ c₂ θ₂) Φ hZ D B v m θ H q hq, show relativeLog q Z D B v θ H =
        fun i => Real.log (relativeNorm q Z D B v θ H i) by rfl, show (Z^ prefactorCenter m D B θ : ℝ) = (Z^(prefactorCenter m D B θ+3*η) : ℝ) * (Real.exp (-3*(η*Real.log Z)) : ℂ) by rw [← Complex.ofReal_mul, initial_normalization_scalar hZ], mul_assoc]
      simpa only [mul_assoc, relativeNorm] using congrArg
        (fun z : ℂ => (Z^(prefactorCenter m D B θ+3*η) : ℝ) * z) (fresh_profile_restore (OAI.SevenEighths.InverseInitialProfile.clippedSource W₁ c₁ θ₁) (OAI.SevenEighths.InverseInitialProfile.clippedSource W₂ c₂ θ₂) w₁ w₂ Φ V (Z^ radialCenter m H θ D B)
              (η*Real.log Z) (relativeNorm q Z D B v θ H)
              (relativeNorm_pos q hq hZ D B v θ H) hw₁ hw₂ hcut),
    normalizedProfile_eq_family W₁ W₂ a b ha hs₁ hs₂ hW₁ hW₂ Φ V hc₁ hc₂, he]
