module

public import OAI.NumberTheory.DirichletL.Inversion.InitialProfile
public import OAI.NumberTheory.DirichletL.Inversion.AmbientProfileTower

@[expose] public noncomputable section

namespace OAI

open MeasureTheory FourierBridge JointLogSeparation EisensteinSchwartzPoisson SevenEighths.InverseMoment SevenEighths.InverseInitialProfile SevenEighths.InverseAmbientProfileTower

open scoped SchwartzMap FourierTransform ContDiff

namespace SevenEighths.InverseSecondProfileUniform

section
variable (g : 𝓢(ℝ, ℂ))

section
variable (M a : ℝ) (hg : Function.support g ⊆ Set.Icc (-M) M)

def rooted : 𝓢(ℝ, ℂ) :=
  InverseClippingProfiles.rootSchwartz g M 0 1 0 a 0 zero_lt_one (by simp) hg

@[simp] theorem rooted_apply (y : ℝ) :
    rooted g M a hg y = (Real.exp (a*y) : ℂ)*g y := by
  simp [rooted, InverseClippingProfiles.rootSchwartz, InverseClippingProfiles.rootedWindow, InverseClippingProfiles.logWindow]

theorem rooted_support :
    Function.support (rooted g M a hg) ⊆ Set.Icc (-M) M := by
  intro y hy
  exact hg (by simpa using hy)

end

def translated (ρ : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compSubConstCLM ℂ (-ρ) g

@[simp] theorem translated_apply (ρ y : ℝ) :
    translated g ρ y = g (y+ρ) := by simp [translated]

theorem fourier_translated (ρ t) :
    (𝓕 (translated g ρ)) t = logPhase t ρ * (𝓕 g) t := by
  rw [SchwartzMap.fourier_coe, show (translated g ρ : ℝ → ℂ) = fun y => g (y+ρ) by
      ext y
      simp, InverseClippingProfiles.fourier_translate, ← SchwartzMap.fourier_coe]

end

def normalization (ρ : Fin 6 → ℝ) (c₁ c₂ L)  :=
  Real.exp (-6*L - ∑ i, InverseClippingProfiles.secondBalancedSlope i*ρ i +
    (Real.log c₁+Real.log c₂)/2)

section
variable (g : Fin 6 → 𝓢(ℝ, ℂ)) (g₁ g₂ b₃ : 𝓢(ℝ, ℂ)) (ρ : Fin 6 → ℝ) (c₁ c₂ θ₁ θ₂ L : ℝ) (p : Ambient (Fin 6))

def density  :=
  normalization ρ c₁ c₂ L *
    fullProfileDensity (fun i => translated (g i) (ρ i))
      (𝓕 (clippedTwist g₁ c₁ θ₁)) (𝓕 (clippedTwist g₂ c₂ θ₂)) b₃ p

theorem density_formula :
    density g g₁ g₂ b₃ ρ c₁ c₂ θ₁ θ₂ L p =
      normalization ρ c₁ c₂ L *
        (sourceDensity g₁ c₁ θ₁ p.1.1 * (sourceDensity g₂ c₂ θ₂ p.1.2.1 * b₃ p.1.2.2)) *
        ∏ i, logPhase (p.2 i) (ρ i) * (𝓕 (g i)) (p.2 i) := by
  simp only [density, fullProfileDensity, tripleCoefficient, coordinateDensity,
    fourier_translated, fourier_clippedTwist]
  ring

end

theorem fourier_twist (g) (θ t) :
    (𝓕 (frequencyTwist g θ)) t = (𝓕 g) (t-θ) := by
  rw [SchwartzMap.fourier_coe, show frequencyTwist g θ = fun y => logPhase θ y * g y by
      ext y
      simp, InverseClippingProfiles.fourier_phase_shift, ← SchwartzMap.fourier_coe]

theorem density_norm (g) (g₁ g₂ b₃)
    (ρ) (c₁ c₂ θ₁ θ₂ L) (p) :
    ‖density g g₁ g₂ b₃ ρ c₁ c₂ θ₁ θ₂ L p‖ = normalization ρ c₁ c₂ L *
      ‖twistedFullDensity g g₁ g₂ b₃ (θ₁,θ₂) p‖ := by
  rw [density_formula]
  simp only [norm_mul, norm_prod, sourceDensity_norm, logPhase_norm, one_mul,
    Complex.norm_real, Real.norm_eq_abs, normalization,
    abs_of_pos (Real.exp_pos _), twistedFullDensity, fullProfileDensity,
    tripleCoefficient, coordinateDensity, fourier_twist]
  ring

theorem translated_box (g : 𝓢(ℝ, ℂ)) (M B ρ)
    (hg : Function.support g ⊆ Set.Icc (-M) M) (hρ : |ρ| ≤ B)
    {y } (hy : translated g ρ y ≠ 0) : |y| ≤ M+B := by
  have h := hg (show g (y+ρ) ≠ 0 from by simpa only [translated_apply] using hy)
  grind

section
variable (g : Fin 6 → 𝓢(ℝ, ℂ)) (g₁ g₂ : 𝓢(ℝ, ℂ))

theorem density_weighted_integral (b₃)
    (ρ) (c₁ c₂ θ₁ θ₂ L) (J) :
    ∫ p : Ambient (Fin 6), ambientWeight J p *
      ‖density g g₁ g₂ b₃ ρ c₁ c₂ θ₁ θ₂ L p‖ = normalization ρ c₁ c₂ L *
        (∫ t : ℝ, (1+‖t‖)^J * ‖(𝓕 (frequencyTwist g₁ θ₁)) t‖) *
        (∫ t : ℝ, (1+‖t‖)^J * ‖(𝓕 (frequencyTwist g₂ θ₂)) t‖) *
        (∫ t : ℝ, (1+‖t‖)^J * ‖b₃ t‖) *
        ∏ i, ∫ t : ℝ, (1+‖t‖)^J * ‖(𝓕 (g i)) t‖ := by
  simp_rw [density_norm]
  have he (p : Ambient (Fin 6)) :
      ambientWeight J p * (normalization ρ c₁ c₂ L *
        ‖twistedFullDensity g g₁ g₂ b₃ (θ₁,θ₂) p‖) =
      normalization ρ c₁ c₂ L * (tripleHeight J p.1 * coordinateHeight J p.2 *
        ‖fullProfileDensity g (𝓕 (frequencyTwist g₁ θ₁))
          (𝓕 (frequencyTwist g₂ θ₂)) b₃ p‖) := by
    unfold ambientWeight tripleHeight coordinateHeight twistedFullDensity
    ring
  simp_rw [he]
  rw [integral_const_mul, InverseMoment.fullProfileDensity_weighted_integral]
  simp only [tripleHeight]
  rw [tripleCoefficient_weighted_integral]
  ring

section
variable (Φ : 𝓢(ℝ, ℂ))

def profile
    (ρ) (c₁ c₂ θ₁ θ₂ R L) (y : Fin 6 → ℝ)  :=
  normalization ρ c₁ c₂ L *
    ((∏ i, translated (g i) (ρ i) (y i)) *
      clippedTwist g₁ c₁ θ₁ (∑ i, secondLeftSlope i*y i) *
      clippedTwist g₂ c₂ θ₂ (∑ i, secondRightSlope i*y i) *
      paperRadialFourier Φ (R*Real.exp (∑ i, secondKernelSlope i*y i)))

theorem common_measure
    (M B : Fin 6 → ℝ) (b)
    (hM : ∀ i, 0 ≤ M i) (hB : ∀ i, 0 ≤ B i)
    (hg : ∀ i, Function.support (g i) ⊆ Set.Icc (-M i) (M i)) (A J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∃ b₃ : 𝓢(ℝ, ℂ),
      ∀ (ρ : Fin 6 → ℝ) (c₁ c₂ θ₁ θ₂ L : ℝ),
      (∀ i, |ρ i| ≤ B i) → 0 < c₁ → 0 < c₂ → c₁ ≤ b → c₂ ≤ b → 0 ≤ L →
      (∀ y : Fin 6 → ℝ, profile g g₁ g₂ Φ ρ c₁ c₂ θ₁ θ₂ R L y =
        ∫ p : Ambient (Fin 6), density g g₁ g₂ b₃ ρ c₁ c₂ θ₁ θ₂ L p *
          pureProfileMode secondLeftSlope secondRightSlope secondKernelSlope y p.1 p.2) ∧
      Integrable (fun p : Ambient (Fin 6) => ambientWeight J p *
        ‖density g g₁ g₂ b₃ ρ c₁ c₂ θ₁ θ₂ L p‖) ∧
      (1+R)^A * ∫ p : Ambient (Fin 6), ambientWeight J p *
        ‖density g g₁ g₂ b₃ ρ c₁ c₂ θ₁ θ₂ L p‖ ≤
        C*((1+‖θ₁‖)^ InverseClippingProfiles.momentOrder J *
          (1+‖θ₂‖)^ InverseClippingProfiles.momentOrder J) := by
  obtain ⟨C₃,hC₃,hsep⟩ := show ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∃ b₃ : 𝓢(ℝ, ℂ), (∀ (V : Fin 6 → ℝ → ℂ), (∀ i y, V i y ≠ 0 → |y| ≤ (fun i => M i + B i) i) → ∀ y : Fin 6 → ℝ, (∏ i, V i (y i))*paperRadialFourier Φ (R*Real.exp (∑ i, secondKernelSlope i*y i)) = ∫ t : ℝ, (∏ i, V i (y i)*logPhase t (secondKernelSlope i*y i))*b₃ t) ∧ (1+R)^A * ∫ t : ℝ, (1+‖t‖)^J * ‖b₃ t‖ ≤ C by
      let box : Fin 6 → ℝ → ℂ := fun i y => if |y| ≤ (fun i => M i + B i) i then 1 else 0
      obtain ⟨C,hC,hs⟩ := paperRadialFourier_log_separation_envelope Φ box
        secondKernelSlope (fun i => M i + B i) (fun i => add_nonneg (hM i) (hB i)) (by grind) A J
      refine ⟨C,hC,?_⟩
      intro R hR
      obtain ⟨b₃,he,_,hm,_⟩ := hs R hR
      refine ⟨b₃,?_,hm⟩
      intro V hV y
      simp only [Finset.prod_mul_distrib]
      by_cases hz : ∏ i, V i (y i) = 0
      · simp [hz]
      · have hall (i : Fin 6) : V i _ ≠ 0 :=
          (Finset.prod_ne_zero_iff.mp hz) i (Finset.mem_univ i)
        have hbox (i : Fin 6) : box i (y i) = 1 := by grind
        have h := he y
        simp only [hbox, one_mul, Finset.prod_const_one] at h
        rw [h, ← integral_const_mul]
        ring
  obtain ⟨C₁,hC₁,h₁⟩ := frequencyTwist_fourier_moment J g₁
  obtain ⟨C₂,hC₂,h₂⟩ := frequencyTwist_fourier_moment J g₂
  let D := ∏ i, ∫ t : ℝ, (1+‖t‖)^J * ‖(𝓕 (g i)) t‖
  let E := Real.exp (∑ i, |InverseClippingProfiles.secondBalancedSlope i| * B i +Real.log b)
  have hE : 0 ≤ E := by positivity
  refine ⟨E*C₁*C₂*C₃*D, by positivity, ?_⟩
  intro R hR
  obtain ⟨b₃,he,hm⟩ := hsep R hR
  refine ⟨b₃,?_⟩
  intro ρ c₁ c₂ θ₁ θ₂ L hρ hc₁ hc₂ hc₁b hc₂b hL
  refine ⟨?_, by
      simp_rw [density_norm]
      convert (InverseAmbientProfileTower.fullProfileDensity_weighted_integrable g
        (𝓕 (frequencyTwist g₁ θ₁)) (𝓕 (frequencyTwist g₂ θ₂)) b₃ J).const_mul
          (normalization ρ c₁ c₂ L) using 1
      funext p
      unfold twistedFullDensity
      ring, ?_⟩
  · intro y
    have habs := profile_integral_coordinate_absorption (fun i => translated (g i) (ρ i))
      (𝓕 (clippedTwist g₁ c₁ θ₁)) (𝓕 (clippedTwist g₂ c₂ θ₂)) b₃
      secondLeftSlope secondRightSlope secondKernelSlope y
    simp only [profileMode] at habs
    unfold profile
    rw [descent_profile_identity (clippedTwist g₁ c₁ θ₁) (clippedTwist g₂ c₂ θ₂)
          Φ (fun i => translated (g i) (ρ i)) secondLeftSlope secondRightSlope secondKernelSlope
          R b₃ (he _ (by grind [translated_box])) y, habs, ← full_density_mode_fubini, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    unfold density
    ring
  · rw [density_weighted_integral]
    have hn := show normalization ρ c₁ c₂ L ≤ Real.exp (∑ i, |InverseClippingProfiles.secondBalancedSlope i| *B i +Real.log b) by
        unfold normalization
        apply Real.exp_le_exp.mpr
        have hs : - ∑ i, InverseClippingProfiles.secondBalancedSlope i*ρ i ≤
            ∑ i, |InverseClippingProfiles.secondBalancedSlope i| *B i := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_le_sum
          intro i _
          calc
            _ ≤ _ := neg_le_abs _
            _ = _ := abs_mul _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left (hρ i) (abs_nonneg _)
        linarith [Real.log_le_log hc₁ hc₁b, Real.log_le_log hc₂ hc₂b]
    convert mul_le_mul hn (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (h₁ θ₁) (h₂ θ₂)
                  (integral_nonneg (fun _ => by positivity)) (by positivity)) hm (by positivity) (by positivity)) (show 0 ≤ D by positivity)) (by positivity) hE using 1 <;>
      (dsimp only [InverseClippingProfiles.momentOrder, E, D]; ring)

end

end

def positiveSource (g : 𝓢(ℝ, ℂ)) (c θ x)  :=
  logPhase θ (Real.log x)*g (Real.log x+Real.log c)

theorem positiveSource_logSchwartz (W) (a b) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    {c x } (hc : 0 < c) (hx : 0 < x) (θ) :
    positiveSource (CubicReflectionKernel.logSchwartz W a b ha hs hW) c θ x =
      clippedSource W c θ x := by
  simp only [positiveSource, CubicReflectionKernel.logSchwartz_apply,
    Real.exp_add, Real.exp_log hc, Real.exp_log hx, clippedSource]
  ring

section
variable (U : Fin 6 → 𝓢(ℝ, ℂ)) (g₁ g₂ Φ : 𝓢(ℝ, ℂ)) (M : Fin 6 → ℝ)

theorem balanced_profile_identity (m₁ m₂)
    (hU : ∀ i, Function.support (U i) ⊆ Set.Icc (-M i) (M i))
    (h₁ : Function.support g₁ ⊆ Set.Icc (-m₁) m₁)
    (h₂ : Function.support g₂ ⊆ Set.Icc (-m₂) m₂)
    (ρ) (c₁ c₂ θ₁ θ₂ R L) (y) :
    profile (fun i => rooted (U i) (M i) (InverseClippingProfiles.secondBalancedSlope i) (hU i))
      (rooted g₁ m₁ (-(1/2)) h₁) (rooted g₂ m₂ (-(1/2)) h₂)
      Φ ρ c₁ c₂ θ₁ θ₂ R L y =
      Real.exp (-6*L) * secondPoissonProfile
        (positiveSource g₁ c₁ θ₁) (positiveSource g₂ c₂ θ₂)
        Φ (fun i y => U i (y+ρ i)) R y := by
  have he := congrArg (fun x : ℝ => (x : ℂ)) (show normalization ρ c₁ c₂ L * (∏ i, Real.exp (InverseClippingProfiles.secondBalancedSlope i*(y i+ρ i))) * Real.exp (-(1/2:ℝ)*(∑ i, secondLeftSlope i*y i +Real.log c₁)) * Real.exp (-(1/2:ℝ)*(∑ i, secondRightSlope i*y i +Real.log c₂)) = Real.exp (-6*L)*Real.exp (InverseClippingProfiles.secondRootExponent y) by
      rw [normalization, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      norm_num [InverseClippingProfiles.secondBalancedSlope,
        InverseClippingProfiles.secondRootExponent, secondLeftSlope, secondRightSlope,
        Fin.sum_univ_succ]
      ring)
  simp only [Complex.ofReal_mul, Complex.ofReal_prod] at he
  unfold profile secondPoissonProfile
  rw [InverseClippingProfiles.secondRootWindows_prod]
  simp only [translated_apply, clippedTwist_apply, rooted_apply, positiveSource, Real.log_exp,
    Finset.prod_mul_distrib]
  grind

theorem second_profile_common_measure (B : Fin 6 → ℝ) (m₁ m₂ b)
    (hM : ∀ i, 0 ≤ M i) (hB : ∀ i, 0 ≤ B i)
    (hU : ∀ i, Function.support (U i) ⊆ Set.Icc (-M i) (M i))
    (h₁ : Function.support g₁ ⊆ Set.Icc (-m₁) m₁)
    (h₂ : Function.support g₂ ⊆ Set.Icc (-m₂) m₂) (A J) :
    let G := fun i => rooted (U i) (M i) (InverseClippingProfiles.secondBalancedSlope i) (hU i)
    let f₁ := rooted g₁ m₁ (-(1/2)) h₁
    let f₂ := rooted g₂ m₂ (-(1/2)) h₂
    ∃ C, 0 ≤ C ∧ ∀ R, 0 < R → ∃ b₃,
      ∀ ρ c₁ c₂ θ₁ θ₂ L,
      (∀ i, |ρ i| ≤ B i) → 1 ≤ c₁ → 1 ≤ c₂ → c₁ ≤ b → c₂ ≤ b → 0 ≤ L →
      (∀ y,
        Real.exp (-6*L) * secondPoissonProfile
          (positiveSource g₁ c₁ θ₁) (positiveSource g₂ c₂ θ₂)
          Φ (fun i y => U i (y+ρ i)) R y =
        ∫ p : Ambient (Fin 6), density G f₁ f₂ b₃ ρ c₁ c₂ θ₁ θ₂ L p *
          pureProfileMode secondLeftSlope secondRightSlope secondKernelSlope y p.1 p.2) ∧
      Integrable (fun p => ambientWeight J p *
        ‖density G f₁ f₂ b₃ ρ c₁ c₂ θ₁ θ₂ L p‖) ∧
      (1+R)^A * ∫ p : Ambient (Fin 6), ambientWeight J p *
        ‖density G f₁ f₂ b₃ ρ c₁ c₂ θ₁ θ₂ L p‖ ≤
        C*((1+‖θ₁‖)^ InverseClippingProfiles.momentOrder J *
          (1+‖θ₂‖)^ InverseClippingProfiles.momentOrder J) := by
  dsimp only
  obtain ⟨C,hC,hs⟩ := common_measure
    _
    _ _ Φ M B b hM hB
    (fun i => rooted_support _ _ _ _) A J
  refine ⟨C,hC,?_⟩
  intro R hR
  obtain ⟨b₃,hb₃⟩ := hs R hR
  refine ⟨b₃,?_⟩
  intro ρ c₁ c₂ θ₁ θ₂ L hρ hc₁ hc₂ hc₁b hc₂b hL
  have h := hb₃ ρ c₁ c₂ θ₁ θ₂ L hρ (zero_lt_one.trans_le hc₁)
    (zero_lt_one.trans_le hc₂) hc₁b hc₂b hL
  refine ⟨?_,h.2⟩
  intro y
  rw [← balanced_profile_identity U g₁ g₂ Φ M m₁ m₂ hU h₁ h₂]
  exact h.1 y

end

theorem fresh_physical_profile (W₁ W₂) (Φ)
    (V) (G₀ E₀ V₀ K₀ X₀ Y L)
    (hG : 0 < G₀) (hE : 0 < E₀) (hV : 0 < V₀) (hK : 0 < K₀) (hX : 0 < X₀)
    (ω₁ ω₂ : ℝ → ℂ) (q) (hq : ∀ i, 0 < q i)
    (hω₁ : W₁ (q 0*q 2*q 4/(G₀*V₀*X₀)) ≠ 0 → ω₁ (q 4/X₀) = 1)
    (hω₂ : W₂ (q 0*q 2*q 5/(G₀*V₀*X₀)) ≠ 0 → ω₂ (q 5/X₀) = 1)
    (hcut : ω₁ (q 4/X₀) ≠ 0 → ω₂ (q 5/X₀) ≠ 0 →
      ∀ i, V i (secondRelativeLog q G₀ E₀ V₀ K₀ X₀ i) = 1) :
    Real.exp (-6*L) * secondNormProfile
      (fun x => W₁ (x/(G₀*V₀*X₀))) (fun x => W₂ (x/(G₀*V₀*X₀)))
      Φ (fun _ _ => 1) Y q =
      ((E₀*V₀*X₀ : ℝ) : ℂ)⁻¹ * (ω₁ (q 4/X₀)*ω₂ (q 5/X₀)) *
        (Real.exp (-6*L) *secondPoissonProfile W₁ W₂ Φ V
          (Y*K₀/(E₀*V₀^2*X₀^2)) (secondRelativeLog q G₀ E₀ V₀ K₀ X₀)) := by
  by_cases hw₁ : ω₁ (q 4/X₀) = 0
  · have hW : W₁ (q 0*q 2*q 4/(G₀*V₀*X₀)) = 0 := by
      grind
    simp only [secondNormProfile,hW,hw₁,mul_zero,zero_mul,zero_div]
  by_cases hw₂ : ω₂ (q 5/X₀) = 0
  · simp only [secondNormProfile,show W₂ (q 0*q 2*q 5/(G₀*V₀*X₀)) = 0 by grind,hw₂,mul_zero,zero_mul,zero_div]
  rw [show secondNormProfile (fun x => W₁ (x/(G₀*V₀*X₀))) (fun x => W₂ (x/(G₀*V₀*X₀))) Φ (fun _ _ => 1) Y q = ω₁ (q 4/X₀)*ω₂ (q 5/X₀) *secondNormProfile (fun x => W₁ (x/(G₀*V₀*X₀))) (fun x => W₂ (x/(G₀*V₀*X₀))) Φ (fun _ _ => 1) Y q by
      by_cases h1 : W₁ (q 0*q 2*q 4/(G₀*V₀*X₀)) = 0
      · simp only [secondNormProfile,h1,mul_zero,zero_mul,zero_div]
      by_cases h2 : W₂ (q 0*q 2*q 5/(G₀*V₀*X₀)) = 0
      · simp only [secondNormProfile,h2,mul_zero,zero_mul,zero_div]
      grind, secondNormProfile_nominal W₁ W₂ Φ G₀ E₀ V₀ K₀ X₀ Y hG hE hV hK hX q hq]
  change _*( _*(_*secondNormProfile W₁ W₂ Φ (fun _ _ => 1) _
    (secondRelativeNorm q G₀ E₀ V₀ K₀ X₀))) = _
  rw [secondNormProfile_eq_full_of_windows W₁ W₂ Φ V _ _
    (secondRelativeNorm_pos q hq G₀ E₀ V₀ K₀ X₀ hG hE hV hK hX) (hcut hw₁ hw₂)]
  ring_nf
  rfl
