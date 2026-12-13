module

public import HypoellipticAleksandrov.KineticAleksandrov.Interval.SlabFourierExtensionDecay
public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourierBound
public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourier
public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourierMarginal
public import HypoellipticAleksandrov.KineticAleksandrov.Interval.SlabReconstruction

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Interval
open PDE
open HypoellipticAleksandrov.KineticAleksandrov.Green HypoellipticAleksandrov.KineticAleksandrov.SectionTwo MeasureTheory Set

section
open HypoellipticAleksandrov
open scoped ENNReal NNReal ProbabilityTheory
/-- Phase-weighted evolution has variation dominated by the positive pushed marginal. -/
theorem interval_evolved_variation_domination
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (κ : ProbabilityTheory.Kernel X Y)
    (ph : Y → ℂ) (π : Y → Z) (_hph : Measurable ph) (hph1 : ∀ y, ‖ph y‖ = 1) :
    (evolvedMeasure μ κ ph π).variation ≤ ((μ ⊗ₘ κ).snd).map π := by
  let Λ := (μ ⊗ₘ κ).snd
  by_cases hi : Integrable ph Λ
  · unfold evolvedMeasure
    refine VectorMeasure.variation_map_le.trans ?_
    rw [Measure.variation_withDensityᵥ hi]
    have he : (fun y => ‖ph y‖ₑ) = (fun _ : Y => (1 : ℝ≥0∞)) := by
      funext y
      simp only [← ofReal_norm, hph1 y, ENNReal.ofReal_one]
    rw [he]
    change Measure.map π (Λ.withDensity (1 : Y → ℝ≥0∞)) ≤ _
    rw [withDensity_one]
  · have hz : Λ.withDensityᵥ ph = 0 := by
      rw [Measure.withDensityᵥ, dite_eq_right hi]
    unfold evolvedMeasure
    rw [hz, VectorMeasure.map_zero, VectorMeasure.variation_zero]
    exact Measure.zero_le _

/-- The dominated phase-weighted evolution has finite variation for finite source and kernel. -/
theorem interval_evolved_variation_finite
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [IsFiniteMeasure μ] (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsFiniteKernel κ] (ph : Y → ℂ) (π : Y → Z)
    (hph : Measurable ph) (hph1 : ∀ y, ‖ph y‖ = 1) :
    IsFiniteMeasure (evolvedMeasure μ κ ph π).variation :=
  isFiniteMeasure_of_le _ (interval_evolved_variation_domination μ κ ph π hph hph1)

/-- Combined Fourier killing bounds control the half-time complex initial mass. -/
theorem killed_halfMeasure_mass_le {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (C k : ℝ)
    (hdec : ∀ (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec d),
      totalVariationNorm (fourierKernel K σ τ hστ ξ v) ≤
        ENNReal.ofReal (C * Real.exp (-k * (τ - σ) *
          (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))))
    (σ : ℝ) (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ))
    [IsFiniteMeasure μ] {T : ℝ} (hT : 0 < T) (ξ : Vec d) :
    (halfMeasure K σ T hT.le μ ξ).variation univ ≤
      μ univ * ENNReal.ofReal (C * Real.exp
        (-(k * (T / 2) * (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))))) := by
  unfold halfMeasure
  refine evolved_variation_le μ _ _ _ (measurable_halfPhase ξ _) (norm_halfPhase ξ _)
    (measurable_halfVelocity _) _ (fun x => ?_)
  refine (fibreMeasure_variation_le K hcov σ _ (le_halfTime σ T hT.le) ξ x).trans ?_
  have h := hdec σ (σ + T / 2) (le_halfTime σ T hT.le) ξ x.1.1
  have he : σ + T / 2 - σ = T / 2 := by ring
  simpa using h
end

section
open scoped ENNReal NNReal ProbabilityTheory
variable {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))

/-- Occupation domination bounds the Fourier density while retaining the half-time
killing and frequency factor. The half-time premise is discharged by the proved decay. -/
theorem killed_slab_fourier_density_bound (hd : 0 < d)
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ)
    (Cocc : ℝ → ℝ) (hocc : OccupationBoundedBy K Cocc)
    (Cdec cdec : ℝ) (hCdec : 0 < Cdec)  (σ₀ : ℝ)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T : ℝ} (hT : 0 < T) (ξ : Vec d) (k : SlabBase d → ℂ) (hk : Integrable k (slabBase d T))
    (hkE : ∀ E : Set (SlabBase d), MeasurableSet E →
      ∫ y in E, k y ∂slabBase d T =
        ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
          Complex.exp (-((vecDot ξ p.2.2 : ℝ) * Complex.I)) ∂Γ)
    (hhalf : (halfMeasure K σ₀ T hT.le μ ξ).variation univ ≤
      μ univ * ENNReal.ofReal (Cdec * Real.exp
        (-(cdec * (T / 2) * (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))))) :
    ∀ γ : ℝ, 1 ≤ γ → γ ≤ slabGamma0 d →
      eLpNorm k (ENNReal.ofReal γ) (slabBase d T) ≤
        ENNReal.ofReal (Cocc γ * Cdec * (2 : ℝ) ^ slabBeta d γ) * μ univ *
          ENNReal.ofReal (T ^ slabBeta d γ) *
          ENNReal.ofReal (Real.exp
            (-((cdec / 2) * T * (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))))) := by
  intro γ hγ1 hγ2
  have hρfin : IsFiniteMeasure (halfMeasure K σ₀ T hT.le μ ξ).variation :=
    interval_evolved_variation_finite μ _ _ _ (measurable_halfPhase ξ _) (norm_halfPhase ξ _)
  obtain ⟨gξ, hgξ, hnorm⟩ := hocc.2 (halfMeasure K σ₀ T hT.le μ ξ).variation (σ₀ + T / 2)
    (3 * T / 2) (by positivity)
  have hint : Integrable gξ
      (volume.restrict (Ioo (0 : ℝ) (3 * T / 2) ×ˢ (univ : Set (Vec d)))) := by
    have := (hnorm 1 le_rfl (one_le_slabGamma0 hd)).1
    rw [ENNReal.ofReal_one] at this
    exact memLp_one_iff_integrable.1 this
  have hkae := slab_fourier_ae_bound K hcov hcomp σ₀ μ Γ hΓ hT ξ gξ hgξ hint k hk hkE
  obtain ⟨hmem, hbd⟩ := hnorm γ hγ1 hγ2
  have hC0 := hocc.1 γ hγ1 hγ2
  have hβ := slabBeta_nonneg hd hγ1 hγ2
  -- step 1: domination
  have h1 : eLpNorm k (ENNReal.ofReal γ) (slabBase d T) ≤
      eLpNorm (fun y => ENNReal.ofReal (gξ (slabShift d (T / 2) y))) (ENNReal.ofReal γ)
        (slabBase d T) := by
    refine eLpNorm_mono_enorm_ae (f := k)
      (g := fun y => ENNReal.ofReal (gξ (slabShift d (T / 2) y))) hk.aestronglyMeasurable ?_
    filter_upwards [hkae] with y hy
    rwa [enorm_eq_self]
  -- step 2: the occupation bound
  set Cn : ℝ := Cocc γ * ((halfMeasure K σ₀ T hT.le μ ξ).variation univ).toReal *
    (3 * T / 2) ^ slabBeta d γ with hCn
  have hbd' : eLpNorm gξ (ENNReal.ofReal γ)
      (volume.restrict (Ioo (0 : ℝ) (3 * T / 2) ×ˢ (univ : Set (Vec d)))) ≤
        ENNReal.ofReal Cn := by
    rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hbd
  have h2 := eLpNorm_slabShift_le gξ hgξ.1 hgξ.2.1 (T / 2) T (3 * T / 2) γ Cn hT.le
    (by linarith) (by linarith) hbd'
  -- step 3: arithmetic
  set E : ℝ := Real.exp (-((cdec / 2) * T * (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hmass := hhalf
  have hrho : ((halfMeasure K σ₀ T hT.le μ ξ).variation univ).toReal ≤
      (μ univ).toReal * (Cdec * E) := by
    have hexp : Real.exp (-(cdec * (T / 2) * (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) = E :=
      by
      rw [hE]; congr 1; ring
    rw [hexp] at hmass
    have hfin : μ univ * ENNReal.ofReal (Cdec * E) ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
    have := ENNReal.toReal_mono hfin hmass
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hCnle :=
    fourier_bound_arith _ _ _ _ _ _ _ hC0 hCdec.le ENNReal.toReal_nonneg hE0 hT hβ hrho
  have hfinal : ENNReal.ofReal Cn ≤
      ENNReal.ofReal (Cocc γ * Cdec * (2 : ℝ) ^ slabBeta d γ) * μ univ *
        ENNReal.ofReal (T ^ slabBeta d γ) * ENNReal.ofReal E := by
    refine (ENNReal.ofReal_le_ofReal hCnle).trans (le_of_eq ?_)
    have h2pos : 0 ≤ Cocc γ * Cdec * (2 : ℝ) ^ slabBeta d γ :=
      mul_nonneg (mul_nonneg hC0 hCdec.le) (Real.rpow_nonneg (by norm_num) _)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul h2pos, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact h1.trans (h2.trans hfinal)
end

section
open scoped ENNReal NNReal ProbabilityTheory
/-- Shared slab reconstruction inputs with the half-time killing factor retained. -/
theorem killed_slab_fourier_of_bounds {d : ℕ} (hd : 0 < d)
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ)
    (Cocc : ℝ → ℝ) (hocc : OccupationBoundedBy K Cocc)
    (Cdec cdec : ℝ) (hCdec : 0 < Cdec) (hcdec : 0 < cdec)
    (hdec : ∀ (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec d),
      totalVariationNorm (fourierKernel K σ τ hστ ξ v) ≤
        ENNReal.ofReal (Cdec * Real.exp (-cdec * (τ - σ) *
          (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))))
    (σ₀ : ℝ) (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T : ℝ} (hT : 0 < T) :
    ∃ g : SlabBase d → ℝ≥0∞, Measurable g ∧
      (slabMeasure d T Γ).fst = (slabBase d T).withDensity g ∧
      (∀ γ : ℝ, 1 ≤ γ → γ ≤ slabGamma0 d →
        eLpNorm g (ENNReal.ofReal γ) (slabBase d T) ≤
          (slabConstant' d Cocc Cdec cdec γ : ℝ≥0∞) * μ univ *
            ENNReal.ofReal (T ^ slabBeta d γ)) ∧
      ∃ f : Vec d → SlabBase d → ℂ, Measurable (Function.uncurry f) ∧
      (∀ ξ, Integrable (f ξ) (slabBase d T) ∧
        ∀ E : Set (SlabBase d), MeasurableSet E →
          ∫ y in E, f ξ y ∂slabBase d T =
            ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
              Complex.exp (-((vecDot ξ p.2.2 : ℝ) * Complex.I)) ∂Γ) ∧
      ∀ γ : ℝ, 1 ≤ γ → γ ≤ slabGamma0 d →
        (∀ ξ, eLpNorm (f ξ) (ENNReal.ofReal γ) (slabBase d T) ≤
          (slabConstant' d Cocc Cdec cdec γ : ℝ≥0∞) * μ univ *
            ENNReal.ofReal (T ^ slabBeta d γ) * ENNReal.ofReal (Real.exp
              (-((cdec / 2) * T * (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))))) ∧
        ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
            ∫⁻ ξ, eLpNorm (f ξ) (ENNReal.ofReal γ) (slabBase d T) ≤
          (slabConstant' d Cocc Cdec cdec γ : ℝ≥0∞) * μ univ *
            ENNReal.ofReal (T ^ (slabBeta d γ - 3 * (d : ℝ) / 2)) *
            ENNReal.ofReal (Real.exp (-((cdec / 2) * T))) := by
  obtain ⟨g, hgm, hgE, hgnorm⟩ := slab_marginal_density hd K hcov Cocc hocc σ₀ μ Γ hΓ hT
  have hΓfin : IsFiniteMeasure (Γ.restrict (slabSet (d := d) T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (green_slab_le K σ₀ μ Γ hΓ hT).trans_lt
      (ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top)
  obtain ⟨kf, hkm, hkf⟩ := exists_measurable_fourier_family hd hT Γ g hgE
  have hk : ∀ (ξ : Vec d) (γ : ℝ), 1 ≤ γ → γ ≤ slabGamma0 d →
      eLpNorm (kf ξ) (ENNReal.ofReal γ) (slabBase d T) ≤
        ENNReal.ofReal (Cocc γ * Cdec * (2 : ℝ) ^ slabBeta d γ) * μ univ *
          ENNReal.ofReal (T ^ slabBeta d γ) *
          ENNReal.ofReal (Real.exp
            (-((cdec / 2) * T * (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))))) :=
    fun ξ => killed_slab_fourier_density_bound K hd hcov hcomp Cocc hocc
      Cdec cdec hCdec σ₀ μ Γ hΓ hT ξ (kf ξ) (hkf ξ).1 (hkf ξ).2
      (killed_halfMeasure_mass_le K hcov Cdec cdec hdec σ₀ μ hT ξ)
  have hCγ : ∀ γ : ℝ, 1 ≤ γ → γ ≤ slabGamma0 d →
      (slabConstant' d Cocc Cdec cdec γ : ℝ≥0∞) = ENNReal.ofReal (Cocc γ * slabK1 d Cdec cdec γ) :=
    fun _ _ _ => rfl
  have hfin : ∫⁻ ζ, decayProfile d (cdec / 2) ζ < ⊤ :=
    lintegral_decayProfile_lt_top hd (by linarith)
  have hAeq : ∫⁻ ζ, decayProfile d (cdec / 2) ζ = ENNReal.ofReal (slabFreqConstant d (cdec / 2)) :=
    (ENNReal.ofReal_toReal hfin.ne).symm
  have hA0 : 0 ≤ slabFreqConstant d (cdec / 2) := ENNReal.toReal_nonneg
  set M : ℝ := (μ univ).toReal with hMdef
  have hM : μ univ = ENNReal.ofReal M := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hq0 : (0 : ℝ) ≤ ((2 * Real.pi) ^ d)⁻¹ := by positivity
  have hF1 := one_le_slabK1_factor (d := d) hCdec cdec
  have hF2 : Cdec ≤ (1 + Cdec) * (1 + ((2 * Real.pi) ^ d)⁻¹ * slabFreqConstant d (cdec / 2)) := by
    nlinarith [mul_nonneg hq0 hA0]
  have hK1 : ∀ γ : ℝ, slabK1 d Cdec cdec γ =
      (2 : ℝ) ^ slabBeta d γ * ((1 + Cdec) *
        (1 + ((2 * Real.pi) ^ d)⁻¹ * slabFreqConstant d (cdec / 2))) := fun γ => by
    unfold slabK1; ring
  have hfam :
      (∀ ξ, Integrable (kf ξ) (slabBase d T) ∧
        ∀ E : Set (SlabBase d), MeasurableSet E →
          ∫ y in E, kf ξ y ∂slabBase d T =
            ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
              Complex.exp (-((vecDot ξ p.2.2 : ℝ) * Complex.I)) ∂Γ) ∧
      ∀ γ : ℝ, 1 ≤ γ → γ ≤ slabGamma0 d →
        (∀ ξ, eLpNorm (kf ξ) (ENNReal.ofReal γ) (slabBase d T) ≤
          (slabConstant' d Cocc Cdec cdec γ : ℝ≥0∞) * μ univ *
            ENNReal.ofReal (T ^ slabBeta d γ) * ENNReal.ofReal (Real.exp
              (-((cdec / 2) * T * (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))))) ∧
        ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
            ∫⁻ ξ, eLpNorm (kf ξ) (ENNReal.ofReal γ) (slabBase d T) ≤
          (slabConstant' d Cocc Cdec cdec γ : ℝ≥0∞) * μ univ *
            ENNReal.ofReal (T ^ (slabBeta d γ - 3 * (d : ℝ) / 2)) *
            ENNReal.ofReal (Real.exp (-((cdec / 2) * T))) := by
    refine ⟨fun ξ => ⟨(hkf ξ).1, (hkf ξ).2⟩, fun γ h1 h2 => ⟨fun ξ => ?_, ?_⟩⟩
    · have hC0 : 0 ≤ Cocc γ := hocc.1 γ h1 h2
      have h2b := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (slabBeta d γ)
      refine (hk ξ γ h1 h2).trans ?_
      rw [hCγ γ h1 h2]
      have hle : ENNReal.ofReal (Cocc γ * Cdec * (2 : ℝ) ^ slabBeta d γ) ≤
          ENNReal.ofReal (Cocc γ * slabK1 d Cdec cdec γ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hK1]
        nlinarith [mul_nonneg hC0 h2b, mul_nonneg hC0 hCdec.le]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' hle le_rfl) le_rfl) le_rfl
    · have hC0 : 0 ≤ Cocc γ := hocc.1 γ h1 h2
      have h2b := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (slabBeta d γ)
      have ht1 : 0 ≤ T ^ slabBeta d γ := Real.rpow_nonneg hT.le _
      have ht2 : 0 ≤ T ^ (-(3 * (d : ℝ) / 2)) := Real.rpow_nonneg hT.le _
      let Q := ENNReal.ofReal (Real.exp (-((cdec / 2) * T)))
      have hsplit (ξ : Vec d) : ENNReal.ofReal (Real.exp
          (-((cdec / 2) * T * (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))))) =
          Q * ENNReal.ofReal (Real.exp
            (-((cdec / 2) * T * vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) := by
        rw [show -((cdec / 2) * T * (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))) =
          -((cdec / 2) * T) + -((cdec / 2) * T * vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))
            by ring, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      set D : ℝ≥0∞ := ENNReal.ofReal (Cocc γ * Cdec * (2 : ℝ) ^ slabBeta d γ) * μ univ *
        ENNReal.ofReal (T ^ slabBeta d γ) * Q with hD
      have hDtop : D ≠ ⊤ := by
        rw [hD]
        exact ENNReal.mul_ne_top
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (measure_ne_top _ _)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
      have hscale := lintegral_decayProfile_scaling d (cdec / 2) T hT
      calc ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
            ∫⁻ ξ, eLpNorm (kf ξ) (ENNReal.ofReal γ) (slabBase d T)
          ≤ ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
            ∫⁻ ξ : Vec d, D * ENNReal.ofReal (Real.exp
              (-((cdec / 2) * T * vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) :=
            mul_le_mul' le_rfl (lintegral_mono (fun ξ => by
              have h := hk ξ γ h1 h2
              rw [hsplit ξ] at h
              simpa only [hD, mul_assoc] using h))
        _ = ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
            (D * (ENNReal.ofReal (T ^ (-(3 * (d : ℝ) / 2))) *
              ENNReal.ofReal (slabFreqConstant d (cdec / 2)))) := by
            rw [lintegral_const_mul' D _ hDtop, hscale, hAeq]
        _ ≤ _ := by
            rw [hCγ γ h1 h2, hD, hM]
            have hrp : T ^ (slabBeta d γ - 3 * (d : ℝ) / 2) =
                T ^ slabBeta d γ * T ^ (-(3 * (d : ℝ) / 2)) := by
              rw [← Real.rpow_add hT, sub_eq_add_neg]
            rw [hrp]
            convert mul_le_mul' (freq_ennreal (Cocc γ) Cdec ((2 : ℝ) ^ slabBeta d γ) M (T ^
              slabBeta d γ)
              (T ^ (-(3 * (d : ℝ) / 2))) (slabFreqConstant d (cdec / 2)) (((2 * Real.pi) ^ d)⁻¹)
              (slabK1 d Cdec cdec γ) _ hC0 hCdec.le h2b hM0 ht1 ht2 hA0 hq0
              (by unfold slabK1; ring) rfl) (le_rfl : Q ≤ Q) using 1; ring
  refine ⟨g, hgm, slabMeasure_fst T Γ g hgE, fun γ h1 h2 => ?_, kf, hkm, hfam⟩
  · have hC0 : 0 ≤ Cocc γ := hocc.1 γ h1 h2
    have h2b := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (slabBeta d γ)
    refine (hgnorm γ h1 h2).trans ?_
    rw [hCγ γ h1 h2]
    have hle : ENNReal.ofReal (Cocc γ * (2 : ℝ) ^ slabBeta d γ) ≤
        ENNReal.ofReal (Cocc γ * slabK1 d Cdec cdec γ) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hK1]
      nlinarith [mul_nonneg hC0 h2b]
    exact mul_le_mul' (mul_le_mul' hle le_rfl) le_rfl
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.Decay
/-- An interval Green measure satisfies the adapted whole-carrier characterization. -/
theorem intervalExtension_isGreenMeasure {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ : ℝ) (μ : Measure (EvolutionState (oneDimensionalAxisBox a c) stationary σ))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier 1)) (hΓ : IsGreenMeasure K σ ⊤ μ Γ) :
    IsGreenMeasure (intervalExtension hJ K) σ ⊤ (μ.map (intervalStateInclusion σ)) Γ := by
  intro F hF
  let Kw := intervalExtension hJ K
  have : ProbabilityTheory.IsFiniteKernel (elapsedKernel Kw σ ⊤) := by
    unfold elapsedKernel
    infer_instance
  have hf : Measurable (fun q :
      (EvolutionState (wholeSpace 1) (fun _ => (0 : Vec 1)) σ × ElapsedTime ⊤) ×
        EvolutionAmbientState 1 => F (q.1.2, q.2)) := hF.comp (by fun_prop)
  have hi : Measurable (fun q :
      EvolutionState (wholeSpace 1) (fun _ => (0 : Vec 1)) σ × ElapsedTime ⊤ =>
      ∫⁻ w, F (q.2, w) ∂elapsedKernel Kw σ ⊤ q) :=
    hf.lintegral_kernel_prod_right'
  have hm : Measurable (fun p :
      EvolutionState (wholeSpace 1) (fun _ => (0 : Vec 1)) σ =>
      ∫⁻ t : ElapsedTime ⊤, ∫⁻ w, F (t, w) ∂Kw.master (elapsedQuery σ p t)
        ∂elapsedVolume ⊤) := hi.lintegral_prod_right'
  rw [lintegral_map hm (measurable_intervalStateInclusion σ), hΓ F hF]
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  dsimp only
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  change (∫⁻ w, F (t, w) ∂K.master (elapsedQuery σ p t)) =
    ∫⁻ w, F (t, w) ∂intervalExtensionMaster hJ K
      (intervalQueryInclusion (elapsedQuery σ p t))
  rw [intervalExtensionMaster_inside]
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.Decay
open scoped ENNReal NNReal
/-- The scalar slab exponent is the literal exponent in case I. -/
theorem interval_slab_beta (γ : ℝ) : slabBeta 1 γ = 3 / (2 * γ) - 1 / 2 := by
  norm_num [slabBeta]

/-- Integrating frequencies gives the scalar slab height exponent. -/
theorem interval_slab_height_exponent (γ : ℝ) :
    slabBeta 1 γ - 3 * (1 : ℝ) / 2 = 3 / (2 * γ) - 2 := by
  rw [interval_slab_beta]
  ring

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) (lam Lam m Lb length : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ Lb) (hlength : 0 < length)
include hH hLE hlam hlamLam hm hmLb hlength

/-- Uniform interval slab Fourier densities, with both killing and frequency decay. -/
theorem interval_slab_fourier :
    ∃ C : ℝ → ℝ≥0, ∃ k : ℝ, 0 < k ∧
    ∀ (a c : ℝ) (_hac : a < c) (B : CoefficientField 1) (b : Vec 1 → Vec 1),
    SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
    ∀ (hJ : MeasurableSet (oneDimensionalAxisBox a c))
      (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
      (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
    RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K →
    c - a = length → ∀ (σ T : ℝ), 0 < T →
    ∀ (μ : Measure (EvolutionState (oneDimensionalAxisBox a c) stationary σ))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier 1)), IsGreenMeasure K σ ⊤ μ Γ →
    ∃ g : SlabBase 1 → ℝ≥0∞, Measurable g ∧
      (slabMeasure 1 T Γ).fst = (slabBase 1 T).withDensity g ∧
      (∀ γ : ℝ, 1 ≤ γ → γ ≤ 2 → eLpNorm g (ENNReal.ofReal γ) (slabBase 1 T) ≤
        (C γ : ℝ≥0∞) * μ univ * ENNReal.ofReal (T ^ (3 / (2 * γ) - 1 / 2))) ∧
      ∃ f : Vec 1 → SlabBase 1 → ℂ, Measurable (Function.uncurry f) ∧
      (∀ ξ, Integrable (f ξ) (slabBase 1 T) ∧
        ∀ E : Set (SlabBase 1), MeasurableSet E → ∫ y in E, f ξ y ∂slabBase 1 T =
          ∫ p in {p : GreenCarrier 1 | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
            Complex.exp (-((vecDot ξ p.2.2 : ℝ) * Complex.I)) ∂Γ) ∧
      ∀ γ : ℝ, 1 ≤ γ → γ ≤ 2 →
        (∀ ξ, eLpNorm (f ξ) (ENNReal.ofReal γ) (slabBase 1 T) ≤
          (C γ : ℝ≥0∞) * μ univ * ENNReal.ofReal (T ^ (3 / (2 * γ) - 1 / 2) *
            Real.exp (-k * T * (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))))) ∧
        ENNReal.ofReal ((2 * Real.pi)⁻¹) *
            ∫⁻ ξ, eLpNorm (f ξ) (ENNReal.ofReal γ) (slabBase 1 T) ≤
          (C γ : ℝ≥0∞) * μ univ *
            ENNReal.ofReal (T ^ (3 / (2 * γ) - 2) * Real.exp (-k * T)) := by
  obtain ⟨Co, hoc⟩ := intervalExtension_occupation hH hLE lam Lam hlam hlamLam
  obtain ⟨Cd, kd, hCd, hkd, hdec⟩ := intervalExtension_fourier_decay hH hLE
    lam Lam m Lb length hlam hlamLam hm hmLb hlength
  refine ⟨slabConstant' 1 Co Cd kd, kd / 2, div_pos hkd (by norm_num), ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ T hT μ _ Γ hΓ
  let Kw := intervalExtension hJ K
  let μw := μ.map (intervalStateInclusion σ)
  have hc := intervalExtension_covariance hJ K
    (interval_evolution_clauses hH hLE hac B b hs hJ S K hr).2.2
  have hcomp :=
    intervalExtension_composition hJ K hr.2.2.2
  have hΓw := intervalExtension_isGreenMeasure hJ K σ μ Γ hΓ
  obtain ⟨g, hgm, hgE, hgb, f, hfm, hfE, hfb⟩ := killed_slab_fourier_of_bounds
    (by norm_num) Kw hc hcomp Co (hoc m Lb hm hmLb a c hac B b hs hJ S K hr)
    Cd kd hCd hkd (hdec a c hac B b hs hJ S K hr hlen) σ μw Γ hΓw hT
  have hM : μw univ = μ univ := by
    dsimp only [μw]
    rw [Measure.map_apply (measurable_intervalStateInclusion σ) MeasurableSet.univ,
      preimage_univ]
  refine ⟨g, hgm, hgE, ?_, f, hfm, hfE, ?_⟩
  · intro γ hγ1 hγ2
    have h := hgb γ hγ1 (by norm_num [slabGamma0]; exact hγ2)
    simpa only [hM, interval_slab_beta] using h
  · intro γ hγ1 hγ2
    obtain ⟨hf, hfreq⟩ := hfb γ hγ1 (by norm_num [slabGamma0]; exact hγ2)
    constructor
    · intro ξ
      have h := hf ξ
      rw [hM, interval_slab_beta] at h
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
      simpa only [neg_mul, mul_assoc] using h
    · rw [hM, Nat.cast_one, interval_slab_height_exponent] at hfreq
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
      simpa only [pow_one, neg_mul, mul_assoc] using hfreq

/-- Uniform interval slab density with exponential killing. -/
theorem interval_slab_density
    (q : ℝ) (hq : 1 < q) (hq2 : q < 2) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
    ∀ (a c : ℝ) (_hac : a < c) (B : CoefficientField 1) (b : Vec 1 → Vec 1),
    SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
    ∀ (hJ : MeasurableSet (oneDimensionalAxisBox a c))
      (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
      (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
    RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K →
    c - a = length → ∀ (σ T : ℝ), 0 < T →
    ∀ (μ : Measure (EvolutionState (oneDimensionalAxisBox a c) stationary σ))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier 1)), IsGreenMeasure K σ ⊤ μ Γ →
    ∃ G : GreenCarrier 1 → ℝ≥0∞, Measurable G ∧
      Γ.restrict (slabSet T) = ((greenLebesgue 1).restrict (slabSet T)).withDensity G ∧
      ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue 1 ≤
        ENNReal.ofReal C * μ univ ^ q *
          ENNReal.ofReal (T ^ (3 - 2 * q) * Real.exp (-k * T)) := by
  obtain ⟨C, k, hk, hfourier⟩ := interval_slab_fourier hH hLE
    lam Lam m Lb length hlam hlamLam hm hmLb hlength
  refine ⟨(slabConstant 1 q C : ℝ) + 1, k * (q - 1),
    by positivity, mul_pos hk (by linarith), ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ T hT μ _ Γ hΓ
  obtain ⟨g, hgm, hgE, hgb, f, _hfm, hf, hfb⟩ :=
    hfourier a c hac B b hs hJ S K hr hlen σ T hT μ Γ hΓ
  have hqd : q < 1 + 1 / ((1 : ℕ) : ℝ) := by norm_num; exact hq2
  have hγ1 := (slab_gamma_one_lt (d := 1) hq hqd).le
  have hγ2 : slabGamma 1 q ≤ 2 := by
    have := (slab_q_lt_gamma (d := 1) hq hqd).2.le
    norm_num [slabGamma0] at this
    exact this
  obtain ⟨G, hGm, hGE, hbd⟩ := killed_slab_reconstruction C k K σ μ Γ hΓ hq hq2 hT
    g hgm hgE (fun r h1 h2 => by
      have h2' : r ≤ 2 := by norm_num [slabGamma0] at h2; exact h2
      simpa only [interval_slab_beta] using hgb r h1 h2') f hf (by
      have he : slabBeta 1 (slabGamma 1 q) - 3 / 2 =
          3 / (2 * slabGamma 1 q) - 2 := by rw [interval_slab_beta]; ring
      simpa only [he] using
        (hfb (slabGamma 1 q) hγ1 hγ2).2)
  refine ⟨G, hGm, hGE, hbd.trans ?_⟩
  apply mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Uniform infinite-horizon interval density and norm, obtained from killed slabs. -/
theorem interval_green_infinite_norm
    (q : ℝ) (hq : 1 < q) (hq2 : q < (3 : ℝ) / 2) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
    ∀ (a c : ℝ) (_hac : a < c) (B : CoefficientField 1) (b : Vec 1 → Vec 1),
    SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
    ∀ (hJ : MeasurableSet (oneDimensionalAxisBox a c))
      (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
      (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
    RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K →
    c - a = length → ∀ (σ : ℝ),
    ∀ (μ : Measure (EvolutionState (oneDimensionalAxisBox a c) stationary σ))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier 1)), IsGreenMeasure K σ ⊤ μ Γ →
    ∃ G : GreenCarrier 1 → ℝ≥0∞, Measurable G ∧
      Γ = (greenLebesgue 1).withDensity G ∧
      eLpNorm G (ENNReal.ofReal q) (greenLebesgue 1) ≤ ENNReal.ofReal C * μ univ := by
  have hq' : q < 2 := by linarith
  have hq0 : 0 < q := by linarith
  have hδ : 0 < 3 - 2 * q := by linarith
  obtain ⟨A, k, _hA, hk, hslab⟩ := interval_slab_density hH hLE
    lam Lam m Lb length hlam hlamLam hm hmLb hlength q hq hq'
  let N := killedGreenConstant A (3 - 2 * q) k q
  have hN : N ≠ ⊤ := killedGreenConstant_ne_top hδ hk hq0
  refine ⟨N.toReal + 1, k, by positivity, hk, ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ μ _ Γ hΓ
  have hloc : ∀ T : ℝ, ∃ G : GreenCarrier 1 → ℝ≥0∞, 0 < T →
      Measurable G ∧
      Γ.restrict (slabSet T) = ((greenLebesgue 1).restrict (slabSet T)).withDensity G ∧
      ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue 1 ≤
        ENNReal.ofReal A * μ univ ^ q *
          ENNReal.ofReal (T ^ (3 - 2 * q) * Real.exp (-k * T)) := by
    intro T
    by_cases hT : 0 < T
    · obtain ⟨G, hG⟩ := hslab a c hac B b hs hJ S K hr hlen σ T hT μ Γ hΓ
      exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h => absurd h hT⟩
  choose Gl hGl using hloc
  obtain ⟨G, hGm, hGE, hGae⟩ := exists_global_density K σ μ Γ hΓ Gl
    (fun T hT => (hGl T hT).1) (fun T hT => (hGl T hT).2.1)
  refine ⟨G, hGm, hGE, ?_⟩
  have hbd := killed_green_norm_bound G hGm A (3 - 2 * q) k q (μ univ) hq0 (by
    intro T hT
    calc ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue 1
        = ∫⁻ p in slabSet T, Gl T p ^ q ∂greenLebesgue 1 := by
          refine lintegral_congr_ae ?_
          filter_upwards [hGae T hT] with p hp
          rw [hp]
      _ ≤ _ := (hGl T hT).2.2)
  apply hbd.trans
  apply mul_le_mul' ?_ le_rfl
  calc N = ENNReal.ofReal N.toReal := (ENNReal.ofReal_toReal hN).symm
    _ ≤ ENNReal.ofReal (N.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Interval
