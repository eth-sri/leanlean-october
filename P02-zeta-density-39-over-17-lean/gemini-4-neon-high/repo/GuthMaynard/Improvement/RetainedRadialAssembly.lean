module
public import GuthMaynard.Improvement.RadialFubini

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped FourierTransform ContDiff
namespace GuthMaynard.Improvement

theorem assembly_cutoff_bound {a : ℝ → ℂ} (ha : Continuous a) {l u : ℝ}
    (hs : ∀ x, x ∉ Icc l u → a x = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, ‖a x‖ ≤ B := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha.continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x
  by_cases hx : x ∈ Icc l u
  · exact (hC x hx).trans (le_max_right _ _)
  · rw [hs x hx,norm_zero]; positivity

theorem spatialCubicModeF_measurable {a F : ℝ → ℂ}
    (ha : Measurable a) (hF : Continuous F) (L : ℝ) (m : ℤ × (ℤ × ℤ)) :
    Measurable (fun x : Triple => spatialCubicModeF a F L m x.1 x.2.1 x.2.2) := by
  have hp := phase_measurable
  have hf := hF.measurable
  have hm : Measurable mellinFrequency := by unfold mellinFrequency; fun_prop
  unfold spatialCubicModeF
  fun_prop

theorem spatialCubicMode_measurable {a : ℝ → ℂ} {μ : ℝ → ℝ}
    (ha : Measurable a) (hi : Integrable μ) (L : ℝ) (m : ℤ × (ℤ × ℤ)) :
    Measurable (fun x : Triple => spatialCubicMode a μ L m x.1 x.2.1 x.2.2) :=
  spatialCubicModeF_measurable ha (time_fourier_continuous hi) L m

theorem spatialCubicModeF_support {a : ℝ → ℂ} {l u : ℝ}
    (hs : ∀ x, x ∉ Icc l u → a x = 0) (F : ℝ → ℂ) (L : ℝ) (m : ℤ × (ℤ × ℤ)) :
    Function.support (fun x : Triple => spatialCubicModeF a F L m x.1 x.2.1 x.2.2) ⊆
      Icc l u ×ˢ (Icc l u ×ˢ Icc l u) := by
  intro x hx
  by_contra hn
  have h : x.1 ∉ Icc l u ∨ x.2.1 ∉ Icc l u ∨ x.2.2 ∉ Icc l u := by simpa only [Set.mem_prod,not_and_or] using hn
  rcases h with h | h | h <;> exact hx (by simp [spatialCubicModeF,hs _ h])

theorem spatialCubicMode_support {a : ℝ → ℂ} {l u : ℝ}
    (hs : ∀ x, x ∉ Icc l u → a x = 0) (μ : ℝ → ℝ) (L : ℝ) (m : ℤ × (ℤ × ℤ)) :
    Function.support (fun x : Triple => spatialCubicMode a μ L m x.1 x.2.1 x.2.2) ⊆
      Icc l u ×ˢ (Icc l u ×ˢ Icc l u) :=
  spatialCubicModeF_support hs _ L m

theorem spatialCubicModeF_integrable {a F : ℝ → ℂ}
    (ha : Continuous a) {l u : ℝ} (hs : ∀ x, x ∉ Icc l u → a x = 0)
    (hF : Continuous F) {M : ℝ} (hM : 0 ≤ M) (hbF : ∀ ξ, ‖F ξ‖ ≤ M)
    (L : ℝ) (m : ℤ × (ℤ × ℤ)) :
    Integrable (fun x : Triple => spatialCubicModeF a F L m x.1 x.2.1 x.2.2) := by
  have hE : IsCompact (Icc l u ×ˢ (Icc l u ×ˢ Icc l u)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  apply (integrableOn_iff_integrable_of_support_subset (spatialCubicModeF_support hs F L m)).mp
  obtain ⟨B,hB,hb⟩ := assembly_cutoff_bound ha hs
  apply (integrableOn_const hE.measure_lt_top.ne (C := B^3*M^3)).mono'
    (spatialCubicModeF_measurable ha.measurable hF L m).aestronglyMeasurable
  filter_upwards with x
  simp only [spatialCubicModeF,norm_mul,phase_norm,mul_one]
  calc _ ≤ (B*B*B)*(M*M*M) := by gcongr <;> first | exact hb _ | exact hbF _
    _ = _ := by ring

theorem spatialCubicMode_integrable {a : ℝ → ℂ} {μ : ℝ → ℝ}
    (ha : Continuous a) {l u : ℝ} (hs : ∀ x, x ∉ Icc l u → a x = 0)
    (hm : Measurable μ) (h0 : ∀ t, 0 ≤ μ t) (hi : Integrable μ)
    (L : ℝ) (m : ℤ × (ℤ × ℤ)) :
    Integrable (fun x : Triple => spatialCubicMode a μ L m x.1 x.2.1 x.2.2) :=
  spatialCubicModeF_integrable ha hs (time_fourier_continuous hi)
    (integral_nonneg h0) (time_fourier_norm_le_mass hm h0 hi) L m

theorem spatialCubicModeF_integral_radial {a F : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hs : ∀ x, x ∉ Icc l u → a x = 0)
    (hF : Continuous F) {M : ℝ} (hM : 0 ≤ M) (hbF : ∀ ξ, ‖F ξ‖ ≤ M)
    (L : ℝ) (m : ℤ × (ℤ × ℤ)) :
    (∫ x : Triple, spatialCubicModeF a F L m x.1 x.2.1 x.2.2) =
      ∫ p in Icc (l/u) (u/l) ×ˢ Icc (l/u) (u/l),
        radialKernel a L m p * ratioFourierProductF F p := by
  let e : Triple ≃ᵐ Triple := MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e volume volume :=
    (measurePreserving_prodAssoc volume volume volume).comp Measure.measurePreserving_swap
  have hp := he.integrable_comp_of_integrable (spatialCubicModeF_integrable ha.continuous hs hF hM hbF L m)
  rw [← he.integral_comp' (fun x : Triple => spatialCubicModeF a F L m x.1 x.2.1 x.2.2)]
  change (∫ x : Triple, spatialCubicModeF a F L m x.2.1 x.2.2 x.1) = _
  change Integrable (fun x : Triple => spatialCubicModeF a F L m x.2.1 x.2.2 x.1) (volume.prod volume) at hp
  change (∫ x : Triple, spatialCubicModeF a F L m x.2.1 x.2.2 x.1 ∂volume.prod volume) = _
  rw [integral_prod _ hp]
  have hh : (∫ r, ∫ p : ℝ × ℝ, spatialCubicModeF a F L m p.1 p.2 r) =
      ∫ r, ∫ x₁, ∫ x₂, spatialCubicModeF a F L m x₁ x₂ r := by
    apply integral_congr_ae
    filter_upwards [hp.prod_right_ae] with r hr
    exact integral_prod _ hr
  rw [hh]
  exact spatialCubicModeF_radial_fubini ha hl hlu hs hF hM hbF L m

theorem spatialCubicMode_integral_radial {a : ℝ → ℂ} {μ : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hs : ∀ x, x ∉ Icc l u → a x = 0)
    (hm : Measurable μ) (h0 : ∀ t, 0 ≤ μ t) (hi : Integrable μ)
    (L : ℝ) (m : ℤ × (ℤ × ℤ)) :
    (∫ x : Triple, spatialCubicMode a μ L m x.1 x.2.1 x.2.2) =
      ∫ p in Icc (l/u) (u/l) ×ˢ Icc (l/u) (u/l),
        radialKernel a L m p * ratioFourierProduct μ p :=
  spatialCubicModeF_integral_radial ha hl hlu hs (time_fourier_continuous hi)
    (integral_nonneg h0) (time_fourier_norm_le_mass hm h0 hi) L m

theorem retained_cubic_radial_assembly_F {a F : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hs : ∀ x, x ∉ Icc l u → a x = 0)
    (hF : Continuous F) {M : ℝ} (hM : 0 ≤ M) (hbF : ∀ ξ, ‖F ξ‖ ≤ M)
    (L : ℝ) (S : Finset ℤ) :
    (∫ x : Triple,
      (retainedAmplitude a L S x.1 * retainedAmplitude a L S x.2.1 * retainedAmplitude a L S x.2.2) *
        (F (mellinFrequency x.2.2 - mellinFrequency x.1) *
          F (mellinFrequency x.1 - mellinFrequency x.2.1) *
          F (mellinFrequency x.2.1 - mellinFrequency x.2.2))
      ∂tripleMeasure (volume.restrict (Icc l u))) =
      (L:ℂ)^3 * ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ m₃ ∈ S,
        ∫ p in Icc (l/u) (u/l) ×ˢ Icc (l/u) (u/l),
          radialKernel a L (m₁,m₂,m₃) p * ratioFourierProductF F p := by
  simp_rw [retainedAmplitude_product, mul_assoc ((L:ℂ)^3)]
  have heq : ∀ x : Triple,
      (∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ m₃ ∈ S,
        (a x.1*a x.2.1*a x.2.2)*phase (-L*((m₁:ℝ)*x.1+(m₂:ℝ)*x.2.1+(m₃:ℝ)*x.2.2))) *
        (F (mellinFrequency x.2.2-mellinFrequency x.1)*
          F (mellinFrequency x.1-mellinFrequency x.2.1)*
          F (mellinFrequency x.2.1-mellinFrequency x.2.2)) =
      ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ m₃ ∈ S, spatialCubicModeF a F L (m₁,m₂,m₃) x.1 x.2.1 x.2.2 := fun x => by
    simp only [Finset.sum_mul,spatialCubicModeF,mul_assoc]
  simp_rw [heq]
  rw [integral_const_mul]
  congr 1
  have hsint : ∀ m, Integrable (fun x : Triple => spatialCubicModeF a F L m x.1 x.2.1 x.2.2)
      (tripleMeasure (volume.restrict (Icc l u))) := fun m => by
    simpa only [tripleMeasure,Measure.prod_restrict,Measure.volume_eq_prod,IntegrableOn] using
      (spatialCubicModeF_integrable ha.continuous hs hF hM hbF L m).integrableOn
        (s := Icc l u ×ˢ (Icc l u ×ˢ Icc l u))
  change (∫ x : Triple, ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ m₃ ∈ S,
    spatialCubicModeF a F L (m₁,m₂,m₃) x.1 x.2.1 x.2.2 ∂tripleMeasure (volume.restrict (Icc l u))) = _
  rw [integral_finsetSum S (fun m₁ _ => integrable_finsetSum S (fun m₂ _ => integrable_finsetSum S (fun m₃ _ => hsint (m₁,m₂,m₃))))]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [integral_finsetSum S (fun m₂ _ => integrable_finsetSum S (fun m₃ _ => hsint (m₁,m₂,m₃)))]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [integral_finsetSum S (fun m₃ _ => hsint (m₁,m₂,m₃))]
  refine Finset.sum_congr rfl fun m₃ _ => ?_
  rw [tripleMeasure,Measure.prod_restrict,Measure.prod_restrict,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => Function.notMem_support.mp
      (fun hn => hx (spatialCubicModeF_support hs F L (m₁,m₂,m₃) hn)))]
  exact spatialCubicModeF_integral_radial ha hl hlu hs hF hM hbF L (m₁,m₂,m₃)

theorem retained_cubic_radial_assembly {a : ℝ → ℂ} {μ : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hs : ∀ x, x ∉ Icc l u → a x = 0)
    (hm : Measurable μ) (h0 : ∀ t, 0 ≤ μ t) (hi : Integrable μ)
    (L : ℝ) (S : Finset ℤ) :
    kernelCubic (timeMeasure μ) (retainedPoissonKernel (volume.restrict (Icc l u)) a L S) =
      (L:ℂ)^3 * ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ m₃ ∈ S,
        ∫ p in Icc (l/u) (u/l) ×ˢ Icc (l/u) (u/l),
          radialKernel a L (m₁,m₂,m₃) p * ratioFourierProduct μ p := by
  obtain ⟨B,hB,hb⟩ := assembly_cutoff_bound ha.continuous hs
  rw [retained_cubic_time_density _ hm h0 hi ha.continuous.measurable hB.le hb]
  exact retained_cubic_radial_assembly_F ha hl hlu hs (time_fourier_continuous hi)
    (integral_nonneg h0) (time_fourier_norm_le_mass hm h0 hi) L S

end GuthMaynard.Improvement
