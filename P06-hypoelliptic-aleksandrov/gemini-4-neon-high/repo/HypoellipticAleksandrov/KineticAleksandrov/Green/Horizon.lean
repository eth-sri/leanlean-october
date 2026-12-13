module

public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourierBound
public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourierPremises
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.WithDensity

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Green
open PDE Real
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo MeasureTheory Set
open scoped ENNReal NNReal

variable {d : ℕ}

section
open ProbabilityTheory
variable {d : ℕ}

/-- The positive weight `w(τ, y) = exp(-|y|^{2/3})` making `w · slabBase` finite. -/
def slabWeight (d : ℕ) (y : SlabBase d) : ℝ≥0∞ := decayProfile d 1 y.2

lemma measurable_slabWeight (d : ℕ) : Measurable (slabWeight d) :=
  (measurable_decayProfile d 1).comp measurable_snd

lemma slabWeight_pos (y : SlabBase d) : 0 < slabWeight d y :=
  ENNReal.ofReal_pos.2 (exp_pos _)

/-- The finite reference measure `m' = w · slabBase`. -/
def slabRef (d : ℕ) (T : ℝ) : Measure (SlabBase d) := (slabBase d T).withDensity (slabWeight d)

lemma isFiniteMeasure_slabRef (hd : 0 < d) {T : ℝ} (hT : 0 < T) :
    IsFiniteMeasure (slabRef d T) := by
  refine ⟨?_⟩
  rw [slabRef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h : ∫⁻ y, slabWeight d y ∂slabBase d T =
      (∫⁻ _τ : ElapsedTime ⊤, (1 : ℝ≥0∞) ∂(elapsedVolume ⊤).restrict (slabTimeSet T)) *
        ∫⁻ ζ, decayProfile d 1 ζ := by
    unfold slabBase slabWeight
    have := lintegral_prod_mul (μ := (elapsedVolume ⊤).restrict (slabTimeSet T))
      (ν := (volume : Measure (Vec d))) (f := fun _ => (1 : ℝ≥0∞))
      (g := decayProfile d 1) aemeasurable_const (measurable_decayProfile d 1).aemeasurable
    simpa only [one_mul] using this
  rw [h, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    elapsedVolume_slabTimeSet hT]
  exact ENNReal.mul_lt_top (by simp)
    (lintegral_decayProfile_lt_top hd one_pos)

/-- The `ℝ≥0∞`-valued density `ofReal (F (e^{-iξ·z'}))` on the Green carrier. -/
def phaseDensity (d : ℕ) (F : ℂ → ℝ) (ξ : Vec d) (p : GreenCarrier d) : ℝ≥0∞ :=
  ENNReal.ofReal (F (greenPhase d ξ p))

lemma measurable_greenPhase_joint (d : ℕ) :
    Measurable (fun x : Vec d × GreenCarrier d => greenPhase d x.1 x.2) := by
  unfold greenPhase vecDot
  fun_prop

lemma measurable_phaseDensity {F : ℂ → ℝ} (hF : Measurable F) :
    Measurable (Function.uncurry (phaseDensity d F)) :=
  ENNReal.measurable_ofReal.comp (hF.comp (measurable_greenPhase_joint d))

/-- The kernel `ξ ↦` pushforward of `φ_ξ`-channel `F` times `Γ|slab` to the slab base. -/
def phaseKernel (d : ℕ) (T : ℝ) (Γ : Measure (GreenCarrier d)) [IsFiniteMeasure
    (Γ.restrict (slabSet (d := d) T))] (F : ℂ → ℝ) : Kernel (Vec d) (SlabBase d) :=
  (Kernel.withDensity (Kernel.const (Vec d) (Γ.restrict (slabSet T)))
    (phaseDensity d F)).map (fun p : GreenCarrier d => (p.1, p.2.1))

section

variable {T : ℝ} {Γ : Measure (GreenCarrier d)} [IsFiniteMeasure (Γ.restrict (slabSet (d := d) T))]
  {F : ℂ → ℝ}

lemma phaseKernel_apply (hF : Measurable F) (ξ : Vec d) {E : Set (SlabBase d)}
    (hE : MeasurableSet E) :
    phaseKernel d T Γ F ξ E =
      ∫⁻ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
        phaseDensity d F ξ p ∂Γ := by
  have hπ : Measurable (fun p : GreenCarrier d => (p.1, p.2.1)) := by fun_prop
  unfold phaseKernel
  rw [Kernel.map_apply' _ hπ _ hE, Kernel.withDensity_apply' _ (measurable_phaseDensity hF),
    Kernel.const_apply, Measure.restrict_restrict (hπ hE), slabPreimage_eq T E, inter_comm]

lemma phaseKernel_le (hF : Measurable F) (hFb : ∀ z : ℂ, ‖z‖ = 1 → F z ≤ 1) (ξ : Vec d)
    {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    phaseKernel d T Γ F ξ E ≤
      Γ {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} := by
  rw [phaseKernel_apply hF ξ hE]
  calc ∫⁻ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
        phaseDensity d F ξ p ∂Γ
      ≤ ∫⁻ _p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T}, 1 ∂Γ := by
        refine lintegral_mono (fun p => ?_)
        unfold phaseDensity
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hFb _ (norm_greenPhase ξ p))
    _ = _ := by rw [setLIntegral_const, one_mul]

theorem phaseKernel_isFiniteKernel (hFb : ∀ z : ℂ, ‖z‖ = 1 → F z ≤ 1) :
    IsFiniteKernel (phaseKernel d T Γ F) := by
  have h : IsFiniteKernel (Kernel.withDensity (Kernel.const (Vec d) (Γ.restrict (slabSet T)))
      (phaseDensity d F)) := by
    refine Kernel.isFiniteKernel_withDensity_of_bounded _ (B := 1) ENNReal.one_ne_top
      (fun ξ p => ?_)
    unfold phaseDensity
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hFb _ (norm_greenPhase ξ p))
  unfold phaseKernel
  infer_instance

/-- **One real channel.**  A jointly measurable family `r^ξ ≥ 0` of densities, on the slab base,
of the measures `E ↦ ∫_{S_E} ofReal (F (e^{-iξ·z'})) dΓ`. -/
theorem exists_channel (hd : 0 < d) (hT : 0 < T) (hF : Measurable F)
    (hFb : ∀ z : ℂ, ‖z‖ = 1 → F z ≤ 1) (g : SlabBase d → ℝ≥0∞)
    (hg : ∀ E : Set (SlabBase d), MeasurableSet E →
      Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} = ∫⁻ y in E, g y ∂slabBase d T) :
    ∃ r : Vec d → SlabBase d → ℝ, Measurable (Function.uncurry r) ∧ (∀ ξ y, 0 ≤ r ξ y) ∧
      ∀ ξ, Integrable (r ξ) (slabBase d T) ∧ ∀ E : Set (SlabBase d), MeasurableSet E →
        ∫ y in E, r ξ y ∂slabBase d T =
          (∫⁻ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
            ENNReal.ofReal (F (greenPhase d ξ p)) ∂Γ).toReal := by
  have hmfin := isFiniteMeasure_slabRef hd hT
  have hκfin := phaseKernel_isFiniteKernel (d := d) (T := T) (Γ := Γ) (F := F) hFb
  set κ := phaseKernel d T Γ F with hκ
  let η : Kernel (Vec d) (SlabBase d) := Kernel.const (Vec d) (slabRef d T)
  have hac : ∀ ξ, κ ξ ≪ η ξ := by
    intro ξ s hs
    rw [Kernel.const_apply] at hs
    obtain ⟨t, hst, ht, hnull⟩ := exists_measurable_superset_of_null hs
    refine measure_mono_null hst ?_
    have h1 : slabBase d T t = 0 := by
      rw [slabRef, withDensity_apply _ ht] at hnull
      have h2 := (lintegral_eq_zero_iff' (measurable_slabWeight d).aemeasurable).1 hnull
      have h3 :=
        h2.mono (fun x hx => (slabWeight_pos x).ne' hx)
      rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h3
      have := congrArg (fun μ => μ univ) h3
      simpa using this
    have h2 := phaseKernel_le (T := T) (Γ := Γ) hF hFb ξ ht
    rw [hg t ht, setLIntegral_measure_zero _ _ h1] at h2
    exact nonpos_iff_eq_zero.1 h2
  have hset : ∀ (ξ : Vec d) (E : Set (SlabBase d)), MeasurableSet E →
      ∫⁻ y in E, slabWeight d y * κ.rnDeriv η ξ y ∂slabBase d T = κ ξ E := by
    intro ξ E hE
    have hr : Measurable (fun y => κ.rnDeriv η ξ y) :=
      (Kernel.measurable_rnDeriv κ η).comp (measurable_const.prodMk measurable_id)
    have h1 := setLIntegral_withDensity_eq_setLIntegral_mul (slabBase d T)
      (measurable_slabWeight d) hr hE
    have h2 := Kernel.setLIntegral_rnDeriv (hac ξ) hE
    rw [Kernel.const_apply] at h2
    exact h1.symm.trans h2
  refine ⟨fun ξ y => (slabWeight d y * κ.rnDeriv η ξ y).toReal, ?_,
    fun ξ y => ENNReal.toReal_nonneg,
    fun ξ => ?_⟩
  · exact ENNReal.measurable_toReal.comp (((measurable_slabWeight d).comp measurable_snd).mul
      (Kernel.measurable_rnDeriv κ η))
  · have hr : Measurable (fun y => κ.rnDeriv η ξ y) :=
      (Kernel.measurable_rnDeriv κ η).comp (measurable_const.prodMk measurable_id)
    have hmeas : Measurable (fun y => slabWeight d y * κ.rnDeriv η ξ y) :=
      (measurable_slabWeight d).mul hr
    have hfin : ∫⁻ y, slabWeight d y * κ.rnDeriv η ξ y ∂slabBase d T ≠ ⊤ := by
      have := hset ξ univ MeasurableSet.univ
      rw [Measure.restrict_univ] at this
      rw [this]
      exact measure_ne_top _ _
    refine ⟨integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hfin, fun E hE => ?_⟩
    have hfinE : ∫⁻ y in E, slabWeight d y * κ.rnDeriv η ξ y ∂slabBase d T ≠ ⊤ := by
      rw [hset ξ E hE]; exact measure_ne_top _ _
    rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfinE), hset ξ E hE,
      hκ, phaseKernel_apply (T := T) (Γ := Γ) hF ξ hE]
    rfl

end

/-- **A jointly Borel family of Fourier densities.**  For every `ξ` the function `k^ξ` is a density
of the complex measure `E ↦ ∫_{(τ,w)∈E, T<τ<2T} e^{-iξ·z'} dΓ`, and `(ξ, y) ↦ k^ξ(y)` is Borel. -/
theorem exists_measurable_fourier_family (hd : 0 < d) {T : ℝ} (hT : 0 < T)
    (Γ : Measure (GreenCarrier d)) [IsFiniteMeasure (Γ.restrict (slabSet (d := d) T))]
    (g : SlabBase d → ℝ≥0∞)
    (hg : ∀ E : Set (SlabBase d), MeasurableSet E →
      Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} = ∫⁻ y in E, g y ∂slabBase d T) :
    ∃ k : Vec d → SlabBase d → ℂ, Measurable (Function.uncurry k) ∧
      ∀ ξ, Integrable (k ξ) (slabBase d T) ∧ ∀ E : Set (SlabBase d), MeasurableSet E →
        ∫ y in E, k ξ y ∂slabBase d T =
          ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
            greenPhase d ξ p ∂Γ := by
  have hre : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 1 :=
    fun z hz => (le_abs_self _).trans ((Complex.abs_re_le_norm z).trans hz.le)
  have hnre : ∀ z : ℂ, ‖z‖ = 1 → -z.re ≤ 1 :=
    fun z hz => (neg_le_abs _).trans ((Complex.abs_re_le_norm z).trans hz.le)
  have him : ∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 1 :=
    fun z hz => (le_abs_self _).trans ((Complex.abs_im_le_norm z).trans hz.le)
  have hnim : ∀ z : ℂ, ‖z‖ = 1 → -z.im ≤ 1 :=
    fun z hz => (neg_le_abs _).trans ((Complex.abs_im_le_norm z).trans hz.le)
  obtain ⟨r1, hm1, -, h1⟩ := exists_channel (Γ := Γ) (F := fun z : ℂ => z.re) hd hT
    Complex.measurable_re hre g hg
  obtain ⟨r2, hm2, -, h2⟩ := exists_channel (Γ := Γ) (F := fun z : ℂ => -z.re) hd hT
    Complex.measurable_re.neg hnre g hg
  obtain ⟨r3, hm3, -, h3⟩ := exists_channel (Γ := Γ) (F := fun z : ℂ => z.im) hd hT
    Complex.measurable_im him g hg
  obtain ⟨r4, hm4, -, h4⟩ := exists_channel (Γ := Γ) (F := fun z : ℂ => -z.im) hd hT
    Complex.measurable_im.neg hnim g hg
  refine ⟨fun ξ y => ((r1 ξ y - r2 ξ y : ℝ) : ℂ) + ((r3 ξ y - r4 ξ y : ℝ) : ℂ) * Complex.I,
    ?_, fun ξ => ⟨?_, fun E hE => ?_⟩⟩
  · exact ((Complex.measurable_ofReal.comp (hm1.sub hm2)).add
      ((Complex.measurable_ofReal.comp (hm3.sub hm4)).mul_const Complex.I))
  · exact (((h1 ξ).1.sub (h2 ξ).1).ofReal).add
      (((h3 ξ).1.sub (h4 ξ).1).ofReal.mul_const Complex.I)
  · have hki : Integrable (fun y => ((r1 ξ y - r2 ξ y : ℝ) : ℂ) +
        ((r3 ξ y - r4 ξ y : ℝ) : ℂ) * Complex.I) (slabBase d T) :=
      (((h1 ξ).1.sub (h2 ξ).1).ofReal).add
        (((h3 ξ).1.sub (h4 ξ).1).ofReal.mul_const Complex.I)
    have hSEm := measurableSet_slabPreimage T hE
    have hsub : {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} ⊆
        slabSet T := fun p hp => ⟨hp.2.1, hp.2.2⟩
    have hΓE :=
      isFiniteMeasure_of_le (Γ.restrict (slabSet (d := d) T)) (Measure.restrict_mono hsub le_rfl)
    have hφ : Integrable (greenPhase d ξ) (Γ.restrict
        {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T}) :=
      integrable_phase_finite _ _ (measurable_greenPhase ξ) (norm_greenPhase ξ)
    apply Complex.ext
    · have e1 := integral_re (hki.restrict (s := E))
      have e2 := integral_re hφ
      simp only [RCLike.re_eq_complex_re] at e1 e2
      rw [← e1, ← e2]
      simp
      rw [integral_sub (h1 ξ).1.integrableOn (h2 ξ).1.integrableOn, (h1 ξ).2 E hE, (h2 ξ).2 E hE]
      exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hφ.re).symm
    · have e1 := integral_im (hki.restrict (s := E))
      have e2 := integral_im hφ
      simp only [RCLike.im_eq_complex_im] at e1 e2
      rw [← e1, ← e2]
      simp
      rw [integral_sub (h3 ξ).1.integrableOn (h4 ξ).1.integrableOn, (h3 ξ).2 E hE, (h4 ξ).2 E hE]
      exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hφ.im).symm
end

/-- Density transport along a measure-preserving measurable equivalence. -/
lemma eq_withDensity_of_map_eq {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (e : X ≃ᵐ Z) {ν : Measure X} {ρ : Measure Z} (he : MeasurePreserving e ν ρ)
    {Γ' : Measure X} {G' : Z → ℝ≥0∞} (hG : Γ'.map e = ρ.withDensity G') :
    Γ' = ν.withDensity (fun x => G' (e x)) := by
  ext B hB
  have h1 : Γ' B = (Γ'.map e) (e.symm ⁻¹' B) := by
    rw [e.map_apply]
    congr 1
    ext x
    simp
  have hB' := e.symm.measurable hB
  rw [h1, hG, withDensity_apply _ hB', withDensity_apply _ hB]
  have := he.setLIntegral_comp_preimage_emb e.measurableEmbedding G' (e.symm ⁻¹' B)
  rw [← this]
  congr 2
  ext x
  simp

/-- The regrouping carries Lebesgue measure on the slab to `slabBase ⊗ Leb`. -/
lemma measurePreserving_slabRegroup (d : ℕ) (T : ℝ) :
    MeasurePreserving (slabRegroup d) ((greenLebesgue d).restrict (slabSet T))
      ((slabBase d T).prod volume) := by
  have h : (greenLebesgue d).restrict (slabSet T) =
      ((elapsedVolume ⊤).restrict (slabTimeSet T)).prod
        (volume : Measure (EvolutionAmbientState d)) := by
    unfold greenLebesgue slabSet
    have := Measure.prod_restrict (μ := elapsedVolume ⊤)
      (ν := (volume : Measure (EvolutionAmbientState d))) (slabTimeSet T) univ
    rw [Measure.restrict_univ, prod_univ] at this
    exact this.symm
  rw [h]
  exact (measurePreserving_prodAssoc _ _ _).symm


section
variable (T : ℝ)

/-- The preimage of a base set under the regrouping, intersected with the slab. -/
lemma regroup_preimage_prod (E : Set (SlabBase d)) :
    (slabRegroup d) ⁻¹' (E ×ˢ (univ : Set (Vec d))) ∩ slabSet T =
      {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} := by
  ext p
  simp [slabRegroup, slabSet, slabTimeSet, MeasurableEquiv.prodAssoc, and_comm]

/-- Total mass of the regrouped slab measure. -/
lemma slabMeasure_univ (Γ : Measure (GreenCarrier d)) :
    slabMeasure d T Γ univ = Γ (slabSet T) := by
  unfold slabMeasure
  rw [MeasurableEquiv.map_apply, preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    univ_inter]

/-- The marginal identity of Lemma 5.1 for the regrouped slab measure. -/
lemma slabMeasure_fst (Γ : Measure (GreenCarrier d))
    (g : SlabBase d → ℝ≥0∞)
    (hg : ∀ E : Set (SlabBase d), MeasurableSet E →
      Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} =
        ∫⁻ y in E, g y ∂slabBase d T) :
    (slabMeasure d T Γ).fst = (slabBase d T).withDensity g := by
  ext E hE
  rw [Measure.fst_apply hE, withDensity_apply _ hE]
  unfold slabMeasure
  rw [MeasurableEquiv.map_apply, Measure.restrict_apply
    ((slabRegroup d).measurable (measurable_fst hE)), ← hg E hE,
    ← regroup_preimage_prod T E]
  congr 2
  ext p
  simp [slabRegroup, MeasurableEquiv.prodAssoc]

/-- The Fourier-marginal identity of Lemma 5.1 for the regrouped slab measure. -/
lemma slabMeasure_fourier (Γ : Measure (GreenCarrier d))
    (ξ : Vec d) (k : SlabBase d → ℂ)
    (hk : ∀ E : Set (SlabBase d), MeasurableSet E →
      ∫ y in E, k y ∂slabBase d T =
        ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
          Complex.exp (-((vecDot ξ p.2.2 : ℝ) * Complex.I)) ∂Γ)
    (E : Set (SlabBase d)) (hE : MeasurableSet E) :
    ∫ y in E, k y ∂slabBase d T =
      ∫ p in E ×ˢ (univ : Set (Vec d)),
        Complex.exp (-((vecDot ξ p.2 : ℝ) * Complex.I)) ∂slabMeasure d T Γ := by
  rw [hk E hE]
  unfold slabMeasure
  rw [setIntegral_map_equiv, Measure.restrict_restrict
    ((slabRegroup d).measurable (hE.prod MeasurableSet.univ)), regroup_preimage_prod T E]
  rfl

end

section
section
variable (d : ℕ) (q : ℝ)
include d q

/-- The intermediate exponent `γ = (q + γ₀)/2` chosen in the proof of Proposition 5.3. -/
def slabGamma : ℝ := (q + slabGamma0 d) / 2

/-- The dual exponent `q₁` with `(q-1)/γ + 1/q₁ = 1`. -/
def slabQ1 : ℝ := slabGamma d q / (slabGamma d q - q + 1)

/-- The constant of Proposition 5.3, in terms of the constants `C_γ` of Lemma 5.1. -/
def slabConstant (C : ℝ → ℝ≥0) : ℝ≥0 :=
  C (slabGamma d q) ^ (q - 1) * C (slabQ1 d q)

end

section Numerics

variable {d : ℕ} {q : ℝ}

lemma slab_d_pos (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ)) : 0 < (d : ℝ) := by grind

lemma slabGamma0_eq {d : ℕ} (hd : 0 < (d : ℝ)) : slabGamma0 d = 1 + 1 / (d : ℝ) := by
  unfold slabGamma0
  field_simp

lemma slab_q_lt_gamma (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ)) :
    q < slabGamma d q ∧ slabGamma d q < slabGamma0 d := by
  have hd := slab_d_pos hq hqd
  unfold slabGamma
  rw [slabGamma0_eq hd]
  constructor <;> linarith [hqd]

lemma slab_gamma_one_lt (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ)) : 1 < slabGamma d q :=
  hq.trans (slab_q_lt_gamma hq hqd).1

lemma slab_hq₁ (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ)) :
    (q - 1) / slabGamma d q + 1 / slabQ1 d q = 1 := by
  have hγ := slab_gamma_one_lt hq hqd
  have h0 : slabGamma d q - q + 1 ≠ 0 := by linarith [(slab_q_lt_gamma hq hqd).1]
  unfold slabQ1
  field_simp
  ring

lemma slab_q1_bounds (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ)) :
    1 ≤ slabQ1 d q ∧ slabQ1 d q ≤ slabGamma0 d := by
  have hd := slab_d_pos hq hqd
  have hγ := slab_gamma_one_lt hq hqd
  have hlt := (slab_q_lt_gamma hq hqd).1
  have hpos : 0 < slabGamma d q - q + 1 := by linarith
  unfold slabQ1
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos, slabGamma0_eq hd]
    have h1 : (d : ℝ) * (q - 1) < 1 := by
      have := mul_lt_mul_of_pos_left (sub_lt_sub_right hqd 1) hd
      rw [show 1 + 1 / (d : ℝ) - 1 = 1 / (d : ℝ) by ring, mul_one_div_cancel hd.ne'] at this
      exact this
    have h2 : (d : ℝ) * (1 + 1 / (d : ℝ)) = d + 1 := by field_simp
    have h3 : slabGamma d q ≤ (1 + 1 / (d : ℝ)) * (slabGamma d q - q + 1) := by
      have : (d : ℝ) * slabGamma d q ≤ (d + 1) * (slabGamma d q - q + 1) := by
        nlinarith
      have h4 : (1 + 1 / (d : ℝ)) * (slabGamma d q - q + 1) =
          ((d : ℝ) + 1) * (slabGamma d q - q + 1) / d := by field_simp
      rw [h4, le_div_iff₀ hd]
      linarith
    exact h3

/-- The power of `T` in Proposition 5.3. -/
lemma slab_exponent (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ)) :
    (q - 1) * (slabBeta d (slabGamma d q) - 3 * (d : ℝ) / 2) +
        slabBeta d (slabQ1 d q) = 1 - 2 * d * (q - 1) := by
  have hγ0 : slabGamma d q ≠ 0 := by linarith [slab_gamma_one_lt hq hqd]
  have hq1 := slab_hq₁ hq hqd
  have hq10 : slabQ1 d q ≠ 0 := by
    intro h; rw [h] at hq1; simp at hq1
    have : (q - 1) / slabGamma d q < 1 := by
      rw [div_lt_one (by linarith [slab_gamma_one_lt hq hqd])]
      linarith [(slab_q_lt_gamma hq hqd).1]
    linarith
  unfold slabBeta
  have key : ((d : ℝ) + 2) / (2 * slabGamma d q) * (q - 1) +
      ((d : ℝ) + 2) / (2 * slabQ1 d q) = ((d : ℝ) + 2) / 2 := by
    have : ((d : ℝ) + 2) / (2 * slabGamma d q) * (q - 1) +
        ((d : ℝ) + 2) / (2 * slabQ1 d q) =
        ((d : ℝ) + 2) / 2 * ((q - 1) / slabGamma d q + 1 / slabQ1 d q) := by
      field_simp
    rw [this, hq1, mul_one]
  nlinarith [key]

end Numerics

/-- Exact `ℝ≥0∞` arithmetic of the final step of Proposition 5.3. -/
lemma slab_arith (a b : ℝ≥0) (M : ℝ≥0∞) {T e₁ e₂ s q : ℝ} (hT : 0 < T) (hq : 1 < q)
    (hs : (q - 1) * e₁ + e₂ = s) :
    ((a : ℝ≥0∞) * M * ENNReal.ofReal (T ^ e₁)) ^ (q - 1) *
        ((b : ℝ≥0∞) * M * ENNReal.ofReal (T ^ e₂)) =
      ((a ^ (q - 1) * b : ℝ≥0) : ℝ≥0∞) * M ^ q * ENNReal.ofReal (T ^ s) := by
  have hq0 : 0 ≤ q - 1 := by linarith
  have hT1 : 0 ≤ T ^ e₁ := (rpow_pos_of_pos hT _).le
  have hT2 : 0 ≤ T ^ e₂ := (rpow_pos_of_pos hT _).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, ENNReal.mul_rpow_of_nonneg _ _ hq0,
    ← ENNReal.coe_rpow_of_nonneg _ hq0, ENNReal.ofReal_rpow_of_nonneg hT1 hq0,
    ← rpow_mul hT.le, ENNReal.coe_mul]
  have hMq : M ^ q = M ^ (q - 1) * M := by
    conv_lhs => rw [show q = (q - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ hq0 zero_le_one, ENNReal.rpow_one]
  have hTs : ENNReal.ofReal (T ^ (e₁ * (q - 1))) * ENNReal.ofReal (T ^ e₂) =
      ENNReal.ofReal (T ^ s) := by
    rw [← ENNReal.ofReal_mul (rpow_pos_of_pos hT _).le, ← rpow_add hT]
    congr 2
    linarith
  rw [hMq, ← hTs]
  ring

/-- **Conditional Proposition 5.3 (case W).**  If the Green measure `Γ_μ^∞` has the outputs
`SlabFourierBounds` of Lemma 5.1 on the slab `(T,2T)`, then for `1 < q < 1 + 1/d` it has
a Lebesgue density `G` on `(T,2T) × ℝ^d × ℝ^d` with
`‖G‖_{L^q}^q ≤ C_q M^q T^{1-2d(q-1)}`, where `C_q = slabConstant d q C` depends only on `d`, `q`
and the constants `C_γ` of Lemma 5.1.  The only premise besides the Green measure
`hΓ` ((2.6)) is `hbounds`, which Lemma 5.1 must discharge. -/
theorem slab_density_of_fourier_marginals (C : ℝ → ℝ≥0) (c : ℝ)
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))) (σ₀ : ℝ)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {q T : ℝ} (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ)) (hT : 0 < T)
    (hbounds : SlabFourierBounds d C c (μ univ) T Γ) :
    ∃ G : GreenCarrier d → ℝ≥0∞, Measurable G ∧
      Γ.restrict (slabSet T) = ((greenLebesgue d).restrict (slabSet T)).withDensity G ∧
      ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue d ≤
        (slabConstant d q C : ℝ≥0∞) * μ univ ^ q *
          ENNReal.ofReal (T ^ (1 - 2 * (d : ℝ) * (q - 1))) := by
  obtain ⟨⟨g, hgm, hgmarg, hgnorm⟩, ⟨k, hk, hkb⟩⟩ := hbounds
  have hq0 : 0 ≤ q - 1 := by linarith
  obtain ⟨hqγ, hγ0⟩ := slab_q_lt_gamma hq hqd
  obtain ⟨hq1a, hq1b⟩ := slab_q1_bounds hq hqd
  have hγ1 := (slab_gamma_one_lt hq hqd).le
  have hMfin : μ univ < ⊤ := measure_lt_top μ _
  have hfin : IsFiniteMeasure (slabMeasure d T Γ) := ⟨by
    rw [slabMeasure_univ]
    exact (green_slab_le K σ₀ μ Γ hΓ hT).trans_lt
      (ENNReal.mul_lt_top hMfin ENNReal.ofReal_lt_top)⟩
  have hgn := hgnorm (slabQ1 d q) hq1a hq1b
  have hgL :=
    hgn.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hMfin)
      ENNReal.ofReal_lt_top)
  obtain ⟨-, hkγ⟩ := hkb (slabGamma d q) hγ1 hγ0.le
  have hH :=
    hkγ.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hMfin)
      ENNReal.ofReal_lt_top)
  obtain ⟨G', hG'm, hΓG', hbd, -⟩ := Reconstruction.reconstruction (m := slabBase d T)
    (slabMeasure d T Γ) hgm (slabMeasure_fst T Γ g hgmarg) hq hqγ (slab_hq₁ hq hqd) hgL k
    (fun ξ => ⟨(hk ξ).1, slabMeasure_fourier T Γ ξ (k ξ) (hk ξ).2⟩) hH
  refine ⟨fun p => G' (slabRegroup d p), hG'm.comp (slabRegroup d).measurable,
    eq_withDensity_of_map_eq (slabRegroup d) (measurePreserving_slabRegroup d T) hΓG', ?_⟩
  calc ∫⁻ p in slabSet T, G' (slabRegroup d p) ^ q ∂greenLebesgue d
      = ∫⁻ y, G' y ^ q ∂((slabBase d T).prod volume) :=
        (measurePreserving_slabRegroup d T).lintegral_comp_emb
          (slabRegroup d).measurableEmbedding (fun y => G' y ^ q)
    _ ≤ _ := hbd
    _ ≤ ((C (slabGamma d q) : ℝ≥0∞) * μ univ *
          ENNReal.ofReal (T ^ (slabBeta d (slabGamma d q) - 3 * (d : ℝ) / 2))) ^ (q - 1) *
        ((C (slabQ1 d q) : ℝ≥0∞) * μ univ * ENNReal.ofReal (T ^ slabBeta d (slabQ1 d q))) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hkγ hq0) hgn
    _ = _ := by
        rw [slab_arith _ _ _ hT hq (slab_exponent hq hqd)]
        rfl
end

instance greenLebesgue_sigmaFinite (d : ℕ) : SigmaFinite (greenLebesgue d) := by
  unfold greenLebesgue; infer_instance

/-- Every point with positive time lies in a slab with rational parameter. -/
lemma exists_rat_slab (p : GreenCarrier d) :
    ∃ r : ℚ, 0 < (r : ℝ) ∧ p ∈ slabSet (d := d) (r : ℝ) := by
  have hp := p.1.2.1
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show p.1.1 / 2 < p.1.1 by linarith)
  refine ⟨r, by linarith, ?_⟩
  simp only [slabSet, slabTimeSet, mem_preimage, mem_ofPred_eq]
  constructor <;> linarith

/-- Slabs with non-positive parameter are empty. -/
lemma slabSet_eq_empty {T : ℝ} (hT : T ≤ 0) : slabSet (d := d) T = ∅ := by
  ext p
  have := p.1.2.1
  simp
  rintro ⟨h1, h2⟩
  linarith

/-- Slab gluing: local slab densities give one global density, equal to each of them a.e. -/
theorem exists_global_density {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (μ : Measure (EvolutionState Ω γ σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    (Gl : ℝ → GreenCarrier d → ℝ≥0∞)
    (hGm : ∀ T : ℝ, 0 < T → Measurable (Gl T))
    (hGl : ∀ T : ℝ, 0 < T →
      Γ.restrict (slabSet T) = ((greenLebesgue d).restrict (slabSet T)).withDensity (Gl T)) :
    ∃ G : GreenCarrier d → ℝ≥0∞, Measurable G ∧ Γ = (greenLebesgue d).withDensity G ∧
      ∀ T : ℝ, 0 < T → ∀ᵐ p ∂((greenLebesgue d).restrict (slabSet T)), G p = Gl T p := by
  have hMfin : μ univ < ⊤ := measure_lt_top μ _
  have hslab_fin : ∀ T : ℝ, 0 < T → Γ (slabSet T) < ⊤ := fun T hT =>
    (green_slab_le K σ₀ μ Γ hΓ hT).trans_lt (ENNReal.mul_lt_top hMfin ENNReal.ofReal_lt_top)
  have hsf : SigmaFinite Γ := by
    refine Measure.sigmaFinite_of_countable (S := range fun r : ℚ => slabSet (d := d) (r : ℝ))
      (countable_range _) ?_ ?_
    · rintro _ ⟨r, rfl⟩
      by_cases hr : 0 < (r : ℝ)
      · exact hslab_fin _ hr
      · show Γ (slabSet (d := d) (r : ℝ)) < ⊤
        rw [slabSet_eq_empty (not_lt.1 hr)]; simp
    · ext p
      simp only [mem_sUnion, mem_range, mem_univ, iff_true]
      obtain ⟨r, -, hr⟩ := exists_rat_slab p
      exact ⟨_, ⟨r, rfl⟩, hr⟩
  have hac : Γ ≪ greenLebesgue d := by
    intro A hA
    have hA' : MeasurableSet (toMeasurable (greenLebesgue d) A) := measurableSet_toMeasurable _ _
    have h0 : greenLebesgue d (toMeasurable (greenLebesgue d) A) = 0 := by
      rwa [measure_toMeasurable]
    refine measure_mono_null (subset_toMeasurable (greenLebesgue d) A) ?_
    set B := toMeasurable (greenLebesgue d) A
    have hcov : B ⊆ ⋃ r : ℚ, (B ∩ slabSet (d := d) (r : ℝ)) := by
      intro p hp
      obtain ⟨r, -, hr⟩ := exists_rat_slab p
      exact mem_iUnion.2 ⟨r, hp, hr⟩
    refine measure_mono_null hcov (measure_iUnion_null fun r => ?_)
    by_cases hr : 0 < (r : ℝ)
    · have h1 : (Γ.restrict (slabSet (r : ℝ))) B = 0 := by
        rw [hGl _ hr, withDensity_apply _ hA', Measure.restrict_restrict hA']
        have : (greenLebesgue d).restrict (B ∩ slabSet (r : ℝ)) = 0 :=
          Measure.restrict_eq_zero.2 (measure_mono_null inter_subset_left h0)
        rw [this]; simp
      rwa [Measure.restrict_apply hA'] at h1
    · rw [slabSet_eq_empty (not_lt.1 hr)]; simp
  refine ⟨(Γ.rnDeriv (greenLebesgue d)), Measure.measurable_rnDeriv _ _,
    (Measure.withDensity_rnDeriv_eq _ _ hac).symm, ?_⟩
  intro T hT
  have hmeas := measurableSet_slabSet (d := d) T
  have hrest : Γ.restrict (slabSet T) =
      ((greenLebesgue d).restrict (slabSet T)).withDensity (Γ.rnDeriv (greenLebesgue d)) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq Γ (greenLebesgue d) hac]
    exact restrict_withDensity hmeas _
  have h1 := hrest.symm.trans (hGl T hT)
  have hfin : ∫⁻ p, Γ.rnDeriv (greenLebesgue d) p ∂((greenLebesgue d).restrict (slabSet T))
      ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hrest,
      Measure.restrict_apply_univ]
    exact (hslab_fin T hT).ne
  exact (withDensity_eq_iff (Measure.measurable_rnDeriv _ _).aemeasurable
    (hGm T hT).aemeasurable hfin).1 h1

/-- The literal inclusion of the finite-horizon carrier into the infinite-horizon one. -/
def horizonInclusion (d : ℕ) (S : ℝ≥0∞) :
    ElapsedTime S × EvolutionAmbientState d → GreenCarrier d :=
  fun q => (elapsedInclusion le_top q.1, q.2)

lemma measurableEmbedding_elapsedInclusion {T S : ℝ≥0∞} (hTS : T ≤ S) :
    MeasurableEmbedding (elapsedInclusion hTS) := by
  have hT :=
    MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime T)
  refine ⟨?_, measurable_elapsedInclusion hTS, ?_⟩
  · intro a b hab
    exact Subtype.ext (by simpa [elapsedInclusion] using congrArg Subtype.val hab)
  · intro B hB
    have : elapsedInclusion hTS '' B = (Subtype.val : ElapsedTime S → ℝ) ⁻¹'
        ((Subtype.val : ElapsedTime T → ℝ) '' B) := by
      ext τ
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        exact ⟨σ, hσ, rfl⟩
      · rintro ⟨σ, hσ, h⟩
        exact ⟨σ, hσ, Subtype.ext h⟩
    rw [this]
    exact measurable_subtype_coe (hT.measurableSet_image.2 hB)

lemma measurableEmbedding_horizonInclusion (d : ℕ) (S : ℝ≥0∞) :
    MeasurableEmbedding (horizonInclusion d S) :=
  (measurableEmbedding_elapsedInclusion (le_top : S ≤ ⊤)).prodMap MeasurableEmbedding.id

/-- Density transport along a measurable embedding. -/
lemma eq_withDensity_of_map_eq_emb {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {f : X → Z} (hf : MeasurableEmbedding f) {ν Γ' : Measure X} {G' : Z → ℝ≥0∞}
    (h : Γ'.map f = (ν.map f).withDensity G') :
    Γ' = ν.withDensity (fun x => G' (f x)) := by
  ext B hB
  have h1 : Γ' B = (Γ'.map f) (f '' B) := by
    rw [hf.map_apply, preimage_image_eq _ hf.injective]
  rw [h1, h, withDensity_apply _ (hf.measurableSet_image.2 hB), withDensity_apply _ hB]
  exact ((MeasurePreserving.mk hf.measurable rfl).setLIntegral_comp_emb hf G' B).symm

/-- Lebesgue measure on the finite carrier pushes forward to the time-restricted one. -/
lemma map_horizonInclusion_lebesgue (d : ℕ) (S : ℝ≥0∞) :
    ((elapsedVolume S).prod (volume : Measure (EvolutionAmbientState d))).map
        (horizonInclusion d S) =
      (greenLebesgue d).restrict {p | ENNReal.ofReal p.1.1 < S} := by
  have h1 := Measure.map_prod_map (elapsedVolume S) (volume : Measure (EvolutionAmbientState d))
    (measurable_elapsedInclusion (le_top : S ≤ ⊤)) measurable_id
  rw [Measure.map_id, elapsedInclusion_map] at h1
  have h2 := Measure.prod_restrict (μ := elapsedVolume ⊤)
    (ν := (volume : Measure (EvolutionAmbientState d))) {τ : ElapsedTime ⊤ | ENNReal.ofReal τ.1 < S}
    univ
  rw [Measure.restrict_univ, prod_univ] at h2
  have h3 : (greenLebesgue d).restrict {p | ENNReal.ofReal p.1.1 < S} =
      ((elapsedVolume ⊤).restrict {τ : ElapsedTime ⊤ | ENNReal.ofReal τ.1 < S}).prod
        (volume : Measure (EvolutionAmbientState d)) := h2.symm
  rw [h3]
  exact h1.symm

end HypoellipticAleksandrov.KineticAleksandrov.Green
