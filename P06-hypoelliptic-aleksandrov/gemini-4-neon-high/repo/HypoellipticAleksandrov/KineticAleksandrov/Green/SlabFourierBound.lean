module

public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourierMarginal
public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourierEvolved

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Green
open PDE Filter Real
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

section
variable {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))

/-- Initial phase `e^{-iξ·z₁}` at the half time. -/
def halfPhase (d : ℕ) (ξ : Vec d) (r : ℝ) :
    EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) r → ℂ :=
  fun w => fourierPhase ξ 0 w.1

/-- Velocity coordinate of a half-time state. -/
def halfVelocity (d : ℕ) (r : ℝ) :
    EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) r → Vec d := fun w => w.1.1

lemma measurable_halfPhase (ξ : Vec d) (r : ℝ) : Measurable (halfPhase d ξ r) :=
  (continuous_fourierPhase ξ 0).measurable.comp measurable_subtype_coe

lemma norm_halfPhase (ξ : Vec d) (r : ℝ) (w) : ‖halfPhase d ξ r w‖ = 1 :=
  norm_fourierPhase ξ 0 w.1

lemma measurable_halfVelocity (r : ℝ) : Measurable (halfVelocity d r) :=
  measurable_fst.comp measurable_subtype_coe

/-- The half-time fibre kernel. -/
def halfKernel (σ₀ r : ℝ) (hσr : σ₀ ≤ r) :
    ProbabilityTheory.Kernel (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀)
      (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) r) :=
  K.fiberKernel MeasurableSet.univ σ₀ r hσr

instance halfKernel_isFiniteKernel (σ₀ r : ℝ) (hσr : σ₀ ≤ r) :
    ProbabilityTheory.IsFiniteKernel (halfKernel K σ₀ r hσr) :=
  fiberKernel_isFiniteKernel K MeasurableSet.univ σ₀ r hσr


/-- Queries at equal times coincide. -/
lemma wholeSpaceQuery_congr (σ a b : ℝ) (h₁ : σ ≤ a) (h₂ : σ ≤ b) (hab : a = b)
    (v z : Vec d) : wholeSpaceQuery σ a h₁ v z = wholeSpaceQuery σ b h₂ v z := by
  subst hab; rfl

/-- The displacement phase integrated over a `v`-slab: `e^{-iξ·z}` times the Fourier kernel. -/
lemma master_phase_integral
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v z : Vec d) {E : Set (Vec d)} (hE : MeasurableSet E) :
    ∫ w, (E ×ˢ (univ : Set (Vec d))).indicator (fourierPhase ξ 0) w
        ∂K.master (wholeSpaceQuery σ τ hστ v z) =
      fourierPhase ξ 0 (v, z) * fourierKernel K σ τ hστ ξ v E := by
  rw [← fourierKernel_eq_startingPosition K hcov σ τ hστ ξ v z,
    fourierProjection_spec K (wholeSpaceQuery σ τ hστ v z) ξ E hE, ← integral_const_mul,
    ← integral_indicator (hE.prod MeasurableSet.univ)]
  refine integral_congr_ae (Eventually.of_forall (fun w => ?_))
  by_cases hw : w ∈ E ×ˢ (univ : Set (Vec d))
  · simp only [indicator_of_mem hw]
    exact fourierPhase_factor ξ 0 (v, z) w
  · simp only [indicator_of_notMem hw]

/-- The fibre measure of the half-time evolution is the Fourier kernel times a unimodular phase. -/
lemma fibreMeasure_halfKernel
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (σ₀ r : ℝ) (hσr : σ₀ ≤ r) (ξ : Vec d)
    (x : EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀)
    {E : Set (Vec d)} (hE : MeasurableSet E) :
    fibreMeasure (halfKernel K σ₀ r hσr) (halfPhase d ξ r) (halfVelocity d r) x E =
      fourierPhase ξ 0 x.1 * fourierKernel K σ₀ r hσr ξ x.1.1 E := by
  rw [fibreMeasure_apply _ _ _ (measurable_halfPhase ξ r) (norm_halfPhase ξ r)
    (measurable_halfVelocity r) x hE]
  let G := (E ×ˢ univ).indicator (fourierPhase ξ 0)
  have hG := (continuous_fourierPhase ξ 0).measurable.indicator
    (hE.prod MeasurableSet.univ)
  have h1 : ∀ y : EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) r,
      (halfVelocity d r ⁻¹' E).indicator (halfPhase d ξ r) y = G y.1 := by
    intro y
    by_cases hy : y.1.1 ∈ E
    · have h2 : y ∈ halfVelocity d r ⁻¹' E := hy
      have h3 : y.1 ∈ E ×ˢ (univ : Set (Vec d)) := ⟨hy, mem_univ _⟩
      rw [indicator_of_mem h2]
      simp only [G, indicator_of_mem h3]
      rfl
    · have h2 : y ∉ halfVelocity d r ⁻¹' E := hy
      have h3 : y.1 ∉ E ×ˢ (univ : Set (Vec d)) := fun h => hy h.1
      rw [indicator_of_notMem h2]
      simp only [G, indicator_of_notMem h3]
  simp_rw [h1]
  have h4 : ∫ y, G y.1 ∂(halfKernel K σ₀ r hσr) x =
      ∫ w, G w ∂K.master (evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ₀ r hσr x) := by
    rw [← K.map_fiberKernel_eq_master MeasurableSet.univ σ₀ r hσr x,
      integral_map measurable_subtype_coe.aemeasurable hG.aestronglyMeasurable]
    rfl
  rw [h4]
  exact master_phase_integral K hcov σ₀ r hσr ξ x.1.1 x.1.2 hE


/-- Each fibre of the half-time evolution has the total variation of the Fourier kernel. -/
lemma fibreMeasure_variation_le
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (σ₀ r : ℝ) (hσr : σ₀ ≤ r) (ξ : Vec d)
    (x : EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀) :
    (fibreMeasure (halfKernel K σ₀ r hσr) (halfPhase d ξ r) (halfVelocity d r) x).variation univ ≤
      totalVariationNorm (fourierKernel K σ₀ r hσr ξ x.1.1) := by
  have hle : (fibreMeasure (halfKernel K σ₀ r hσr) (halfPhase d ξ r)
      (halfVelocity d r) x).variation ≤ (fourierKernel K σ₀ r hσr ξ x.1.1).variation := by
    refine VectorMeasure.variation_le_of_forall_enorm_le (fun E hE => ?_)
    have h1 : ‖fourierPhase ξ 0 x.1‖ₑ = 1 := by
      rw [← ofReal_norm, norm_fourierPhase]; simp
    rw [fibreMeasure_halfKernel K hcov σ₀ r hσr ξ x hE, enorm_mul, h1, one_mul]
    exact VectorMeasure.enorm_measure_le_variation _ E
  exact Measure.le_iff.1 hle univ MeasurableSet.univ


/-- The phase `e^{-iξ·z'}` cut to the velocity set `E`. -/
def phaseSection (d : ℕ) (ξ : Vec d) (E : Set (Vec d)) : EvolutionAmbientState d → ℂ :=
  (E ×ˢ (univ : Set (Vec d))).indicator (fourierPhase ξ 0)

lemma measurable_phaseSection (ξ : Vec d) {E : Set (Vec d)} (hE : MeasurableSet E) :
    Measurable (phaseSection d ξ E) :=
  (continuous_fourierPhase ξ 0).measurable.indicator (hE.prod MeasurableSet.univ)

lemma norm_phaseSection_le (ξ : Vec d) (E : Set (Vec d)) (w : EvolutionAmbientState d) :
    ‖phaseSection d ξ E w‖ ≤ 1 := by
  unfold phaseSection
  by_cases hw : w ∈ E ×ˢ (univ : Set (Vec d))
  · rw [indicator_of_mem hw, norm_fourierPhase]
  · rw [indicator_of_notMem hw, norm_zero]; exact zero_le_one

/-- **Composition and covariance at the half time.** -/
theorem slab_pairing
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ) (σ₀ : ℝ)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀))
    [IsFiniteMeasure μ] (r : ℝ) (hσr : σ₀ ≤ r) (ξ : Vec d) (τ : ElapsedTime ⊤)
    (hrτ : r ≤ σ₀ + τ.1) {E : Set (Vec d)} (hE : MeasurableSet E) :
    ∫ p, ∫ w, phaseSection d ξ E w ∂K.master (elapsedQuery σ₀ p τ) ∂μ =
      ∫ x, ∫ y, fourierKernel K r (σ₀ + τ.1) hrτ ξ (halfVelocity d r y) E * halfPhase d ξ r y
        ∂halfKernel K σ₀ r hσr x ∂μ := by
  refine integral_congr_ae (Eventually.of_forall (fun p => ?_))
  dsimp only
  have hq : elapsedQuery σ₀ p τ = evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ₀ (σ₀ + τ.1)
      (le_add_of_nonneg_right τ.2.1.le) p := rfl
  rw [hq, master_integral_composition K MeasurableSet.univ hcomp σ₀ r (σ₀ + τ.1) hσr hrτ p
    (phaseSection d ξ E) (measurable_phaseSection ξ hE) ⟨1, norm_phaseSection_le ξ E⟩]
  refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
  dsimp only
  have hq' : evolutionQueryOfState (wholeSpace d) (fun _ => 0) r (σ₀ + τ.1) hrτ y =
      wholeSpaceQuery r (σ₀ + τ.1) hrτ y.1.1 y.1.2 := rfl
  rw [hq']
  have := master_phase_integral K hcov r (σ₀ + τ.1) hrτ ξ y.1.1 y.1.2 hE
  rw [mul_comm]
  exact this


/-- The half time `σ₀ + T/2`. -/
lemma le_halfTime (σ₀ T : ℝ) (hT : 0 ≤ T) : σ₀ ≤ σ₀ + T / 2 :=
  le_add_of_nonneg_right (by positivity)

/-- The complex velocity measure `η_T^ξ` of the half-time evolution of `μ`. -/
def halfMeasure (σ₀ T : ℝ) (hT : 0 ≤ T)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀)) (ξ : Vec d) :
    VectorMeasure (Vec d) ℂ :=
  evolvedMeasure μ (halfKernel K σ₀ (σ₀ + T / 2) (le_halfTime σ₀ T hT))
    (halfPhase d ξ (σ₀ + T / 2)) (halfVelocity d (σ₀ + T / 2))

/-- At a time `τ` in the slab, `occupationKernel` from the half time is the velocity marginal. -/
lemma occupationKernel_half (σ₀ T : ℝ) (τ : ℝ) (hτ : T < τ) (hT : 0 < T) (v : Vec d) :
    occupationKernel K (σ₀ + T / 2) (τ - T / 2) v =
      K.firstMarginal (wholeSpaceQuery (σ₀ + T / 2) (σ₀ + τ)
        (by linarith) v 0) := by
  rw [occupationKernel_of_nonneg K _ _ (by linarith) v, wholeSpaceQuery_congr (σ₀ + T / 2) _ (σ₀ + τ) _ (by linarith) (by ring) v 0]

/-- **Per-section bound.**  For `τ` in the slab, the section integral is dominated by the occupation
of `|η_T^ξ|`. -/
theorem slab_section_bound
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ) (σ₀ : ℝ)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀))
    [IsFiniteMeasure μ] {T : ℝ} (hT : 0 < T) (ξ : Vec d) (τ : ElapsedTime ⊤)
    (hτ : T < τ.1) {E : Set (Vec d)} (hE : MeasurableSet E) :
    ‖∫ p, ∫ w, phaseSection d ξ E w ∂K.master (elapsedQuery σ₀ p τ) ∂μ‖ₑ ≤
      ∫⁻ v, occupationKernel K (σ₀ + T / 2) (τ.1 - T / 2) v E
        ∂(halfMeasure K σ₀ T hT.le μ ξ).variation := by
  have hrτ : σ₀ + T / 2 ≤ σ₀ + τ.1 := by linarith
  rw [slab_pairing K hcov hcomp σ₀ μ (σ₀ + T / 2) (le_halfTime σ₀ T hT.le) ξ τ hrτ hE]
  have hb : ∃ C : ℝ, ∀ v : Vec d,
      ‖fourierKernel K (σ₀ + T / 2) (σ₀ + τ.1) hrτ ξ v E‖ ≤ C :=
    ⟨1, fun v => fourierKernel_apply_norm_le_one K _ _ hrτ ξ v E⟩
  refine (evolved_integral_enorm_le μ (halfKernel K σ₀ (σ₀ + T / 2) (le_halfTime σ₀ T hT.le))
    (halfPhase d ξ (σ₀ + T / 2)) (halfVelocity d (σ₀ + T / 2)) (measurable_halfPhase ξ _)
    (norm_halfPhase ξ _) (measurable_halfVelocity _)
    (fun v => fourierKernel K (σ₀ + T / 2) (σ₀ + τ.1) hrτ ξ v E)
    (measurable_fourierKernel_apply K _ _ hrτ ξ E hE) hb).trans ?_
  refine lintegral_mono (fun v => ?_)
  rw [occupationKernel_half K σ₀ T τ.1 hτ hT v]
  refine (VectorMeasure.enorm_measure_le_variation _ E).trans ?_
  exact Measure.le_iff.1 (fourierKernel_variation_le K _ _ hrτ ξ v) E hE


/-- The Fourier phase on the Green carrier. -/
def greenPhase (d : ℕ) (ξ : Vec d) (p : GreenCarrier d) : ℂ :=
  Complex.exp (-((vecDot ξ p.2.2 : ℝ) * Complex.I))

lemma greenPhase_eq (ξ : Vec d) (τ : ElapsedTime ⊤) (w : EvolutionAmbientState d) :
    greenPhase d ξ (τ, w) = fourierPhase ξ 0 w := by
  unfold greenPhase fourierPhase
  rw [sub_zero, neg_mul, mul_comm]

lemma measurable_greenPhase (ξ : Vec d) : Measurable (greenPhase d ξ) := by
  unfold greenPhase vecDot
  fun_prop

lemma norm_greenPhase (ξ : Vec d) (p : GreenCarrier d) : ‖greenPhase d ξ p‖ = 1 := by
  rw [greenPhase_eq ξ p.1 p.2]
  exact norm_fourierPhase ξ 0 p.2

/-- The slab set of a measurable `E ⊆ SlabBase`. -/
lemma slabPreimage_eq {d : ℕ} (T : ℝ) (E : Set (SlabBase d)) :
    {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} =
      (fun p : GreenCarrier d => (p.1, p.2.1)) ⁻¹' E ∩ slabSet T := by
  ext p; simp [slabSet, slabTimeSet]

lemma measurableSet_slabPreimage {d : ℕ} (T : ℝ) {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    MeasurableSet {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} := by
  rw [slabPreimage_eq]
  exact (hE.preimage (by fun_prop)).inter (measurableSet_slabSet T)

/-- **Domination of the Fourier marginal (`#fourier-domination`, inequality for sets).** -/
theorem slab_domination_ineq
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ) (σ₀ : ℝ)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T : ℝ} (hT : 0 < T) (ξ : Vec d) {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    ‖∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
        greenPhase d ξ p ∂Γ‖ₑ ≤
      ∫⁻ v, (∫⁻ τ in slabTimeSet T, occupationKernel K (σ₀ + T / 2) (τ.1 - T / 2) v
          {w | (τ, w) ∈ E} ∂elapsedVolume ⊤) ∂(halfMeasure K σ₀ T hT.le μ ξ).variation := by
  set ρ := (halfMeasure K σ₀ T hT.le μ ξ).variation with hρ
  have hρfin : IsFiniteMeasure ρ :=
    evolved_variation_finite μ _ _ _ (measurable_halfPhase ξ _) (norm_halfPhase ξ _)
  have hSEm := measurableSet_slabPreimage T hE
  set SE : Set (GreenCarrier d) := {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} with hSE
  have hSEsub : SE ⊆ slabSet T := by
    intro p hp; exact ⟨hp.2.1, hp.2.2⟩
  have hf1m :=
    (measurable_greenPhase ξ).indicator hSEm
  have hf1b : ∀ p, ‖SE.indicator (greenPhase d ξ) p‖ ≤ 1 := by
    intro p
    by_cases hp : p ∈ SE
    · rw [indicator_of_mem hp, norm_greenPhase]
    · rw [indicator_of_notMem hp, norm_zero]; exact zero_le_one
  have hf1s : ∀ p, p ∉ slabSet T → SE.indicator (greenPhase d ξ) p = 0 :=
    fun p hp => indicator_of_notMem (fun h => hp (hSEsub h)) _
  rw [← integral_indicator hSEm,
    green_integral K σ₀ μ Γ hΓ hT _ hf1m hf1b hf1s]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hmeas : Measurable (fun x : ElapsedTime ⊤ × Vec d =>
      occupationKernel K (σ₀ + T / 2) (x.1.1 - T / 2) x.2 {w | (x.1, w) ∈ E}) := by
    have hE' : MeasurableSet {z : (ElapsedTime ⊤ × Vec d) × Vec d | (z.1.1, z.2) ∈ E} :=
      hE.preimage (by fun_prop)
    exact measurable_occupationKernel_sectionGen K (σ₀ + T / 2)
      (f := fun x : ElapsedTime ⊤ × Vec d => x.1.1 - T / 2) (u := fun x => x.2)
      (by fun_prop) (by fun_prop) hE'
  calc ∫⁻ τ, ‖∫ p, ∫ w, SE.indicator (greenPhase d ξ) (τ, w) ∂K.master (elapsedQuery σ₀ p τ) ∂μ‖ₑ
        ∂elapsedVolume ⊤
      ≤ ∫⁻ τ, (slabTimeSet T).indicator (fun τ => ∫⁻ v, occupationKernel K (σ₀ + T / 2)
          (τ.1 - T / 2) v {w | (τ, w) ∈ E} ∂ρ) τ ∂elapsedVolume ⊤ := by
        refine lintegral_mono (fun τ => ?_)
        by_cases hτ : τ ∈ slabTimeSet T
        · rw [indicator_of_mem hτ]
          have hsec : MeasurableSet {w' : Vec d | (τ, w') ∈ E} := measurable_prodMk_left hE
          have hfun : ∀ w : EvolutionAmbientState d, SE.indicator (greenPhase d ξ) (τ, w) =
              phaseSection d ξ {w' : Vec d | (τ, w') ∈ E} w := by
            intro w
            unfold phaseSection
            by_cases hw : (τ, w.1) ∈ E
            · have h1 : (τ, w) ∈ SE := ⟨hw, hτ.1, hτ.2⟩
              have h2 : w ∈ ({w' : Vec d | (τ, w') ∈ E} ×ˢ (univ : Set (Vec d))) :=
                ⟨hw, mem_univ _⟩
              rw [indicator_of_mem h1, indicator_of_mem h2, greenPhase_eq]
            · have h1 : (τ, w) ∉ SE := fun h => hw h.1
              have h2 : w ∉ ({w' : Vec d | (τ, w') ∈ E} ×ˢ (univ : Set (Vec d))) :=
                fun h => hw h.1
              rw [indicator_of_notMem h1, indicator_of_notMem h2]
          simp_rw [hfun]
          exact slab_section_bound K hcov hcomp σ₀ μ hT ξ τ hτ.1 hsec
        · rw [indicator_of_notMem hτ]
          have hz : ∀ w : EvolutionAmbientState d, SE.indicator (greenPhase d ξ) (τ, w) = 0 :=
            fun w => indicator_of_notMem (fun h => hτ ⟨h.2.1, h.2.2⟩) _
          simp [hz]
    _ = ∫⁻ τ in slabTimeSet T, ∫⁻ v, occupationKernel K (σ₀ + T / 2) (τ.1 - T / 2) v
          {w | (τ, w) ∈ E} ∂ρ ∂elapsedVolume ⊤ :=
        lintegral_indicator (measurableSet_slabTimeSet T) _
    _ = _ := by
        refine lintegral_lintegral_swap ?_
        exact hmeas.aemeasurable
end

section
/-- A density `k` with `‖∫_E k‖ ≤ ∫_E ĝ` for all measurable `E` satisfies `‖k‖ ≤ ĝ` a.e. -/
theorem ae_enorm_le_of_setIntegral_enorm_le {α : Type*} [MeasurableSpace α] (m : Measure α)
    [SigmaFinite m] (k : α → ℂ) (hk : Integrable k m) (G : α → ℝ≥0∞)
    (h : ∀ E, MeasurableSet E → ‖∫ y in E, k y ∂m‖ₑ ≤ ∫⁻ y in E, G y ∂m) :
    ∀ᵐ y ∂m, ‖k y‖ₑ ≤ G y := by
  have hv :=
    Measure.variation_withDensityᵥ hk
  have hle : (m.withDensityᵥ k).variation ≤ m.withDensity G := by
    refine VectorMeasure.variation_le_of_forall_enorm_le (fun E hE => ?_)
    rw [withDensityᵥ_apply hk hE, withDensity_apply _ hE]
    exact h E hE
  rw [hv] at hle
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hk.aestronglyMeasurable.enorm
    (fun E hE _ => ?_)
  have := Measure.le_iff.1 hle E hE
  rwa [withDensity_apply _ hE, withDensity_apply _ hE] at this


variable {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))

/-- **Lemma 5.1: pointwise domination of any density `k^ξ`.**
`gξ` is the occupation density of `|η_T^ξ|` (start time `σ₀ + T/2`, horizon `3T/2`); `k` is any
integrable density of the Fourier marginal. -/
theorem slab_fourier_ae_bound
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ) (σ₀ : ℝ)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T : ℝ} (hT : 0 < T) (ξ : Vec d) (gξ : ℝ × Vec d → ℝ)
    (hgξ : SlabOccupationDensity K (σ₀ + T / 2) (3 * T / 2)
      (halfMeasure K σ₀ T hT.le μ ξ).variation gξ)
    (hint : Integrable gξ (volume.restrict (Ioo (0 : ℝ) (3 * T / 2) ×ˢ (univ : Set (Vec d)))))
    (k : SlabBase d → ℂ) (hk : Integrable k (slabBase d T))
    (hkE : ∀ E : Set (SlabBase d), MeasurableSet E →
      ∫ y in E, k y ∂slabBase d T =
        ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
          Complex.exp (-((vecDot ξ p.2.2 : ℝ) * Complex.I)) ∂Γ) :
    ∀ᵐ y ∂slabBase d T, ‖k y‖ₑ ≤ ENNReal.ofReal (gξ (slabShift d (T / 2) y)) := by
  have hρfin : IsFiniteMeasure (halfMeasure K σ₀ T hT.le μ ξ).variation :=
    evolved_variation_finite μ _ _ _ (measurable_halfPhase ξ _) (norm_halfPhase ξ _)
  refine ae_enorm_le_of_setIntegral_enorm_le (slabBase d T) k hk _ (fun E hE => ?_)
  rw [hkE E hE]
  refine (slab_domination_ineq K hcov hcomp σ₀ μ Γ hΓ hT ξ hE).trans (le_of_eq ?_)
  exact (slab_occupation_identity K (σ₀ + T / 2) (T / 2) T (3 * T / 2) (by linarith) hT
    (by linarith) (by linarith) _ gξ hgξ hint hE).symm
end

section
variable {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))

/-- The mass of `|η_T^ξ|` is at most `M · C exp(-c (T/2) |ξ|^{2/3})`. -/
theorem halfMeasure_mass_le
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (Cdec cdec : ℝ) (hdec : FourierDecayBoundedBy K Cdec cdec) (σ₀ : ℝ)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀))
    [IsFiniteMeasure μ] {T : ℝ} (hT : 0 < T) (ξ : Vec d) :
    (halfMeasure K σ₀ T hT.le μ ξ).variation univ ≤
      μ univ * ENNReal.ofReal (Cdec * exp
        (-(cdec * (T / 2) * vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) := by
  unfold halfMeasure
  refine evolved_variation_le μ _ _ _ (measurable_halfPhase ξ _) (norm_halfPhase ξ _)
    (measurable_halfVelocity _) _ (fun x => ?_)
  refine (fibreMeasure_variation_le K hcov σ₀ _ (le_halfTime σ₀ T hT.le) ξ x).trans ?_
  have hlt : σ₀ < σ₀ + T / 2 := by linarith
  have h := hdec σ₀ (σ₀ + T / 2) hlt x.1.1 ξ
  have he : σ₀ + T / 2 - σ₀ = T / 2 := by ring
  rw [he] at h
  exact h


/-- `β_γ ≥ 0` for `1 ≤ γ ≤ γ₀`. -/
lemma slabBeta_nonneg {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ slabGamma0 d) :
    0 ≤ slabBeta d γ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hγ : 0 < γ := by linarith
  have h1 : (d : ℝ) * γ ≤ d + 1 := by
    have := (le_div_iff₀ hd').1 hγ2
    linarith
  unfold slabBeta
  have : (d : ℝ) / 2 ≤ ((d : ℝ) + 2) / (2 * γ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith

/-- Real arithmetic of the `L^γ` bound for `k^ξ`. -/
lemma fourier_bound_arith (Cocc Cdec M E β T ρm : ℝ) (hC : 0 ≤ Cocc) (hCd : 0 ≤ Cdec)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hT : 0 < T) (hβ : 0 ≤ β) (hρ : ρm ≤ M * (Cdec * E)) :
    Cocc * ρm * (3 * T / 2) ^ β ≤ (Cocc * Cdec * (2 : ℝ) ^ β) * M * T ^ β * E := by
  have h32 : (3 * T / 2) ^ β = (3 / 2 : ℝ) ^ β * T ^ β := by
    rw [show 3 * T / 2 = (3 / 2) * T by ring, mul_rpow (by norm_num) hT.le]
  have h2 : (3 / 2 : ℝ) ^ β ≤ (2 : ℝ) ^ β := rpow_le_rpow (by norm_num) (by norm_num) hβ
  have hT' : 0 ≤ T ^ β := rpow_nonneg hT.le _
  have h3 : 0 ≤ (3 / 2 : ℝ) ^ β := rpow_nonneg (by norm_num) _
  calc Cocc * ρm * (3 * T / 2) ^ β
      ≤ Cocc * (M * (Cdec * E)) * ((3 / 2 : ℝ) ^ β * T ^ β) := by
        rw [h32]
        gcongr
    _ ≤ Cocc * (M * (Cdec * E)) * ((2 : ℝ) ^ β * T ^ β) := by gcongr
    _ = (Cocc * Cdec * (2 : ℝ) ^ β) * M * T ^ β * E := by ring


/-- **Lemma 5.1.**  Any integrable density `k^ξ` of the Fourier marginal
satisfies `‖k^ξ‖_{L^γ} ≤ C_γ C 2^{β_γ} M T^{β_γ} exp(-(c/2) T |ξ|^{2/3})` for `1 ≤ γ ≤ γ₀`
(`C_γ` the occupation constant, `C, c` the decay constants). -/
theorem slab_fourier_density_bound (hd : 0 < d)
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ)
    (Cocc : ℝ → ℝ) (hocc : OccupationBoundedBy K Cocc)
    (Cdec cdec : ℝ) (hCdec : 0 < Cdec) (hdec : FourierDecayBoundedBy K Cdec cdec) (σ₀ : ℝ)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T : ℝ} (hT : 0 < T) (ξ : Vec d) (k : SlabBase d → ℂ) (hk : Integrable k (slabBase d T))
    (hkE : ∀ E : Set (SlabBase d), MeasurableSet E →
      ∫ y in E, k y ∂slabBase d T =
        ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
          Complex.exp (-((vecDot ξ p.2.2 : ℝ) * Complex.I)) ∂Γ) :
    ∀ γ : ℝ, 1 ≤ γ → γ ≤ slabGamma0 d →
      eLpNorm k (ENNReal.ofReal γ) (slabBase d T) ≤
        ENNReal.ofReal (Cocc γ * Cdec * (2 : ℝ) ^ slabBeta d γ) * μ univ *
          ENNReal.ofReal (T ^ slabBeta d γ) *
          ENNReal.ofReal (exp
            (-((cdec / 2) * T * vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) := by
  intro γ hγ1 hγ2
  have hρfin : IsFiniteMeasure (halfMeasure K σ₀ T hT.le μ ξ).variation :=
    evolved_variation_finite μ _ _ _ (measurable_halfPhase ξ _) (norm_halfPhase ξ _)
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
  set E : ℝ := exp (-((cdec / 2) * T * vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))) with hE
  have hE0 : 0 ≤ E := (exp_pos _).le
  have hmass := halfMeasure_mass_le K hcov Cdec cdec hdec σ₀ μ hT ξ
  have hrho : ((halfMeasure K σ₀ T hT.le μ ξ).variation univ).toReal ≤
      (μ univ).toReal * (Cdec * E) := by
    have hexp : exp (-(cdec * (T / 2) * vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))) = E := by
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
      mul_nonneg (mul_nonneg hC0 hCdec.le) (rpow_nonneg (by norm_num) _)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul h2pos, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact h1.trans (h2.trans hfinal)
end

end HypoellipticAleksandrov.KineticAleksandrov.Green
