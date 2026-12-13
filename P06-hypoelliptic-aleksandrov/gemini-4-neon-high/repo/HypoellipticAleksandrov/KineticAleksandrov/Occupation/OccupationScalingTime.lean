module

public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelEvolution
public import HypoellipticAleksandrov.Parabolic.ScalarClassical
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourierPremises
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Uniqueness
public import HypoellipticAleksandrov.Parabolic.ScalingMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Fourier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation
open PDE Real
open MeasureTheory Set

variable {d : ℕ}

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal
/-- The stationary whole-space kinetic kernel underlying the parabolic marginal. -/
abbrev WholeKernel (d : ℕ) :=
  MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))

/-- The stationary whole-space terminal operator family. -/
abbrev WholeFamily (d : ℕ) :=
  TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d))

/-- The bounded-Borel characterization of the elapsed-time velocity density. -/
def IsOccupationDensity (K : WholeKernel d)
    (σ₀ T : ℝ) (ρ : Measure (Vec d)) (g : TimeVelocity d → ℝ) : Prop :=
  Measurable g ∧ (∀ q, 0 ≤ g q) ∧
    ∀ φ : BoundedBorel (TimeVelocity d),
      (∫ q, φ q * g q ∂volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)) =
        ∫ v, ∫ τ : ElapsedTime (ENNReal.ofReal T),
          ∫ w, φ (τ.1, w) ∂K.firstMarginal
            (wholeSpaceQuery σ₀ (σ₀ + τ.1)
              (le_add_of_nonneg_right τ.2.1.le) v 0)
          ∂elapsedVolume (ENNReal.ofReal T) ∂ρ

/-- The unnormalised real-valued occupation norm; finite-norm results also assert `MemLp`. -/
def occupationLpNorm (T γ : ℝ) (g : TimeVelocity d → ℝ) : ℝ :=
  (eLpNorm g (ENNReal.ofReal γ)
    (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ))).toReal

/-- The source parabolic scaling exponent. -/
def occupationBeta (d : ℕ) (γ : ℝ) : ℝ :=
  ((d : ℝ) + 2) / (2 * γ) - (d : ℝ) / 2
end

section
open SectionTwo HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped ENNReal ProbabilityTheory
variable {d : ℕ}

/-- Unit elapsed-time Lebesgue measure is finite. -/
instance unitElapsedVolume_finite : IsFiniteMeasure (elapsedVolume (ENNReal.ofReal (1 : ℝ))) := ⟨by
  rw [elapsedVolume_univ 1 zero_lt_one]
  exact ENNReal.ofReal_lt_top⟩

/-- Pull back the first marginal along the literal unit-time occupation queries. -/
def unitOccupationKernel (K : WholeKernel d) :
    ProbabilityTheory.Kernel (Vec d × ElapsedTime (ENNReal.ofReal (1 : ℝ))) (Vec d) :=
  K.firstMarginal.comap (fun q => wholeSpaceQuery 0 q.2.1 q.2.2.1.le q.1 0) (by
    apply Measurable.subtype_mk
    change Measurable (fun q : Vec d × ElapsedTime (ENNReal.ofReal (1 : ℝ)) =>
      (0, (q.2.1, (q.1, 0))))
    fun_prop)

/-- The pulled-back velocity kernel is finite. -/
instance unitOccupationKernel_finite (K : WholeKernel d) :
    ProbabilityTheory.IsFiniteKernel (unitOccupationKernel K) := by
  unfold unitOccupationKernel MovingFiberKernel.firstMarginal
  infer_instance

/-- The pulled-back kernel remains a subprobability kernel. -/
theorem unitOccupationKernel_mass_le (K : WholeKernel d)
    (q : Vec d × ElapsedTime (ENNReal.ofReal (1 : ℝ))) :
    unitOccupationKernel K q univ ≤ 1 := by
  change K.firstMarginal (wholeSpaceQuery 0 q.2.1 q.2.2.1.le q.1 0) univ ≤ 1
  rw [K.firstMarginal_apply _ _ MeasurableSet.univ]
  simpa using K.mass_le_one (wholeSpaceQuery 0 q.2.1 q.2.2.1.le q.1 0)

/-- The product-kernel measure has mass at most the initial mass. -/
theorem unitOccupationProduct_mass_le (K : WholeKernel d) (ρ : Measure (Vec d))
    [IsFiniteMeasure ρ] :
    ((ρ.prod (elapsedVolume (ENNReal.ofReal (1 : ℝ)))).compProd
      (unitOccupationKernel K)) univ ≤ ρ univ := by
  rw [Measure.compProd_apply MeasurableSet.univ]
  calc
    _ ≤ ∫⁻ q, (1 : ℝ≥0∞) ∂ρ.prod (elapsedVolume (ENNReal.ofReal (1 : ℝ))) :=
      lintegral_mono fun q => by simpa using unitOccupationKernel_mass_le K q
    _ = ρ univ := by
      rw [lintegral_const, one_mul, ← univ_prod_univ, Measure.prod_prod]
      have he : elapsedVolume (ENNReal.ofReal (1 : ℝ)) univ = 1 := by
        rw [elapsedVolume_univ (1 : ℝ) zero_lt_one, ENNReal.ofReal_one]
      rw [he, mul_one]

/-- The unprojected product-kernel occupation measure is finite. -/
instance unitOccupationProduct_finite (K : WholeKernel d) (ρ : Measure (Vec d))
    [IsFiniteMeasure ρ] :
    IsFiniteMeasure ((ρ.prod (elapsedVolume (ENNReal.ofReal (1 : ℝ)))).compProd
      (unitOccupationKernel K)) :=
  ⟨(unitOccupationProduct_mass_le K ρ).trans_lt (measure_lt_top ρ univ)⟩

/-- The unit-time occupation measure, with time and velocity in source order. -/
def unitOccupationMeasure (K : WholeKernel d) (ρ : Measure (Vec d)) :
    Measure (TimeVelocity d) :=
  ((ρ.prod (elapsedVolume (ENNReal.ofReal (1 : ℝ)))).compProd (unitOccupationKernel K)).map
    (fun q => (q.1.2.1, q.2))

/-- The projected occupation measure is finite for finite initial measures. -/
instance unitOccupationMeasure_finite (K : WholeKernel d) (ρ : Measure (Vec d))
    [IsFiniteMeasure ρ] : IsFiniteMeasure (unitOccupationMeasure K ρ) := by
  unfold unitOccupationMeasure
  infer_instance

/-- Unit-time occupation mass is at most the initial mass. -/
theorem unitOccupationMeasure_mass_le (K : WholeKernel d) (ρ : Measure (Vec d))
    [IsFiniteMeasure ρ] : unitOccupationMeasure K ρ univ ≤ ρ univ := by
  rw [unitOccupationMeasure, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
  exact unitOccupationProduct_mass_le K ρ

/-- Positive elapsed time puts the entire occupation measure in the open unit slab. -/
theorem unitOccupationMeasure_compl_slab (K : WholeKernel d) (ρ : Measure (Vec d)) :
    unitOccupationMeasure K ρ (Ioo (0 : ℝ) 1 ×ˢ univ)ᶜ = 0 := by
  rw [unitOccupationMeasure, Measure.map_apply (by fun_prop)
    ((measurableSet_Ioo.prod MeasurableSet.univ).compl)]
  have he : (fun q : (Vec d × ElapsedTime (ENNReal.ofReal (1 : ℝ))) × Vec d =>
      (q.1.2.1, q.2)) ⁻¹'
      (Ioo (0 : ℝ) 1 ×ˢ univ)ᶜ = ∅ := by
    ext q
    simp
    exact ⟨q.1.2.2.1, ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp q.1.2.2.2)⟩
  rw [he, measure_empty]

/-- Projected occupation integration is the full iterated first-marginal characterization. -/
theorem integral_unitOccupationMeasure (K : WholeKernel d) (ρ : Measure (Vec d))
    [IsFiniteMeasure ρ] (φ : TimeVelocity d → ℝ) (hφ : Measurable φ)
    (hφb : ∃ M : ℝ, ∀ q, |φ q| ≤ M) :
    (∫ q, φ q ∂unitOccupationMeasure K ρ) =
      ∫ v, ∫ τ : ElapsedTime (ENNReal.ofReal (1 : ℝ)),
        ∫ w, φ (τ.1, w) ∂K.firstMarginal
          (wholeSpaceQuery 0 (0 + τ.1) (le_add_of_nonneg_right τ.2.1.le) v 0)
        ∂elapsedVolume (ENNReal.ofReal (1 : ℝ)) ∂ρ := by
  obtain ⟨M, hM⟩ := hφb
  let ψ : (Vec d × ElapsedTime (ENNReal.ofReal (1 : ℝ))) × Vec d → ℝ :=
    fun q => φ (q.1.2.1, q.2)
  have hψ : Measurable ψ := hφ.comp (by fun_prop)
  have hi : Integrable ψ ((ρ.prod (elapsedVolume (ENNReal.ofReal (1 : ℝ)))).compProd
      (unitOccupationKernel K)) :=
    (integrable_const M).mono' hψ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by simpa only [norm_eq_abs] using hM _)
  rw [unitOccupationMeasure, integral_map (by fun_prop) hφ.aestronglyMeasurable]
  rw [Measure.integral_compProd hi]
  exact (integral_prod _ hi.integral_compProd).trans (by
    simp only [ProbabilityTheory.Kernel.prodMkLeft_apply, unitOccupationKernel,
      ProbabilityTheory.Kernel.comap_apply, ψ, zero_add])
end

/-- The density characterization is exactly the slab consumer's predicate. -/
theorem isOccupationDensity_iff_slabOccupationDensity (K : WholeKernel d)
    (σ₀ T : ℝ) (ρ : Measure (Vec d)) (g : ℝ × Vec d → ℝ) :
    IsOccupationDensity K σ₀ T ρ g ↔ Green.SlabOccupationDensity K σ₀ T ρ g := by
  rfl

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped MatrixOrder ProbabilityTheory
/-- The entire terminal evolution statement, retaining its shared witnesses and clauses. -/
def TerminalEvolutionStatement : Prop :=
  ∀
    (n : ℕ) (_hn : 1 ≤ n)
    (lam Lam m L_b : ℝ)
    (_hlam : 0 < lam) (_hlamLam : lam ≤ Lam)
    (_hm : 0 < m) (_hmLb : m ≤ L_b)
    (Ω : Set (Vec n))
    (γ : ℝ → Vec n)
    (B : FullKineticCoefficient n)
    (b : Vec n → Vec n)
    (hΩ : IsAdmissibleEvolutionDomain Ω)
    (_hγ : IsContinuousPiecewiseC1 γ)
    (_hB_smooth : IsSmoothFullKineticCoefficient B)
    (_hB_symm : IsSymmetricFullKineticCoefficient B)
    (_hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (_hb_smooth : IsSmoothDrift b)
    (_hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
    (_hb_coercive : HasUnitDirectionDriftCoercivity m b),
    ∃ P : TerminalOperatorFamily Ω γ,
      ∃ K : MovingFiberKernel Ω γ,
        (∀ (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n)),
          IsSmoothCompactTerminalDatum Ω γ τ F →
            ∃ u : KineticPoint n → ℝ,
              IsClassicalTerminalSolution Ω γ B b τ F u ∧
              (∀ (σ : ℝ) (hστ : σ ≤ τ)
                  (p : EvolutionState Ω γ σ),
                u ⟨σ, p.1.1, p.1.2⟩ =
                  P σ τ hστ (terminalStateDatum F) p) ∧
              (∀ v : KineticPoint n → ℝ,
                IsClassicalTerminalSolution Ω γ B b τ F v →
                  EqOn v u (evolutionPastClosedCylinder Ω γ τ))) ∧
        (∀ (σ : ℝ),
          P σ σ le_rfl =
            (LinearMap.id :
              BoundedBorel (EvolutionState Ω γ σ) →ₗ[ℝ]
                BoundedBorel (EvolutionState Ω γ σ))) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
            (f : BoundedBorel (EvolutionState Ω γ τ)),
          0 ≤ f → 0 ≤ P σ τ hστ f) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ),
          P σ τ hστ (1 : BoundedBorel (EvolutionState Ω γ τ)) ≤
            (1 : BoundedBorel (EvolutionState Ω γ σ))) ∧
        (∀ (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ),
          P σ τ (hσr.trans hrτ) =
            (P σ r hσr).comp (P r τ hrτ)) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
            (p : EvolutionState Ω γ σ)
            (f : BoundedBorel (EvolutionState Ω γ τ)),
          P σ τ hστ f p =
            ∫ q, f q ∂(K.fiberKernel
              (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
              σ τ hστ p)) ∧
        (∀ q : EvolutionQuery Ω γ,
          (K.master q).restrict (evolutionStateSet Ω γ q.1.2.1) =
            K.master q) ∧
        (∀ q : EvolutionQuery Ω γ, K.master q univ ≤ 1) ∧
        (∀ (E : Set (EvolutionAmbientState n))
            (_hE : MeasurableSet E),
          Measurable (fun q : EvolutionQuery Ω γ => K.master q E)) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
            (p : EvolutionState Ω γ σ),
          K.fiberKernel
            (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
            σ τ hστ p univ ≤ 1) ∧
        MovingFiberKernel.HasEndpoint K
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) ∧
        MovingFiberKernel.HasComposition K
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) ∧
        (∀ hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z',
          let _ := hBz
          IsTranslationCovariantEvolution Ω γ
            (measurableSet_of_isAdmissibleEvolutionDomain hΩ) K) ∧
        IsDomainMonotoneEvolution Ω γ B b K ∧
        HasParabolicMarginalBundle Ω γ
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B K

/-- Transfer the source clauses by uniqueness, rather than assuming them for the given kernel. -/
theorem evolution_clauses_of_realization
    (hEvol : TerminalEvolutionStatement)
    (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ L_b)
    (Ω : Set (Vec n)) (γ : ℝ → Vec n)
    (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
    (hBs : IsSmoothFullKineticCoefficient B) (hBsym : IsSymmetricFullKineticCoefficient B)
    (hBell : HasEverywhereLoewnerBounds lam Lam B) (hbs : IsSmoothDrift b)
    (hbl : HasEuclideanLipschitzDrift L_b b) (hbc : HasUnitDirectionDriftCoercivity m b)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B b S K) :
    (∀ hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z',
      let _ := hBz
      IsTranslationCovariantEvolution Ω γ
        (measurableSet_of_isAdmissibleEvolutionDomain hΩ) K) ∧
    IsDomainMonotoneEvolution Ω γ B b K ∧
    HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B K := by
  obtain ⟨S₀, K₀, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, hcov, hdom, hpar⟩ :=
    hEvol n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b hΩ hγ hBs hBsym hBell
      hbs hbl hbc
  have hr₀ : RealizesTerminalEvolution Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B b S₀ K₀ :=
    ⟨hc, hi, he, hcomp⟩
  have hunique := terminalEvolution_unique Ω γ hΩ B b S S₀ K K₀ hreal hr₀
  rw [hunique.2]
  exact ⟨hcov, hdom, hpar⟩

/-- The full evolution premise supplies the marginal bundle for every whole-space realization. -/
theorem wholeSpace_marginalBundle_of_evolution
    (hEvol : TerminalEvolutionStatement) {d : ℕ} (hd : 0 < d)
    {lam Lam : ℝ} {B : CoefficientField d} (hB : IsSectionTwoCoefficient lam Lam B)
    (S : TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))
    (hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d))
      MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K) :
    HasParabolicMarginalBundle (wholeSpace d) (fun _ => (0 : Vec d))
      MeasurableSet.univ (zIndependentCoefficient B) K := by
  obtain ⟨hBs, hBsym, hBell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  have hb := identityDrift_bounds d
  exact (evolution_clauses_of_realization hEvol d hd lam Lam 1 1 hB.1 hB.2.1
    one_pos le_rfl (wholeSpace d) (fun _ => 0) (zIndependentCoefficient B)
    (identityDrift d) (wholeSpace_admissible d) (zeroCurve_piecewiseC1 d)
    hBs hBsym hBell (identityDrift_smooth d) hb.1 hb.2 S K hreal).2.2
end

section
open HypoellipticAleksandrov.Parabolic
open scoped ENNReal
section
variable (t₀ : ℝ) (v₀ : Vec d) {r : ℝ} (hr : 0 < r)
include hr

/-- Restricted volume under the parabolic affine change of variables. -/
theorem occupation_map_restrict_parabolicAffine (s : Set (TimeVelocity d)) :
    Measure.map (parabolicAffine t₀ v₀ r) (volume.restrict s) =
      ENNReal.ofReal ((r ^ (d + 2))⁻¹) •
        volume.restrict (parabolicAffine t₀ v₀ r '' s) := by
  have he := parabolicAffine_measurableEmbedding (t₀ := t₀) (v₀ := v₀) hr
  have hp : parabolicAffine t₀ v₀ r ⁻¹' (parabolicAffine t₀ v₀ r '' s) = s :=
    preimage_image_eq _ (parabolicAffine_injective hr)
  calc
    _ = (Measure.map (parabolicAffine t₀ v₀ r) volume).restrict
        (parabolicAffine t₀ v₀ r '' s) := by
      have hh := (he.restrict_map volume (parabolicAffine t₀ v₀ r '' s)).symm
      simpa only [hp] using hh
    _ = _ := by rw [map_volume_parabolicAffine t₀ v₀ hr, Measure.restrict_smul]

/-- Pullback norm with a scalar prefactor, at every extended exponent. -/
theorem occupation_eLpNorm_pullback (a : ℝ) (g : TimeVelocity d → ℝ)
    (p : ℝ≥0∞) (s : Set (TimeVelocity d)) :
    eLpNorm (fun z => a * g (parabolicAffine t₀ v₀ r z)) p (volume.restrict s) =
      ‖a‖ₑ * (ENNReal.ofReal ((r ^ (d + 2))⁻¹) ^ (1 / p).toReal) *
        eLpNorm g p (volume.restrict (parabolicAffine t₀ v₀ r '' s)) := by
  have hc : ENNReal.ofReal ((r ^ (d + 2))⁻¹) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (pow_pos hr _))
  have he := parabolicAffine_measurableEmbedding (t₀ := t₀) (v₀ := v₀) hr
  change eLpNorm (a • (g ∘ parabolicAffine t₀ v₀ r)) p (volume.restrict s) = _
  rw [eLpNorm_const_smul, ← he.eLpNorm_map_measure,
    occupation_map_restrict_parabolicAffine t₀ v₀ hr s,
    eLpNorm_smul_measure_of_ne_zero hc]
  simp only [smul_eq_mul, mul_assoc]

end

/-- Inverse parabolic dilation carries the length-T open slab onto the unit slab. -/
theorem occupation_inverseScaling_image_slab {T : ℝ} (hT : 0 < T) :
    parabolicAffine 0 (0 : Vec d) (sqrt T)⁻¹ ''
      (Ioo (0 : ℝ) T ×ˢ univ) = Ioo (0 : ℝ) 1 ×ˢ univ := by
  have hs := sq_sqrt hT.le
  have hs0 := (sqrt_pos.mpr hT).ne'
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    change (0 < 0 + (sqrt T)⁻¹ ^ 2 * z.1 ∧
      0 + (sqrt T)⁻¹ ^ 2 * z.1 < 1) ∧ _
    rw [inv_pow, hs]
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · simpa only [zero_add] using mul_pos (inv_pos.mpr hT) hz.1.1
    · simpa only [zero_add, inv_mul_eq_div] using (div_lt_one hT).mpr hz.1.2
  · intro hq
    refine ⟨(T * q.1, sqrt T • q.2), ?_, ?_⟩
    · exact ⟨⟨mul_pos hT hq.1.1, by nlinarith only [hq.1.2, hT]⟩, mem_univ _⟩
    · apply Prod.ext
      · change 0 + (sqrt T)⁻¹ ^ 2 * (T * q.1) = q.1
        rw [inv_pow, hs]
        field_simp
        simp only [zero_add]
      · ext j
        change 0 + (sqrt T)⁻¹ * (sqrt T * q.2 j) = q.2 j
        field_simp
        simp only [zero_add]

/-- The scalar determinant factor is exactly the source time exponent. -/
theorem occupation_scaling_factor {T γ : ℝ} (hT : 0 < T) :
    T ^ (-(d : ℝ) / 2) *
      (((sqrt T)⁻¹ ^ (d + 2))⁻¹) ^ (1 / γ) =
        T ^ occupationBeta d γ := by
  have hs := sqrt_pos.mpr hT
  rw [inv_pow, inv_inv, ← rpow_natCast, sqrt_eq_rpow,
    ← rpow_mul hT.le, ← rpow_mul hT.le, ← rpow_add hT]
  congr 1
  unfold occupationBeta
  push_cast
  ring

/-- The real norm of the constructed scaled density has the exact source factor. -/
theorem occupationLpNorm_scaledDensity {T γ : ℝ} (hT : 0 < T)
    (hγ : 0 ≤ γ) (g : TimeVelocity d → ℝ) :
    occupationLpNorm T γ
      (fun q => T ^ (-(d : ℝ) / 2) * g (q.1 / T, (sqrt T)⁻¹ • q.2)) =
        T ^ occupationBeta d γ * occupationLpNorm 1 γ g := by
  have hs := sqrt_pos.mpr hT
  have hsq := sq_sqrt hT.le
  have hf : (fun q : TimeVelocity d =>
      T ^ (-(d : ℝ) / 2) * g (q.1 / T, (sqrt T)⁻¹ • q.2)) =
      fun q => T ^ (-(d : ℝ) / 2) *
        g (parabolicAffine 0 0 (sqrt T)⁻¹ q) := by
    funext q
    congr 2
    apply Prod.ext
    · change q.1 / T = 0 + (sqrt T)⁻¹ ^ 2 * q.1
      rw [inv_pow, hsq]
      simp only [zero_add, inv_mul_eq_div]
    · simp only [parabolicAffine, zero_add]
  unfold occupationLpNorm
  rw [hf, occupation_eLpNorm_pullback 0 0 (inv_pos.mpr hs),
    occupation_inverseScaling_image_slab hT, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, enorm_of_nonneg (rpow_nonneg hT.le _),
    ENNReal.toReal_ofReal (rpow_nonneg hT.le _),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg (inv_nonneg.mpr hs.le) _)),
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hγ,
    occupation_scaling_factor hT]

/-- Parabolic pullback with a finite prefactor preserves finite extended norms. -/
theorem occupation_memLp_pullback (t₀ : ℝ) (v₀ : Vec d)
    {r : ℝ} (hr : 0 < r) (a : ℝ) (g : TimeVelocity d → ℝ)
    (p : ℝ≥0∞) (s : Set (TimeVelocity d))
    (hg : MemLp g p (volume.restrict (parabolicAffine t₀ v₀ r '' s))) :
    MemLp (fun z => a * g (parabolicAffine t₀ v₀ r z)) p (volume.restrict s) := by
  change eLpNorm _ _ _ < ⊤
  rw [occupation_eLpNorm_pullback t₀ v₀ hr]
  apply ENNReal.mul_lt_top
  · apply ENNReal.mul_lt_top enorm_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  · exact hg

/-- The inverse-density prefactor times its Jacobian equals the elapsed-time scale. -/
theorem occupation_density_jacobian {T : ℝ} (hT : 0 < T) :
    T ^ (-(d : ℝ) / 2) * ((sqrt T)⁻¹ ^ (d + 2))⁻¹ = T := by
  have hh := occupation_scaling_factor (d := d) (γ := 1) hT
  have hb : occupationBeta d 1 = 1 := by unfold occupationBeta; ring
  simpa only [div_one, rpow_one, hb] using hh
end

section
open HypoellipticAleksandrov.Parabolic
section
variable {T : ℝ} (hT : 0 < T)
include hT

/-- Pairing after inverse dilation picks up exactly the time length. -/
theorem occupation_integral_scaled_pullback
    (f : TimeVelocity d → ℝ) :
    ∫ q in Ioo (0 : ℝ) T ×ˢ univ,
      T ^ (-(d : ℝ) / 2) * f (parabolicAffine 0 0 (sqrt T)⁻¹ q) =
      T * ∫ q in Ioo (0 : ℝ) 1 ×ˢ univ, f q := by
  have hs := sqrt_pos.mpr hT
  have he := parabolicAffine_measurableEmbedding (d := d) (t₀ := 0) (v₀ := 0)
    (inv_pos.mpr hs)
  rw [integral_const_mul, ← he.integral_map,
    occupation_map_restrict_parabolicAffine 0 0 (inv_pos.mpr hs),
    occupation_inverseScaling_image_slab hT, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg (inv_nonneg.mpr hs.le) _)),
    smul_eq_mul, ← mul_assoc, occupation_density_jacobian hT]

/-- Forward and inverse parabolic dilations cancel with radius sqrt(T). -/
theorem occupation_forward_inverse
    (q : TimeVelocity d) :
    parabolicAffine 0 0 (sqrt T)
      (parabolicAffine 0 0 (sqrt T)⁻¹ q) = q := by
  have hs := (sqrt_pos.mpr hT).ne'
  apply Prod.ext
  · change 0 + (sqrt T) ^ 2 * (0 + (sqrt T)⁻¹ ^ 2 * q.1) = q.1
    rw [inv_pow]
    field_simp
    simp
  · ext j
    change 0 + sqrt T * (0 + (sqrt T)⁻¹ * q.2 j) = q.2 j
    field_simp
    simp

/-- The density pairing transforms with exactly one factor of T. -/
theorem occupation_scaledDensity_pairing
    (φ g : TimeVelocity d → ℝ) :
    ∫ q in Ioo (0 : ℝ) T ×ˢ univ,
      φ q * (T ^ (-(d : ℝ) / 2) *
        g (parabolicAffine 0 0 (sqrt T)⁻¹ q)) =
      T * ∫ q in Ioo (0 : ℝ) 1 ×ˢ univ,
        φ (parabolicAffine 0 0 (sqrt T) q) * g q := by
  have hh := occupation_integral_scaled_pullback hT
    (fun q => φ (parabolicAffine 0 0 (sqrt T) q) * g q)
  convert hh using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun q => by
    dsimp only
    rw [occupation_forward_inverse hT]
    ring
end

end

section
open scoped ENNReal
section
variable {T : ℝ} (hT : 0 < T)
include hT

/-- Multiplication by T maps unit-interval volume to inverse-T times slab volume. -/
theorem occupation_map_timeVolume :
    Measure.map (fun t : ℝ => T * t) (volume.restrict (Ioo 0 1)) =
      ENNReal.ofReal T⁻¹ • volume.restrict (Ioo 0 T) := by
  have he : MeasurableEmbedding (fun t : ℝ => T * t) :=
    (Homeomorph.mulLeft₀ T hT.ne').measurableEmbedding
  have hp : (fun t : ℝ => T * t) ⁻¹' Ioo 0 T = Ioo 0 1 := by
    ext t
    simp only [mem_preimage, mem_Ioo]
    constructor
    · intro ht
      exact ⟨(mul_pos_iff_of_pos_left hT).mp ht.1, by nlinarith only [ht.2, hT]⟩
    · intro ht
      exact ⟨mul_pos hT ht.1, by nlinarith only [ht.2, hT]⟩
  calc
    _ = (Measure.map (fun t : ℝ => T * t) volume).restrict (Ioo 0 T) := by
      have hh := (he.restrict_map volume (Ioo 0 T)).symm
      simpa only [hp] using hh
    _ = _ := by
      rw [map_volume_mul_left hT.ne', abs_of_pos (inv_pos.mpr hT),
        Measure.restrict_smul]

/-- Ordinary interval integrals under positive elapsed-time dilation. -/
theorem occupation_integral_time_dilation (f : ℝ → ℝ) :
    ∫ t in Ioo 0 1, f (T * t) = T⁻¹ * ∫ t in Ioo 0 T, f t := by
  have he : MeasurableEmbedding (fun t : ℝ => T * t) :=
    (Homeomorph.mulLeft₀ T hT.ne').measurableEmbedding
  rw [← he.integral_map, occupation_map_timeVolume hT, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr hT).le, smul_eq_mul]
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Occupation
