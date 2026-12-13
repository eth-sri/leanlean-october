module

public import HypoellipticAleksandrov.KineticAleksandrov.Interval.Scaling
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.Occupation
public import HypoellipticAleksandrov.KineticAleksandrov.Interval.GreenMass

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Interval
open PDE Filter Real
open HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.Decay HypoellipticAleksandrov.KineticAleksandrov.SectionTwo MeasureTheory Set

section
open HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.Occupation
open scoped ENNReal
/-- Interval occupation has a common density with constants independent of interval length. -/
theorem interval_occupation
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ C : ℝ → ℝ, (∀ γ : ℝ, 1 ≤ γ → γ ≤ 2 → 0 ≤ C γ) ∧
    ∀ (m Lb : ℝ), 0 < m → m ≤ Lb →
    ∀ (a c : ℝ) (_hac : a < c) (B : CoefficientField 1) (b : Vec 1 → Vec 1),
    SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
    ∀ (hJ : MeasurableSet (oneDimensionalAxisBox a c))
      (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
      (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
    RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K →
    ∀ (σ T : ℝ), 0 < T →
    ∀ (ρ : Measure (oneDimensionalAxisBox a c)) [IsFiniteMeasure ρ],
    ∃ g : TimeVelocity 1 → ℝ, Measurable g ∧ (∀ p, 0 ≤ g p) ∧
      (∀ φ : BoundedBorel (TimeVelocity 1),
        (∫ p, φ p * g p ∂volume.restrict (Ioo 0 T ×ˢ oneDimensionalAxisBox a c)) =
        ∫ v, ∫ t : ElapsedTime (ENNReal.ofReal T), ∫ w, φ (t.1, w)
          ∂P K hJ (scalarQuery σ (σ + t.1) (le_add_of_nonneg_right t.2.1.le) v.1
            (by simpa only [movingDomain_stationary] using v.2))
          ∂elapsedVolume (ENNReal.ofReal T) ∂ρ) ∧
      ∀ γ : ℝ, 1 ≤ γ → γ ≤ 2 →
        MemLp g (ENNReal.ofReal γ)
          (volume.restrict (Ioo 0 T ×ˢ oneDimensionalAxisBox a c)) ∧
        eLpNorm g (ENNReal.ofReal γ)
          (volume.restrict (Ioo 0 T ×ˢ oneDimensionalAxisBox a c)) ≤
          ENNReal.ofReal (C γ) * ρ univ * ENNReal.ofReal (T ^ (3 / (2 * γ) - 1 / 2)) := by
  obtain ⟨C, hC, hocc⟩ := occupation hH (d := 1) (by norm_num)
    lam Lam hlam hlamLam
  refine ⟨C, fun γ hγ1 hγ2 => hC γ hγ1 (by norm_num; exact hγ2), ?_⟩
  intro m Lb _hm _hmLb a c hac B b hs hJ S K hr σ T hT ρ _
  have hp := (interval_evolution_clauses hH hLE hac B b hs hJ S K hr).2.1
  have hsetting : SourceSetting lam Lam 1 1 (univ : Set (Vec 1)) B (identityDrift 1) :=
    ⟨hs.1, identityDrift_smooth 1, zero_lt_one, le_rfl, identityDrift_bounds 1,
      Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨Sw, Kw, hrw, _, hpw, _⟩ :=
    exists_unitBlock_evolution (exists_terminalEvolution_of_classical hLE hH)
      (by norm_num) lam Lam 1 1 univ B (identityDrift 1) hsetting
      (wholeSpace 1) (fun _ => 0) (wholeSpace_admissible 1) (zeroCurve_piecewiseC1 1)
  obtain ⟨gw, hgw, hgwLp⟩ := hocc B hs.1 Sw Kw hrw hpw (ρ.map Subtype.val) σ T hT
  have hgwi : Integrable gw (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)) :=
    memLp_one_iff_integrable.1 (by simpa using (hgwLp 1 le_rfl (by norm_num)).1)
  have hgwSlab :=
    (isOccupationDensity_iff_slabOccupationDensity Kw σ T (ρ.map Subtype.val) gw).mp hgw
  have hdom := intervalOccupationMeasure_le_density hac B hs.1 hJ K hp Kw hpw
    σ T hT ρ gw hgwSlab hgwi
  let U : Set (TimeVelocity 1) := Ioo 0 T ×ˢ oneDimensionalAxisBox a c
  have hU : MeasurableSet U := measurableSet_Ioo.prod hJ
  have hνU : (intervalOccupationMeasure σ T K ρ).restrict U =
      intervalOccupationMeasure σ T K ρ :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]; exact intervalOccupationMeasure_compl_region σ T hT hJ K ρ)
  have hdomU : intervalOccupationMeasure σ T K ρ ≤
      (volume.restrict U).withDensity (fun p => ENNReal.ofReal (gw p)) := by
    have h := Measure.restrict_mono_measure hdom U
    rw [hνU, restrict_withDensity hU, Measure.restrict_restrict_of_subset
      (prod_mono Subset.rfl (subset_univ _))] at h
    exact h
  have := intervalOccupationMeasure_finite σ T hT K ρ
  obtain ⟨g, hgm, hg0, _hgi, hgle, hpair⟩ := exists_real_density_of_le_withDensity
    (volume.restrict U) (intervalOccupationMeasure σ T K ρ) gw hgw.1 hgw.2.1 hdomU
  refine ⟨g, hgm, hg0, ?_, ?_⟩
  · intro φ
    rw [hpair φ]
    obtain ⟨M, _, hM⟩ := φ.exists_bound
    rw [integral_intervalOccupationMeasure σ T hT K ρ φ φ.measurable ⟨M, hM⟩]
    apply integral_congr_ae
    refine Eventually.of_forall fun v => ?_
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    dsimp only
    rw [interval_firstMarginal_eq_parabolic hJ K B hp σ (σ + t.1)
      (le_add_of_nonneg_right t.2.1.le) v.1 0]
  · intro γ hγ1 hγ2
    have hw := hgwLp γ hγ1 (by norm_num; exact hγ2)
    have hmeasure : volume.restrict U ≤ volume.restrict (Ioo (0 : ℝ) T ×ˢ univ) :=
      Measure.restrict_mono_set _ (prod_mono Subset.rfl (subset_univ _))
    have hgwU := hw.1.mono_measure hmeasure
    have hnorm : ∀ᵐ p ∂volume.restrict U, ‖g p‖ ≤ ‖gw p‖ := by
      filter_upwards [hgle] with p hp
      simpa only [norm_of_nonneg (hg0 p), norm_of_nonneg (hgw.2.1 p)] using hp
    have hgLp := hgwU.mono hgm.aestronglyMeasurable hnorm
    refine ⟨hgLp, ?_⟩
    have hle : eLpNorm g (ENNReal.ofReal γ) (volume.restrict U) ≤
        eLpNorm gw (ENNReal.ofReal γ) (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)) :=
      (eLpNorm_mono_ae hgm.aestronglyMeasurable hnorm).trans
        (eLpNorm_mono_measure gw hmeasure)
    have hbound : eLpNorm gw (ENNReal.ofReal γ)
        (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)) ≤
        ENNReal.ofReal (C γ * (ρ univ).toReal * T ^ (3 / (2 * γ) - 1 / 2)) := by
      apply (ENNReal.toReal_le_toReal hw.1.eLpNorm_ne_top ENNReal.ofReal_ne_top).mp
      have hpos : 0 ≤ C γ * (ρ univ).toReal * T ^ (3 / (2 * γ) - 1 / 2) := by
        exact mul_nonneg (mul_nonneg (hC γ hγ1 (by norm_num; exact hγ2))
          ENNReal.toReal_nonneg) (rpow_nonneg hT.le _)
      rw [ENNReal.toReal_ofReal hpos]
      have hm : (ρ.map Subtype.val) univ = ρ univ :=
        Measure.map_apply measurable_subtype_coe MeasurableSet.univ |>.trans (by
          rw [preimage_univ])
      simpa only [occupationLpNorm, occupationBeta, Nat.cast_one, hm,
        show (1 : ℝ) + 2 = 3 from by norm_num] using hw.2
    apply hle.trans
    convert hbound using 1
    rw [ENNReal.ofReal_mul (mul_nonneg (hC γ hγ1 (by norm_num; exact hγ2))
      ENNReal.toReal_nonneg), ENNReal.ofReal_mul (hC γ hγ1 (by norm_num; exact hγ2)),
      ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
end

/-- The whole-space carrier used by the adapter is measurable. -/
theorem intervalWholeSpace_measurable : MeasurableSet (wholeSpace 1) := MeasurableSet.univ

section
variable {a c : ℝ}

/-- Include a literal interval query in the stationary whole-space query carrier. -/
def intervalQueryInclusion :
    EvolutionQuery (oneDimensionalAxisBox a c) stationary →
      EvolutionQuery (wholeSpace 1) (fun _ => (0 : Vec 1)) :=
  fun q => ⟨q.1, q.2.1, by rw [movingDomain_wholeSpace]; trivial, q.2.2.2⟩

/-- Inclusion of interval queries is a measurable embedding. -/
theorem intervalQueryInclusion_measurableEmbedding
    (hJ : MeasurableSet (oneDimensionalAxisBox a c)) :
    MeasurableEmbedding (intervalQueryInclusion (a := a) (c := c)) := by
  have hq : MeasurableSet {q : RawEvolutionQuery 1 |
      q.1 ≤ q.2.1 ∧ q.2.2.1 ∈ movingDomain (oneDimensionalAxisBox a c)
        stationary q.1 ∧ q.2.2.2 ∈ (univ : Set (Vec 1))} := by
    simp only [movingDomain_stationary, mem_univ, and_true]
    exact (measurableSet_le
      (show Measurable (fun q : RawEvolutionQuery 1 => q.1) from by fun_prop)
      (show Measurable (fun q : RawEvolutionQuery 1 => q.2.1) from by fun_prop)).inter
      (hJ.preimage ( by fun_prop))
  have he := MeasurableEmbedding.subtype_coe hq
  refine ⟨?_, ?_, ?_⟩
  · intro p q hpq
    apply Subtype.ext
    exact congrArg (fun r : EvolutionQuery (wholeSpace 1)
      (fun _ => (0 : Vec 1)) => r.1) hpq
  · apply Measurable.subtype_mk
    exact measurable_subtype_coe
  · intro A hA
    have him := he.measurableSet_image.2 hA
    have heq : intervalQueryInclusion '' A =
        (Subtype.val : EvolutionQuery (wholeSpace 1) (fun _ => (0 : Vec 1)) →
          RawEvolutionQuery 1) ⁻¹' (Subtype.val '' A) := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, he⟩
        exact ⟨p, hp, Subtype.ext he⟩
    rw [heq]
    exact him.preimage measurable_subtype_coe

/-- Zero-extended master kernel, with the same ambient terminal state measure. -/
def intervalExtensionMaster
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary) :
    ProbabilityTheory.Kernel
      (EvolutionQuery (wholeSpace 1) (fun _ => (0 : Vec 1))) (EvolutionAmbientState 1) where
  toFun := Function.extend intervalQueryInclusion K.master (fun _ => 0)
  measurable' := (intervalQueryInclusion_measurableEmbedding hJ).measurable_extend
    K.master.measurable measurable_const

/-- The zero extension agrees exactly with the interval master at interior queries. -/
theorem intervalExtensionMaster_inside
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (q : EvolutionQuery (oneDimensionalAxisBox a c) stationary) :
    intervalExtensionMaster hJ K (intervalQueryInclusion q) = K.master q := by
  change Function.extend intervalQueryInclusion K.master (fun _ => 0)
    (intervalQueryInclusion q) = K.master q
  exact (intervalQueryInclusion_measurableEmbedding hJ).injective.extend_apply _ _ q

/-- The adapted kernel has whole-space carriers and zero transitions outside the interval. -/
def intervalExtension
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary) :
    MovingFiberKernel (wholeSpace 1) (fun _ => (0 : Vec 1)) where
  master := intervalExtensionMaster hJ K
  terminal_support := by
    intro q
    simp only [evolutionStateSet, movingDomain_wholeSpace, univ_prod_univ,
      Measure.restrict_univ]
  mass_le_one := by
    intro q
    by_cases hq : ∃ p : EvolutionQuery (oneDimensionalAxisBox a c) stationary,
      intervalQueryInclusion p = q
    · obtain ⟨p, rfl⟩ := hq
      rw [intervalExtensionMaster_inside]
      exact K.mass_le_one p
    · change (Function.extend intervalQueryInclusion K.master (fun _ => 0) q) univ ≤ 1
      rw [Function.extend_apply' _ _ _ hq]
      exact zero_le

/-- Include an interval state in the whole-space fiber at the same time. -/
def intervalStateInclusion (σ : ℝ) :
    EvolutionState (oneDimensionalAxisBox a c) stationary σ →
      EvolutionState (wholeSpace 1) (fun _ => (0 : Vec 1)) σ :=
  fun p => ⟨p.1, by rw [evolutionStateSet, movingDomain_wholeSpace]; trivial⟩

/-- The fixed-time state inclusion is measurable. -/
theorem measurable_intervalStateInclusion (σ : ℝ) :
    Measurable (intervalStateInclusion (a := a) (c := c) σ) :=
  measurable_subtype_coe.subtype_mk

/-- Exterior queries have zero master measure under the extension. -/
theorem intervalExtensionMaster_outside
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (q : EvolutionQuery (wholeSpace 1) (fun _ => (0 : Vec 1)))
    (hq : q.1.2.2.1 ∉ oneDimensionalAxisBox a c) :
    intervalExtensionMaster hJ K q = 0 := by
  change Function.extend intervalQueryInclusion K.master (fun _ => 0) q = 0
  apply Function.extend_apply'
  rintro ⟨p, hp⟩
  have he : p.1 = q.1 := congrArg Subtype.val hp
  apply hq
  rw [← he]
  simpa only [movingDomain_stationary] using p.2.2.1

/-- Interior extended fibers are literal pushforwards of the original interval fibers. -/
theorem intervalExtension_fiber_inside
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ)
    (p : EvolutionState (oneDimensionalAxisBox a c) stationary σ) :
    (intervalExtension hJ K).fiberKernel intervalWholeSpace_measurable σ τ hστ
      (intervalStateInclusion σ p) =
      (K.fiberKernel hJ σ τ hστ p).map (intervalStateInclusion τ) := by
  apply (MeasurableEmbedding.subtype_coe
    (measurableSet_evolutionStateSet intervalWholeSpace_measurable τ)).map_injective
  rw [(intervalExtension hJ K).map_fiberKernel_eq_master intervalWholeSpace_measurable,
    Measure.map_map measurable_subtype_coe (measurable_intervalStateInclusion τ)]
  change intervalExtensionMaster hJ K
    (intervalQueryInclusion (evolutionQueryOfState (oneDimensionalAxisBox a c)
      stationary σ τ hστ p)) =
    (K.fiberKernel hJ σ τ hστ p).map Subtype.val
  rw [intervalExtensionMaster_inside, K.map_fiberKernel_eq_master]

/-- Starting outside the interval gives the zero fixed-time fiber. -/
theorem intervalExtension_fiber_outside
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ)
    (p : EvolutionState (wholeSpace 1) (fun _ => (0 : Vec 1)) σ)
    (hp : p.1.1 ∉ oneDimensionalAxisBox a c) :
    (intervalExtension hJ K).fiberKernel intervalWholeSpace_measurable σ τ hστ p = 0 := by
  rw [MovingFiberKernel.fiberKernel_apply]
  change Measure.comap Subtype.val (intervalExtensionMaster hJ K
    (evolutionQueryOfState (wholeSpace 1) (fun _ => (0 : Vec 1)) σ τ hστ p)) = 0
  rw [intervalExtensionMaster_outside hJ K _ hp, Measure.comap_zero]

end

section
open scoped ProbabilityTheory
/-- Zero extension preserves the composition law of the interval kernel. -/
theorem intervalExtension_composition {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hcomp : K.HasComposition hJ) :
    (intervalExtension hJ K).HasComposition intervalWholeSpace_measurable := by
  intro σ r τ hσr hrτ
  apply ProbabilityTheory.Kernel.ext
  intro p
  apply Measure.ext
  intro A hA
  by_cases hp : p.1.1 ∈ oneDimensionalAxisBox a c
  · let pj : EvolutionState (oneDimensionalAxisBox a c) stationary σ :=
      ⟨p.1, by simpa only [evolutionStateSet, mem_prod, movingDomain_stationary,
        mem_univ, and_true] using hp⟩
    have he : intervalStateInclusion σ pj = p := Subtype.ext rfl
    rw [← he, intervalExtension_fiber_inside,
      Measure.map_apply (measurable_intervalStateInclusion τ) hA,
      hcomp σ r τ hσr hrτ,
      ProbabilityTheory.Kernel.comp_apply' _ _ _
        (hA.preimage (measurable_intervalStateInclusion τ)),
      ProbabilityTheory.Kernel.comp_apply' _ _ _ hA,
      intervalExtension_fiber_inside,
      lintegral_map
        (((intervalExtension hJ K).fiberKernel intervalWholeSpace_measurable r τ
          hrτ).measurable_coe hA)
        (measurable_intervalStateInclusion r)]
    apply lintegral_congr_ae
    refine Eventually.of_forall fun w => ?_
    dsimp only
    rw [intervalExtension_fiber_inside,
      Measure.map_apply (measurable_intervalStateInclusion τ) hA]
  · rw [intervalExtension_fiber_outside hJ K σ τ (hσr.trans hrτ) p hp,
      ProbabilityTheory.Kernel.comp_apply' _ _ _ hA,
      intervalExtension_fiber_outside hJ K σ r hσr p hp]
    simp only [Measure.coe_zero, Pi.zero_apply, lintegral_zero_measure]
end

section
variable {a c : ℝ}

/-- Inclusion of interval states commutes with position translation. -/
theorem intervalStateInclusion_shift (σ : ℝ) (z : Vec 1)
    (p : EvolutionState (oneDimensionalAxisBox a c) stationary σ) :
    evolutionStateShift (wholeSpace 1) (fun _ => (0 : Vec 1)) σ z
      (intervalStateInclusion σ p) =
      intervalStateInclusion σ
        (evolutionStateShift (oneDimensionalAxisBox a c) stationary σ z p) := rfl

/-- Literal zero extension preserves position-translation covariance. -/
theorem intervalExtension_covariance
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hc : IsTranslationCovariantEvolution (oneDimensionalAxisBox a c)
      stationary hJ K) :
    IsTranslationCovariantEvolution (wholeSpace 1) (fun _ => (0 : Vec 1))
      intervalWholeSpace_measurable (intervalExtension hJ K) := by
  intro σ τ hστ z p
  by_cases hp : p.1.1 ∈ oneDimensionalAxisBox a c
  · let pj : EvolutionState (oneDimensionalAxisBox a c) stationary σ :=
      ⟨p.1, by simpa only [evolutionStateSet, mem_prod, movingDomain_stationary,
        mem_univ, and_true] using hp⟩
    have he : intervalStateInclusion σ pj = p := Subtype.ext rfl
    rw [← he, intervalStateInclusion_shift, intervalExtension_fiber_inside,
      intervalExtension_fiber_inside,
      Measure.map_map (measurable_evolutionStateShift _ _ τ z)
        (measurable_intervalStateInclusion τ),
      ← hc σ τ hστ z pj,
      Measure.map_map (measurable_intervalStateInclusion τ)
        (measurable_evolutionStateShift _ _ τ z)]
    rfl
  · have hs : (evolutionStateShift (wholeSpace 1) (fun _ => (0 : Vec 1)) σ z p).1.1
        ∉ oneDimensionalAxisBox a c := hp
    rw [intervalExtension_fiber_outside hJ K σ τ hστ p hp,
      intervalExtension_fiber_outside hJ K σ τ hστ _ hs, Measure.map_zero]

/-- Whole-space scalar queries inside the interval recover the original first marginal. -/
theorem intervalExtension_first_inside
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v : oneDimensionalAxisBox a c) :
    (intervalExtension hJ K).firstMarginal (wholeSpaceQuery σ τ hστ v.1 0) =
      K.firstMarginal (movingQuery σ τ hστ v.1 0
        (by simpa only [movingDomain_stationary] using v.2)) := by
  unfold MovingFiberKernel.firstMarginal
  rw [ProbabilityTheory.Kernel.fst_apply, ProbabilityTheory.Kernel.fst_apply]
  congr 1
  change intervalExtensionMaster hJ K (intervalQueryInclusion
    (movingQuery σ τ hστ v.1 0
      (by simpa only [movingDomain_stationary] using v.2))) = _
  exact intervalExtensionMaster_inside hJ K _

/-- Whole-space first marginals vanish when the starting velocity is exterior. -/
theorem intervalExtension_first_outside
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v : Vec 1)
    (hv : v ∉ oneDimensionalAxisBox a c) :
    (intervalExtension hJ K).firstMarginal (wholeSpaceQuery σ τ hστ v 0) = 0 := by
  unfold MovingFiberKernel.firstMarginal
  rw [ProbabilityTheory.Kernel.fst_apply]
  change Measure.map Prod.fst (intervalExtensionMaster hJ K
    (wholeSpaceQuery σ τ hστ v 0)) = 0
  rw [intervalExtensionMaster_outside hJ K _ hv, Measure.map_zero]

/-- Pulling an ambient finite measure back to the actual interval cannot increase mass. -/
theorem intervalInitial_comap_mass_le
    (hJ : MeasurableSet (oneDimensionalAxisBox a c)) (ρ : Measure (Vec 1)) :
    (Measure.comap (Subtype.val : oneDimensionalAxisBox a c → Vec 1) ρ) univ ≤
      ρ univ := by
  rw [(MeasurableEmbedding.subtype_coe hJ).comap_apply ρ univ]
  exact measure_mono (subset_univ _)

end

section
open HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.Green
open scoped ENNReal
/-- The proved interval occupation constants also bound its zero-extension carrier. -/
theorem intervalExtension_occupation
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ C : ℝ → ℝ,
    ∀ (m Lb : ℝ), 0 < m → m ≤ Lb →
    ∀ (a c : ℝ) (_hac : a < c) (B : CoefficientField 1) (b : Vec 1 → Vec 1),
    SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
    ∀ (hJ : MeasurableSet (oneDimensionalAxisBox a c))
      (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
      (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
    RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K → OccupationBoundedBy (intervalExtension hJ K) C := by
  obtain ⟨C, hC, hocc⟩ := interval_occupation hH hLE lam Lam hlam hlamLam
  refine ⟨C, ?_⟩
  intro m Lb hm hmLb a c hac B b hs hJ S K hr
  refine ⟨fun γ hγ1 hγ2 => hC γ hγ1 (by norm_num [slabGamma0] at hγ2; exact hγ2), ?_⟩
  intro ρ _ σ T hT
  let ρj : Measure (oneDimensionalAxisBox a c) := Measure.comap Subtype.val ρ
  have hρj : ρj univ ≤ ρ univ := intervalInitial_comap_mass_le hJ ρ
  have : IsFiniteMeasure ρj := ⟨hρj.trans_lt (measure_lt_top ρ univ)⟩
  obtain ⟨g, hgm, hg0, hchar, hb⟩ :=
    hocc m Lb hm hmLb a c hac B b hs hJ S K hr σ T hT ρj
  have hp := (interval_evolution_clauses hH hLE hac B b hs hJ S K hr).2.1
  let U : Set (TimeVelocity 1) := Ioo 0 T ×ˢ oneDimensionalAxisBox a c
  let gw := U.indicator g
  have hU : MeasurableSet U := measurableSet_Ioo.prod hJ
  have hUR : U ⊆ Ioo (0 : ℝ) T ×ˢ univ := prod_mono Subset.rfl (subset_univ _)
  have hgw := hgm.indicator hU
  have hgw0 : ∀ p, 0 ≤ gw p := fun p => by
    by_cases hp : p ∈ U
    · simpa only [gw, indicator_of_mem hp] using hg0 p
    · simp only [gw, indicator_of_notMem hp, le_refl]
  refine ⟨gw, ⟨hgw, hgw0, ?_⟩, ?_⟩
  · intro φ
    have hfun : (fun p => φ p * gw p) = U.indicator (fun p => φ p * g p) := by
      funext p
      by_cases hp : p ∈ U <;> simp [gw, hp]
    rw [hfun, integral_indicator hU, Measure.restrict_restrict_of_subset hUR, hchar φ]
    let F : Vec 1 → ℝ := fun v =>
      ∫ t : ElapsedTime (ENNReal.ofReal T), ∫ w, φ (t.1, w)
        ∂(intervalExtension hJ K).firstMarginal
          (wholeSpaceQuery σ (σ + t.1) (le_add_of_nonneg_right t.2.1.le) v 0)
        ∂elapsedVolume (ENNReal.ofReal T)
    have hFzero : ∀ v, v ∉ oneDimensionalAxisBox a c → F v = 0 := by
      intro v hv
      dsimp only [F]
      simp_rw [intervalExtension_first_outside hJ K σ _ _ v hv]
      simp only [integral_zero_measure, integral_zero]
    change _ = ∫ v, F v ∂ρ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFzero,
      ← integral_subtype_comap hJ F]
    apply integral_congr_ae
    refine Eventually.of_forall fun v => ?_
    dsimp only [F]
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    dsimp only
    rw [intervalExtension_first_inside,
      interval_firstMarginal_eq_parabolic hJ K B hp]
  · intro γ hγ1 hγ2
    have hγ2' : γ ≤ 2 := by norm_num [slabGamma0] at hγ2; exact hγ2
    obtain ⟨hgLp, hgBound⟩ := hb γ hγ1 hγ2'
    have hnorm : eLpNorm gw (ENNReal.ofReal γ)
        (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)) =
        eLpNorm g (ENNReal.ofReal γ) (volume.restrict U) := by
      dsimp only [gw]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hU,
        Measure.restrict_restrict_of_subset hUR]
    have hgwLp : MemLp gw (ENNReal.ofReal γ)
        (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)) := by
      change eLpNorm gw _ _ < ⊤
      rw [hnorm]
      exact hgLp.eLpNorm_lt_top
    refine ⟨hgwLp, ?_⟩
    have hbd : eLpNorm gw (ENNReal.ofReal γ)
        (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)) ≤
        ENNReal.ofReal (C γ * (ρ univ).toReal * T ^ slabBeta 1 γ) := by
      rw [hnorm]
      have hB := hgBound.trans (mul_le_mul'
        (mul_le_mul' le_rfl hρj) le_rfl)
      have hβ : slabBeta 1 γ = 3 / (2 * γ) - 1 / 2 := by
        norm_num [slabBeta]
      rw [hβ, ENNReal.ofReal_mul (mul_nonneg (hC γ hγ1 hγ2') ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (hC γ hγ1 hγ2'),
        ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
      exact hB
    have hpos : 0 ≤ C γ * (ρ univ).toReal * T ^ slabBeta 1 γ :=
      mul_nonneg (mul_nonneg (hC γ hγ1 hγ2') ENNReal.toReal_nonneg)
        (rpow_nonneg hT.le _)
    simpa only [ENNReal.toReal_ofReal hpos] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
end

section
open scoped ENNReal
section
variable {a c : ℝ} (hJ : MeasurableSet (oneDimensionalAxisBox a c)) (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)

/-- Interior Fourier measures of the carrier adapter are exactly the interval Fourier measures. -/
theorem intervalExtension_fourier_inside
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1) (v : oneDimensionalAxisBox a c) :
    fourierKernel (intervalExtension hJ K) σ τ hστ ξ v.1 =
      intervalFourierKernel K σ τ hστ ξ v := by
  have he : (intervalExtension hJ K).master (wholeSpaceQuery σ τ hστ v.1 0) =
      K.master (movingQuery σ τ hστ v.1 0
        (by simpa only [movingDomain_stationary] using v.2)) := by
    change intervalExtensionMaster hJ K (intervalQueryInclusion
      (movingQuery σ τ hστ v.1 0
        (by simpa only [movingDomain_stationary] using v.2))) = _
    exact intervalExtensionMaster_inside hJ K _
  apply VectorMeasure.ext
  intro E hE
  rw [fourierKernel_spec _ _ _ _ _ _ E hE,
    intervalFourierKernel_spec _ _ _ _ _ _ E hE, he]
  rfl

/-- Exterior Fourier measures of the carrier adapter vanish. -/
theorem intervalExtension_fourier_outside
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec 1)
    (hv : v ∉ oneDimensionalAxisBox a c) :
    fourierKernel (intervalExtension hJ K) σ τ hστ ξ v = 0 := by
  have he : (intervalExtension hJ K).master (wholeSpaceQuery σ τ hστ v 0) = 0 :=
    intervalExtensionMaster_outside hJ K _ hv
  apply VectorMeasure.ext
  intro E hE
  rw [fourierKernel_spec _ _ _ _ _ _ E hE, he]
  simp only [Measure.restrict_zero, integral_zero_measure, zero_apply]

end

/-- The uniform interval killing and frequency decay also hold for the carrier adapter. -/
theorem intervalExtension_fourier_decay
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam m Lb length : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) (hlength : 0 < length) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
    ∀ (a c : ℝ) (_hac : a < c) (B : CoefficientField 1) (b : Vec 1 → Vec 1),
    SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
    ∀ (hJ : MeasurableSet (oneDimensionalAxisBox a c))
      (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
      (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
    RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K →
    c - a = length → ∀ (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec 1),
    totalVariationNorm (fourierKernel (intervalExtension hJ K) σ τ hστ ξ v) ≤
      ENNReal.ofReal (C * exp (-k * (τ - σ) *
        (1 + vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) := by
  obtain ⟨C, k, hC, hk, hdec⟩ := interval_fourier_decay hH hLE lam Lam m Lb length
    hlam hlamLam hm hmLb hlength
  refine ⟨C, k, hC, hk, ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ τ hστ ξ v
  by_cases hv : v ∈ oneDimensionalAxisBox a c
  · rw [intervalExtension_fourier_inside hJ K σ τ hστ ξ ⟨v, hv⟩]
    have h := hdec a c hac B b hs hJ S K hr hlen σ τ hστ v ξ
      (by simpa only [movingDomain_stationary] using hv) _
      (intervalFourierKernel_spec K σ τ hστ ξ ⟨v, hv⟩)
    rw [← ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top
          (intervalFourierKernel_totalVariation_le_one K σ τ hστ ξ ⟨v, hv⟩))]
    exact ENNReal.ofReal_le_ofReal h
  · rw [intervalExtension_fourier_outside hJ K σ τ hστ ξ v hv]
    simp only [totalVariationNorm, VectorMeasure.variation_zero, Measure.coe_zero, Pi.zero_apply,
      zero_le]
end

end HypoellipticAleksandrov.KineticAleksandrov.Interval
