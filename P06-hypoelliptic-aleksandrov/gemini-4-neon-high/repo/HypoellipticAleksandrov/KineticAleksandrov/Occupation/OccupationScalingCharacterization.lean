module

public import HypoellipticAleksandrov.KineticAleksandrov.Scaling.Radius
public import HypoellipticAleksandrov.KineticAleksandrov.Scaling.Pushforward
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.OccupationScalingTime
public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourierMarginal

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation
open PDE Filter Real
open MeasureTheory Scaling

section
open SectionTwo
/-- Measurable pullback is a real-linear map on bounded Borel data. -/
def occupation_borelComap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : Measurable f) : BoundedBorel β →ₗ[ℝ] BoundedBorel α where
  toFun g := ⟨fun x => g (f x), g.measurable.comp hf, by
    obtain ⟨C, hC, hb⟩ := g.exists_bound
    exact ⟨C, hC, fun x => hb _⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of measurable bounded-Borel pullback. -/
@[simp] theorem occupation_borelComap_apply {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (f : α → β) (hf : Measurable f)
    (g : BoundedBorel β) (x : α) : occupation_borelComap f hf g x = g (f x) := rfl

section
variable {d : ℕ}

/-- The whole-space scalar position equivalence at the two corresponding times. -/
def occupation_positionEquiv (Φ : KineticAffineScaling d) (t : ℝ) :
    EvolutionPosition (wholeSpace d) (fun _ => (0 : Vec d)) t ≃ᵐ
      EvolutionPosition (wholeSpace d) (fun _ => (0 : Vec d)) (Φ.time t) :=
  (wholeSpacePositionEquiv d t).trans
    (Φ.positionHomeo.toMeasurableEquiv.trans (wholeSpacePositionEquiv d (Φ.time t)).symm)

/-- Conjugation of the original scalar operators by their fixed-time position equivalences. -/
def occupation_pushParabolicFamily (Φ : KineticAffineScaling d)
    (Q : ParabolicOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d))) :
    ParabolicOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)) :=
  fun σ τ hστ =>
    (occupation_borelComap (occupation_positionEquiv Φ σ)
      (occupation_positionEquiv Φ σ).measurable).comp
      ((Q (Φ.time σ) (Φ.time τ) (Φ.time_le_iff.mpr hστ)).comp
        (occupation_borelComap (occupation_positionEquiv Φ τ).symm
          (occupation_positionEquiv Φ τ).symm.measurable))

/-- The conjugated scalar family inherits the original endpoint identity. -/
theorem occupation_pushParabolicFamily_endpoint (Φ : KineticAffineScaling d)
    (Q : ParabolicOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
    (hQ : ∀ σ, Q σ σ le_rfl = LinearMap.id) (σ : ℝ) :
    occupation_pushParabolicFamily Φ Q σ σ le_rfl = LinearMap.id := by
  ext f y
  simp only [occupation_pushParabolicFamily, LinearMap.comp_apply,
    occupation_borelComap_apply]
  rw [hQ]
  exact congrArg f ((occupation_positionEquiv Φ σ).symm_apply_apply y)

/-- The conjugated scalar family preserves positive data. -/
theorem occupation_pushParabolicFamily_positive (Φ : KineticAffineScaling d)
    (Q : ParabolicOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
    (hQ : ∀ σ τ hστ f, 0 ≤ f → 0 ≤ Q σ τ hστ f)
    (σ τ : ℝ) (hστ : σ ≤ τ)
    (f : BoundedBorel (EvolutionPosition (wholeSpace d) (fun _ => 0) τ)) (hf : 0 ≤ f) :
    0 ≤ occupation_pushParabolicFamily Φ Q σ τ hστ f := by
  intro y
  change 0 ≤ Q (Φ.time σ) (Φ.time τ) (Φ.time_le_iff.mpr hστ)
    (occupation_borelComap (occupation_positionEquiv Φ τ).symm
      (occupation_positionEquiv Φ τ).symm.measurable f)
    (occupation_positionEquiv Φ σ y)
  have hf0 : 0 ≤ occupation_borelComap (occupation_positionEquiv Φ τ).symm
      (occupation_positionEquiv Φ τ).symm.measurable f := by
    intro x
    exact hf ((occupation_positionEquiv Φ τ).symm x)
  exact hQ (Φ.time σ) (Φ.time τ) (Φ.time_le_iff.mpr hστ) _ hf0
    (occupation_positionEquiv Φ σ y)

/-- The conjugated scalar family retains its sub-Markov contraction. -/
theorem occupation_pushParabolicFamily_contraction (Φ : KineticAffineScaling d)
    (Q : ParabolicOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
    (hQ : ∀ σ τ hστ, Q σ τ hστ 1 ≤ 1) (σ τ : ℝ) (hστ : σ ≤ τ) :
    occupation_pushParabolicFamily Φ Q σ τ hστ 1 ≤ 1 := by
  intro y
  exact hQ (Φ.time σ) (Φ.time τ) (Φ.time_le_iff.mpr hστ)
    (occupation_positionEquiv Φ σ y)

/-- The conjugated scalar family retains composition. -/
theorem occupation_pushParabolicFamily_composition (Φ : KineticAffineScaling d)
    (Q : ParabolicOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
    (hQ : ∀ σ r τ hσr hrτ, Q σ τ (hσr.trans hrτ) =
      (Q σ r hσr).comp (Q r τ hrτ))
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) :
    occupation_pushParabolicFamily Φ Q σ τ (hσr.trans hrτ) =
      (occupation_pushParabolicFamily Φ Q σ r hσr).comp
        (occupation_pushParabolicFamily Φ Q r τ hrτ) := by
  ext f y
  have hcancel (g : BoundedBorel
      (EvolutionPosition (wholeSpace d) (fun _ => (0 : Vec d)) (Φ.time r))) :
      occupation_borelComap (occupation_positionEquiv Φ r).symm
        (occupation_positionEquiv Φ r).symm.measurable
        (occupation_borelComap (occupation_positionEquiv Φ r)
          (occupation_positionEquiv Φ r).measurable g) = g := by
    ext x
    exact congrArg g ((occupation_positionEquiv Φ r).apply_symm_apply x)
  simp only [occupation_pushParabolicFamily, LinearMap.comp_apply,
    occupation_borelComap_apply]
  rw [show Q (Φ.time σ) (Φ.time τ) (Φ.time_le_iff.mpr (hσr.trans hrτ)) =
      (Q (Φ.time σ) (Φ.time r) (Φ.time_le_iff.mpr hσr)).comp
        (Q (Φ.time r) (Φ.time τ) (Φ.time_le_iff.mpr hrτ)) from hQ _ _ _ _ _]
  simp
  rw [hcancel]
end

end

section
variable {d : ℕ}

/-- The first marginal of the pushed kernel is the inverse velocity affine image. -/
theorem firstMarginal_pushKernel (Φ : KineticAffineScaling d)
    {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d}
    (h : Φ.MapsDomain Ω γ Ω' γ') (K : MovingFiberKernel Ω γ)
    (q : EvolutionQuery Ω' γ') :
    (KineticAffineScaling.pushKernel h K).firstMarginal q =
      (K.firstMarginal (KineticAffineScaling.queryMap h q)).map Φ.positionInv := by
  rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
    KineticAffineScaling.pushKernel_master_apply,
    Measure.map_map measurable_fst (Φ.ambientEquiv q.1.2.1).symm.measurable]
  rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
    Measure.map_map Φ.continuous_positionInv.measurable measurable_fst]
  rfl

/-- Radius transport on a whole-space query starting at scaled time zero. -/
theorem firstMarginal_radius_query (σ₀ : ℝ) (r : {r : ℝ // 0 < r})
    (K : MovingFiberKernel (SectionTwo.wholeSpace d) (fun _ => (0 : Vec d)))
    (t : ℝ) (ht : 0 ≤ t) (v : Vec d) :
    let Φ := KineticAffineScaling.ofRadius σ₀ 0 0 (SectionTwo.identityDrift d) r
    (KineticAffineScaling.pushKernel
      (KineticAffineScaling.mapsDomain_wholeSpace Φ) K).firstMarginal
        (SectionTwo.wholeSpaceQuery 0 t ht v 0) =
      (K.firstMarginal (SectionTwo.wholeSpaceQuery σ₀ (σ₀ + r.1 ^ 2 * t)
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg r.1) ht)) (r.1 • v) 0)).map
          (fun w => r.1⁻¹ • w) := by
  dsimp only
  unfold SectionTwo.wholeSpace at K ⊢
  let Φ := KineticAffineScaling.ofRadius σ₀ 0 0 (SectionTwo.identityDrift d) r
  have hh := firstMarginal_pushKernel Φ (KineticAffineScaling.mapsDomain_wholeSpace Φ)
    K (SectionTwo.wholeSpaceQuery 0 t ht v 0)
  refine hh.trans ?_
  congr 1
  · funext w
    simp [Φ, KineticAffineScaling.positionInv, KineticAffineScaling.ofRadius]
  · congr 1
    apply Subtype.ext
    simp [Φ, KineticAffineScaling.queryMap, KineticAffineScaling.rawQuery,
      KineticAffineScaling.ofRadius, KineticAffineScaling.time,
      KineticAffineScaling.position,
      KineticAffineScaling.transport, SectionTwo.wholeSpaceQuery]

/-- The original parabolic bundle makes the master velocity marginal position independent. -/
theorem firstMarginal_independent_position {B : CoefficientField d}
    (K : MovingFiberKernel (SectionTwo.wholeSpace d) (fun _ => (0 : Vec d)))
    (hP : SectionTwo.HasParabolicMarginalBundle (SectionTwo.wholeSpace d)
      (fun _ => (0 : Vec d)) MeasurableSet.univ (zIndependentCoefficient B) K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z z' : Vec d) :
    K.firstMarginal (SectionTwo.wholeSpaceQuery σ τ hστ v z) =
      K.firstMarginal (SectionTwo.wholeSpaceQuery σ τ hστ v z') := by
  obtain ⟨_Q, h1, -, -, -, -, -, -, -, -, -⟩ := hP (fun _ _ _ _ => rfl)
  let y : EvolutionPosition (SectionTwo.wholeSpace d) (fun _ => (0 : Vec d)) σ :=
    ⟨v, by simp [SectionTwo.movingDomain_wholeSpace]⟩
  have hsame := (h1 σ τ hστ y z).symm.trans (h1 σ τ hστ y z')
  have hh := congrArg
    (Measure.map ((↑) : EvolutionPosition (SectionTwo.wholeSpace d)
      (fun _ => (0 : Vec d)) τ → Vec d)) hsame
  have hz := MovingFiberKernel.map_fiberFirstMarginal_eq_firstMarginal K
    MeasurableSet.univ σ τ hστ
    (evolutionStateOfPosition (SectionTwo.wholeSpace d) (fun _ => 0) σ y z)
  have hz' := MovingFiberKernel.map_fiberFirstMarginal_eq_firstMarginal K
    MeasurableSet.univ σ τ hστ
    (evolutionStateOfPosition (SectionTwo.wholeSpace d) (fun _ => 0) σ y z')
  exact hz.symm.trans (hh.trans hz')

/-- The scaled scalar marginal is conjugate by the fixed-time position equivalences. -/
theorem occupation_parabolicMarginal_conjugate {B : CoefficientField d}
    (Φ : KineticAffineScaling d)
    (K : MovingFiberKernel (SectionTwo.wholeSpace d) (fun _ => (0 : Vec d)))
    (hP : SectionTwo.HasParabolicMarginalBundle (SectionTwo.wholeSpace d)
      (fun _ => (0 : Vec d)) MeasurableSet.univ (zIndependentCoefficient B) K)
    (σ τ : ℝ) (hστ : σ ≤ τ)
    (y : EvolutionPosition (SectionTwo.wholeSpace d) (fun _ => (0 : Vec d)) σ) :
    let Kt := KineticAffineScaling.pushKernel (KineticAffineScaling.mapsDomain_wholeSpace Φ) K
    parabolicMarginalKernel Kt MeasurableSet.univ σ τ hστ y =
      (parabolicMarginalKernel K MeasurableSet.univ (Φ.time σ) (Φ.time τ)
        (Φ.time_le_iff.mpr hστ) (occupation_positionEquiv Φ σ y)).map
          (occupation_positionEquiv Φ τ).symm := by
  dsimp only
  let Kt := KineticAffineScaling.pushKernel (KineticAffineScaling.mapsDomain_wholeSpace Φ) K
  have he := (SectionTwo.wholeSpacePositionEquiv d τ).measurableEmbedding
  apply he.map_injective
  have ht := MovingFiberKernel.map_fiberFirstMarginal_eq_firstMarginal Kt
    MeasurableSet.univ σ τ hστ
    (positionStateZero (SectionTwo.wholeSpace d) (fun _ => 0) σ y)
  have ho := MovingFiberKernel.map_fiberFirstMarginal_eq_firstMarginal K
    MeasurableSet.univ (Φ.time σ) (Φ.time τ) (Φ.time_le_iff.mpr hστ)
    (positionStateZero (SectionTwo.wholeSpace d) (fun _ => 0) (Φ.time σ)
      (occupation_positionEquiv Φ σ y))
  have hp := firstMarginal_pushKernel Φ (KineticAffineScaling.mapsDomain_wholeSpace Φ)
    K (evolutionQueryOfState (SectionTwo.wholeSpace d) (fun _ => 0) σ τ hστ
      (positionStateZero (SectionTwo.wholeSpace d) (fun _ => 0) σ y))
  have hquery : KineticAffineScaling.queryMap (KineticAffineScaling.mapsDomain_wholeSpace Φ)
      (evolutionQueryOfState (SectionTwo.wholeSpace d) (fun _ => 0) σ τ hστ
        (positionStateZero (SectionTwo.wholeSpace d) (fun _ => 0) σ y)) =
      SectionTwo.wholeSpaceQuery (Φ.time σ) (Φ.time τ) (Φ.time_le_iff.mpr hστ)
        (Φ.position y.1) (Φ.transport σ 0) := by
    apply Subtype.ext
    rfl
  rw [hquery] at hp
  have hind := firstMarginal_independent_position K hP (Φ.time σ) (Φ.time τ)
    (Φ.time_le_iff.mpr hστ) (Φ.position y.1) (Φ.transport σ 0) 0
  have hp2 := hp.trans (congrArg (Measure.map Φ.positionInv) hind)
  have hrhs : Measure.map Subtype.val
      ((parabolicMarginalKernel K MeasurableSet.univ (Φ.time σ) (Φ.time τ)
        (Φ.time_le_iff.mpr hστ) (occupation_positionEquiv Φ σ y)).map
          (occupation_positionEquiv Φ τ).symm) =
      Measure.map Φ.positionInv (Measure.map Subtype.val
        (parabolicMarginalKernel K MeasurableSet.univ (Φ.time σ) (Φ.time τ)
          (Φ.time_le_iff.mpr hστ) (occupation_positionEquiv Φ σ y))) := by
    rw [Measure.map_map measurable_subtype_coe
      (occupation_positionEquiv Φ τ).symm.measurable,
      Measure.map_map Φ.continuous_positionInv.measurable measurable_subtype_coe]
    rfl
  have hh := congrArg (Measure.map Φ.positionInv) ho
  exact ht.trans (hp2.trans (hh.symm.trans hrhs.symm))

/-- Position independence survives the constructed affine kernel pushforward. -/
theorem occupation_scaled_firstMarginal_independent {B : CoefficientField d}
    (Φ : KineticAffineScaling d)
    (K : MovingFiberKernel (SectionTwo.wholeSpace d) (fun _ => (0 : Vec d)))
    (hP : SectionTwo.HasParabolicMarginalBundle (SectionTwo.wholeSpace d)
      (fun _ => (0 : Vec d)) MeasurableSet.univ (zIndependentCoefficient B) K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z z' : Vec d) :
    let Kt := KineticAffineScaling.pushKernel (KineticAffineScaling.mapsDomain_wholeSpace Φ) K
    Kt.firstMarginal (SectionTwo.wholeSpaceQuery σ τ hστ v z) =
      Kt.firstMarginal (SectionTwo.wholeSpaceQuery σ τ hστ v z') := by
  have hq (w : Vec d) :
      KineticAffineScaling.queryMap (KineticAffineScaling.mapsDomain_wholeSpace Φ)
        (SectionTwo.wholeSpaceQuery σ τ hστ v w) =
      SectionTwo.wholeSpaceQuery (Φ.time σ) (Φ.time τ) (Φ.time_le_iff.mpr hστ)
        (Φ.position v) (Φ.transport σ w) := by
    apply Subtype.ext
    rfl
  have hp := firstMarginal_pushKernel Φ (KineticAffineScaling.mapsDomain_wholeSpace Φ)
    K (SectionTwo.wholeSpaceQuery σ τ hστ v z)
  have hp' := firstMarginal_pushKernel Φ (KineticAffineScaling.mapsDomain_wholeSpace Φ)
    K (SectionTwo.wholeSpaceQuery σ τ hστ v z')
  rw [hq] at hp hp'
  have hh := firstMarginal_independent_position K hP (Φ.time σ) (Φ.time τ)
    (Φ.time_le_iff.mpr hστ) (Φ.position v) (Φ.transport σ z) (Φ.transport σ z')
  exact hp.trans ((congrArg (Measure.map Φ.positionInv) hh).trans hp'.symm)

/-- Equality of the scaled scalar kernel with the constructed kernel conjugation. -/
theorem occupation_parabolicKernel_conjugate {B : CoefficientField d}
    (Φ : KineticAffineScaling d)
    (K : MovingFiberKernel (SectionTwo.wholeSpace d) (fun _ => (0 : Vec d)))
    (hP : SectionTwo.HasParabolicMarginalBundle (SectionTwo.wholeSpace d)
      (fun _ => (0 : Vec d)) MeasurableSet.univ (zIndependentCoefficient B) K)
    (σ τ : ℝ) (hστ : σ ≤ τ) :
    parabolicMarginalKernel
      (KineticAffineScaling.pushKernel (KineticAffineScaling.mapsDomain_wholeSpace Φ) K)
      MeasurableSet.univ σ τ hστ =
    kernelConj (occupation_positionEquiv Φ σ) (occupation_positionEquiv Φ τ)
      (parabolicMarginalKernel K MeasurableSet.univ (Φ.time σ) (Φ.time τ)
        (Φ.time_le_iff.mpr hστ)) := by
  ext y : 1
  exact (occupation_parabolicMarginal_conjugate Φ K hP σ τ hστ y).trans
    (kernelConj_apply (occupation_positionEquiv Φ σ) (occupation_positionEquiv Φ τ)
      (parabolicMarginalKernel K MeasurableSet.univ (Φ.time σ) (Φ.time τ)
        (Φ.time_le_iff.mpr hστ)) y).symm

/-- The ambient scalar marginal is a measurable-query evaluation of the master marginal. -/
theorem occupation_parabolicMarginalAmbient_eq
    (K : MovingFiberKernel (SectionTwo.wholeSpace d) (fun _ => (0 : Vec d)))
    (q : ParabolicEvolutionQuery (SectionTwo.wholeSpace d) (fun _ => (0 : Vec d))) :
    parabolicMarginalAmbientMeasure K MeasurableSet.univ q =
      K.firstMarginal (SectionTwo.wholeSpaceQuery q.1.1 q.1.2.1 q.2.1 q.1.2.2 0) := by
  exact MovingFiberKernel.map_fiberFirstMarginal_eq_firstMarginal K MeasurableSet.univ
    q.1.1 q.1.2.1 q.2.1
    (positionStateZero (SectionTwo.wholeSpace d) (fun _ => 0) q.1.1 (parabolicQuerySource q))

/-- Joint measurable-set evaluation for every whole-space scalar marginal. -/
theorem occupation_parabolicMarginal_measurable
    (K : MovingFiberKernel (SectionTwo.wholeSpace d) (fun _ => (0 : Vec d)))
    (E : Set (Vec d)) (hE : MeasurableSet E) :
    Measurable (fun q : ParabolicEvolutionQuery (SectionTwo.wholeSpace d)
      (fun _ => (0 : Vec d)) => parabolicMarginalAmbientMeasure K MeasurableSet.univ q E) := by
  have hq : Measurable (fun q : ParabolicEvolutionQuery (SectionTwo.wholeSpace d)
      (fun _ => (0 : Vec d)) =>
      SectionTwo.wholeSpaceQuery q.1.1 q.1.2.1 q.2.1 q.1.2.2 0) := by
    apply Measurable.subtype_mk
    fun_prop
  have hh := (ProbabilityTheory.Kernel.measurable_coe K.firstMarginal hE).comp hq
  convert hh using 1
  funext q
  exact congrArg (fun μ : Measure (Vec d) => μ E)
    (occupation_parabolicMarginalAmbient_eq K q)

end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic SectionTwo Set
open scoped ENNReal
section
variable {d : ℕ}

/-- Elapsed-time pairing is the ordinary open-interval pairing with the marginal kernel. -/
theorem occupation_rhs_interval (K : WholeKernel d) (σ T : ℝ) (hT : 0 < T)
    (ρ : Measure (Vec d)) (φ : TimeVelocity d → ℝ) :
    (∫ v, ∫ τ : ElapsedTime (ENNReal.ofReal T),
      ∫ w, φ (τ.1, w) ∂K.firstMarginal
        (wholeSpaceQuery σ (σ + τ.1) (le_add_of_nonneg_right τ.2.1.le) v 0)
      ∂elapsedVolume (ENNReal.ofReal T) ∂ρ) =
    ∫ v, (∫ t in Ioo 0 T, ∫ w, φ (t, w) ∂Green.occupationKernel K σ t v) ∂ρ := by
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  have hh := Green.integral_elapsed_finite T hT
    (fun t => ∫ w, φ (t, w) ∂Green.occupationKernel K σ t v)
  dsimp only
  rw [← hh]
  apply integral_congr_ae
  refine Eventually.of_forall fun τ => ?_
  dsimp only
  rw [Green.occupationKernel_of_nonneg K σ τ.1 τ.2.1.le v]

/-- Bounded-Borel pullback by the forward parabolic dilation. -/
def occupation_scaledTest (T : ℝ) (φ : BoundedBorel (TimeVelocity d)) :
    BoundedBorel (TimeVelocity d) :=
  ⟨fun q => φ (parabolicAffine 0 0 (sqrt T) q),
    φ.measurable.comp ((contDiff_infty_parabolicAffine 0 0 (sqrt T)).continuous.measurable),
    by
      obtain ⟨C, hC, hb⟩ := φ.exists_bound
      exact ⟨C, hC, fun q => hb _⟩⟩

/-- The real-interval occupation pairing of the constructed scaled kernel. -/
theorem occupation_rhs_scaled (K : WholeKernel d) (σ₀ : ℝ)
    {T : ℝ} (hT : 0 < T) (ρ : Measure (Vec d))
    (φ : TimeVelocity d → ℝ) :
    let r : {r : ℝ // 0 < r} := ⟨sqrt T, sqrt_pos.mpr hT⟩
    let Φ := KineticAffineScaling.ofRadius σ₀ 0 0 (identityDrift d) r
    let Kt := KineticAffineScaling.pushKernel (KineticAffineScaling.mapsDomain_wholeSpace Φ) K
    (∫ v, (∫ t in Ioo (0 : ℝ) 1,
      ∫ w, φ (parabolicAffine 0 0 (sqrt T) (t, w))
        ∂Green.occupationKernel Kt 0 t v) ∂ρ.map (fun v => (sqrt T)⁻¹ • v)) =
      T⁻¹ * ∫ v, (∫ t in Ioo (0 : ℝ) T,
        ∫ w, φ (t, w) ∂Green.occupationKernel K σ₀ t v) ∂ρ := by
  dsimp only
  let r : {r : ℝ // 0 < r} := ⟨sqrt T, sqrt_pos.mpr hT⟩
  let Φ := KineticAffineScaling.ofRadius σ₀ 0 0 (identityDrift d) r
  let Kt := KineticAffineScaling.pushKernel (KineticAffineScaling.mapsDomain_wholeSpace Φ) K
  have hs : sqrt T ≠ 0 := (sqrt_pos.mpr hT).ne'
  have hsq := sq_sqrt hT.le
  have he : MeasurableEmbedding (fun v : Vec d => (sqrt T)⁻¹ • v) :=
    (Homeomorph.smulOfNeZero (sqrt T)⁻¹ (inv_ne_zero hs)).measurableEmbedding
  rw [he.integral_map, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  dsimp only
  rw [← occupation_integral_time_dilation hT]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hkernel := firstMarginal_radius_query σ₀ r K t ht.1.le
    ((sqrt T)⁻¹ • v)
  have hcancel : r.1 • ((sqrt T)⁻¹ • v) = v := by
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hKT : Green.occupationKernel Kt 0 t ((sqrt T)⁻¹ • v) =
      (Green.occupationKernel K σ₀ (T * t) v).map
        (fun w => (sqrt T)⁻¹ • w) := by
    rw [Green.occupationKernel_of_nonneg Kt 0 t ht.1.le]
    change (KineticAffineScaling.pushKernel
      (KineticAffineScaling.mapsDomain_wholeSpace Φ) K).firstMarginal _ = _
    dsimp only at hkernel
    rw [hcancel] at hkernel
    have hh := Green.occupationKernel_of_nonneg K σ₀
      (T * t) (mul_nonneg hT.le ht.1.le) v
    simpa only [r, hsq, zero_add, hh] using hkernel
  rw [hKT, he.integral_map]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  dsimp only
  congr 1
  apply Prod.ext
  · change 0 + (sqrt T) ^ 2 * t = T * t
    rw [hsq, zero_add]
  · change 0 + sqrt T • ((sqrt T)⁻¹ • w) = w
    rw [zero_add, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- A unit-time density for the constructed pushforward yields the original slab density. -/
theorem isOccupationDensity_scaled (K : WholeKernel d) (σ₀ : ℝ)
    {T : ℝ} (hT : 0 < T) (ρ : Measure (Vec d)) (gt : TimeVelocity d → ℝ)
    (hgt : IsOccupationDensity
      (KineticAffineScaling.pushKernel (KineticAffineScaling.mapsDomain_wholeSpace
        (KineticAffineScaling.ofRadius σ₀ 0 0 (identityDrift d)
          ⟨sqrt T, sqrt_pos.mpr hT⟩)) K) 0 1
      (ρ.map (fun v => (sqrt T)⁻¹ • v)) gt) :
    IsOccupationDensity K σ₀ T ρ
      (fun q => T ^ (-(d : ℝ) / 2) *
        gt (parabolicAffine 0 0 (sqrt T)⁻¹ q)) := by
  refine ⟨measurable_const.mul (hgt.1.comp
    ((contDiff_infty_parabolicAffine 0 0 (sqrt T)⁻¹).continuous.measurable)),
    fun q => mul_nonneg (rpow_nonneg hT.le _) (hgt.2.1 _), ?_⟩
  intro φ
  rw [occupation_scaledDensity_pairing hT]
  have hh := hgt.2.2 (occupation_scaledTest T φ)
  change (∫ q in Ioo (0 : ℝ) 1 ×ˢ univ,
    φ (parabolicAffine 0 0 (sqrt T) q) * gt q) = _ at hh
  rw [hh, occupation_rhs_interval _ 0 1 zero_lt_one]
  change T * (∫ v, (∫ t in Ioo (0 : ℝ) 1,
    ∫ w, φ (parabolicAffine 0 0 (sqrt T) (t, w)) ∂_) ∂_) = _
  have hs := occupation_rhs_scaled K σ₀ hT ρ φ
  have hp := occupation_rhs_interval K σ₀ T hT ρ φ
  have hm := congrArg (fun a : ℝ => T * a) hs
  rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul] at hm
  exact hm.trans hp.symm
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Occupation
