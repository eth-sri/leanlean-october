module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Maximum.TruncLe
public import HypoellipticAleksandrov.Occupation.GreenPhase
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Green.GreenArith
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Measure.Prod
public import HypoellipticAleksandrov.Decay.ComparisonClosureForwardCylinderEq
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.Compact
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Occupation.HasLineDerivAtZIndepSpatial
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Evolution.IntegralRegularizedAdjointOfJets

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology MatrixOrder ContDiff Matrix.Norms.Elementwise

namespace KineticAleksandrovChallenge

/-- **Conditional Theorem 2.4 (case W).**  Let `μ` be a finite measure of mass `M = μ univ` and
suppose the infinite-horizon Green measure `Γ_μ^∞` has the outputs `SlabFourierBounds` of
Lemma 5.1 on every slab `(T,2T)`, `T > 0`. Then for every `S > 0` and
`1 < q < 1 + 1/(2d)` the finite-horizon Green measure `Γ_μ^S` has a Lebesgue density `G` on
`(0,S) × ℝ^d × ℝ^d` with `‖G‖_{L^q} ≤ C M S^{(1-2d(q-1))/q}`, `C = greenConstant d q C_γ`.

The only premise besides the two Green measures ((2.6)) is `hbounds`, which
Lemma 5.1 must discharge. -/
theorem green_density_of_slab_marginals {d : ℕ} (C : ℝ → ℝ≥0)
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0)) (σ₀ : ℝ)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => 0) σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    (hbounds : ∀ T , 0 < T → SlabFourierBounds d C 0 (μ univ) T Γ)
    {q S : ℝ} (hq : 1 < q) (hqd : q < 1 + 1 / (2 * d)) (hS : 0 < S)
    (ΓS : Measure (ElapsedTime (ENNReal.ofReal S) × EvolutionAmbientState d))
    (hΓS : IsGreenMeasure K σ₀ (ENNReal.ofReal S) μ ΓS) :
    ∃ G , Measurable G ∧
      ΓS = ((elapsedVolume (ENNReal.ofReal S)).prod
        volume).withDensity G ∧
      eLpNorm G (ENNReal.ofReal q) ((elapsedVolume (ENNReal.ofReal S)).prod
        volume) ≤
        (greenConstant d q C) * μ univ *
          ENNReal.ofReal (S ^ (greenDelta d q / q)) := by
  have hδ := greenDelta_pos hq hqd
  have hd : 0 < (d : ℝ) := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hqd; linarith
    · exact_mod_cast h
  have hqd' : q < 1 + 1 / d := by
    have : 1 / (2 * (d : ℝ)) ≤ 1 / (d : ℝ) :=
      one_div_le_one_div_of_le hd (by linarith)
    linarith
  have hq0 : 0 < q := by linarith
  -- local densities on every slab (conditional Proposition 5.3)
  have hloc : ∀ T , ∃ G , 0 < T →
      (Measurable G ∧
        Γ.restrict (slabSet T) = ((greenLebesgue d).restrict (slabSet T)).withDensity G ∧
        ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue d ≤
          (slabConstant d q C) * μ univ ^ q *
            ENNReal.ofReal (T ^ (1 - 2 * d * (q - 1)))) := by
    intro T
    by_cases hT : 0 < T
    · obtain ⟨G, h1, h2, h3⟩ :=
        slab_density_of_fourier_marginals C 0 K σ₀ μ Γ hΓ hq hqd' hT (hbounds T hT)
      exact ⟨G, fun _ => ⟨h1, h2, by simpa using h3⟩⟩
    · exact ⟨0, fun h => absurd h hT⟩
  choose Gl hGl using hloc
  -- gluing
  obtain ⟨G, hGm, hΓG, hGae⟩ := exists_global_density K σ₀ μ Γ hΓ Gl
    (fun T hT => (hGl T hT).1) (fun T hT => (hGl T hT).2.1)
  -- logarithmic integration
  set M := μ univ with hM
  set Kq := (slabConstant d q C) * M ^ q with hKq
  have hν_slab : ∀ T , 0 < T →
      ((greenLebesgue d).withDensity (fun p => G p ^ q)) (slabSet T) ≤
        Kq * ENNReal.ofReal (T ^ greenDelta d q) := by
    intro T hT
    rw [withDensity_apply _ (measurableSet_slabSet T)]
    calc ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue d
        = ∫⁻ p in slabSet T, Gl T p ^ q ∂greenLebesgue d := by
          refine lintegral_congr_ae ?_
          filter_upwards [hGae T hT] with p hp
          rw [hp]
      _ ≤ _ := (hGl T hT).2.2
  have hlog := log_mul_measure_le ((greenLebesgue d).withDensity (fun p => G p ^ q))
    
    (measurable_subtype_coe.comp measurable_fst) (fun p => p.1.2.1) S
  have hint : ENNReal.ofReal (Real.log 2) *
      ((greenLebesgue d).withDensity (fun p => G p ^ q)) {p | p.1.1 < S} ≤
        Kq * ENNReal.ofReal (S ^ greenDelta d q / greenDelta d q) := by
    refine hlog.trans ?_
    rw [← lintegral_inv_mul_rpow hS hδ Kq]
    refine setLIntegral_mono' measurableSet_Ioc fun T hT => ?_
    exact mul_le_mul_right (hν_slab T hT.1) _
  -- restriction to the horizon `S`
  have hR : MeasurableSet {p : GreenCarrier d | ENNReal.ofReal p.1.1 < ENNReal.ofReal S} :=
    (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp measurable_fst))
      measurableSet_Iio
  have hRset : {p | ENNReal.ofReal p.1.1 < ENNReal.ofReal S} =
      {p : GreenCarrier d | p.1.1 < S} := by
    ext p
    simp only [mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff hS]
  have hres := greenMeasure_horizonRestriction K σ₀ (ENNReal.ofReal S) ⊤ le_top μ ΓS Γ hΓS hΓ
  have hemb := measurableEmbedding_horizonInclusion d (ENNReal.ofReal S)
  have hden : ΓS = ((elapsedVolume (ENNReal.ofReal S)).prod
      volume).withDensity
        (fun x => G (horizonInclusion d (ENNReal.ofReal S) x)) := by
    refine eq_withDensity_of_map_eq_emb hemb ?_
    rw [map_horizonInclusion_lebesgue, ← restrict_withDensity hR, ← hΓG]
    exact hres
  have hlint : ∫⁻ x, (G (horizonInclusion d (ENNReal.ofReal S) x)) ^ q
      ∂((elapsedVolume (ENNReal.ofReal S)).prod volume) =
        ((greenLebesgue d).withDensity (fun p => G p ^ q)) {p | p.1.1 < S} := by
    rw [← hRset, withDensity_apply _ hR, ← map_horizonInclusion_lebesgue d (ENNReal.ofReal S),
      hemb.lintegral_map]
  refine ⟨fun x => G (horizonInclusion d (ENNReal.ofReal S) x), hGm.comp hemb.measurable,
    hden, ?_⟩
  have hp0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hmeasGS : Measurable (fun x => G (horizonInclusion d (ENNReal.ofReal S) x)) :=
    hGm.comp hemb.measurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top
    hmeasGS.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  simp only [enorm_eq_self]
  rw [hlint]
  have hl0 := Real.log_pos one_lt_two
  have hL0 := (ENNReal.ofReal_pos.2 hl0).ne'
  have hν := (ENNReal.mul_le_iff_le_inv hL0 ENNReal.ofReal_ne_top).1 hint
  have h1q : 0 ≤ 1 / q := by positivity
  have hcg : (greenConstant d q C) =
      ((slabConstant d q C) * (ENNReal.ofReal (Real.log 2))⁻¹ *
        ENNReal.ofReal (1 / greenDelta d q)) ^ (1 / q) := by
    refine ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg h1q ?_)
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.inv_ne_top.2 hL0)) ENNReal.ofReal_ne_top
  rw [hcg, ← green_arith (slabConstant d q C) M hS hδ hq]
  refine (ENNReal.rpow_le_rpow hν h1q).trans (le_of_eq ?_)
  congr 1
  rw [hKq]
  ring

/-- The kinetic points whose absolute time lies strictly between `σ₀` and `σ₀ + S`. -/
def elapsedSlab (d : ℕ) (σ₀ : ℝ) (S : ℝ≥0∞) : Set (KineticPoint d) :=
  {P | σ₀ < P.time ∧ ENNReal.ofReal (P.time - σ₀) < S}

/-- The coordinate change `(t,(w,z)) ↦ (σ₀ + t, X = z, v = w)` as a measurable equivalence. -/
def absoluteTimeEquiv (d : ℕ) (σ₀ : ℝ) : ℝ × EvolutionAmbientState d ≃ᵐ KineticPoint d :=
  ((MeasurableEquiv.addLeft σ₀).prodCongr MeasurableEquiv.prodComm).trans
    (KineticPoint.homeomorphProd d).symm.toMeasurableEquiv

theorem absoluteTimeEquiv_apply (d : ℕ) (σ₀ : ℝ) (q : ℝ × EvolutionAmbientState d) :
    absoluteTimeEquiv d σ₀ q = ⟨σ₀ + q.1, q.2.2, q.2.1⟩ := rfl

theorem greenKineticPoint_eq (d : ℕ) (σ₀ : ℝ) (S : ℝ≥0∞) :
    greenKineticPoint d σ₀ (S := S) =
      absoluteTimeEquiv d σ₀ ∘ Prod.map Subtype.val id := rfl

/-- Absolute-time writing is a measurable embedding. -/
theorem measurableEmbedding_greenKineticPoint (d : ℕ) (σ₀ : ℝ) (S : ℝ≥0∞) :
    MeasurableEmbedding (greenKineticPoint d σ₀ (S := S)) := by
  rw [greenKineticPoint_eq]
  exact (absoluteTimeEquiv d σ₀).measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime S)).prodMap
      MeasurableEmbedding.id)

/-- Elapsed-time Lebesgue measure times Lebesgue measure is pushed to the slab Lebesgue measure. -/
theorem map_greenKineticPoint (d : ℕ) (σ₀ : ℝ) (S : ℝ≥0∞) :
    ((elapsedVolume S).prod volume).map
        (greenKineticPoint d σ₀) = volume.restrict (elapsedSlab d σ₀ S) := by
  have h1 : ((elapsedVolume S).prod (volume : Measure (EvolutionAmbientState d))).map
      (Prod.map Subtype.val
        id) =
      volume.restrict
        ({τ | 0 < τ ∧ ENNReal.ofReal τ < S} ×ˢ univ) := by
    have h := Measure.map_prod_map (elapsedVolume S)
      (volume : Measure (EvolutionAmbientState d)) measurable_subtype_coe
      measurable_id
    rw [Measure.map_id] at h
    rw [← h]
    have h2 : (elapsedVolume S).map (Subtype.val : ElapsedTime S → ℝ) =
        volume.restrict {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < S} :=
      map_comap_subtype_coe (measurableSet_elapsedTime S) volume
    rw [h2]
    have h3 := Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (EvolutionAmbientState d)))
      {τ | 0 < τ ∧ ENNReal.ofReal τ < S} univ
    aesop
  -- The absolute-time coordinate change preserves Lebesgue measure.
  have measurePreserving_absoluteTimeEquiv : MeasurePreserving (absoluteTimeEquiv d σ₀) volume volume := by
    let e := (KineticPoint.homeomorphProd d).toMeasurableEquiv
    exact ((KineticPoint.measurePreserving_equivProd d).symm e).comp ((measurePreserving_add_left volume σ₀).prod Measure.measurePreserving_swap)
  rw [greenKineticPoint_eq, ← Measure.map_map (absoluteTimeEquiv d σ₀).measurable (measurable_subtype_coe.prodMap measurable_id), h1,
    ((measurePreserving_absoluteTimeEquiv).restrict_image_emb
      (absoluteTimeEquiv d σ₀).measurableEmbedding _).map_eq]
  congr 1
  ext P
  constructor
  · rintro ⟨⟨t, w, z⟩, ⟨ht, -⟩, rfl⟩
    refine ⟨by simpa [absoluteTimeEquiv_apply] using ht.1, ?_⟩
    simpa [absoluteTimeEquiv_apply] using ht.2
  · rintro ⟨h0, hS⟩
    refine ⟨(P.time - σ₀, P.velocity, P.position), ⟨⟨sub_pos.2 h0, hS⟩, mem_univ _⟩, ?_⟩
    ext <;> simp [absoluteTimeEquiv_apply]

/-- Transport of a Green density and its `L^q` norm to Lebesgue measure on kinetic space.

If `Γ = (elapsedVolume S ⊗ Leb).withDensity G`, then on every measurable `Q` the absolute-time
pushforward of `Γ`, restricted to `Q`, has the density `extend ι G 0` (zero off the slab) with
respect to Lebesgue measure restricted to `Q`, and its `L^q(Q)` norm is at most that of `G`. -/
theorem greenKineticPoint_density {d : ℕ} (σ₀ : ℝ) (S : ℝ≥0∞)
    (Γ : Measure (ElapsedTime S × EvolutionAmbientState d))
    (G : ElapsedTime S × EvolutionAmbientState d → ℝ≥0∞) (hG : Measurable G)
    (hΓ : Γ = ((elapsedVolume S).prod volume).withDensity G)
    {Q : Set (KineticPoint d)} (hQ : MeasurableSet Q) :
    Measurable (Function.extend (greenKineticPoint d σ₀ ) G 0) ∧
      (Γ.map (greenKineticPoint d σ₀)).restrict Q =
        (volume.restrict Q).withDensity
          (Function.extend (greenKineticPoint d σ₀ ) G 0) ∧
      ∀ q , eLpNorm (Function.extend (greenKineticPoint d σ₀ ) G 0) q
          (volume.restrict Q) ≤
        eLpNorm G q ((elapsedVolume S).prod volume) := by
  set ν := (elapsedVolume S).prod (volume : Measure (EvolutionAmbientState d)) with hν
  set ι := greenKineticPoint d σ₀ with hι
  have hemb := measurableEmbedding_greenKineticPoint d σ₀ S
  set Gx := Function.extend ι G 0 with hGx
  have hGxm : Measurable Gx := hemb.measurable_extend hG measurable_const
  have hGxι : Gx ∘ ι = G := by
    funext x
    exact hemb.injective.extend_apply G 0 x
  -- The absolute-time slab is a measurable subset of kinetic space.
  have measurableSet_elapsedSlab : MeasurableSet (elapsedSlab d σ₀ S) := by
    have ht : Measurable (@KineticPoint.time d) := continuous_time.measurable
    exact (measurableSet_lt measurable_const ht).inter
      ((ENNReal.measurable_ofReal.comp (ht.sub_const σ₀)) measurableSet_Iio)
  have hslab := measurableSet_elapsedSlab
  have hGxs : Gx = (elapsedSlab d σ₀ S).indicator Gx := by
    funext P
    by_cases hP : P ∈ elapsedSlab d σ₀ S
    · rw [indicator_of_mem hP]
    · rw [indicator_of_notMem hP]
      refine (Function.extend_apply' G (0 : KineticPoint d → ℝ≥0∞) P ?_).trans rfl
      rintro ⟨x, rfl⟩
      exact hP ⟨by simpa [hι, greenKineticPoint] using x.1.2.1,
        by simpa [hι, greenKineticPoint] using x.1.2.2⟩
  have hmap : Γ.map ι = (ν.map ι).withDensity Gx := by
    ext B hB
    rw [Measure.map_apply hemb.measurable hB, hΓ, withDensity_apply _ (hemb.measurable hB),
      withDensity_apply _ hB]
    calc ∫⁻ x in ι ⁻¹' B, G x ∂ν
        = ∫⁻ x, (ι ⁻¹' B).indicator G x ∂ν := (lintegral_indicator (hemb.measurable hB) _).symm
      _ = ∫⁻ x, B.indicator Gx (ι x) ∂ν := by
          refine lintegral_congr fun x => ?_
          by_cases hx : ι x ∈ B
          · simp only [indicator_of_mem (show x ∈ ι ⁻¹' B from hx),
              indicator_of_mem hx, ← hGxι]
            rfl
          · simp [indicator_of_notMem (show x ∉ ι ⁻¹' B from hx),
              indicator_of_notMem hx]
      _ = _ := (hemb.lintegral_map _).symm
      _ = _ := lintegral_indicator hB _
  have hvol : Γ.map ι = volume.withDensity Gx := by
    rw [hmap, map_greenKineticPoint, ← withDensity_indicator hslab, ← hGxs]
  refine ⟨hGxm, ?_, fun q => ?_⟩
  · rw [hvol, restrict_withDensity hQ]
  · have hnorm : eLpNorm Gx q (volume.restrict Q) =
        eLpNorm Gx q ((volume.restrict Q).restrict (elapsedSlab d σ₀ S)) := by
      conv_lhs => rw [hGxs]
      exact eLpNorm_indicator_eq_eLpNorm_restrict hslab
    calc eLpNorm Gx q (volume.restrict Q)
        = eLpNorm Gx q ((volume.restrict Q).restrict (elapsedSlab d σ₀ S)) := hnorm
      _ ≤ eLpNorm Gx q (volume.restrict (elapsedSlab d σ₀ S)) :=
          eLpNorm_mono_measure _ (by
            rw [Measure.restrict_restrict hslab, inter_comm, ← Measure.restrict_restrict hQ]
            exact Measure.restrict_le_self)
      _ = eLpNorm Gx q (ν.map ι) := by rw [hι, map_greenKineticPoint]
      _ = _ :=
          eLpNorm_map_measure hGxm.aestronglyMeasurable hemb.measurable.aemeasurable
      _ = eLpNorm G q ν := by rw [hGxι]

/-- **Conditional Theorem 1.1.**  See the module docstring.  The premise `hbounds`
is the conclusion of Lemma 5.1 for all case-W coefficients and realizing `(S,K)`, with
structural constants `C_γ, c` fixed first; `C = greenConstant d (p/(p-1)) C_γ` depends only on
`d, λ, Λ, p`. -/
theorem green_density_bound_of_slabFourierBounds {d : ℕ} (hd : 1 ≤ d) (lam Lam p : ℝ)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 2 * d + 1 < p)
    (hbounds : ∃ C : ℝ → ℝ≥0, ∀ B,
      IsSectionTwoCoefficient lam Lam B →
      ∀ S
        K,
      RealizesTerminalEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ
        (zIndependentCoefficient B) (identityDrift d) S K →
      ∀ σ₀ μ
        [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)), IsGreenMeasure K σ₀ ⊤ μ Γ →
      ∀ T , 0 < T → SlabFourierBounds d C 0 (μ univ) T Γ) :
    ∃ C , 0 ≤ C ∧
      ∀ P₀ R hR A,
        IsSmoothCoefficient A → IsSymmetricCoefficient A →
        HasLowerEllipticity lam A → HasUpperEllipticity Lam A →
      ∀ S
        K,
      RealizesTerminalEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ
        (zIndependentCoefficient (kineticReflectedCoefficient A)) (identityDrift d) S K →
      ∀ P ∈ forwardCylinder (kineticReflection P₀) R hR,
      ∀ ΓP ,
        IsGreenMeasure K P.time (ENNReal.ofReal (remainingTime (kineticReflection P₀) P R))
          (Measure.dirac (kineticStartState d P)) ΓP →
      ∃ G , Measurable G ∧
        (ΓP.map (greenKineticPoint d P.time)).restrict
            (forwardCylinder (kineticReflection P₀) R hR) =
          (volume.restrict (forwardCylinder (kineticReflection P₀) R hR)).withDensity G ∧
        eLpNorm G (ENNReal.ofReal (p / (p - 1)))
            (volume.restrict (forwardCylinder (kineticReflection P₀) R hR)) ≤
          ENNReal.ofReal (C * remainingTime (kineticReflection P₀) P R ^
            ((1 - 2 * d * (p / (p - 1) - 1)) / (p / (p - 1)))) ∧
        C * remainingTime (kineticReflection P₀) P R ^
            ((1 - 2 * d * (p / (p - 1) - 1)) / (p / (p - 1))) ≤
          C * R ^ (2 - (4 * d + 2) / p) := by
  obtain ⟨Cγ, hb⟩ := hbounds
  have hq : 1 < p / (p - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hqd : p / (p - 1) < 1 + 1 / (2 * d) := by
    have h : p / (p - 1) = 1 + 1 / (p - 1) := by grind
    rw [h]
    have : 1 / (p - 1) < 1 / (2 * (d : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  refine ⟨(greenConstant d (p / (p - 1)) Cγ), NNReal.coe_nonneg _, ?_⟩
  intro P₀ R hR A hsm hsymm hlo hhi S K hreal P hP ΓP hΓP
  have hP' := (mem_forwardCylinder_iff _ _ _ hR).1 hP
  have hSP : 0 < remainingTime (kineticReflection P₀) P R := by
    unfold remainingTime
    linarith
  have hSR : remainingTime (kineticReflection P₀) P R < R ^ 2 := by
    unfold remainingTime
    linarith
  let μ :=
    Measure.dirac (kineticStartState d P)
  have hΓ := greenMeasure_spec K P.time ⊤ (by simp) μ
  -- The reflected coefficient and the identity drift satisfy the setting (W) premises,
  -- with `m = L_b = 1` and `D = ℝ^d`.
  have caseW_sourceSetting : SourceSetting lam Lam 1 1 (wholeSpace d) (kineticReflectedCoefficient A)
        (identityDrift d) := by
    refine ⟨⟨hlam, hLam, isSmoothFullKineticCoefficient_zIndependent
        (isSmoothCoefficient_kineticReflectedCoefficient A hsm),
      isSymmetricCoefficient_kineticReflectedCoefficient A hsymm,
      fun s v => hlo (-s) v, fun s v => hhi (-s) v⟩,
      identityDrift_smooth d, one_pos, le_rfl, identityDrift_bounds d,
      Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨G₀, hG₀m, hΓP', hnorm⟩ := green_density_of_slab_marginals Cγ K P.time μ _ hΓ (hb _ (caseW_sourceSetting).1 S K hreal P.time μ _ hΓ)
    hq hqd hSP ΓP hΓP
  -- Forward cylinders are open, hence measurable.
  have measurableSet_forwardCylinder' : MeasurableSet (forwardCylinder (kineticReflection P₀) R hR) := by
    have ht : Continuous (@KineticPoint.time d) := continuous_time
    exact ((isOpen_lt continuous_const ht).inter ((isOpen_lt ht continuous_const).inter
      (((isOpen_euclideanBall (kineticReflection P₀).velocity R).preimage continuous_velocity).inter
        ((isOpen_euclideanBall 0 (R ^ 3)).preimage ((continuous_position.sub continuous_const).sub
        ((ht.sub continuous_const).smul continuous_const)))))).measurableSet
  obtain ⟨hGm, hGden, hGnorm⟩ := greenKineticPoint_density P.time _ ΓP G₀ hG₀m hΓP'
    (measurableSet_forwardCylinder')
  refine ⟨_, hGm, hGden, ?_, ?_⟩
  · refine (hGnorm _).trans (hnorm.trans (le_of_eq ?_))
    rw [measure_univ, mul_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    rfl
  · -- Exponent algebra: with `q = p/(p-1)` and `p > 2d+1`, `S^{δ_q/q} ≤ (R²)^{δ_q/q} = R^{2-(4d+2)/p}`
    -- for `0 ≤ S ≤ R²`.
    exact mul_le_mul_of_nonneg_left
      (by
          have hp0 : 0 < p := by linarith
          have he : (1 - 2 * d * (p / (p - 1) - 1)) / (p / (p - 1)) = (p - 1 - 2 * d) / p := by
            grind
          have h2 : 2 - (4 * d + 2) / p = 2 * ((p - 1 - 2 * d) / p) := by
            grind
          rw [he, h2, Real.rpow_mul hR.le]
          calc (remainingTime (kineticReflection P₀) P R) ^ ((p - 1 - 2 * d) / p) ≤ (R ^ 2) ^ ((p - 1 - 2 * d) / p) :=
                Real.rpow_le_rpow hSP.le hSR.le (div_nonneg (by linarith) hp0.le)
            _ = (R ^ (2 : ℝ)) ^ ((p - 1 - 2 * d) / p) := by
                simp) (NNReal.coe_nonneg _)

/-- Integrate a source at the terminal time of a valid evolution query. -/
def duhamelSourceIntegral {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (q : EvolutionQuery Ω γ) : ℝ :=
  ∫ w, g ⟨q.1.2.1, w.1, w.2⟩ ∂K.master q

/-- The source-time integrand is zero outside the valid starting fiber. -/
def duhamelIntegrand {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (p : KineticPoint d) (r : ℝ) : ℝ := by
  classical
  exact if h : p.time ≤ r ∧ p.position ∈ movingDomain Ω γ p.time then
    duhamelSourceIntegral K g
      ⟨(p.time, (r, (p.position, p.velocity))), h.1, h.2, mem_univ _⟩
  else 0

/-- The Duhamel potential is the absolute-time source integral, extended by zero off the fiber. -/
def duhamelPotential {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (τplus : ℝ) (g : KineticPoint d → ℝ)
    (p : KineticPoint d) : ℝ :=
  ∫ r in Set.Ioc p.time τplus, duhamelIntegrand K g p r

/-- Nonnegative sources have nonnegative kernel integrals. -/
theorem duhamelSourceIntegral_nonneg {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (hgn : ∀ p, 0 ≤ g p) (q : EvolutionQuery Ω γ) :
    0 ≤ duhamelSourceIntegral K g q :=
  integral_nonneg (fun w => hgn ⟨q.1.2.1, w.1, w.2⟩)

/-- The valid-branch source-time integrand is nonnegative. -/
theorem duhamelIntegrand_nonneg {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (hgn : ∀ p, 0 ≤ g p) (p : KineticPoint d) (r : ℝ) :
    0 ≤ duhamelIntegrand K g p r := by
  unfold duhamelIntegrand
  split
  · exact duhamelSourceIntegral_nonneg K g hgn _
  · exact le_rfl

/-- Contraction bounds each nonnegative source-time kernel integral. -/
theorem duhamelSourceIntegral_le {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (hgn : ∀ p, 0 ≤ g p) (C : ℝ) (hC : 0 ≤ C) (hgb : ∀ p, g p ≤ C)
    (q : EvolutionQuery Ω γ) : duhamelSourceIntegral K g q ≤ C := by
  have hn : ‖duhamelSourceIntegral K g q‖ ≤ C * (K.master q).real univ := by
    apply norm_integral_le_of_norm_le_const
    exact Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgn _)]
      exact hgb _
  have hm : (K.master q).real univ ≤ 1 := by
    simpa [Measure.real, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (K.mass_le_one q)
  rw [Real.norm_eq_abs] at hn
  exact (le_abs_self _).trans (hn.trans (by nlinarith))

/-- Contraction also bounds the integrand on its zero branch. -/
theorem duhamelIntegrand_le {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (hgn : ∀ p, 0 ≤ g p) (C : ℝ) (hC : 0 ≤ C) (hgb : ∀ p, g p ≤ C)
    (p : KineticPoint d) (r : ℝ) : duhamelIntegrand K g p r ≤ C := by
  unfold duhamelIntegrand
  split
  · exact duhamelSourceIntegral_le K g hgn C hC hgb _
  · exact hC

/-- Joint Borel dependence of the source-time integrand uses no default kernel query. -/
theorem measurable_duhamelIntegrand {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (hγ : Continuous γ) (g : KineticPoint d → ℝ) (hg : Measurable g) :
    Measurable (fun q : KineticPoint d × ℝ => duhamelIntegrand K g q.1 q.2) := by
  classical
  let D : Set (KineticPoint d × ℝ) :=
    {q | q.1.time ≤ q.2 ∧ q.1.position ∈ movingDomain Ω γ q.1.time}
  have hD : MeasurableSet D := by
    convert (measurableSet_le (continuous_time.measurable.comp measurable_fst) measurable_snd).inter (hΩ.preimage
      ((continuous_position.measurable.comp measurable_fst).sub
        (hγ.measurable.comp (continuous_time.measurable.comp measurable_fst)))) using 1
    ext q
    simp
    change (_ ∧ _ ∈ translateSet (γ q.1.time) Ω) ↔ _
    rw [mem_translateSet_iff_sub_mem]
  let Q : D → EvolutionQuery Ω γ := fun q =>
    ⟨(q.1.1.time, (q.1.2, (q.1.1.position, q.1.1.velocity))),
      q.2.1, q.2.2, mem_univ _⟩
  have hQ : Measurable Q := by
    apply Measurable.subtype_mk
    exact (continuous_time.measurable.comp measurable_subtype_coe.fst).prodMk
      (measurable_subtype_coe.snd.prodMk
        ((continuous_position.measurable.comp measurable_subtype_coe.fst).prodMk
          (continuous_velocity.measurable.comp measurable_subtype_coe.fst)))
  -- Query-dependent integration of a measurable source is Borel.
  have measurable_duhamelSourceIntegral : Measurable (duhamelSourceIntegral K g) := by
    have hm : Measurable (fun q : EvolutionQuery Ω γ × EvolutionAmbientState d =>
        g ⟨q.1.1.2.1, q.2.1, q.2.2⟩) := by
      convert hg.comp ((KineticPoint.measurable_equivProd_symm d).comp
        ((measurable_subtype_coe.snd.fst.comp measurable_fst).prodMk (measurable_snd.fst.prodMk measurable_snd.snd))) using 1
      rfl
    exact (hm.stronglyMeasurable.integral_kernel_prod_right' ).measurable
  exact ((measurable_duhamelSourceIntegral).comp hQ).dite measurable_const hD

/-- Source-time integration vanishes outside the source's time support window. -/
theorem duhamelIntegrand_eq_zero_of_time_not_mem {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (a b : ℝ) (hgt : ∀ p, p.time ∉ Icc a b → g p = 0)
    (p : KineticPoint d) (r : ℝ) (hr : r ∉ Icc a b) :
    duhamelIntegrand K g p r = 0 := by
  unfold duhamelIntegrand
  split
  · unfold duhamelSourceIntegral
    have hf : (fun w : EvolutionAmbientState d => g ⟨r, w.1, w.2⟩) = 0 := by
      funext w
      exact hgt ⟨r, w.1, w.2⟩ hr
    rw [hf]
    exact integral_zero' _ _
  · rfl

/-- Compact spacetime support is contained in a finite absolute-time window. -/
theorem exists_time_window_of_hasCompactSupport {d : ℕ}
    (g : KineticPoint d → ℝ) (hg : HasCompactSupport g) :
    ∃ a b , a ≤ b ∧ ∀ p, p.time ∉ Icc a b → g p = 0 := by
  have ht := hg.image continuous_time
  obtain ⟨a, ha⟩ := ht.bddBelow
  obtain ⟨b, hb⟩ := ht.bddAbove
  refine ⟨min a b, max a b, min_le_max, ?_⟩
  intro p hp
  apply image_eq_zero_of_notMem_tsupport
  intro hpg
  apply hp
  have hpt : p.time ∈ KineticPoint.time '' tsupport g := ⟨p, hpg, rfl⟩
  exact ⟨(min_le_left a b).trans (ha hpt), (hb hpt).trans (le_max_right a b)⟩

/-- A bounded Borel spacetime source restricted to one absolute-time state slice. -/
def duhamelSlice {d : ℕ} (g : BoundedBorel (KineticPoint d)) (r : ℝ) :
    BoundedBorel (EvolutionAmbientState d) := by
  refine ⟨fun w => g ⟨r, w.1, w.2⟩, ?_, ?_⟩
  · convert g.measurable.comp ((KineticPoint.measurable_equivProd_symm d).comp
      (measurable_const.prodMk measurable_id)) using 1
    rfl
  · obtain ⟨C, hC, hg⟩ := g.exists_bound
    exact ⟨C, hC, fun w => hg ⟨r, w.1, w.2⟩⟩

/-- A continuous compactly supported kinetic source as bounded Borel data. -/
def duhamelSourceBorel {d : ℕ} (g : KineticPoint d → ℝ) (hg : Continuous g)
    (hc : HasCompactSupport g) : BoundedBorel (KineticPoint d) :=
  ⟨g, hg.measurable, by
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
    refine ⟨max C 0, le_max_right _ _, fun p => ?_⟩
    simp_all⟩

/-- The supplied terminal evolution identifies every source slice with a classical solution. -/
theorem exists_duhamelSlice_solution {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (hΩ : MeasurableSet Ω)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (g : KineticPoint d → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (T : ℝ)
    (hU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T) (r : ℝ) :
    ∃ V ,
      IsClassicalTerminalSolution Ω γ B b r
        (duhamelSlice (duhamelSourceBorel g hg hc) r) V ∧
      ∀ s hsr p,
        V ⟨s, p.1.1, p.1.2⟩ =
          duhamelSourceIntegral K g (evolutionQueryOfState Ω γ s r hsr p) := by
  -- A smooth source supported in the past cylinder gives smooth compact terminal slices.
  have isSmoothCompactTerminalDatum_duhamelSlice : IsSmoothCompactTerminalDatum Ω γ r (duhamelSlice (duhamelSourceBorel g hg hc) r) := by
    let f : EvolutionAmbientState d → ℝ := fun w => g ⟨r, w.1, w.2⟩
    let P : KineticPoint d → EvolutionAmbientState d := fun p => (p.position, p.velocity)
    have hP : Continuous P := continuous_position.prodMk continuous_velocity
    have hsub : tsupport f ⊆ P '' (tsupport g ∩ KineticPoint.time ⁻¹' {r}) := by
      apply closure_minimal
      · intro w hw
        exact ⟨⟨r, w.1, w.2⟩, ⟨subset_closure hw, rfl⟩, rfl⟩
      · exact ((hc.inter_right (isClosed_eq continuous_time continuous_const)).image hP).isClosed
    refine ⟨hs.comp (contDiff_const.prodMk contDiff_id), ?_, ?_⟩
    · exact ((hc.inter_right (isClosed_eq continuous_time continuous_const)).image hP
        ).of_isClosed_subset (isClosed_tsupport f) hsub
    · intro w hw
      obtain ⟨p, ⟨hp, hpr⟩, rfl⟩ := hsub hw
      refine ⟨?_, mem_univ _⟩
      have hm := (hU hp).2
      grind
  obtain ⟨V, hV, hVS, -⟩ := hreal.1 r _
    (isSmoothCompactTerminalDatum_duhamelSlice)
  refine ⟨V, hV, fun s hsr p => ?_⟩
  rw [hVS s hsr p]
  -- Each source-time kernel integral equals the supplied terminal evolution action.
  have duhamelSourceIntegral_eq_evolution : duhamelSourceIntegral K (duhamelSourceBorel g hg hc) (evolutionQueryOfState Ω γ s r hsr p) =
        S s r hsr (terminalStateDatum (duhamelSlice (duhamelSourceBorel g hg hc) r)) p := by
    rw [hreal.2.1 s r hsr p (terminalStateDatum (duhamelSlice (duhamelSourceBorel g hg hc) r))]
    unfold duhamelSourceIntegral
    rw [← K.map_fiberKernel_eq_master hΩ s r hsr p]
    exact integral_map measurable_subtype_coe.aemeasurable
      (duhamelSlice (duhamelSourceBorel g hg hc) r).measurable.aestronglyMeasurable
  exact (duhamelSourceIntegral_eq_evolution).symm

/-- On the closed source cylinder the zero-extended integrand is the classical slice solution. -/
theorem duhamelIntegrand_eq_slice_solution {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (hΩa : IsAdmissibleEvolutionDomain Ω)
    (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ) (r : ℝ)
    (V : KineticPoint d → ℝ)
    (hlat : ∀ p ∈ evolutionLateralFrontier Ω γ r, V p = 0)
    (hV : ∀ s hsr p,
      V ⟨s, p.1.1, p.1.2⟩ =
        duhamelSourceIntegral K g (evolutionQueryOfState Ω γ s r hsr p))
    (p : KineticPoint d) (hp : p ∈ evolutionPastClosedCylinder Ω γ r) :
    duhamelIntegrand K g p r = V p := by
  classical
  by_cases hm : p.position ∈ movingDomain Ω γ p.time
  · rw [duhamelIntegrand, dite_eq_left ⟨hp.1, hm⟩]
    exact (hV p.time hp.1 ⟨(p.position, p.velocity), hm, mem_univ _⟩).symm
  · rw [duhamelIntegrand, dite_eq_right (fun h => hm h.2)]
    have hf : p.position ∈ frontier (movingDomain Ω γ p.time) := by
      rw [(isOpen_movingDomain_of_isAdmissibleEvolutionDomain γ hΩa p.time).frontier_eq]
      exact ⟨hp.2, hm⟩
    exact (hlat p ⟨hp.1, hf⟩).symm

/-- The kinetic Duhamel potential is continuous on the entire closed past cylinder. -/
theorem continuousOn_duhamelPotential {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (hΩa : IsAdmissibleEvolutionDomain Ω)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (g : KineticPoint d → ℝ) (hgn : ∀ p, 0 ≤ g p) (hg : Continuous g)
    (hgc : HasCompactSupport g)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (T : ℝ)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T) :
    ContinuousOn (duhamelPotential K T g) (evolutionPastClosedCylinder Ω γ T) :=
  fun p hp => by
      obtain ⟨a, btime, -, hab⟩ := exists_time_window_of_hasCompactSupport g hgc
      obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
      have hgb := fun p => (le_abs_self _).trans (by simpa using hC p)
      have hC0 := (hgn ⟨0, 0, 0⟩).trans (hgb _)
      let F := fun p r =>
        (Ioc p.time T).indicator (duhamelIntegrand K g p) r
      have hW : duhamelPotential K T g = fun p => ∫ r, F p r :=
        funext fun p => (integral_indicator measurableSet_Ioc).symm
      have hF0 : ∀ p r, r ∉ Icc a btime → F p r = 0 := by
        intro p r hr
        by_cases h : r ∈ Ioc p.time T
        · exact (indicator_of_mem h _).trans
            (duhamelIntegrand_eq_zero_of_time_not_mem K g a btime hab p r hr)
        · exact indicator_of_notMem h _
      have hbd : ∀ p r, ‖F p r‖ ≤ (Icc a btime).indicator (fun _ => C) r := by
        intro p r
        by_cases hr : r ∈ Icc a btime
        · rw [indicator_of_mem hr, Real.norm_eq_abs]
          by_cases h : r ∈ Ioc p.time T
          · change |(Ioc p.time T).indicator (duhamelIntegrand K g p) r| ≤ C
            rw [indicator_of_mem h,
              abs_of_nonneg (duhamelIntegrand_nonneg K g hgn p r)]
            exact duhamelIntegrand_le K g hgn C hC0 hgb p r
          · change |(Ioc p.time T).indicator (duhamelIntegrand K g p) r| ≤ C
            rw [indicator_of_notMem h, abs_zero]
            exact hC0
        simp_all
      have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({p.time} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
      have hcont : ∀ᵐ r ∂volume,
          ContinuousWithinAt (fun p => F p r) (evolutionPastClosedCylinder Ω γ T) p := by
        filter_upwards [hne] with r hr
        rcases lt_trichotomy r p.time with h | h | h
        · have hev : (fun p => F p r) =ᶠ[𝓝[evolutionPastClosedCylinder Ω γ T] p] fun _ => 0 := by
            filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_time).mem_nhds h)] with p hp
            exact indicator_of_notMem (fun hh => absurd hh.1 (not_lt.2 hp.le)) _
          exact continuousWithinAt_const.congr_of_eventuallyEq hev (indicator_of_notMem (fun hh => absurd hh.1 (not_lt.2 h.le)) _)
        · grind
        · by_cases hrT : r ≤ T
          · have hnh : evolutionPastClosedCylinder Ω γ r ∈ 𝓝[evolutionPastClosedCylinder Ω γ T] p :=
              mem_nhdsWithin.2 ⟨{p | p.time < r}, isOpen_lt continuous_time continuous_const, h,
                fun p hp => ⟨hp.1.le, hp.2.2⟩⟩
            -- Source slices are continuous on their closed past cylinders.
            have continuousOn_duhamelIntegrand : ContinuousOn (fun p => duhamelIntegrand K g p r)
                  (evolutionPastClosedCylinder Ω γ r) := by
              obtain ⟨V, hV, hVe⟩ := exists_duhamelSlice_solution hΩ B b S K hreal g hg hgc hgs T hgU r
              exact hV.2.1.congr (fun p hp =>
                duhamelIntegrand_eq_slice_solution hΩa K g r V hV.2.2.2.2.2 hVe p hp)
            have hc2 := ((continuousOn_duhamelIntegrand) p ⟨h.le, hp.2⟩).mono_of_mem_nhdsWithin hnh
            have hev : (fun p => F p r) =ᶠ[𝓝[evolutionPastClosedCylinder Ω γ T] p]
                fun p => duhamelIntegrand K g p r := by
              filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_time continuous_const).mem_nhds h)] with p hp
              exact indicator_of_mem (show r ∈ Ioc p.time T from ⟨hp, hrT⟩) _
            exact hc2.congr_of_eventuallyEq hev
              (indicator_of_mem (show r ∈ Ioc p.time T from ⟨h, hrT⟩) _)
          · have hz : ∀ p, F p r = 0 := fun p =>
              indicator_of_notMem (fun hh => hrT hh.2) _
            simp [hz]
            exact continuousWithinAt_const
      rw [hW]
      exact continuousWithinAt_of_dominated
        (Eventually.of_forall fun p => ((fun p =>
        ((measurable_duhamelIntegrand K hΩ hγ g hg.measurable).comp (measurable_const.prodMk measurable_id)).indicator measurableSet_Ioc) p).aestronglyMeasurable)
        (Eventually.of_forall fun p => Eventually.of_forall (hbd p)) ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))) hcont

/-- The kinetic past cylinder is open for an open base domain and continuous motion. -/
theorem isOpen_duhamelCylinder {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (hΩ : IsOpen Ω) (hγ : Continuous γ) (T : ℝ) :
    IsOpen (evolutionPastOpenCylinder Ω γ T) := by
  convert (isOpen_lt continuous_time (continuous_const )).inter (hΩ.preimage (continuous_position.sub (hγ.comp continuous_time))) using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff]
  change (_ ∧ _ ∈ translateSet (γ p.time) Ω) ↔ _
  rw [mem_translateSet_iff_sub_mem]
  rfl

end KineticAleksandrovChallenge
