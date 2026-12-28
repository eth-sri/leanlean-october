module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Autonomous.BoundedSourceHomogeneousL2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Evolution.IntegralRegularizedAdjointOfJets
public import HypoellipticAleksandrov.Occupation.PotentialEqIntegralIoi
public import HypoellipticAleksandrov.Evolution.IntegralTransportedAdjointContDiffOn
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ProbabilityTheory

namespace KineticAleksandrovChallenge

/-- Evaluation agrees pointwise with any actual continuous representative of the class. -/
theorem compactRepresentativeMap_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsOpenPosMeasure] (U K : Set E) (hU : IsOpen U) (hKU : K ⊆ U) (H : Submodule ℝ (Lp ℝ 2 (μ.restrict U))) (hrep : ∀ u : H, ∃ f : E → ℝ, ContinuousOn f U ∧ (u.1 : E → ℝ) =ᵐ[μ.restrict U] f) (u : H) (g : E → ℝ)
    (hg : ContinuousOn g U) (he : u.1 =ᵐ[μ.restrict U] g) (z : K) :
    compactRepresentativeMap μ U K hU hKU H hrep u z = g z := (Measure.eqOn_open_of_ae_eq ((continuousWeakRepresentative_ae μ U H hrep u).symm.trans he) hU
    (continuousWeakRepresentative_continuous μ U H hrep u) hg) (hKU z.2)

/-- Compact evaluation of the continuous representatives is a continuous linear map. -/
theorem continuous_compactRepresentativeMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsOpenPosMeasure] (U K : Set E) (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K) (hKi : K ⊆ closure (interior K)) (H : Submodule ℝ (Lp ℝ 2 (μ.restrict U))) (hH : IsClosed (H : Set (Lp ℝ 2 (μ.restrict U)))) (hrep : ∀ u : H, ∃ f : E → ℝ, ContinuousOn f U ∧ (u.1 : E → ℝ) =ᵐ[μ.restrict U] f) :
    Continuous (compactRepresentativeMap μ U K hU hKU H hrep) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompleteSpace H := hH.isComplete.completeSpace_coe
  apply LinearMap.continuous_of_seq_closed_graph
  intro u x y hu hy
  let f := continuousWeakRepresentative μ U H hrep
  have hf := continuousWeakRepresentative_continuous μ U H hrep x
  have hx := continuousWeakRepresentative_ae μ U H hrep x
  have hlp : Tendsto (fun n => (u n).1) atTop (𝓝 x.1) :=
    continuous_subtype_val.tendsto x |>.comp hu
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlp).exists_seq_tendsto_ae
  have hseq : ∀ᵐ z ∂μ.restrict U, ∀ n, (u n).1 z = f (u n) z :=
    ae_all_iff.mpr (fun n => continuousWeakRepresentative_ae μ U H hrep (u n))
  let yext : E → ℝ := fun z => if hz : z ∈ K then y ⟨z, hz⟩ else 0
  have hyc : ContinuousOn yext K := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert y.continuous using 1
    ext z
    exact dite_eq_left z.2
  have heq : yext =ᵐ[μ.restrict K] f x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKU hae,
      ae_restrict_of_ae_restrict_of_subset hKU hseq,
      ae_restrict_of_ae_restrict_of_subset hKU hx, ae_restrict_mem hK.measurableSet]
      with z hz hs hxz hzK
    have hp := (continuous_eval_const ⟨z, hzK⟩).tendsto y |>.comp hy
    have hpσ := hp.comp hσ.tendsto_atTop
    have hactual : Tendsto (fun n => f (u (σ n)) z) atTop (𝓝 (f x z)) := by
      rw [hxz] at hz
      exact hz.congr' (Eventually.of_forall fun n => hs (σ n))
    have hp' : Tendsto (fun n => f (u (σ n)) z) atTop (𝓝 (y ⟨z, hzK⟩)) := hpσ
    change yext z = f x z
    rw [show yext z = y ⟨z, hzK⟩ from dite_eq_left hzK]
    exact tendsto_nhds_unique hp' hactual
  have hpoint := Measure.eqOn_of_ae_eq heq hyc (hf.mono hKU) hKi
  ext z
  change y z = f x z
  simpa only [yext, dite_eq_left z.2] using hpoint z.2

/-- This continuous functional is exactly the distributional test integral. -/
theorem boundedSource_testFunctional_apply {d : ℕ} (B : FullKineticCoefficient d)
    (b : Vec d → Vec d) (hB : IsSmoothFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (U : Set (EvolutionVec d)) (φ : BoundedSourceSmoothTest U)
    (u : Lp ℝ 2 (volume.restrict U)) :
    boundedSource_testFunctional B b hB hb U φ u =
      ∫ z in U, u z * transportedAdjoint B b φ.toFun z := by
  rw [boundedSource_testFunctional, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(boundedSource_testAdjoint_memLp B b hB hb U φ).coeFn_toLp] with z hz
  simp_all

/-- An actual homogeneous L2 function belongs to the closed weak-solution space. -/
theorem mem_boundedSourceHomogeneousL2Space_of_isWeak {d : ℕ}
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (hB : IsSmoothFullKineticCoefficient B) (hb : IsSmoothDrift b)
    (U : Set (EvolutionVec d)) (u : EvolutionVec d → ℝ)
    (hu : MemLp u 2 (volume.restrict U))
    (hw : IsWeakTransportedSolution B b U u (fun _ => 0)) :
    hu.toLp u ∈ boundedSourceHomogeneousL2Space B b hB hb U := by
  change hu.toLp u ∈ ⨅ φ ,
    (boundedSource_testFunctional B b hB hb U φ).ker
  simp
  intro φ
  rw [boundedSource_testFunctional_apply]
  have he : (∫ z in U, (hu.toLp u) z * transportedAdjoint B b φ.toFun z) =
      ∫ z in U, u z * transportedAdjoint B b φ.toFun z := by
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with z hz
    grind
  rw [he]
  simpa using hw.2 φ.toFun φ.smooth φ.compact φ.support

/-- Hörmander gives continuous representatives for every member of the closed space. -/
theorem boundedSourceHomogeneousL2Space_hasContinuousRepresentative {d : ℕ}
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (hB : IsSmoothFullKineticCoefficient B) (hb : IsSmoothDrift b)
    (lam Lam m : ℝ) (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b)
    (U : Set (EvolutionVec d)) (hU : IsOpen U) [IsFiniteMeasure (volume.restrict U)]
    (u : boundedSourceHomogeneousL2Space B b hB hb U) :
    ∃ f , ContinuousOn f U ∧
      u.1 =ᵐ[volume.restrict U] f := by
  -- Members of the closed space satisfy the actual homogeneous weak equation.
  have boundedSourceHomogeneousL2Space_isWeak : IsWeakTransportedSolution B b U u.1 (fun _ => 0) := by
    have hi : IntegrableOn (u.1 : EvolutionVec d → ℝ) U :=
      MemLp.integrable (by norm_num) (Lp.memLp u.1)
    refine ⟨hi.locallyIntegrableOn, fun φ hφ hc hs => ?_⟩
    have hm := u.2
    change u.1 ∈ ⨅ ψ ,
      (boundedSource_testFunctional B b hB hb U ψ).ker at hm
    simp at hm
    have hz := hm ⟨φ, hφ, hc, hs⟩
    rw [boundedSource_testFunctional_apply] at hz
    simpa using hz
  obtain ⟨f, hf, he⟩ := exists_smooth_representative_transported_source hlam hB hell hb
    hm hcoerc hU (boundedSourceHomogeneousL2Space_isWeak) contDiffOn_const
  exact ⟨f, hf.continuousOn, he⟩

/-- Restrict an ambient homogeneous weak solution while retaining the literal adjoint. -/
theorem boundedSource_ambientWeak_restrict {d : ℕ} {U V : Set (EvolutionVec d)}
    (hUV : U ⊆ V) (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (u : EvolutionVec d → ℝ) (h : IsWeakTransportedSolution B b V u (fun _ => 0)) :
    IsWeakTransportedSolution B b U u (fun _ => 0) := by
  refine ⟨h.1.mono_set hUV, fun ψ hψ hc hs => ?_⟩
  have heq := h.2 ψ hψ hc (hs.trans hUV)
  have hadj : ∀ W , tsupport ψ ⊆ W →
      (∫ z in W, u z * transportedAdjoint B b ψ z) =
        ∫ z, u z * transportedAdjoint B b ψ z := by
    intro W hW
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ (fun hm => hz (hW hm)), mul_zero]
  simp at heq ⊢
  grind

/-- Approximation for the actual finite source-action measure yields almost-everywhere
convergence of the literal bounded potentials for the supplied starting measure. -/
theorem ae_tendsto_duhamelPotential_of_action_ae {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (ν : Measure (KineticPoint d)) [IsFiniteMeasure ν] (a T : ℝ)
    (hfloor : ∀ᵐ p ∂ν, a ≤ p.time)
    (f : ℕ → KineticPoint d → ℝ) (hf : ∀ n, Measurable (f n))
    (F : KineticPoint d → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n p, |f n p| ≤ C)
    (hae : ∀ᵐ q ∂boundedSourceActionMeasure K ν a T,
      Tendsto (fun n => f n ⟨q.1, q.2.1, q.2.2⟩) atTop
        (𝓝 (F ⟨q.1, q.2.1, q.2.2⟩))) :
    ∀ᵐ p ∂ν, Tendsto (fun n => duhamelPotential K T (f n) p) atTop
      (𝓝 (duhamelPotential K T F p)) := by
  classical
  let ρ := ν.prod (volume.restrict (Ioo a T))
  let η := ρ.comap ((↑) : BoundedSourcePair Ω γ → KineticPoint d × ℝ)
  let κ := boundedSourcePairKernel K
  have : ProbabilityTheory.IsFiniteKernel κ := by
    dsimp only [κ, boundedSourcePairKernel]
    infer_instance
  have hD := measurableSet_boundedSourcePairSet hΩ hγ
  have hout : ∀ᵐ q ∂η.compProd κ,
      Tendsto (fun n => f n ⟨q.1.1.2, q.2.1, q.2.2⟩) atTop
        (𝓝 (F ⟨q.1.1.2, q.2.1, q.2.2⟩)) := ae_of_ae_map measurable_boundedSourceOutput.aemeasurable hae
  have hdis := Measure.ae_ae_of_ae_compProd hout
  have hvalid : ∀ᵐ q ∂η,
      Tendsto (fun n => duhamelIntegrand K (f n) q.1.1 q.1.2) atTop
        (𝓝 (duhamelIntegrand K F q.1.1 q.1.2)) := by
    filter_upwards [hdis] with q hq
    have : IsFiniteMeasure (κ q) := inferInstance
    have hi := tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hf n).aestronglyMeasurable.comp_measurable
        ((KineticPoint.measurable_equivProd_symm d).comp
          (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))))
      (integrable_const C) (fun n => Eventually.of_forall fun w => by
        simp_all) hq
    have he (g : KineticPoint d → ℝ) :
        duhamelIntegrand K g q.1.1 q.1.2 = ∫ w, g ⟨q.1.2, w.1, w.2⟩ ∂κ q := by
      unfold duhamelIntegrand
      have hqvalid : q.1.1.time ≤ q.1.2 ∧
          q.1.1.position ∈ movingDomain Ω γ q.1.1.time := q.2
      rw [dite_eq_left hqvalid]
      rfl
    aesop
  have hrestricted : ∀ᵐ q ∂ρ.restrict (boundedSourcePairSet Ω γ),
      Tendsto (fun n => duhamelIntegrand K (f n) q.1 q.2) atTop
        (𝓝 (duhamelIntegrand K F q.1 q.2)) := by
    simpa [η, map_comap_subtype_coe hD] using (ae_map_iff measurable_subtype_coe.aemeasurable
      (measurableSet_tendsto_fun (fun n =>
        measurable_duhamelIntegrand K hΩ hγ (f n) (hf n))
        (measurable_duhamelIntegrand K hΩ hγ F hF))).2 hvalid
  have hpairs : ∀ᵐ q ∂ρ,
      Tendsto (fun n => duhamelIntegrand K (f n) q.1 q.2) atTop
        (𝓝 (duhamelIntegrand K F q.1 q.2)) := by
    filter_upwards [(ae_restrict_iff' hD).mp hrestricted] with q hq
    by_cases hqm : q ∈ boundedSourcePairSet Ω γ
    · grind
    · have hz (g : KineticPoint d → ℝ) : duhamelIntegrand K g q.1 q.2 = 0 := by
        exact dite_eq_right hqm
      simp_all
  filter_upwards [(Measure.ae_ae_of_ae_prod hpairs), hfloor] with p hp hpa
  have hi := tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((measurable_duhamelIntegrand K hΩ hγ (f n) (hf n)).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
    (integrable_const C) (fun n => Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs]
      exact abs_duhamelIntegrand_le K (f n) C hC (hb n) p r) hp
  have he (g : KineticPoint d → ℝ) := duhamelPotential_eq_integral_window K g p (T := T) hpa
  grind

open Function in
/-- Nonnegative bounded Borel data have uniformly bounded positive smooth approximants
supported in an open domain, converging almost everywhere for the supplied finite measure. -/
theorem exists_boundedSourceSmoothApproximation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (U : Set E) (hU : IsOpen U)
    (F : E → ℝ) (hF : Measurable F) (M : ℝ) (hM : 0 ≤ M)
    (hFb : ∀ x, 0 ≤ F x ∧ F x ≤ M) (hFz : ∀ x ∉ U, F x = 0) :
    ∃ f : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n) ∧ HasCompactSupport (f n) ∧ tsupport (f n) ⊆ U) ∧
      (∀ n x, 0 ≤ f n x ∧ f n x ≤ M + 2) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
  classical
  let ε : ℕ → ℝ := fun n => 1 / (n + 1)
  have hεp (n : ℕ) : 0 < ε n := by positivity
  have hε1 (n : ℕ) : ε n ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    simp
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hmem : MemLp F 1 μ := by
    apply memLp_one_iff_integrable.mpr
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    apply HasFiniteIntegral.of_bounded
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hFb x).1]
      exact (hFb x).2
  have hex (n : ℕ) := hmem.exist_eLpNorm_sub_le (by norm_num) le_rfl (hεp n)
  choose g hgc hgs hge using hex
  have hnorm : Tendsto (fun n => eLpNorm (g n - F) 1 μ) atTop (𝓝 0) := by
    have hεe : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hε0
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεe
      (fun _ => zero_le) (fun n => ?_)
    rw [eLpNorm_sub_comm]
    exact hge n
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hnorm
    ).exists_seq_tendsto_ae
  let G (n : ℕ) (x : E) := max 0 (min M (g (σ n) x))
  have hGc (n : ℕ) : Continuous (G n) :=
    continuous_const.max (continuous_const.min (hgs (σ n)).continuous)
  have hGb (n : ℕ) (x : E) : 0 ≤ G n x ∧ G n x ≤ M := ⟨le_max_left _ _, max_le hM (min_le_left _ _)⟩
  have hGsup (n : ℕ) : support (G n) ⊆ support (g (σ n)) := by
    aesop
  have hGcompact (n : ℕ) :=
    (hgc (σ n)).mono (hGsup n)
  have hsmooth (n : ℕ) := (hGc n).exists_contDiff_approx (⊤)
     continuous_const (fun _ => hεp n)
  choose q hqs hqe hqsub using hsmooth
  have hχex (n : ℕ) := exists_smooth_cutoff (hGcompact n) isOpen_univ
    (subset_univ (tsupport (G n)))
  choose χ hχs hχc hχsub hχb hχone using hχex
  -- Every open finite-dimensional domain has bounded smooth cutoffs eventually equal to one
  -- at each of its points. Their closed supports stay inside the literal domain.
  obtain ⟨ρ, hρs, hρb, hρone⟩ : ∃ χ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n) ∧ HasCompactSupport (χ n) ∧ tsupport (χ n) ⊆ U) ∧
        (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
        ∀ x ∈ U, ∀ᶠ n in atTop, χ n x = 1 := by
    classical
    let : LocallyCompactSpace U := hU.locallyCompactSpace
    let C (n : ℕ) : Set E := Subtype.val '' compactCovering U n
    have hC (n : ℕ) : IsCompact (C n) :=
      (isCompact_compactCovering U n).image continuous_subtype_val
    have hCU (n : ℕ) : C n ⊆ U := by
      rintro x ⟨y, _, rfl⟩
      exact y.2
    have hex (n : ℕ) := exists_smooth_cutoff (hC n) hU (hCU n)
    choose χ hs hc hsub hb he using hex
    refine ⟨χ, fun n => ⟨hs n, hc n, hsub n⟩, hb, ?_⟩
    intro x hx
    obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨x, hx⟩ : U)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact he m x ⟨⟨x, hx⟩, compactCovering_subset U hm hn, rfl⟩
  let f (n : ℕ) (x : E) := ρ n x * (q n x + ε n * χ n x)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(hρs n).1.mul ((hqs n).add (contDiff_const.mul (hχs n))),
      (hρs n).2.1.mul_right, tsupport_mul_subset_left.trans (hρs n).2.2⟩
  · intro n x
    have hdist : |q n x - G n x| < ε n := by
      simpa only [Real.dist_eq] using hqe n x
    have hpos : 0 ≤ q n x + ε n * χ n x := by
      by_cases hx : x ∈ tsupport (G n)
      · rw [hχone n x hx, mul_one]
        have hh := (abs_lt.mp hdist).1
        linarith [(hGb n x).1]
      · have hz : q n x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          exact fun h => hx (closure_mono (hqsub n) h)
        simp_all
    have hup : q n x + ε n * χ n x ≤ M + 2 := by
      have hh := (abs_lt.mp hdist).2
      have hχe := mul_le_mul_of_nonneg_left (hχb n x).2 (hεp n).le
      linarith [(hGb n x).2, hε1 n]
    exact ⟨mul_nonneg (hρb n x).1 hpos,
      (mul_le_mul_of_nonneg_right (hρb n x).2 hpos).trans (by linarith)⟩
  · filter_upwards [hae] with x hx
    by_cases hxU : x ∈ U
    · have hGlim : Tendsto (fun n => G n x) atTop (𝓝 (F x)) := by
        have hMlim : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
        have h0lim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
        have hh := h0lim.max (hMlim.min hx)
        simpa only [G, min_eq_right (hFb x).2, max_eq_right (hFb x).1] using hh
      have herror : Tendsto (fun n => q n x - G n x) atTop (𝓝 0) := by
        apply squeeze_zero_norm (fun n => ?_) hε0
        simpa only [Real.norm_eq_abs, Real.dist_eq] using (hqe n x).le
      have hqlim : Tendsto (fun n => q n x) atTop (𝓝 (F x)) := by
        have hh := herror.add hGlim
        simpa using hh
      have hχlim : Tendsto (fun n => ε n * χ n x) atTop (𝓝 0) := by
        apply squeeze_zero (fun n => mul_nonneg (hεp n).le (hχb n x).1)
          (fun n => by simp_all) hε0
      have hlim := hqlim.add hχlim
      have heq : (fun n => f n x) =ᶠ[atTop] (fun n => q n x + ε n * χ n x) := by
        filter_upwards [hρone x hxU] with n hn
        grind
      have hlim' : Tendsto (fun n => q n x + ε n * χ n x) atTop (𝓝 (F x)) := by
        simpa using hlim
      exact hlim'.congr' heq.symm
    · have hz (n : ℕ) : f n x = 0 := by
        have hρz := image_eq_zero_of_notMem_tsupport
          (fun h => hxU ((hρs n).2.2 h))
        grind
      simp_all

/-- A positive bounded source supported strictly in the future gives a continuous literal
potential on every compact regular collar lying strictly before the source starts. -/
theorem continuousOn_duhamelFuture_compact_collar {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (lam Lam m : ℝ) (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b)
    (a s T : ℝ) (has : a ≤ s) (hsT : s ≤ T)
    (U C : Set (EvolutionVec d)) (hU : IsOpen U) (hC : IsCompact C)
    (hCi : C ⊆ closure (interior C)) (hCU : C ⊆ U)
    [IsFiniteMeasure (volume.restrict U)]
    (hUpast : U ⊆ evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ s)
    (hUfloor : ∀ z ∈ U, a ≤ (evolutionHomeomorph d z).time)
    (F : KineticPoint d → ℝ) (hF : Measurable F) (M : ℝ) (hM : 0 ≤ M)
    (hFb : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    (hFz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourceFutureSet Ω γ s T → F p = 0) :
    ContinuousOn (duhamelPotential K T F ∘ evolutionHomeomorph d) C := by
  classical
  let P := evolutionHomeomorph d
  let u := duhamelPotential K T F ∘ P
  let μ := volume.restrict U
  have hzero : ∀ p , p.time < s → F p = 0 := by
    intro p hp
    apply hFz p
    intro h
    exact (not_lt_of_gt hp) h.1
  have hw := boundedSource_ambientWeak_restrict hUpast B b u (duhamelPotential_weak_before_source hΩa hΩ hγ B b S K hreal hB hBs hb
    F hF M hM (fun p => by grind)
    s T hsT hzero)
  have hbound (g : KineticPoint d → ℝ) (Cg : ℝ) (hCg : 0 ≤ Cg)
      (hgb : ∀ p, |g p| ≤ Cg) := fun z hz => (abs_duhamelPotential_le K g Cg hCg hgb (P z) T ((hUpast hz).1.le.trans hsT)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (hUfloor z hz) T) hCg)
  have hub : ∀ᵐ z ∂μ, |u z| ≤ (T - a) * (M + 2) := by
    apply ae_restrict_of_forall_mem hU.measurableSet
    grind
  have hu : MemLp u 2 μ := MemLp.of_bound ((measurable_duhamelPotential K hΩ hγ T F hF).comp P.measurable).aestronglyMeasurable.restrict
    ((T - a) * (M + 2)) (by assumption)
  -- Homogeneous L2 limits have a continuous representative identified by every actual
  -- homogeneous approximating sequence at every point where that sequence converges.
  obtain ⟨v, hvc, hve, hidentify⟩ : ∃ v , ContinuousOn v U ∧ u =ᵐ[volume.restrict U] v ∧
          ∀ (f : ℕ → EvolutionVec d → ℝ)
            (hf : ∀ n, MemLp (f n) 2 (volume.restrict U)),
            (∀ n, ContinuousOn (f n) U) →
            (∀ n, IsWeakTransportedSolution B b U (f n) (fun _ => 0)) →
            Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hu.toLp u)) →
            ∀ z ∈ C, Tendsto (fun n => f n z) atTop (𝓝 (u z)) → u z = v z := by
      classical
      let H := boundedSourceHomogeneousL2Space B b hB hb U
      have hrep := boundedSourceHomogeneousL2Space_hasContinuousRepresentative B b hB hb
        lam Lam m hlam hm hell hcoerc U hU
      let x : H := ⟨hu.toLp u, mem_boundedSourceHomogeneousL2Space_of_isWeak B b hB hb U u hu hw⟩
      let v := continuousWeakRepresentative volume U H hrep x
      refine ⟨v, continuousWeakRepresentative_continuous volume U H hrep x, hu.coeFn_toLp.symm.trans
        (continuousWeakRepresentative_ae volume U H hrep x), ?_⟩
      intro f hf hfc hfw hlim z hz hp
      let fn (n : ℕ) : H := ⟨(hf n).toLp (f n),
        mem_boundedSourceHomogeneousL2Space_of_isWeak B b hB hb U (f n) (hf n) (hfw n)⟩
      have hfn : Tendsto fn atTop (𝓝 x) := tendsto_subtype_rng.mpr hlim
      let L := compactRepresentativeMap volume U C hU hCU H hrep
      -- The homogeneous weak-solution space is a closed L2 subspace.
      have hmaps := ((continuous_compactRepresentativeMap volume U C hU hCU hC hCi H (by
          change IsClosed (↑(⨅ φ ,
            (boundedSource_testFunctional B b hB hb U φ).ker) : Set (Lp ℝ 2 (volume.restrict U)))
          rw [Submodule.coe_iInf]
          exact isClosed_iInter fun φ => (boundedSource_testFunctional B b hB hb U φ).isClosed_ker) hrep).tendsto x).comp hfn
      have hpoint := (continuous_eval_const ⟨z, hz⟩).tendsto (L x) |>.comp hmaps
      have heq (n : ℕ) :=
        compactRepresentativeMap_apply_eq volume U C hU hCU H hrep (fn n) (f n)
          (hfc n) (hf n).coeFn_toLp ⟨z, hz⟩
      exact tendsto_nhds_unique hp (hpoint.congr' (Eventually.of_forall heq))
  have heq : EqOn u v C := by
    intro z hz
    let ν := μ.map P + Measure.dirac (P z)
    have hfloor : ∀ᵐ p ∂ν, a ≤ p.time := by
      apply ae_add_measure_iff.mpr
      refine ⟨?_, ?_⟩
      · apply (ae_map_iff P.measurable.aemeasurable
          (measurableSet_le measurable_const continuous_time.measurable)).2
        exact ae_restrict_of_forall_mem hU.measurableSet hUfloor
      · simpa only [ae_dirac_eq, eventually_pure] using hUfloor z (hCU hz)
    -- Actual positive bounded future potentials have continuous homogeneous approximants
    -- converging for any supplied finite starting measure.
    obtain ⟨f, hfm, hfb, hfc, hfw, hlim⟩ : ∃ f : ℕ → KineticPoint d → ℝ,
          (∀ n, Measurable (f n)) ∧ (∀ n p, 0 ≤ f n p ∧ f n p ≤ M + 2) ∧
          (∀ n, ContinuousOn (duhamelPotential K T (f n))
            (evolutionPastClosedCylinder Ω γ T)) ∧
          (∀ n, IsWeakTransportedSolution B b
            (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ s)
            (duhamelPotential K T (f n) ∘ evolutionHomeomorph d) (fun _ => 0)) ∧
          (∀ᵐ p ∂ν, Tendsto (fun n => duhamelPotential K T (f n) p) atTop
            (𝓝 (duhamelPotential K T F p))) := by
      classical
      let μ := boundedSourceActionMeasure K ν a T
      let G : ℝ × EvolutionAmbientState d → ℝ :=
        fun q => F ⟨q.1, q.2.1, q.2.2⟩
      have hG := hF.comp (KineticPoint.measurable_equivProd_symm d)
      -- The future source region is open with the original moving geometry.
      have isOpen_boundedSourceFutureSet : IsOpen (boundedSourceFutureSet Ω γ s T) := (isOpen_lt continuous_const continuous_fst).inter (isOpen_boundedSourcePast (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T)
      have hU := isOpen_boundedSourceFutureSet
      obtain ⟨φ, hφ, hφb, hφlim⟩ := exists_boundedSourceSmoothApproximation μ
        (boundedSourceFutureSet Ω γ s T) hU G hG M hM (fun q => hFb _) (by
          intro q hq
          exact hFz _ hq)
      let f (n : ℕ) := φ n ∘ KineticPoint.equivProd d
      have hfc (n : ℕ) :=
        (hφ n).1.continuous.comp (KineticPoint.homeomorphProd d).continuous
      have hfs (n : ℕ) := (hφ n).1
      have hfn (n : ℕ) : ∀ p, 0 ≤ f n p := fun p => (hφb n _).1
      have hfb (n : ℕ) : ∀ p, |f n p| ≤ M + 2 := fun p => by
        rw [abs_of_nonneg (hfn n p)]
        exact (hφb n _).2
      have hfsup (n : ℕ) : tsupport (f n) ⊆ evolutionPastOpenCylinder Ω γ T := by
        intro p hp
        rw [boundedSourceTest_support] at hp
        exact ((hφ n).2.2 hp).2
      have hzero (n : ℕ) : ∀ p , p.time < s → f n p = 0 := by
        intro p hp
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        rw [boundedSourceTest_support] at hm
        have hs := ((hφ n).2.2 hm).1
        exact (not_lt_of_gt hp) hs
      refine ⟨f, fun n => (hfc n).measurable, fun n p => hφb n _, ?_, ?_, ?_⟩
      · intro n
        exact continuousOn_duhamelPotential hΩa hΩ hγ B b S K hreal (f n) (hfn n)
          (hfc n) ((hφ n).2.1.comp_homeomorph (KineticPoint.homeomorphProd d))
          (hfs n) T (hfsup n)
      · intro n
        exact duhamelPotential_weak_before_source hΩa hΩ hγ B b S K hreal hB hBs hb
          (f n) (hfc n).measurable (M + 2) (by linarith) (hfb n) s T hsT (hzero n)
      · exact ae_tendsto_duhamelPotential_of_action_ae K hΩ hγ ν a T hfloor f
          (fun n => (hfc n).measurable) F hF (M + 2) (by linarith) hfb hφlim
    let fn (n : ℕ) := duhamelPotential K T (f n) ∘ P
    have hfnm (n : ℕ) :=
      (measurable_duhamelPotential K hΩ hγ T (f n) (hfm n)).comp P.measurable
    have hfnb (n : ℕ) : ∀ᵐ w ∂μ, |fn n w| ≤ (T - a) * (M + 2) := by
      apply ae_restrict_of_forall_mem hU.measurableSet
      grind
    have hfn (n : ℕ) : MemLp (fn n) 2 μ :=
      MemLp.of_bound (hfnm n).aestronglyMeasurable.restrict ((T - a) * (M + 2))
        (by simpa using hfnb n)
    have hconv := ae_add_measure_iff.mp hlim
    have hp : Tendsto (fun n => fn n z) atTop (𝓝 (u z)) := by
      simpa [fn, u] using hconv.2
    have hfnc (n : ℕ) :=
      (hfc n).comp P.continuous.continuousOn (fun w hw =>
        ⟨(hUpast hw).1.le.trans hsT, subset_closure (hUpast hw).2⟩)
    have hfnw (n : ℕ) := boundedSource_ambientWeak_restrict hUpast B b (fn n) (hfw n)
    exact hidentify fn hfn hfnc hfnw (tendsto_toLp_two_of_bounded_ae μ fn u hfn hu
      ((T - a) * (M + 2)) (mul_nonneg (sub_nonneg.mpr (has.trans hsT)) (by linarith))
      hfnb hub (ae_of_ae_map P.measurable.aemeasurable hconv.1)) z hz hp
  exact (hvc.mono hCU).congr (fun z hz => heq hz)

open Metric in
/-- The literal positive bounded Borel potential is continuous on the open past cylinder. -/
theorem continuousOn_duhamelPotential_bounded_nonneg {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (lam Lam m : ℝ) (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b)
    (T : ℝ) (F : KineticPoint d → ℝ) (hF : Measurable F) (M : ℝ) (hM : 0 ≤ M)
    (hFb : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    (hFz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourcePast Ω γ T → F p = 0) :
    ContinuousOn (duhamelPotential K T F) (evolutionPastOpenCylinder Ω γ T) := by
  classical
  intro p hp
  have hc : ContinuousAt (duhamelPotential K T F) p := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := min ((T - p.time) / 2) (ε / (16 * (M + 1)))
    have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr hp.1)) (by positivity)
    have hδT : δ ≤ (T - p.time) / 2 := min_le_left _ _
    have hδε : δ * (16 * (M + 1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    let s := p.time + δ
    have hsT : s ≤ T := by linarith
    let f := {q | s < q.time}.indicator F
    let g := {q | q.time ≤ s}.indicator F
    have hfm : Measurable f := hF.indicator (measurableSet_lt measurable_const
      continuous_time.measurable)
    have hfb : ∀ q, 0 ≤ f q ∧ f q ≤ M := by
      intro q
      by_cases hq : s < q.time
      · simpa only [f, indicator_apply, mem_ofPred_eq, ite_eq_left hq] using hFb q
      · simp only [f, indicator_apply, mem_ofPred_eq, ite_eq_right hq]
        grind
    have hgb : ∀ q, 0 ≤ g q ∧ g q ≤ M := by
      intro q
      by_cases hq : q.time ≤ s
      · simpa only [g, indicator_apply, mem_ofPred_eq, ite_eq_left hq] using hFb q
      · simp only [g, indicator_apply, mem_ofPred_eq, ite_eq_right hq]
        grind
    have hfz : ∀ q, KineticPoint.equivProd d q ∉ boundedSourceFutureSet Ω γ s T →
        f q = 0 := by
      intro q hq
      by_cases hqt : s < q.time
      · simp only [f, indicator_apply, mem_ofPred_eq, ite_eq_left hqt, hFz q (fun h => hq ⟨hqt, h⟩)]
      · simp only [f, indicator_apply, mem_ofPred_eq, ite_eq_right hqt]
    have hgzero : ∀ q , s < q.time → g q = 0 := by
      intro q hq
      simp only [g, indicator_apply, mem_ofPred_eq, ite_eq_right (not_le_of_gt hq)]
    have hsplit : F = (fun q => f q + g q) := by
      funext q
      by_cases hq : s < q.time
      · simp only [f, g, indicator_apply, mem_ofPred_eq, ite_eq_left hq,
          ite_eq_right (not_le_of_gt hq), add_zero]
      · simp only [f, g, indicator_apply, mem_ofPred_eq, ite_eq_right hq,
          ite_eq_left (le_of_not_gt hq), zero_add]
    have hga : ∀ q, |g q| ≤ M := fun q => by
      rw [abs_of_nonneg (hgb q).1]; grind
    have heq (q : KineticPoint d) : duhamelPotential K T F q =
        duhamelPotential K T f q + duhamelPotential K T g q := by
      conv_lhs => rw [hsplit]
      exact duhamelPotential_add_bounded K hΩ hγ f g hfm (hF.indicator (measurableSet_le continuous_time.measurable
      measurable_const)) M M hM hM (fun q => by
      grind) hga T q
    have hfuture := by
      classical
      let P := evolutionHomeomorph d
      let D := P ⁻¹' evolutionPastOpenCylinder Ω γ s
      have hc : ContinuousOn (duhamelPotential K T f ∘ P) D := by
        intro z hz
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ((isOpen_evolutionPastOpenCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa)
          hγ s).preimage P.continuous) z hz
        let U := ball z r
        let C := closedBall z (r / 2)
        have hCi : C ⊆ closure (interior C) := by
          rw [interior_closedBall z (half_pos hr).ne', closure_ball z (half_pos hr).ne']
        have hbig := isCompact_closedBall z r
        let : IsFiniteMeasure (volume.restrict U) := ⟨by
          rw [Measure.restrict_apply_univ]
          exact (measure_mono ball_subset_closedBall).trans_lt hbig.measure_lt_top⟩
        obtain ⟨q, hq, hmin⟩ := hbig.exists_isMinOn
          ⟨z, mem_closedBall_self hr.le⟩ (continuous_time.comp P.continuous).continuousOn
        let a := min (P q).time s
        exact ((continuousOn_duhamelFuture_compact_collar hΩa hΩ hγ B b S K hreal
          hB hBs hb lam Lam m hlam hm hell hcoerc a s T (min_le_right _ _) hsT U C
          isOpen_ball (isCompact_closedBall z (r / 2)) hCi (closedBall_subset_ball (half_lt_self hr)) hball (fun w hw => (min_le_left _ _).trans (hmin (ball_subset_closedBall hw))) f hfm M hM hfb hfz).continuousAt (closedBall_mem_nhds z (half_pos hr))).continuousWithinAt
      simpa [Function.comp_def, Homeomorph.apply_symm_apply] using hc.comp P.symm.continuous.continuousOn (fun p hp => by
        simpa [D, mem_preimage] using hp)
    have hfutureAt := hfuture.continuousAt
      ((isOpen_evolutionPastOpenCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa)
        hγ s).mem_nhds ⟨by linarith, hp.2⟩)
    have hnear := hfutureAt.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    have htime := continuous_time.continuousAt.eventually (Metric.ball_mem_nhds p.time hδ)
    filter_upwards [hnear, htime] with q hq hqt
    rw [Real.dist_eq] at hq hqt
    have hqtime : q.time ≤ s := by
      grind
    have hrecent (w : KineticPoint d) (hws : w.time ≤ s) :
        |duhamelPotential K T g w| ≤ (s - w.time) * M := by
      -- Removing terminal times above the source support does not change the actual potential.
      have duhamelPotential_eq_short_terminal : duhamelPotential K T g w = duhamelPotential K s g w := by
        apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
          (fun r hr => ⟨hr.1, hr.2.trans hsT⟩)
        -- A source that vanishes above a source time has zero integrand at that time.
        exact Eventually.of_forall fun r hr => by
            unfold duhamelIntegrand
            split
            · change (∫ w, g ⟨r, w.1, w.2⟩ ∂K.master _) = 0
              have hz (w : EvolutionAmbientState d) :=
                hgzero ⟨r, w.1, w.2⟩ (lt_of_not_ge fun h => hr.2 ⟨hr.1.1, h⟩)
              simp_rw [hz]
              exact integral_zero _ _
            · rfl
      rw [duhamelPotential_eq_short_terminal]
      exact abs_duhamelPotential_le K g M hM hga w s hws
    have hbq : |duhamelPotential K T g q| ≤ 2 * δ * M := by
      have ht := (abs_lt.mp hqt).1
      exact (hrecent q hqtime).trans (mul_le_mul_of_nonneg_right (by linarith) hM)
    have hbp : |duhamelPotential K T g p| ≤ δ * M := by
      grind
    have habs : |duhamelPotential K T F q - duhamelPotential K T F p| ≤
        |duhamelPotential K T f q - duhamelPotential K T f p| +
          |duhamelPotential K T g q| + |duhamelPotential K T g p| := by
      rw [heq q, heq p]
      have hid (a b c d : ℝ) : (a + b) - (c + d) = (a - c) + (b - d) := by ring
      rw [hid]
      exact (abs_add_le _ _).trans (by
        have hh := abs_sub (duhamelPotential K T g q) (duhamelPotential K T g p)
        linarith)
    rw [Real.dist_eq]
    nlinarith
  exact hc.continuousWithinAt

/-- Every signed bounded Borel source supported in the past domain has a continuous
literal potential there, with only the Hörmander input. -/
theorem continuousOn_duhamelPotential_bounded_signed {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (lam Lam m : ℝ) (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b)
    (T : ℝ) (F : KineticPoint d → ℝ) (hF : Measurable F) (M : ℝ) (hM : 0 ≤ M)
    (hFb : ∀ p, |F p| ≤ M)
    (hFz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourcePast Ω γ T → F p = 0) :
    ContinuousOn (duhamelPotential K T F) (evolutionPastOpenCylinder Ω γ T) := by
  let f := fun p => max (F p) 0
  let g := fun p => max (-F p) 0
  have hfm : Measurable f := hF.max measurable_const
  have hgm : Measurable g := hF.neg.max measurable_const
  have hfb (p : KineticPoint d) : 0 ≤ f p ∧ f p ≤ M :=
    ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hFb p)) hM⟩
  have hgb (p : KineticPoint d) : 0 ≤ g p ∧ g p ≤ M :=
    ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hFb p)) hM⟩
  have hfz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourcePast Ω γ T → f p = 0 := by
    grind
  have hgz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourcePast Ω γ T → g p = 0 := by
    grind
  have hsplit : F = (fun p => f p + -g p) := by
    grind
  have heq : duhamelPotential K T F =
      (fun p => duhamelPotential K T f p - duhamelPotential K T g p) := by
    funext p
    conv_lhs => rw [hsplit]
    rw [duhamelPotential_add_bounded K hΩ hγ f (fun p => -g p) hfm hgm.neg M M hM hM
      (fun p => by grind)
      (fun p => by grind),
      duhamelPotential_neg]
    rfl
  rw [heq]
  exact (continuousOn_duhamelPotential_bounded_nonneg hΩa hΩ hγ B b S K hreal
    hB hBs hb lam Lam m hlam hm hell hcoerc T f hfm M hM hfb hfz).sub (continuousOn_duhamelPotential_bounded_nonneg hΩa hΩ hγ B b S K hreal
    hB hBs hb lam Lam m hlam hm hell hcoerc T g hgm M hM hgb hgz)

end KineticAleksandrovChallenge
