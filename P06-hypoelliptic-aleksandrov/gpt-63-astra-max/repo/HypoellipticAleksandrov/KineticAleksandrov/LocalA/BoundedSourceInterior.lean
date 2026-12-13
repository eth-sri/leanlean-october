module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceRestriction
public import HypoellipticAleksandrov.Parabolic.WeakHessianDifferenceQuotientEnergy
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Separation.Regular
public import PDEFoundation.Sobolev.W1p.Composition
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Smooth compact cutoffs exhausting an open source domain -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

open Set Filter
open scoped Topology

open MeasureTheory Function

/-! # Bounded smooth source approximation for actual finite measures

The approximation works for singular finite Borel measures as well as volume. A continuous
clamp preserves the source bound; smooth approximation and compact cutoffs preserve positivity.
-/

/-- Nonnegative bounded Borel data have uniformly bounded positive smooth approximants
supported in an open domain, converging almost everywhere for the supplied finite measure. -/
theorem exists_boundedSourceSmoothApproximation
    {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] U (hU : IsOpen U)
    F (hF : Measurable F) M (hM : 0 ≤ M)
    (hFb : ∀ x, 0 ≤ F x ∧ F x ≤ M) (hFz : ∀ x ∉ U, F x = 0) :
    ∃ f : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n) ∧ HasCompactSupport (f n) ∧ tsupport (f n) ⊆ U) ∧
      (∀ n x, 0 ≤ f n x ∧ f n x ≤ M + 2) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
  classical
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεp n : 0 < ε n := by positivity
  have hε1 n : ε n ≤ 1 := by
    bound
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hmem : MemLp F 1 μ := by
    apply memLp_one_iff_integrable.mpr
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    apply HasFiniteIntegral.of_bounded (C := M)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hFb x).1]
      exact (hFb x).2
  have hex n := hmem.exist_eLpNorm_sub_le (by norm_num) le_rfl (hεp n)
  choose g hgc hgs hge using hex
  have hnorm : Tendsto (fun n => eLpNorm (g n - F) 1 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hε0)
      (fun _ => zero_le) (fun n => ?_)
    rw [eLpNorm_sub_comm]
    exact hge n
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hnorm
    ).exists_seq_tendsto_ae
  let G n x := max 0 (min M (g (σ n) x))
  have hGc n : Continuous (G n) :=
    continuous_const.max (continuous_const.min (hgs (σ n)).continuous)
  have hGb n x : 0 ≤ G n x ∧ G n x ≤ M := ⟨le_max_left _ _, max_le hM (min_le_left _ _)⟩
  have hGsup n : support (G n) ⊆ support (g (σ n)) := by
    intro x hx
    contrapose! hx
    simp only [Function.mem_support, not_not] at hx ⊢
    change max 0 (min M (g (σ n) x)) = 0
    rw [hx, min_eq_right hM, max_self]
  have hGcompact n :=
    (hgc (σ n)).mono (hGsup n)
  have hsmooth n := (hGc n).exists_contDiff_approx (⊤) continuous_const (fun _ => hεp n)
  choose q hqs hqe hqsub using hsmooth
  have hχex n := exists_smooth_cutoff (hGcompact n) isOpen_univ
    (subset_univ (tsupport (G n)))
  choose χ hχs hχc hχsub hχb hχone using hχex
  obtain ⟨ρ, hρs, hρb, hρone⟩ :
    ∃ χ : ℕ → E → ℝ,
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n) ∧ HasCompactSupport (χ n) ∧ tsupport (χ n) ⊆ U) ∧
    (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
    ∀ x ∈ U, ∀ᶠ n in atTop, χ n x = 1 := by
    classical
    let : LocallyCompactSpace U := hU.locallyCompactSpace
    let C n := Subtype.val '' compactCovering U n
    have hC n :=
      (isCompact_compactCovering U n).image continuous_subtype_val
    have hCU n : C n ⊆ U := by
      grind
    have hex n := exists_smooth_cutoff (hC n) hU (hCU n)
    choose χ hs hc hsub hb he using hex
    refine ⟨χ, fun n => ⟨hs n, hc n, hsub n⟩, hb, ?_⟩
    intro x hx
    obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨x, hx⟩ : U)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact he m x ⟨⟨x, hx⟩, compactCovering_subset U hm hn, rfl⟩
  let f n x := ρ n x * (q n x + ε n * χ n x)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(hρs n).1.mul ((hqs n).add (contDiff_const.mul (hχs n))),
      (hρs n).2.1.mul_right, tsupport_mul_subset_left.trans (hρs n).2.2⟩
  · intro n x
    have hdist := hqe n x
    have hpos : 0 ≤ q n x + ε n * χ n x := by
      by_cases hx : x ∈ tsupport (G n)
      · rw [hχone n x hx, mul_one]
        have hh := (abs_lt.mp hdist).1
        linarith [(hGb n x).1]
      · have hz : q n x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          exact fun h => hx (closure_mono (hqsub n) h)
        rw [hz, zero_add]
        exact mul_nonneg (hεp n).le (hχb n x).1
    have hup : q n x + ε n * χ n x ≤ M + 2 := by
      have hh := (abs_lt.mp hdist).2
      have hχe := mul_le_mul_of_nonneg_left (hχb n x).2 (hεp n).le
      linarith [(hGb n x).2, hε1 n]
    exact ⟨mul_nonneg (hρb n x).1 hpos,
      (mul_le_mul_of_nonneg_right (hρb n x).2 hpos).trans (by simpa using hup)⟩
  · filter_upwards [hae] with x hx
    by_cases hxU : x ∈ U
    · have hGlim : Tendsto (G · x) atTop (𝓝 (F x)) := by
        have hMlim : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
        have h0lim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
        simpa only [G, min_eq_right (hFb x).2, max_eq_right (hFb x).1] using h0lim.max (hMlim.min hx)
      have herror : Tendsto (fun n => q n x - G n x) atTop (𝓝 0) := by
        apply squeeze_zero_norm (fun n => ?_) hε0
        exact (hqe n x).le
      have hqlim := by
        simpa using herror.add hGlim
      have hlim := hqlim.add (by
        apply squeeze_zero (fun n => mul_nonneg (hεp n).le (hχb n x).1)
          (fun n => by simpa using
            mul_le_mul_of_nonneg_left (hχb n x).2 (hεp n).le) hε0)
      have heq : (f · x) =ᶠ[atTop] (fun n => q n x + ε n * χ n x) := by
        filter_upwards [hρone x hxU] with n hn
        simp only [f, hn, one_mul]
      have hlim' : Tendsto (fun n => q n x + ε n * χ n x) atTop (𝓝 (F x)) := by
        simpa only [add_zero] using hlim
      exact hlim'.congr' heq.symm
    · have hz n : f n x = 0 := by
        simp only [f, (image_eq_zero_of_notMem_tsupport
          (fun h => hxU ((hρs n).2.2 h))), zero_mul]
      simpa only [hz, hFz x hxU] using tendsto_const_nhds

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Actual source-action convergence of bounded potentials

Almost-everywhere approximation for the literal occupation measure is disintegrated back
through the master kernel. Two dominated-convergence steps recover the potential itself.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

open Set MeasureTheory Evolution Occupation
open scoped Topology

/-! # Homogeneous regularity before a bounded source starts

A bounded Borel source that vanishes before a fixed time has homogeneous weak forcing
there. Hörmander gives a smooth almost-everywhere representative on that earlier domain.
-/

/-- A bounded potential is an actual homogeneous weak solution before its source starts. -/
theorem duhamelPotential_weak_before_source
    {d} {Ω} {γ}
    (hΩa : IsAdmissibleEvolutionDomain Ω) hΩ (hγ : Continuous γ)
    B b
    S K
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) g (hg : Measurable g)
    M (hM : 0 ≤ M) (hgb : ∀ p, |g p| ≤ M) s T (hsT : s ≤ T)
    (hgz : ∀ p, p.time < s → g p = 0) :
    IsWeakTransportedSolution B b
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ s)
      (duhamelPotential K T g ∘ evolutionHomeomorph d) (fun _ => 0) := by
  have hsub : evolutionPastOpenCylinder Ω γ s ⊆ evolutionPastOpenCylinder Ω γ T :=
    fun p hp => ⟨hp.1.trans_le hsT, hp.2⟩
  have hzero := boundedSource_weak_source_congr
    (isOpen_evolutionPastOpenCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa)
      hγ s).measurableSet B b
    (duhamelPotential K T g) (-g ·) (fun _ => 0) (by
      intro p hp
      change -g p = 0
      rw [hgz p hp.1, neg_zero]) (boundedSource_weak_restrict hsub B b (duhamelPotential K T g)
        (-g ·) (duhamel_bounded_isKineticWeakTransportedSolution hΩa hΩ hγ B b S K hreal
          hB hBs hb g hg M hM hgb T))
  exact (isWeakTransportedSolution_comp_iff B b _ _ _).2 hzero

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Actual homogeneous approximations before the forcing starts -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set Filter Evolution
open scoped Topology
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- The literal source domain strictly after a chosen separating time. -/
def boundedSourceFutureSet (Ω : Set (PDE.Vec d)) (γ : ℝ → PDE.Vec d) (s T : ℝ) :
    Set (ℝ × EvolutionAmbientState d) :=
  {q | s < q.1 ∧ q ∈ boundedSourcePast Ω γ T}

/-- Actual positive bounded future potentials have continuous homogeneous approximants
converging for any supplied finite starting measure. -/
theorem exists_duhamelFuture_approximating_sequence
    (hΩa : IsAdmissibleEvolutionDomain Ω) hΩ (hγ : Continuous γ)
    B b
    S K
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) a s T (hsT : s ≤ T)
    (ν : Measure (KineticPoint d)) [IsFiniteMeasure ν] (hfloor : ∀ᵐ p ∂ν, a ≤ p.time)
    F (hF : Measurable F) M (hM : 0 ≤ M)
    (hFb : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    (hFz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourceFutureSet Ω γ s T → F p = 0) :
    ∃ f : ℕ → KineticPoint d → ℝ,
      (∀ n, Measurable (f n)) ∧ (∀ n p, 0 ≤ f n p ∧ f n p ≤ M + 2) ∧
      (∀ n, ContinuousOn (duhamelPotential K T (f n))
        (evolutionPastClosedCylinder Ω γ T)) ∧
      (∀ n, IsWeakTransportedSolution B b
        (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ s)
        (duhamelPotential K T (f n) ∘ evolutionHomeomorph d) (fun _ => 0)) ∧
      (∀ᵐ p ∂ν, Tendsto (fun n => duhamelPotential K T (f n) p) atTop
        (𝓝 (duhamelPotential K T F p))) := by
  classical
  let G : ℝ × EvolutionAmbientState d → ℝ :=
    fun q => F ⟨q.1, q.2.1, q.2.2⟩
  obtain ⟨φ, hφ, hφb, hφlim⟩ := exists_boundedSourceSmoothApproximation
    (boundedSourceActionMeasure K ν a T)
    (boundedSourceFutureSet Ω γ s T)
      ((isOpen_lt continuous_const continuous_fst).inter (isOpen_boundedSourcePast (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T)) G (hF.comp (KineticPoint.measurable_equivProd_symm d)) M hM (fun q => hFb _) (fun q hq => hFz _ hq)
  let f n := φ n ∘ KineticPoint.equivProd d
  have hfc n :=
    (hφ n).1.continuous.comp (KineticPoint.homeomorphProd d).continuous
  have hfs n := (hφ n).1
  have hfn n : ∀ p, 0 ≤ f n p := fun p => (hφb n _).1
  have hfb n : ∀ p, |f n p| ≤ M + 2 := fun p => by
    grind
  have hfsup n : tsupport (f n) ⊆ evolutionPastOpenCylinder Ω γ T := by
    intro p hp
    rw [boundedSourceTest_support] at hp
    exact ((hφ n).2.2 hp).2
  have hzero n : ∀ p, p.time < s → f n p = 0 := by
    intro p hp
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    rw [boundedSourceTest_support] at hm
    exact (not_lt_of_gt hp) ((hφ n).2.2 hm).1
  refine ⟨f, fun n => (hfc n).measurable, fun n p => hφb n _, ?_, ?_, ?_⟩
  · intro n
    exact continuousOn_duhamelPotential hΩa hΩ hγ B b S K hreal (f n) (hfn n)
      (hfc n) ((hφ n).2.1.comp_homeomorph (KineticPoint.homeomorphProd d))
      (hfs n) T (hfsup n)
  · intro n
    exact duhamelPotential_weak_before_source hΩa hΩ hγ B b S K hreal hB hBs hb
      (f n) (hfc n).measurable (M + 2) (by linarith) (hfb n) s T hsT (hzero n)
  · have hf := fun n => (hfc n).measurable
    let C := M + 2
    have hC : 0 ≤ C := by linarith
    classical
    let ρ := ν.prod (volume.restrict (Ioo a T))
    let η := ρ.comap ((↑) : BoundedSourcePair Ω γ → KineticPoint d × ℝ)
    let κ := boundedSourcePairKernel K
    have : ProbabilityTheory.IsFiniteKernel κ := by
      dsimp only [κ, boundedSourcePairKernel]
      infer_instance
    have hD := measurableSet_boundedSourcePairSet hΩ hγ
    have hout : ∀ᵐ q ∂η.compProd κ,
        Tendsto (f · ⟨q.1.1.2, q.2.1, q.2.2⟩) atTop
          (𝓝 (F ⟨q.1.1.2, q.2.1, q.2.2⟩)) := by
      exact ae_of_ae_map measurable_boundedSourceOutput.aemeasurable hφlim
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
        (integrable_const C) (fun n => Eventually.of_forall fun w => hfb n _) hq
      have he (g : KineticPoint d → ℝ) :
          duhamelIntegrand K g q.1.1 q.1.2 = ∫ w, g ⟨q.1.2, w.1, w.2⟩ ∂κ q := by
        unfold duhamelIntegrand
        have hqvalid : q.1.1.time ≤ q.1.2 ∧
            q.1.1.position ∈ movingDomain Ω γ q.1.1.time := q.2
        rw [dite_eq_left hqvalid]
        rfl
      change Tendsto (∫ w, f · ⟨q.1.2, w.1, w.2⟩ ∂κ q)
        atTop _ at hi
      simpa only [← he] using hi
    have hstarts := Measure.ae_ae_of_ae_prod (by
      filter_upwards [(ae_restrict_iff' hD).mp (by
        simpa only [η, map_comap_subtype_coe hD] using ((ae_map_iff measurable_subtype_coe.aemeasurable
          (measurableSet_tendsto_fun (fun n =>
            measurable_duhamelIntegrand K hΩ hγ (f n) (hf n))
            (measurable_duhamelIntegrand K hΩ hγ F hF))).2 hvalid))] with q hq
      by_cases hqm : q ∈ boundedSourcePairSet Ω γ
      · exact hq hqm
      · have hz g : duhamelIntegrand K g q.1 q.2 = 0 := by
          unfold duhamelIntegrand
          exact dite_eq_right hqm
        simpa only [hz] using tendsto_const_nhds)
    filter_upwards [hstarts, hfloor] with p hp hpa
    have hi := tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => ((measurable_duhamelIntegrand K hΩ hγ (f n) (hf n)).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
      (integrable_const C) (fun n => Eventually.of_forall fun r => abs_duhamelIntegrand_le K (f n) C hC (hfb n) p r) hp
    have he (g : KineticPoint d → ℝ) := duhamelPotential_eq_integral_window K g p (T := T) hpa
    simpa only [Function.comp_apply, id_eq, ← he] using hi

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Compact evaluation of continuous representatives

The closed graph theorem controls continuous representatives of a closed L2 subspace.
The application to homogeneous kinetic solutions supplies the representatives by Hörmander.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsOpenPosMeasure]
  (U K : Set E) (hU : IsOpen U) (hKU : K ⊆ U)
  (hK : IsCompact K) (hKi : K ⊆ closure (interior K))
  (H : Submodule ℝ (Lp ℝ 2 (μ.restrict U))) (hH : IsClosed (H : Set (Lp ℝ 2 (μ.restrict U))))
  (hrep : ∀ u : H, ∃ f : E → ℝ, ContinuousOn f U ∧
    (u.1 : E → ℝ) =ᵐ[μ.restrict U] f)

/-- Chosen continuous representative of a homogeneous L2 class. -/
def continuousWeakRepresentative (u : H) : E → ℝ := (hrep u).choose

omit [NormedSpace ℝ E] [BorelSpace E] [μ.IsOpenPosMeasure] in
/-- The chosen representative is continuous on the open domain. -/
theorem continuousWeakRepresentative_continuous (u : H) :
    ContinuousOn (continuousWeakRepresentative μ U H hrep u) U :=
  (hrep u).choose_spec.1

omit [NormedSpace ℝ E] [BorelSpace E] [μ.IsOpenPosMeasure] in
/-- The chosen representative equals its L2 class almost everywhere. -/
theorem continuousWeakRepresentative_ae (u : H) :
    (u.1 : E → ℝ) =ᵐ[μ.restrict U] continuousWeakRepresentative μ U H hrep u :=
  (hrep u).choose_spec.2

/-- Restriction of the uniquely determined continuous representative to a compact set. -/
def compactRepresentativeMap : H →ₗ[ℝ] C(K, ℝ) := by
  let f := continuousWeakRepresentative μ U H hrep
  have hc (u : H) : ContinuousOn (f u) U :=
    continuousWeakRepresentative_continuous μ U H hrep u
  have he (u : H) : (u.1 : E → ℝ) =ᵐ[μ.restrict U] f u :=
    continuousWeakRepresentative_ae μ U H hrep u
  refine { toFun := fun u => ⟨fun z => f u z, (hc u).comp_continuous
      continuous_subtype_val (fun z => hKU z.2)⟩, map_add' := ?_, map_smul' := ?_ }
  · intro u v
    have hae : f (u + v) =ᵐ[μ.restrict U] (fun z => f u z + f v z) := by
      filter_upwards [he (u + v), he u, he v, Lp.coeFn_add u.1 v.1] with z ha hb hd heq
      change (u.1 + v.1) z = f (u + v) z at ha
      simp only [Pi.add_apply] at heq
      linarith
    have hpoint := Measure.eqOn_open_of_ae_eq hae hU (hc (u + v)) ((hc u).add (hc v))
    ext z
    exact hpoint (hKU z.2)
  · intro c u
    have hae : f (c • u) =ᵐ[μ.restrict U] (fun z => c * f u z) := by
      filter_upwards [he (c • u), he u, Lp.coeFn_smul c u.1] with z ha hb heq
      change (c • u.1) z = f (c • u) z at ha
      simp only [Pi.smul_apply, smul_eq_mul] at heq
      rw [← ha, heq, hb]
    have hpoint := Measure.eqOn_open_of_ae_eq hae hU (hc (c • u))
      (continuousOn_const.mul (hc u))
    ext z
    exact hpoint (hKU z.2)

/-- Evaluation agrees pointwise with any actual continuous representative of the class. -/
theorem compactRepresentativeMap_apply_eq u g
    (hg : ContinuousOn g U) (he : u.1 =ᵐ[μ.restrict U] g) z :
    compactRepresentativeMap μ U K hU hKU H hrep u z = g z :=
      (Measure.eqOn_open_of_ae_eq ((continuousWeakRepresentative_ae μ U H hrep u).symm.trans he) hU
        (continuousWeakRepresentative_continuous μ U H hrep u) hg) (hKU z.2)

include hK hKi hH in
/-- Compact evaluation of the continuous representatives is a continuous linear map. -/
theorem continuous_compactRepresentativeMap :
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

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # The closed L2 space of homogeneous kinetic solutions

Compact smooth tests give continuous linear functionals on L2. Their common kernel is
closed, and the Hörmander theorem supplies its continuous representatives.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set Evolution Occupation
open scoped Topology
variable {d : ℕ}

/-- A genuine smooth compact test supported in the chosen open domain. -/
structure BoundedSourceSmoothTest (U : Set (EvolutionVec d)) where
  /-- The ambient smooth test function. -/
  toFun : EvolutionVec d → ℝ
  /-- Full smoothness of the test. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) toFun
  /-- Compactness of the closed support. -/
  compact : HasCompactSupport toFun
  /-- The closed support lies inside the testing domain. -/
  support : tsupport toFun ⊆ U

section
variable (B : FullKineticCoefficient d) (b : PDE.Vec d → PDE.Vec d)

/-- The literal adjoint of a compact smooth test is in restricted L2. -/
theorem boundedSource_testAdjoint_memLp (hB : IsSmoothFullKineticCoefficient B)
    (hb : IsSmoothDrift b) U (φ : BoundedSourceSmoothTest U) :
    MemLp (transportedAdjoint B b φ.toFun) 2 (volume.restrict U) :=
  (contDiff_transportedAdjoint hB hb φ.smooth).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_transportedAdjoint φ.compact)

/-- Pairing a restricted L2 function with the actual kinetic adjoint test. -/
def boundedSource_testFunctional (hB : IsSmoothFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (U : Set (EvolutionVec d)) (φ : BoundedSourceSmoothTest U) :
    Lp ℝ 2 (volume.restrict U) →L[ℝ] ℝ :=
  innerSL ℝ ((boundedSource_testAdjoint_memLp B b hB hb U φ).toLp
    (transportedAdjoint B b φ.toFun))

/-- This continuous functional is exactly the distributional test integral. -/
theorem boundedSource_testFunctional_apply hB
    hb U φ
    u :
    boundedSource_testFunctional B b hB hb U φ u =
      ∫ z in U, u z * transportedAdjoint B b φ.toFun z := by
  rw [boundedSource_testFunctional, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(boundedSource_testAdjoint_memLp B b hB hb U φ).coeFn_toLp] with z hz
  simp [hz]

/-- The common kernel of all actual distributional adjoint tests. -/
def boundedSourceHomogeneousL2Space (hB : IsSmoothFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (U : Set (EvolutionVec d)) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict U)) :=
  ⨅ φ : BoundedSourceSmoothTest U, (boundedSource_testFunctional B b hB hb U φ).ker

/-- An actual homogeneous L2 function belongs to the closed weak-solution space. -/
theorem mem_boundedSourceHomogeneousL2Space_of_isWeak
    hB hb
    U (u : EvolutionVec d → ℝ)
    (hu : MemLp u 2 (volume.restrict U))
    (hw : IsWeakTransportedSolution B b U u (fun _ => 0)) :
    hu.toLp u ∈ boundedSourceHomogeneousL2Space B b hB hb U := by
  change hu.toLp u ∈ ⨅ φ : BoundedSourceSmoothTest U,
    (boundedSource_testFunctional B b hB hb U φ).ker
  simp
  intro φ
  change boundedSource_testFunctional B b hB hb U φ (hu.toLp u) = 0
  rw [boundedSource_testFunctional_apply]
  have he : (∫ z in U, (hu.toLp u) z * transportedAdjoint B b φ.toFun z) =
      ∫ z in U, u z * transportedAdjoint B b φ.toFun z := by
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with z hz
    rw [hz]
  rw [he]
  simpa using hw.2 φ.toFun φ.smooth φ.compact φ.support

/-- Hörmander gives continuous representatives for every member of the closed space. -/
theorem boundedSourceHomogeneousL2Space_hasContinuousRepresentative
    hB hb
    lam Lam m (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b)
    U (hU : IsOpen U) [IsFiniteMeasure (volume.restrict U)]
    (u : boundedSourceHomogeneousL2Space B b hB hb U) :
    ∃ f, ContinuousOn f U ∧
      (u.1 : EvolutionVec d → ℝ) =ᵐ[volume.restrict U] f := by
  obtain ⟨f, hf, he⟩ := exists_smooth_representative_transported_source hlam hB hell hb
    hm hcoerc hU (show IsWeakTransportedSolution B b U u.1 (fun _ => 0) from by
        have hi : IntegrableOn (u.1 : EvolutionVec d → ℝ) U :=
          MemLp.integrable (by norm_num) (Lp.memLp u.1)
        refine ⟨hi.locallyIntegrableOn, fun φ hφ hc hs => ?_⟩
        have hm := u.2
        change u.1 ∈ ⨅ ψ : BoundedSourceSmoothTest U,
          (boundedSource_testFunctional B b hB hb U ψ).ker at hm
        simp only [Submodule.mem_iInf] at hm
        have hz := hm ⟨φ, hφ, hc, hs⟩
        change boundedSource_testFunctional B b hB hb U ⟨φ, hφ, hc, hs⟩ u.1 = 0 at hz
        rw [boundedSource_testFunctional_apply] at hz
        simpa using hz) contDiffOn_const
  exact ⟨f, hf.continuousOn, he⟩

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

open MeasureTheory Set Filter Evolution
open scoped Topology

/-! # Pointwise identification using homogeneous L2 convergence

A common continuous representative on an open domain is identified at a chosen point by
any genuine continuous homogeneous approximation converging in L2 and at that point.
The pointwise approximation may depend on the point; the representative does not.
-/

/-! # Bounded almost-everywhere convergence in the literal L2 carrier -/

/-- Uniformly bounded functions on a finite measure space converge strongly in L2 when
an actual almost-everywhere pointwise limit is supplied. -/
theorem tendsto_toLp_two_of_bounded_ae
    {E} [MeasurableSpace E] μ [IsFiniteMeasure μ]
    (f : ℕ → E → ℝ) (F : E → ℝ)
    (hf : ∀ n, MemLp (f n) 2 μ) (hF : MemLp F 2 μ)
    C (hC : 0 ≤ C) (hb : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ C)
    (hFb : ∀ᵐ x ∂μ, |F x| ≤ C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hF.toLp F)) := by
  have hbound n : ∀ᵐ x ∂μ, ‖(f n x - F x) ^ 2‖ ≤ (2 * C) ^ 2 := by
    filter_upwards [hb n, hFb] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hh := (sq_le_sq₀ (abs_nonneg (f n x - F x))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)).2 (by simpa [two_mul] using
        ((abs_sub _ _).trans (add_le_add hx hy)))
    simpa using hh
  have hm n := ((hf n).aestronglyMeasurable.sub hF.aestronglyMeasurable).pow 2
  have ha : ∀ᵐ x ∂μ, Tendsto (fun n => (f n x - F x) ^ 2) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    have hc : Tendsto (fun _ : ℕ => F x) atTop (𝓝 (F x)) := tendsto_const_nhds
    simpa using (hx.sub hc).pow 2
  have hnorm n : ‖(hf n).toLp (f n) - hF.toLp F‖ ^ 2 =
      ∫ x, (f n x - F x) ^ 2 ∂μ := by
    rw [← (hf n).toLp_sub, Lp.norm_toLp]
    exact (HypoellipticAleksandrov.Parabolic.integral_sq_eq_toReal_eLpNorm_sq (f n - F)
      ((hf n).sub hF)).symm
  have hsqrt := Real.continuous_sqrt.tendsto 0 |>.comp (by
    simpa using tendsto_integral_of_dominated_convergence (fun _ => (2 * C) ^ 2)
      hm (integrable_const _) hbound ha)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simpa only [Function.comp_def, ← hnorm, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_zero] using hsqrt

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Pointwise continuity of bounded future potentials on compact collars

The starting measure is volume on the collar plus a Dirac mass at the chosen point. The
actual source approximation therefore gives both L2 convergence and that point's value.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set Filter Evolution
open scoped Topology
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- A positive bounded source supported strictly in the future gives a continuous literal
potential on every compact regular collar lying strictly before the source starts. -/
theorem continuousOn_duhamelFuture_compact_collar
    (hΩa : IsAdmissibleEvolutionDomain Ω) hΩ (hγ : Continuous γ)
    B b
    S K
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) lam Lam m (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b)
    a s T (has : a ≤ s) (hsT : s ≤ T)
    U C (hU : IsOpen U) (hC : IsCompact C)
    (hCi : C ⊆ closure (interior C)) (hCU : C ⊆ U)
    [IsFiniteMeasure (volume.restrict U)]
    (hUpast : U ⊆ evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ s)
    (hUfloor : ∀ z ∈ U, a ≤ (evolutionHomeomorph d z).time)
    F (hF : Measurable F) M (hM : 0 ≤ M)
    (hFb : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    (hFz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourceFutureSet Ω γ s T → F p = 0) :
    ContinuousOn (duhamelPotential K T F ∘ evolutionHomeomorph d) C := by
  classical
  let P := evolutionHomeomorph d
  let u := duhamelPotential K T F ∘ P
  let μ := volume.restrict U
  have hweak := duhamelPotential_weak_before_source hΩa hΩ hγ B b S K hreal hB hBs hb
    F hF M hM (fun p => by grind)
    s T hsT (by
      intro p hp
      apply hFz p
      intro h
      exact (not_lt_of_gt hp) h.1)
  have hw := boundedSource_ambientWeak_restrict hUpast B b u hweak
  have hbound g Cg (hCg : 0 ≤ Cg)
      (hgb : ∀ p, |g p| ≤ Cg) : ∀ z ∈ U,
      |duhamelPotential K T g (P z)| ≤ (T - a) * Cg := by
    intro z hz
    exact (abs_duhamelPotential_le K g Cg hCg hgb (P z) T ((hUpast hz).1.le.trans hsT)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (hUfloor z hz) T) hCg)
  have hub : ∀ᵐ z ∂μ, |u z| ≤ (T - a) * (M + 2) := by
    apply MeasureTheory.ae_restrict_of_forall_mem hU.measurableSet
    intro z hz
    exact hbound F (M + 2) (by linarith) (fun p => by
      rw [abs_of_nonneg (hFb p).1]; linarith [(hFb p).2]) z hz
  have hu : MemLp u 2 μ := MemLp.of_bound ((measurable_duhamelPotential K hΩ hγ T F hF).comp P.measurable).aestronglyMeasurable.restrict
    ((T - a) * (M + 2)) hub
  obtain ⟨v, hvc, hve, hidentify⟩ :
    ∃ v, ContinuousOn v U ∧ u =ᵐ[volume.restrict U] v ∧
    ∀ (f : ℕ → EvolutionVec d → ℝ)
      (hf : ∀ n, MemLp (f n) 2 (volume.restrict U)),
      (∀ n, ContinuousOn (f n) U) →
      (∀ n, IsWeakTransportedSolution B b U (f n) (fun _ => 0)) →
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hu.toLp u)) →
      ∀ z ∈ C, Tendsto (f · z) atTop (𝓝 (u z)) → u z = v z := by
    classical
    let H := boundedSourceHomogeneousL2Space B b hB hb U
    have hrep := boundedSourceHomogeneousL2Space_hasContinuousRepresentative B b hB hb
      lam Lam m hlam hm hell hcoerc U hU
    let x : H := ⟨hu.toLp u, mem_boundedSourceHomogeneousL2Space_of_isWeak B b hB hb U u hu hw⟩
    refine ⟨(continuousWeakRepresentative volume U H hrep x), continuousWeakRepresentative_continuous volume U H hrep x, hu.coeFn_toLp.symm.trans
      (continuousWeakRepresentative_ae volume U H hrep x), ?_⟩
    intro f hf hfc hfw hlim z hz hp
    let fn n : H := ⟨(hf n).toLp (f n),
      mem_boundedSourceHomogeneousL2Space_of_isWeak B b hB hb U (f n) (hf n) (hfw n)⟩
    have hfn : Tendsto fn atTop (𝓝 x) := tendsto_subtype_rng.mpr hlim
    have hmaps := ((continuous_compactRepresentativeMap volume U C hU hCU hC hCi H
      (by
        change IsClosed (↑(⨅ φ : BoundedSourceSmoothTest U,
          (boundedSource_testFunctional B b hB hb U φ).ker) : Set (Lp ℝ 2 (volume.restrict U)))
        rw [Submodule.coe_iInf]
        exact isClosed_iInter fun φ => (boundedSource_testFunctional B b hB hb U φ).isClosed_ker) hrep).tendsto x).comp hfn
    have hpoint := (continuous_eval_const (⟨z, hz⟩ : C)).tendsto ((compactRepresentativeMap volume U C hU hCU H hrep) x) |>.comp hmaps
    have heq n :=
      compactRepresentativeMap_apply_eq volume U C hU hCU H hrep (fn n) (f n)
        (hfc n) (hf n).coeFn_toLp ⟨z, hz⟩
    exact tendsto_nhds_unique hp (hpoint.congr' (Eventually.of_forall heq))
  have heq : EqOn u v C := by
    intro z hz
    obtain ⟨f, hfm, hfb, hfc, hfw, hlim⟩ := exists_duhamelFuture_approximating_sequence
      hΩa hΩ hγ B b S K hreal hB hBs hb a s T hsT (μ.map P + Measure.dirac (P z)) (by
        apply ae_add_measure_iff.mpr
        refine ⟨?_, ?_⟩
        · apply (ae_map_iff P.measurable.aemeasurable
            (measurableSet_le measurable_const continuous_time.measurable)).2
          exact MeasureTheory.ae_restrict_of_forall_mem hU.measurableSet hUfloor
        · simpa only [ae_dirac_eq, eventually_pure] using hUfloor z (hCU hz)) F hF M hM hFb hFz
    let fn n := duhamelPotential K T (f n) ∘ P
    have hfnm n :=
      (measurable_duhamelPotential K hΩ hγ T (f n) (hfm n)).comp P.measurable
    have hfnb n : ∀ᵐ w ∂μ, |fn n w| ≤ (T - a) * (M + 2) := by
      apply MeasureTheory.ae_restrict_of_forall_mem hU.measurableSet
      exact hbound (f n) (M + 2) (by linarith) (fun p => by
        grind)
    have hfn n : MemLp (fn n) 2 μ :=
      MemLp.of_bound (hfnm n).aestronglyMeasurable.restrict ((T - a) * (M + 2))
        (hfnb n)
    have hconv := ae_add_measure_iff.mp hlim
    have hstrong := tendsto_toLp_two_of_bounded_ae μ fn u hfn hu
      ((T - a) * (M + 2)) (mul_nonneg (sub_nonneg.mpr (has.trans hsT)) (by linarith))
      hfnb hub (ae_of_ae_map P.measurable.aemeasurable hconv.1)
    have hfnc n :=
      (hfc n).comp P.continuous.continuousOn (fun w hw =>
        ⟨(hUpast hw).1.le.trans hsT, subset_closure (hUpast hw).2⟩)
    have hfnw n := boundedSource_ambientWeak_restrict hUpast B b (fn n) (hfw n)
    refine hidentify fn hfn hfnc hfnw hstrong z hz ?_
    simpa [fn, u] using hconv.2
  exact (hvc.mono hCU).congr (fun z hz => heq hz)

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Continuity strictly before a bounded source starts -/

/-! # Interior continuity for positive bounded Borel sources

A separating time splits the actual source into a continuous future potential and a recent
potential uniformly controlled by the short time barrier. No continuity of the source is used.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set Filter Evolution Metric
open scoped Topology
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- The literal positive bounded Borel potential is continuous on the open past cylinder. -/
theorem continuousOn_duhamelPotential_bounded_nonneg
    (hΩa : IsAdmissibleEvolutionDomain Ω) hΩ (hγ : Continuous γ)
    B b
    S K
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) lam Lam m (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b)
    T F (hF : Measurable F) M (hM : 0 ≤ M)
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
    have hps : p.time < s := by linarith
    have hsT : s ≤ T := by linarith
    let f := {q : KineticPoint d | s < q.time}.indicator F
    let g := {q : KineticPoint d | q.time ≤ s}.indicator F
    have hfm : Measurable f := hF.indicator (measurableSet_lt measurable_const
      continuous_time.measurable)
    have hfb : ∀ q, 0 ≤ f q ∧ f q ≤ M := by
      intro q
      by_cases hq : s < q.time
      · simpa [f, indicator_apply, mem_ofPred_eq, ite_eq_left hq] using hFb q
      · simp only [f, indicator_apply, mem_ofPred_eq, ite_eq_right hq]
        exact ⟨le_rfl, hM⟩
    have hgb : ∀ q, 0 ≤ g q ∧ g q ≤ M := by
      intro q
      by_cases hq : q.time ≤ s
      · simpa [g, indicator_apply, mem_ofPred_eq, ite_eq_left hq] using hFb q
      · simp only [g, indicator_apply, mem_ofPred_eq, ite_eq_right hq]
        exact ⟨le_rfl, hM⟩
    have hgzero : ∀ q, s < q.time → g q = 0 := by
      intro q hq
      simp [g, indicator_apply, mem_ofPred_eq, ite_eq_right (not_le_of_gt hq)]
    have hsplit : F = (fun q => f q + g q) := by
      funext q
      by_cases hq : s < q.time
      · simp [f, g, indicator_apply, mem_ofPred_eq, ite_eq_left hq,
          ite_eq_right (not_le_of_gt hq), add_zero]
      · simp [f, g, indicator_apply, mem_ofPred_eq, ite_eq_right hq,
          ite_eq_left (le_of_not_gt hq), zero_add]
    have hga : ∀ q, |g q| ≤ M := fun q => by
      rw [abs_of_nonneg (hgb q).1]; exact (hgb q).2
    have heq q : duhamelPotential K T F q =
        duhamelPotential K T f q + duhamelPotential K T g q := by
      conv_lhs => rw [hsplit]
      exact duhamelPotential_add_bounded K hΩ hγ f g hfm
        (hF.indicator (measurableSet_le continuous_time.measurable
          measurable_const)) M M hM hM (fun q => by
        rw [abs_of_nonneg (hfb q).1]; exact (hfb q).2) hga T q
    have hfuture := by
      have hFz₀ : ∀ p, KineticPoint.equivProd d p ∉ boundedSourceFutureSet Ω γ s T → f p = 0 := by
        intro q hq
        by_cases hqt : s < q.time
        · simp [f, hFz q (hq ⟨hqt, ·⟩)]
        · simp [f, indicator_apply, mem_ofPred_eq, ite_eq_right hqt]
      classical
      let P := evolutionHomeomorph d
      let D := P ⁻¹' evolutionPastOpenCylinder Ω γ s
      have hc : ContinuousOn (duhamelPotential K T f ∘ P) D := by
        intro z hz
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
          ((isOpen_evolutionPastOpenCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa)
            hγ s).preimage P.continuous) z hz
        let U := ball z r
        let C := closedBall z (r / 2)
        have hbig := isCompact_closedBall z r
        let : IsFiniteMeasure (volume.restrict U) := ⟨by
          rw [Measure.restrict_apply_univ]
          exact (measure_mono ball_subset_closedBall).trans_lt hbig.measure_lt_top⟩
        obtain ⟨q, hq, hmin⟩ := hbig.exists_isMinOn
          ⟨z, mem_closedBall_self hr.le⟩ (continuous_time.comp P.continuous).continuousOn
        let a := min (P q).time s
        have hcont := continuousOn_duhamelFuture_compact_collar hΩa hΩ hγ B b S K hreal
          hB hBs hb lam Lam m hlam hm hell hcoerc a s T (min_le_right _ _) hsT U C
          isOpen_ball (isCompact_closedBall z (r / 2)) (by
            rw [interior_closedBall z (half_pos hr).ne', closure_ball z (half_pos hr).ne']) (closedBall_subset_ball (half_lt_self hr)) hball (by
            intro w hw
            exact (min_le_left _ _).trans (hmin (ball_subset_closedBall hw))) f hfm M hM hfb hFz₀
        exact (hcont.continuousAt (closedBall_mem_nhds z (half_pos hr))).continuousWithinAt
      have hcomp := hc.comp P.symm.continuous.continuousOn (fun p hp => by
        simpa [D, Homeomorph.apply_symm_apply] using hp)
      simpa [Function.comp_def, Homeomorph.apply_symm_apply] using hcomp
    have hnear := (hfuture.continuousAt
      ((isOpen_evolutionPastOpenCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa)
        hγ s).mem_nhds ⟨hps, hp.2⟩)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    filter_upwards [hnear, continuous_time.continuousAt.eventually (Metric.ball_mem_nhds p.time hδ)] with q hq hqt
    change _ < ε / 2 at hq
    change _ < δ at hqt
    rw [Real.dist_eq] at hq hqt
    have hrecent w (hws : w.time ≤ s) :
        |duhamelPotential K T g w| ≤ (s - w.time) * M := by
      rw [(show duhamelPotential K T g w = duhamelPotential K s g w from by
          apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
            (fun r hr => ⟨hr.1, hr.2.trans hsT⟩)
          exact Eventually.of_forall fun r hr => by
              unfold duhamelIntegrand
              split
              · change (∫ w, g ⟨r, w.1, w.2⟩ ∂K.master _) = 0
                have hz (w : EvolutionAmbientState d) :=
                  hgzero ⟨r, w.1, w.2⟩ (lt_of_not_ge fun h => hr.2 ⟨hr.1.1, h⟩)
                simp_rw [hz]
                simp
              · rfl)]
      exact abs_duhamelPotential_le K g M hM hga w s hws
    have hbq : |duhamelPotential K T g q| ≤ 2 * δ * M := by
      have ht := (abs_lt.mp hqt).1
      refine (hrecent q ?_).trans (mul_le_mul_of_nonneg_right (by linarith) hM)
      have ht := (abs_lt.mp hqt).2
      linarith
    have hbp := by
      simpa [s] using hrecent p hps.le
    have habs : |duhamelPotential K T F q - duhamelPotential K T F p| ≤
        |duhamelPotential K T f q - duhamelPotential K T f p| +
          |duhamelPotential K T g q| + |duhamelPotential K T g p| := by
      rw [heq, heq]
      have hid (a b c d : ℝ) : a + b - (c + d) = a - c + (b - d) := by ring
      rw [hid]
      exact (abs_add_le _ _).trans (by
        have hh := abs_sub (duhamelPotential K T g q) (duhamelPotential K T g p)
        linarith)
    rw [Real.dist_eq]
    nlinarith
  exact hc.continuousWithinAt

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Interior continuity of literal signed bounded source potentials -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set Evolution
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- Every signed bounded Borel source supported in the past domain has a continuous
literal potential there, with only the Hörmander input. -/
theorem continuousOn_duhamelPotential_bounded_signed
    (hΩa : IsAdmissibleEvolutionDomain Ω) hΩ (hγ : Continuous γ)
    B b
    S K
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) lam Lam m (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b)
    T F (hF : Measurable F) M (hM : 0 ≤ M)
    (hFb : ∀ p, |F p| ≤ M)
    (hFz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourcePast Ω γ T → F p = 0) :
    ContinuousOn (duhamelPotential K T F) (evolutionPastOpenCylinder Ω γ T) := by
  let f := fun p => max (F p) 0
  let g := fun p => max (-F p) 0
  have hfm : Measurable f := hF.max measurable_const
  have hgm : Measurable g := hF.neg.max measurable_const
  have hfb p : 0 ≤ f p ∧ f p ≤ M :=
    ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hFb p)) hM⟩
  have hgb p : 0 ≤ g p ∧ g p ≤ M :=
    ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hFb p)) hM⟩
  have hfc := continuousOn_duhamelPotential_bounded_nonneg hΩa hΩ hγ B b S K hreal
    hB hBs hb lam Lam m hlam hm hell hcoerc T f hfm M hM hfb (by
      intro p hp
      simp [f, hFz p hp])
  have hgc := continuousOn_duhamelPotential_bounded_nonneg hΩa hΩ hγ B b S K hreal
    hB hBs hb lam Lam m hlam hm hell hcoerc T g hgm M hM hgb (by
      intro p hp
      simp [g, hFz p hp])
  have hsplit : F = (fun p => f p + -g p) := by
    grind
  have heq : duhamelPotential K T F =
      (fun p => duhamelPotential K T f p - duhamelPotential K T g p) := by
    funext p
    conv_lhs => rw [hsplit]
    rw [duhamelPotential_add_bounded K hΩ hγ f (-g ·) hfm hgm.neg M M hM hM
      (fun p => by grind)
      (fun p => by grind),
      duhamelPotential_neg]
    rfl
  rw [heq]
  exact hfc.sub hgc

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
