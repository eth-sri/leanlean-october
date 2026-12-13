/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ReflectionMassMeasurability
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-!
# Brownian restart at bounded raw stopping times

Countable stopping fibers reduce future increment tests to deterministic weak Markov
independence. Dyadic ceilings and dominated convergence preserve finite joint laws;
projective uniqueness gives the entire future process law and stopped-past independence.
The construction stays on the original sample space and identifies the actual continuous
path law on the `BrownianPath` carrier.
-/

/-- The stopped sigma algebra localizes each event to every finite stopping-time fiber. -/
theorem brownian_stopped_event_fiber {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (𝓕 : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime 𝓕 (fun ω => τ ω))
    (A : Set Ω) (hA : MeasurableSet[hτ.measurableSpace] A) (s : ℝ≥0) :
    MeasurableSet[𝓕 s] (A ∩ {ω | τ ω = s}) := by
  simpa only [WithTop.coe_eq_coe] using (hτ.measurableSet_inter_eq_iff A s).mp (hA.inter (hτ.measurableSet_eq' s))

/-- A jointly measurable scalar process can be evaluated at any measurable random time. -/
theorem measurable_brownian_random_increment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hBm : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2))
    (τ : Ω → ℝ≥0) (hτm : Measurable τ) (t : ℝ≥0) :
    Measurable (fun ω => B (τ ω+t) ω-B (τ ω) ω) := by
  fun_prop

/-- Every finite raw stopping time is a measurable real-time random variable. -/
theorem measurable_finite_brownian_stoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (𝓕 : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime 𝓕 (fun ω => τ ω)) : Measurable τ := by
  apply measurable_of_Iic
  intro s
  simpa only [Set.preimage,mem_Iic,WithTop.coe_le_coe] using 𝓕.le s _ (hτ.measurableSet_le s)

/-- The dyadic ceilings have a countable range as finite nonnegative times. -/
theorem brownianDyadicCeiling_countable_range {Ω : Type*} (τ : Ω → ℝ≥0) (n : ℕ) :
    (range (brownianDyadicCeiling τ n)).Countable := by
  apply Set.Countable.mono ?_ (Set.countable_range fun k : ℕ => k/brownianDyadicMesh n)
  rintro s ⟨ω,rfl⟩
  exact ⟨Nat.ceil (τ ω*brownianDyadicMesh n),rfl⟩

/-- Deterministic Brownian restart preserves the full evaluation-generated process law. -/
theorem brownian_shift_process_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) (s : ℝ≥0) :
    P.map (fun ω t => B (s+t) ω-B s ω) = P.map (fun ω t => B t ω) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  apply (map_eq_iff_forall_finset_map_restrict_eq
    (Measurable.of_eval (fun t => (hm (s+t)).sub (hm s))).aemeasurable
    (Measurable.of_eval hm).aemeasurable).mpr
  intro I
  exact ((hB.shift s).hasLaw I).map_eq.trans (hB.hasLaw I).map_eq.symm

/-- Every finite future increment test integrates independently of the raw deterministic past. -/
theorem brownian_finite_increment_setIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hm : ∀ s, Measurable (B s)) (s : ℝ≥0) {I : Type*} [Fintype I] (times : I → ℝ≥0)
    (A : Set Ω) (hA : MeasurableSet[brownianRawFiltration B hm s] A)
    (F : (I → ℝ) → ℝ) (hF : Measurable F) :
    (∫ ω in A, F (fun i => B (s+times i) ω-B s ω) ∂P) =
      P.real A*(∫ ω, F (fun i => B (times i) ω) ∂P) := by
  let G : (ℝ≥0 → ℝ) → ℝ := fun f => F (fun i => f (times i))
  have hG : Measurable G := hF.comp (Measurable.of_eval (fun i => measurable_pi_apply _))
  have hind := (IndepFun_iff_Indep _ _ P).mp (hB.indepFun_shift s).symm
  rw [brownianHistorySigma_eq B s] at hind
  rw [hind.setIntegral_eq_mul (brownianRawFiltration B hm |>.le s)
    ((Measurable.of_eval (fun t => (hm (s+t)).sub (hm s))).aemeasurable) hA hG.aestronglyMeasurable]
  congr 1
  refine Eq.trans ?_ (integral_map (Measurable.of_eval hm).aemeasurable hG.aestronglyMeasurable)
  rw [← brownian_shift_process_map_eq hB hm s]
  simpa only [Pi.sub_apply] using (integral_map
    (Measurable.of_eval (fun t => (hm (s+t)).sub (hm s))).aemeasurable hG.aestronglyMeasurable).symm
/-- Countable-range restart retains every finite joint increment law on each stopped-past event. -/
theorem brownian_countable_stopped_finite_setIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hm : ∀ s, Measurable (B s)) (hBm : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime (brownianRawFiltration B hm) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hc : (range τ).Countable) (A : Set Ω) (hA : MeasurableSet[hτ.measurableSpace] A)
    {I : Type*} [Fintype I] (times : I → ℝ≥0) (F : (I → ℝ) → ℝ) (hF : Measurable F) (C : ℝ) (hbound : ∀ x, ‖F x‖ ≤ C) :
    (∫ ω in A, F (fun i => B (τ ω+times i) ω-B (τ ω) ω) ∂P) =
      P.real A*(∫ ω, F (fun i => B (times i) ω) ∂P) := by
  classical
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := hc.to_subtype
  let S (s : range τ) := A ∩ {ω | τ ω = s.1}
  have hs (s : range τ) :=
    brownian_stopped_event_fiber (brownianRawFiltration B hm) τ hτ A hA s.1
  have hsm (s : range τ) := (brownianRawFiltration B hm).le s.1 _ (hs s)
  have hunion : (⋃ s : range τ, S s) = A := by
    ext ω
    simp only [mem_iUnion,S,mem_inter_iff,mem_ofPred_eq]
    constructor
    · grind
    · simp
  have hdis : Pairwise (fun s u => Disjoint (S s) (S u)) := by
    intro s u hsu
    apply disjoint_left.mpr
    intro ω hsω huω
    exact hsu (Subtype.ext (hsω.2.symm.trans huω.2))
  let L := ∫ ω, F (fun i => B (times i) ω) ∂P
  have hlocal (s : range τ) : (∫ ω in S s, (fun ω => F (fun i => B (τ ω+times i) ω-B (τ ω) ω)) ω ∂P) = ∫ _ in S s, L ∂P := by
    refine Eq.trans ?_ (setIntegral_const L).symm
    refine Eq.trans ?_ (brownian_finite_increment_setIntegral hB hm _ times (S s) (hs s) F hF)
    apply setIntegral_congr_fun (hsm s)
    intro ω hω
    grind
  trans ∑' s : range τ, ∫ _ in S s, L ∂P
  · refine Eq.trans ?_ (tsum_congr hlocal)
    exact hunion.symm ▸ integral_iUnion hsm hdis (Integrable.of_bound (hF.comp (Measurable.of_eval (fun i => measurable_brownian_random_increment B hBm τ
      (measurable_finite_brownian_stoppingTime _ τ hτ) (times i)))).aestronglyMeasurable C (ae_of_all P (fun ω => hbound _))).integrableOn
  refine Eq.trans ?_ (setIntegral_const L)
  exact hunion.symm ▸ (integral_iUnion hsm hdis (integrable_const L).integrableOn).symm

/-- Bounded restart preserves all finite joint increment laws independently of the stopped past. -/
theorem brownian_bounded_stopped_finite_setIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ s, Measurable (B s)) (hBm : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime (brownianRawFiltration B hm) (fun ω => (τ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) (A : Set Ω) (hA : MeasurableSet[hτ.measurableSpace] A)
    {I : Type*} [Fintype I] (times : I → ℝ≥0) (F : (I → ℝ) → ℝ) (hF : Continuous F) (C : ℝ) (hbound : ∀ x, ‖F x‖ ≤ C) :
    (∫ ω in A, F (fun i => B (τ ω+times i) ω-B (τ ω) ω) ∂P) =
      P.real A*(∫ ω, F (fun i => B (times i) ω) ∂P) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hτn,_hτnT,hτnlim,_hτnrange⟩ := brownian_dyadicCeiling_properties
    _ τ hτ T hτT
  have hAn n :=
    hτ.measurableSpace_mono (hτn n)
      (fun ω => WithTop.coe_le_coe.mpr (by
          apply (le_div_iff₀ (show 0 < brownianDyadicMesh n from pow_pos (by norm_num) n)).mpr
          exact Nat.le_ceil _)) _ hA
  have hmean n := brownian_countable_stopped_finite_setIntegral hB.toIsPreBrownianReal hm hBm
    (brownianDyadicCeiling τ n) (hτn n) (brownianDyadicCeiling_countable_range τ n) A (hAn n) times F hF.measurable C hbound
  have hgm n : Measurable (fun ω => F (fun i => B (brownianDyadicCeiling τ n ω+times i) ω-B (brownianDyadicCeiling τ n ω) ω)) :=
    hF.measurable.comp (Measurable.of_eval (fun i => measurable_brownian_random_increment B hBm _
      (measurable_finite_brownian_stoppingTime _ _ (hτn n)) (times i)))
  have ht := tendsto_integral_of_dominated_convergence (μ := P.restrict A)
    (f := fun ω => F (fun i => B (τ ω+times i) ω-B (τ ω) ω))
    (fun _ => C) (fun n => (hgm n).aestronglyMeasurable) (integrable_const C)
    (fun n => ae_of_all _ (fun ω => hbound _)) ?_
  · simp_rw [hmean] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · filter_upwards [ae_restrict_of_ae hB.cont] with ω hω
    exact (hF.tendsto _).comp
      (tendsto_pi_nhds.mpr (fun i =>
        ((hω.tendsto (τ ω+times i)).comp ((hτnlim ω).add_const (times i))).sub
          ((hω.tendsto (τ ω)).comp (hτnlim ω))))

/-- Bounded stopping-time restart identifies each finite future law on every stopped event. -/
theorem brownian_bounded_stopped_finite_restrict_map {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ s, Measurable (B s)) (hBm : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime (brownianRawFiltration B hm) (fun ω => (τ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) (A : Set Ω) (hA : MeasurableSet[hτ.measurableSpace] A)
    {I : Type*} [Fintype I] (times : I → ℝ≥0) :
    (P.restrict A).map (fun ω i => B (τ ω+times i) ω-B (τ ω) ω) =
      P A • P.map (fun ω i => B (times i) ω) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := Measure.smul_finite (P.map (fun ω i => B (times i) ω)) (measure_ne_top P A)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (Measurable.of_eval (fun i => measurable_brownian_random_increment B hBm τ
    (measurable_finite_brownian_stoppingTime _ τ hτ) (times i))).aemeasurable F.continuous.measurable.aestronglyMeasurable,
    integral_smul_measure,integral_map (Measurable.of_eval (fun i => hm (times i))).aemeasurable F.continuous.measurable.aestronglyMeasurable]
  exact brownian_bounded_stopped_finite_setIntegral hB hm hBm τ hτ T hτT A hA times
    F F.continuous _ F.norm_coe_le_norm

/-- The entire evaluation-generated restarted process has the original Brownian law on every bounded stopped event. -/
theorem brownian_bounded_stopped_process_restrict_map {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ s, Measurable (B s)) (hBm : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime (brownianRawFiltration B hm) (fun ω => (τ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) (A : Set Ω) (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map (fun ω t => B (τ ω+t) ω-B (τ ω) ω) =
      P A • P.map (fun ω t => B t ω) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let K (I : Finset ℝ≥0) := P A • P.map (fun ω (i : I) => B i ω)
  have hK I : IsFiniteMeasure (K I) := Measure.smul_finite _ (measure_ne_top P A)
  let _ := hK
  apply IsProjectiveLimit.unique (P := K)
  · intro I
    rw [Measure.map_map (Finset.measurable_restrict I) (Measurable.of_eval (fun t => measurable_brownian_random_increment B hBm τ
      (measurable_finite_brownian_stoppingTime _ τ hτ) t))]
    exact brownian_bounded_stopped_finite_restrict_map hB hm hBm τ hτ T hτT A hA
      _
  · intro I
    rw [Measure.map_smul _ (Finset.measurable_restrict I).aemeasurable,Measure.map_map (Finset.measurable_restrict I) (Measurable.of_eval hm)]
    rfl

/-- Bounded restart gives the actual original law of the whole future increment process. -/
theorem brownian_bounded_stopped_process_map_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ s, Measurable (B s)) (hBm : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime (brownianRawFiltration B hm) (fun ω => (τ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) :
    P.map (fun ω t => B (τ ω+t) ω-B (τ ω) ω) = P.map (fun ω t => B t ω) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  simpa only [Measure.restrict_univ,measure_univ,one_smul] using
    brownian_bounded_stopped_process_restrict_map hB hm hBm τ hτ T hτT univ MeasurableSet.univ

/-- The raw stopped sigma algebra is independent of the entire future process after bounded restart. -/
theorem brownian_bounded_stopped_process_indep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ s, Measurable (B s)) (hBm : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime (brownianRawFiltration B hm) (fun ω => (τ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) :
    Indep hτ.measurableSpace
      (MeasurableSpace.comap (fun ω t => B (τ ω+t) ω-B (τ ω) ω) MeasurableSpace.pi) P := by
  let V : Ω → ℝ≥0 → ℝ := fun ω t => B (τ ω+t) ω-B (τ ω) ω
  have hV := Measurable.of_eval (fun t => measurable_brownian_random_increment B hBm τ
    (measurable_finite_brownian_stoppingTime _ τ hτ) t)
  apply (Indep_iff _ _ P).mpr
  intro A E hA hE
  obtain ⟨S,hS,rfl⟩ := hE
  have he := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ S) (brownian_bounded_stopped_process_restrict_map hB hm hBm τ hτ T hτT A hA)
  rw [Measure.map_apply hV hS,Measure.restrict_apply (hS.preimage hV),Measure.smul_apply] at he
  rw [inter_comm] at he
  rw [← Measure.map_apply hV hS,brownian_bounded_stopped_process_map_eq hB hm hBm τ hτ T hτT]
  exact he

/-- The continuous-path sigma algebra is the pullback of the evaluation-generated process sigma algebra. -/
theorem brownianPath_measurableSpace_eq_comap :
    (inferInstance : MeasurableSpace BrownianPath) =
      MeasurableSpace.comap (fun p : BrownianPath => fun t => p t) MeasurableSpace.pi := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.comap_process_pi]

/-- Equality of process laws determines equality of the actual continuous-path laws. -/
theorem brownianPath_measure_eq_of_process_map_eq (P Q : Measure BrownianPath)
    (h : P.map (fun p t => p t) = Q.map (fun p t => p t)) : P = Q := by
  have hm : Measurable (fun p : BrownianPath => fun t => p t) :=
    Measurable.of_eval ContinuousMap.measurable_eval
  apply Measure.ext
  intro S hS
  obtain ⟨A,hA,rfl⟩ := (brownianPath_measurableSpace_eq_comap.le S hS)
  rw [← Measure.map_apply hm hA,← Measure.map_apply hm hA,h]

/-- The literal future increment path on the continuous-path carrier. -/
def brownianShiftPath (s : ℝ≥0) (p : BrownianPath) : BrownianPath :=
  ⟨fun t => p (s+t)-p s,(p.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

/-- Joint shift evaluation is continuous, including variation of the initial path. -/
theorem continuous_brownianShiftPath : Continuous (fun z : ℝ≥0 × BrownianPath => brownianShiftPath z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ℝ≥0 × BrownianPath) × ℝ≥0 => z.1.2 (z.1.1+z.2)-z.1.2 z.1.1)
  fun_prop

/-- Canonical Brownian path evaluation is jointly measurable. -/
theorem measurable_brownianPath_evaluation :
    Measurable (fun z : ℝ≥0 × BrownianPath => z.2 z.1) :=
  (continuous_eval.comp continuous_swap).measurable

/-- Bounded dyadic restart preserves the actual law on the continuous-path carrier. -/
theorem brownianPath_bounded_restart_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (τ : BrownianPath → ℝ≥0)
    (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval) (fun p => τ p))
    (T : ℝ≥0) (hτT : ∀ p, τ p ≤ T) :
    P.map (fun p => brownianShiftPath (τ p) p) = P := by
  have hτm := measurable_finite_brownian_stoppingTime _ τ hτ
  apply brownianPath_measure_eq_of_process_map_eq
  exact Measure.map_map (Measurable.of_eval (fun t => ContinuousMap.measurable_eval t)) (continuous_brownianShiftPath.measurable.comp (hτm.prodMk measurable_id)) ▸ brownian_bounded_stopped_process_map_eq hB ContinuousMap.measurable_eval
    measurable_brownianPath_evaluation τ hτ T hτT

/-- A nonnegative compact initial interval is compact. -/
theorem isCompact_nnreal_Iic (s : ℝ≥0) : IsCompact (Iic s) := by
  have he : Iic s = Icc 0 s := by
    ext u
    exact ⟨fun h => ⟨zero_le,h⟩,(·.2)⟩
  exact he ▸ isCompact_Icc

/-- Every continuous path is bounded above on a compact initial interval. -/
theorem brownianPath_Iic_bddAbove (p : BrownianPath) (s : ℝ≥0) :
    BddAbove (range (fun u : Iic s => p u)) := by
  have h := ((isCompact_nnreal_Iic s).image p.continuous).bddAbove
  have he : range (fun u : Iic s => p u) = p '' Iic s := by
    ext y
    simp only [mem_range,mem_image,SetCoe.exists]
    constructor
    · grind
    · grind
  rwa [he]

/-- The compact running maximum depends measurably only on the raw history. -/
theorem measurable_brownianPath_runningMaximum (s : ℝ≥0) :
    Measurable[brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval s]
      (fun p : BrownianPath => ⨆ u : Iic s, p u) := by
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense (Iic s)
  let _ := hDc.to_subtype
  have hm (u : D) : Measurable[brownianRawFiltration (fun t (p : BrownianPath) => p t)
      ContinuousMap.measurable_eval s] (· u.1.1) := by
    apply Measurable.of_comap_le
    exact le_iSup_of_le _ (le_iSup_of_le u.1.2 le_rfl)
  convert Measurable.iSup hm using 1
  funext p
  exact (hDd.ciSup (p.continuous.comp continuous_subtype_val) (brownianPath_Iic_bddAbove p s)).symm

/-- The maximum on a compact initial interval is actually attained. -/
theorem brownianPath_runningMaximum_attained (p : BrownianPath) (s : ℝ≥0) :
    ∃ u : Iic s, (⨆ v : Iic s, p v) = p u := by
  obtain ⟨u,hu,hmax⟩ := (isCompact_nnreal_Iic s).exists_isMaxOn (f := fun u => p u) ⟨s,le_rfl⟩ p.continuous.continuousOn
  refine ⟨⟨u,hu⟩,le_antisymm ?_ (le_ciSup (brownianPath_Iic_bddAbove p s) ⟨u,hu⟩)⟩
  exact ciSup_le (hmax ·.2)

/-- The compact crossing event is measurable in the raw history sigma algebra. -/
theorem measurableSet_brownianPath_crossing (s : ℝ≥0) (β : ℝ) :
    MeasurableSet[brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval s] {p : BrownianPath | ∃ u ≤ s, β ≤ p u} := by
  have he : {p : BrownianPath | ∃ u ≤ s, β ≤ p u} = {p : BrownianPath | β ≤ ⨆ u : Iic s, p u} := by
    ext p
    constructor
    · rintro ⟨u,hu,hβ⟩
      exact hβ.trans (le_ciSup (brownianPath_Iic_bddAbove p s) ⟨u,hu⟩)
    · intro hβ
      obtain ⟨u,hu⟩ := brownianPath_runningMaximum_attained p s
      grind
  exact he ▸ measurableSet_le measurable_const (measurable_brownianPath_runningMaximum s)

/-- First passage capped at a finite horizon, with a literal terminal point ensuring nonemptiness. -/
def cappedBrownianFirstPassage (β : ℝ) (T : ℝ≥0) (p : BrownianPath) : ℝ≥0 :=
  sInf ({u : ℝ≥0 | u ≤ T ∧ β ≤ p u} ∪ {T})

/-- The capped hit is bounded by its terminal horizon. -/
theorem cappedBrownianFirstPassage_le (β : ℝ) (T : ℝ≥0) (p : BrownianPath) :
    cappedBrownianFirstPassage β T p ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Or.inr (mem_singleton T))

/-- The capped first passage belongs to the compact hitting set or is the terminal horizon. -/
theorem cappedBrownianFirstPassage_mem (β : ℝ) (T : ℝ≥0) (p : BrownianPath) :
    (cappedBrownianFirstPassage β T p ≤ T ∧ β ≤ p (cappedBrownianFirstPassage β T p)) ∨
      cappedBrownianFirstPassage β T p = T := by
  exact ((isClosed_Iic.inter (isClosed_le continuous_const p.continuous)).union isClosed_singleton).csInf_mem ⟨T,Or.inr (mem_singleton T)⟩ (OrderBot.bddBelow _)

/-- Capped hitting sublevels are exactly compact crossing events before the horizon. -/
theorem cappedBrownianFirstPassage_le_iff (β : ℝ) (T s : ℝ≥0) (p : BrownianPath) :
    cappedBrownianFirstPassage β T p ≤ s ↔ T ≤ s ∨ ∃ u ≤ s, u ≤ T ∧ β ≤ p u := by
  constructor
  · intro hs
    rcases cappedBrownianFirstPassage_mem β T p with hhit | hT
    · grind
    · grind
  · rintro (hT | ⟨u,hus,huT,hβ⟩)
    · exact (cappedBrownianFirstPassage_le β T p).trans hT
    · exact (csInf_le (s := {u : ℝ≥0 | u ≤ T ∧ β ≤ p u} ∪ {T}) (OrderBot.bddBelow _) (Or.inl ⟨huT,hβ⟩)).trans hus

/-- Capped first passage is a stopping time of the raw natural Brownian filtration. -/
theorem cappedBrownianFirstPassage_isStoppingTime (β : ℝ) (T : ℝ≥0) :
    IsStoppingTime (brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval)
      (fun p => cappedBrownianFirstPassage β T p) := by
  intro s
  conv => rhs; equals if T ≤ s then univ else {p : BrownianPath | ∃ u ≤ s, β ≤ p u} =>
    ext p
    simp only [WithTop.coe_le_coe,cappedBrownianFirstPassage_le_iff]
    by_cases hTs : T ≤ s
    · simp [hTs]
    · simp only [hTs,mem_ofPred_eq,false_or]
      grind
  split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_brownianPath_crossing s β
/-- Before the cap, a path starting strictly below the barrier hits it without overshoot. -/
theorem cappedBrownianFirstPassage_value (β : ℝ) (T : ℝ≥0) (p : BrownianPath)
    (h0 : p 0 < β) (hτ : cappedBrownianFirstPassage β T p < T) :
    p (cappedBrownianFirstPassage β T p) = β := by
  obtain ⟨u,hu,hpu⟩ := intermediate_value_Icc (a := (0 : ℝ≥0)) (b := cappedBrownianFirstPassage β T p)
    (f := fun v : ℝ≥0 => p v) zero_le p.continuous.continuousOn ⟨h0.le,(by
      rcases cappedBrownianFirstPassage_mem β T p with h | h
      · exact h.2
      · exact (hτ.ne h).elim)⟩
  simpa [le_antisymm hu.2 (csInf_le (s := {u : ℝ≥0 | u ≤ T ∧ β ≤ p u} ∪ {T})
    (OrderBot.bddBelow _) (Or.inl ⟨hu.2.trans (cappedBrownianFirstPassage_le β T p),hpu ▸ le_rfl⟩))] using hpu

/-- A strict terminal crossing forces the capped hit strictly before the cap. -/
theorem cappedBrownianFirstPassage_lt_of_terminal (β : ℝ) (T : ℝ≥0)
    (p : BrownianPath) (h0 : p 0 < β) (hT : β < p T) :
    cappedBrownianFirstPassage β T p < T := by
  obtain ⟨u,hu,hpu⟩ := intermediate_value_Icc (a := (0 : ℝ≥0)) (b := T)
    (f := fun v : ℝ≥0 => p v) zero_le p.continuous.continuousOn ⟨h0.le,hT.le⟩
  exact lt_of_le_of_lt (csInf_le
    (OrderBot.bddBelow _) (Or.inl ⟨hu.2,hpu ▸ le_rfl⟩)) (lt_of_le_of_ne hu.2 (by intro he; grind))

/-- The finite stopping time itself is measurable for its stopped sigma algebra. -/
theorem measurable_finite_stoppingTime_stopped {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (Φ : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime Φ (fun ω => τ ω)) :
    Measurable[hτ.measurableSpace] τ := by
  apply measurable_of_Iic
  intro s
  simpa only [preimage,mem_Iic,WithTop.coe_le_coe] using hτ.measurableSet_le' s

/-- A stopping-time observable and the full continuous future path are independent. -/
theorem brownianPath_bounded_restart_indepFun {E : Type*} [MeasurableSpace E]
    (P : Measure BrownianPath) (hB : IsBrownianReal (fun t p => p t) P)
    (τ : BrownianPath → ℝ≥0)
    (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval) (fun p => τ p))
    (T : ℝ≥0) (hτT : ∀ p, τ p ≤ T) (X : BrownianPath → E)
    (hX : Measurable[hτ.measurableSpace] X) :
    IndepFun X (fun p => brownianShiftPath (τ p) p) P := by
  /- The full continuous future path is independent of the raw stopped sigma algebra. -/
  have brownianPath_bounded_restart_indep :
      Indep hτ.measurableSpace (MeasurableSpace.comap (fun p => brownianShiftPath (τ p) p)
        inferInstance) P := by
    rw [brownianPath_measurableSpace_eq_comap,MeasurableSpace.comap_comp]
    exact brownian_bounded_stopped_process_indep hB ContinuousMap.measurable_eval
      measurable_brownianPath_evaluation τ hτ T hτT
  apply (Indep_iff _ _ P).mpr
  intro A S hA hS
  exact (Indep_iff _ _ P).mp (brownianPath_bounded_restart_indep)
    A S (hX.comap_le A hA) hS

/-- The joint law of a stopped observable and the future path factors into its actual marginal laws. -/
theorem brownianPath_bounded_restart_joint_map {E : Type*} [MeasurableSpace E]
    (P : Measure BrownianPath) (hB : IsBrownianReal (fun t p => p t) P)
    (τ : BrownianPath → ℝ≥0)
    (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval) (fun p => τ p))
    (T : ℝ≥0) (hτT : ∀ p, τ p ≤ T) (X : BrownianPath → E)
    (hX : Measurable[hτ.measurableSpace] X) :
    P.map (fun p => (X p,brownianShiftPath (τ p) p)) = (P.map X).prod P := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmτ := measurable_finite_brownian_stoppingTime _ τ hτ
  have hmV : Measurable (fun p => brownianShiftPath (τ p) p) :=
    continuous_brownianShiftPath.measurable.comp (hmτ.prodMk measurable_id)
  rw [(brownianPath_bounded_restart_indepFun P hB τ hτ T hτT X hX).map_prod_eq_prod_map_map
    (hX.mono hτ.measurableSpace_le le_rfl).aemeasurable hmV.aemeasurable,
    brownianPath_bounded_restart_map P hB τ hτ T hτT]
/-- Centered Brownian motion is symmetric as an actual continuous-path law. -/
theorem brownianPath_neg_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) : P.map (fun p => -p) = P := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  apply brownianPath_measure_eq_of_process_map_eq
  rw [Measure.map_map (Measurable.of_eval (fun t => ContinuousMap.measurable_eval t)) measurable_neg]
  apply (map_eq_iff_forall_finset_map_restrict_eq
    (Measurable.of_eval (fun t => (ContinuousMap.measurable_eval t).neg)).aemeasurable
    (Measurable.of_eval ContinuousMap.measurable_eval).aemeasurable).mpr
  intro I
  exact (hB.neg.hasLaw I).map_eq.trans (hB.hasLaw I).map_eq.symm

/-- A stopped observable cannot distinguish the future path from its negative. -/
theorem brownianPath_bounded_restart_joint_neg {E : Type*} [MeasurableSpace E]
    (P : Measure BrownianPath) (hB : IsBrownianReal (fun t p => p t) P)
    (τ : BrownianPath → ℝ≥0)
    (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval) (fun p => τ p))
    (T : ℝ≥0) (hτT : ∀ p, τ p ≤ T) (X : BrownianPath → E)
    (hX : Measurable[hτ.measurableSpace] X) :
    P.map (fun p => (X p,brownianShiftPath (τ p) p)) =
      P.map (fun p => (X p,-brownianShiftPath (τ p) p)) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmτ := measurable_finite_brownian_stoppingTime _ τ hτ
  have hmV : Measurable (fun p => brownianShiftPath (τ p) p) :=
    continuous_brownianShiftPath.measurable.comp (hmτ.prodMk measurable_id)
  have he := (brownianPath_bounded_restart_indepFun P hB τ hτ T hτT X hX).neg_right.map_prod_eq_prod_map_map
    (hX.mono hτ.measurableSpace_le le_rfl).aemeasurable hmV.neg.aemeasurable
  simp only [Pi.neg_apply,Pi.neg_def] at he
  conv at he => rhs; rhs; equals P =>
    have he := (Measure.map_map (μ := P) measurable_neg hmV).symm
    rw [brownianPath_bounded_restart_map P hB τ hτ T hτT,brownianPath_neg_map P hB] at he
    simpa only [Function.comp_def] using he
  exact (brownianPath_bounded_restart_joint_map P hB τ hτ T hτT X hX).trans he.symm

/-- Evaluating a future path at the random remaining horizon preserves its sign symmetry. -/
theorem brownianPath_bounded_restart_remaining_sign (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (τ : BrownianPath → ℝ≥0)
    (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval) (fun p => τ p))
    (T : ℝ≥0) (hτT : ∀ p, τ p ≤ T) :
    P {p | τ p < T ∧ 0 < brownianShiftPath (τ p) p (T-τ p)} =
      P {p | τ p < T ∧ brownianShiftPath (τ p) p (T-τ p) < 0} := by
  have hmτ := measurable_finite_brownian_stoppingTime _ τ hτ
  have hmV : Measurable (fun p => brownianShiftPath (τ p) p) :=
    continuous_brownianShiftPath.measurable.comp (hmτ.prodMk measurable_id)
  let S : Set (ℝ≥0 × BrownianPath) := {z | z.1 < T ∧ 0 < z.2 (T-z.1)}
  have hS : MeasurableSet S := by
    apply (measurableSet_lt measurable_fst measurable_const).inter
    exact measurableSet_lt measurable_const (measurable_brownianPath_evaluation.comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd))
  have he := congrArg (· S)
    (brownianPath_bounded_restart_joint_neg P hB τ hτ T hτT τ
      (measurable_finite_stoppingTime_stopped _ τ hτ))
  rw [Measure.map_apply (hmτ.prodMk hmV) hS,
    Measure.map_apply (show Measurable (fun p => (τ p,-brownianShiftPath (τ p) p)) from hmτ.prodMk hmV.neg) hS] at he
  simpa [S,preimage,mem_ofPred_eq,ContinuousMap.neg_apply,neg_pos] using he

/-- Reflection at the first hit exchanges strict terminal positions above and below the barrier. -/
theorem brownianPath_firstHit_terminal_reflection (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β) (T : ℝ≥0) :
    P {p | β < p T} =
      P {p | cappedBrownianFirstPassage β T p < T ∧ p T < β} := by
  let τ := cappedBrownianFirstPassage β T
  have hlower : {p : BrownianPath | τ p < T ∧ brownianShiftPath (τ p) p (T-τ p) < 0}
      =ᵐ[P] {p | τ p < T ∧ p T < β} := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
    by_cases hτ : τ p < T
    · apply propext
      dsimp [brownianShiftPath]
      rw [add_tsub_cancel_of_le (cappedBrownianFirstPassage_le β T p),
        cappedBrownianFirstPassage_value β T p (hp ▸ hβ) hτ,sub_neg]
    · simp [hτ,false_and]
  refine (measure_congr ?_).symm.trans ((brownianPath_bounded_restart_remaining_sign P hB τ
    (cappedBrownianFirstPassage_isStoppingTime β T) T (cappedBrownianFirstPassage_le β T)).trans (measure_congr hlower))
  filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
  have h0 := hp ▸ hβ
  have hv (hτ : τ p < T) : brownianShiftPath (τ p) p (T-τ p) = p T-β := by
    dsimp [brownianShiftPath]
    rw [add_tsub_cancel_of_le (cappedBrownianFirstPassage_le β T p),
      cappedBrownianFirstPassage_value β T p h0 hτ]
  apply propext
  constructor
  · grind
  · intro h; have hτ := cappedBrownianFirstPassage_lt_of_terminal β T p h0 h
    grind
/-- A nondegenerate Brownian time marginal has no atom at any barrier. -/
theorem brownianPath_terminal_ne_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (T : ℝ≥0) (hT : T ≠ 0) (β : ℝ) :
    ∀ᵐ p ∂P, p T ≠ β := by
  let _ := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) hT
  have he : P {p | p T = β} = 0 := by
    have he := (hB.hasLaw_eval T).measure_eq
      (show MeasurableSet {x : ℝ | x = β} from measurableSet_singleton β)
    exact he.trans (measure_singleton β)
  apply ae_iff.mpr
  simpa using he

/-- Crossing by the terminal horizon differs from crossing before it only on an endpoint atom. -/
theorem brownianPath_crossing_ae_firstHit (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) :
    {p : BrownianPath | ∃ u ≤ T, β ≤ p u} =ᵐ[P]
      {p | cappedBrownianFirstPassage β T p < T} := by
  filter_upwards [hB.eval_zero_ae_eq_zero,brownianPath_terminal_ne_ae P hB T hT β] with p hp hn
  apply propext
  constructor
  · rintro ⟨u,hu,hβu⟩
    by_cases hτT : cappedBrownianFirstPassage β T p < T
    · exact hτT
    · exact cappedBrownianFirstPassage_lt_of_terminal β T p (hp ▸ hβ) (lt_of_le_of_ne ((le_antisymm hu ((le_antisymm (cappedBrownianFirstPassage_le β T p) (le_of_not_gt hτT)) ▸ (csInf_le (OrderBot.bddBelow _)
        (Or.inl ⟨hu,hβu⟩)))) ▸ hβu) hn.symm)
  · intro hτ
    refine ⟨_,(cappedBrownianFirstPassage_le β T p),?_⟩
    exact (cappedBrownianFirstPassage_value β T p (hp ▸ hβ) hτ).ge

/-- The reflection principle for the running maximum of the canonical continuous Brownian path. -/
theorem brownianPath_runningMaximum_reflection (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) :
    P {p | ∃ u ≤ T, β ≤ p u} = 2*P {p | β < p T} := by
  /- The capped first-hit event has twice the upper Gaussian terminal tail. -/
  have brownianPath_firstHit_probability :
      P {p | cappedBrownianFirstPassage β T p < T} = 2*P {p | β < p T} := by
    let τ := cappedBrownianFirstPassage β T
    have hu : {p : BrownianPath | τ p < T} =ᵐ[P]
        ({p | β < p T} ∪ {p | τ p < T ∧ p T < β}) := by
      filter_upwards [hB.eval_zero_ae_eq_zero,brownianPath_terminal_ne_ae P hB T hT β] with p hp hn
      apply propext
      constructor
      · grind
      · rintro (hgt | ⟨hτ,_⟩)
        · exact cappedBrownianFirstPassage_lt_of_terminal β T p (hp ▸ hβ) hgt
        · exact hτ
    have hd : Disjoint {p : BrownianPath | β < p T} {p | τ p < T ∧ p T < β} := by
      apply disjoint_left.mpr
      intro p hup hlo
      exact (hup.trans hlo.2).false
    rw [measure_congr hu,measure_union hd
      ((measurableSet_lt (measurable_finite_brownian_stoppingTime _ τ
        (cappedBrownianFirstPassage_isStoppingTime β T)) measurable_const).inter
        (measurableSet_lt (ContinuousMap.measurable_eval T) measurable_const)),
      ← brownianPath_firstHit_terminal_reflection P hB β hβ T,two_mul]
  exact measure_congr (brownianPath_crossing_ae_firstHit P hB β hβ T hT) ▸ brownianPath_firstHit_probability
/-- The barrier event is the closed sublevel of the compact running maximum. -/
theorem brownianPath_barrier_iff_runningMaximum (p : BrownianPath) (T : ℝ≥0) (β : ℝ) :
    (∀ u : ℝ≥0, u ≤ T → p u ≤ β) ↔ (⨆ u : Iic T, p u) ≤ β := by
  constructor
  · intro h
    exact ciSup_le (fun u => h u.1 u.2)
  · intro h u hu
    exact (le_ciSup (brownianPath_Iic_bddAbove p T) ⟨u,hu⟩).trans h

/-- The barrier event is measurable in the raw terminal history. -/
theorem measurableSet_brownianPath_barrier (T : ℝ≥0) (β : ℝ) :
    MeasurableSet[brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval T]
      {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} := by
  have he : {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} =
      {p | (⨆ u : Iic T, p u) ≤ β} := by
    ext p
    exact brownianPath_barrier_iff_runningMaximum p T β
  exact he ▸ measurableSet_le (measurable_brownianPath_runningMaximum T) measurable_const

/-- A strict maximum above the barrier is witnessed by a time in the compact interval. -/
theorem brownianPath_runningMaximum_gt_iff (p : BrownianPath) (T : ℝ≥0) (β : ℝ) :
    β < (⨆ u : Iic T, p u) ↔ ∃ u ≤ T, β < p u := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := brownianPath_runningMaximum_attained p T
    grind
  · rintro ⟨u,hu,hβ⟩
    exact hβ.trans_le (le_ciSup (brownianPath_Iic_bddAbove p T) ⟨u,hu⟩)

/-- The strict crossing event is measurable in the raw terminal history. -/
theorem measurableSet_brownianPath_strict_crossing (T : ℝ≥0) (β : ℝ) :
    MeasurableSet[brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval T]
      {p : BrownianPath | ∃ u ≤ T, β < p u} := by
  have he : {p : BrownianPath | ∃ u ≤ T, β < p u} = {p | β < (⨆ u : Iic T, p u)} := by
    ext p
    exact (brownianPath_runningMaximum_gt_iff p T β).symm
  exact he ▸ measurableSet_lt measurable_const (measurable_brownianPath_runningMaximum T)

/-!
# Reflection and the zero-drift barrier probability

The dyadic restart and capped first-hit reflection are supplied by `FirstPassage`.
This module transports their continuous-path identities to the arbitrary sample
space of `DOZZ.brownian_zeroDrift_barrier_bound`. A countable dense evaluation
embedding supplies almost-everywhere measurability without strengthening the
Brownian hypotheses.

Positive running-maximum levels have no atoms. The reflected endpoint interval is
then evaluated with the centered Gaussian density, scaled by its standard
deviation, in the literal half-normal normalization of the statement.
-/

/-- Countably many dense evaluations detect almost-everywhere measurability of continuous paths. -/
theorem aemeasurable_brownianPath_of_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → BrownianPath}
    (hX : ∀ t, AEMeasurable (X · t) P) : AEMeasurable X P := by
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense (ℝ≥0)
  let _ := hDc.to_subtype
  let E : BrownianPath → (D → ℝ) := fun p t => p t.1
  have hmE : Measurable E := Measurable.of_eval (ContinuousMap.measurable_eval ·.1)
  apply (hmE.measurableEmbedding (by
    intro p q hpq
    apply ContinuousMap.ext
    exact congrFun (hDd.denseRange_val.equalizer p.continuous q.continuous hpq))).aemeasurable_comp_iff.mp
  measurability

/-- Pack a sample path into `BrownianPath`, using the zero path off the continuous samples. -/
def brownianContinuousPath {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (ω : Ω) : BrownianPath := ContinuousMap.mkD (fun t => B t ω) 0

/-- The packed continuous path agrees at every time on one common almost-everywhere event. -/
theorem brownianContinuousPath_eval_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ t, brownianContinuousPath B ω t = B t ω := by
  filter_upwards [hB.cont] with ω hω t
  exact ContinuousMap.mkD_apply_of_continuous hω

/-- No pointwise measurability premise is needed to push an arbitrary Brownian motion onto paths. -/
theorem aemeasurable_brownianContinuousPath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    AEMeasurable (brownianContinuousPath B) P := by
  apply aemeasurable_brownianPath_of_eval
  intro t
  exact (hB.hasLaw_eval t).aemeasurable.congr
    ((brownianContinuousPath_eval_ae hB).mono (fun ω hω => (hω t).symm))

/-- The actual continuous-path pushforward of an arbitrary Brownian motion is Brownian. -/
theorem brownianContinuousPath_isBrownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsBrownianReal (fun t p => p t) (P.map (brownianContinuousPath B)) := by
  refine ⟨⟨?_⟩,ae_of_all _ (fun p => p.continuous)⟩
  intro I
  refine ⟨((Finset.measurable_restrict I).comp
    (Measurable.of_eval ContinuousMap.measurable_eval)).aemeasurable,?_⟩
  exact (AEMeasurable.map_map_of_aemeasurable (μ := P) ((Finset.measurable_restrict I).comp
    (Measurable.of_eval (fun t => ContinuousMap.measurable_eval t))).aemeasurable (aemeasurable_brownianContinuousPath hB)).trans ((Measure.map_congr (by
    filter_upwards [brownianContinuousPath_eval_ae hB] with ω hω
    exact funext (hω ·.1))).trans (hB.hasLaw I).map_eq)
/-- The running-maximum reflection principle on an arbitrary sample space. -/
theorem brownian_runningMaximum_reflection {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (β : ℝ) (hβ : 0 < β) (T : ℝ≥0) (hT : T ≠ 0) :
    P {ω | ∃ u ≤ T, β ≤ B u ω} = 2*P {ω | β < B T ω} := by
  let X := brownianContinuousPath B
  have hm : AEMeasurable X P := aemeasurable_brownianContinuousPath hB
  trans (P.map X) {p | ∃ u ≤ T, β ≤ p u}
  · rw [Measure.map_apply_of_aemeasurable hm
      ((brownianRawFiltration _ (fun t => ContinuousMap.measurable_eval t)).le T _
        (measurableSet_brownianPath_crossing T β))]
    apply measure_congr
    filter_upwards [brownianContinuousPath_eval_ae hB] with ω hω
    apply propext
    simp only [mem_ofPred_eq,mem_preimage,X,hω]
  rw [brownianPath_runningMaximum_reflection _ (brownianContinuousPath_isBrownian hB) β hβ T hT, show (P.map X) {p | β < p T} = P {ω | β < B T ω} by
    rw [Measure.map_apply_of_aemeasurable hm
      (measurableSet_lt measurable_const (ContinuousMap.measurable_eval T))]
    apply measure_congr
    filter_upwards [brownianContinuousPath_eval_ae hB] with ω hω
    simp only [mem_ofPred_eq,mem_preimage,X,hω]]
/-- Positive reciprocal offsets exhaust a strict real inequality. -/
theorem lt_iff_exists_reciprocal_offset (a b : ℝ) :
    a < b ↔ ∃ n : ℕ, a+1/(n+1) ≤ b := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    exact ⟨n,by linarith⟩
  · rintro ⟨n,hn⟩
    have hp : 0 < 1/((n : ℝ)+1) := by positivity
    linarith

/-- The strict crossing version of the continuous-path running-maximum reflection principle. -/
theorem brownianPath_strict_runningMaximum_reflection (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) :
    P {p | ∃ u ≤ T, β < p u} = 2*P {p | β < p T} := by
  let b : ℕ → ℝ := fun n => β+1/(n+1)
  have hb : Antitone b := antitone_const.add (by
      intro n m hnm
      apply one_div_le_one_div_of_le
      · positivity
      · gcongr)
  have ht : Monotone (fun n => {p : BrownianPath | b n < p T}) := by
    intro n m hnm p h
    exact (hb hnm).trans_lt h
  conv_lhs => rhs; equals ⋃ n, {p | ∃ u ≤ T, b n ≤ p u} =>
    ext p
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨u,hu,hβu⟩
      obtain ⟨n,hn⟩ := (lt_iff_exists_reciprocal_offset β _).mp hβu
      grind
    · rintro ⟨n,u,hu,hn⟩
      exact ⟨u,hu,(lt_iff_exists_reciprocal_offset β _).mpr ⟨n,hn⟩⟩
  rw [(Monotone.measure_iUnion (by
    intro n m hnm p
    rintro ⟨u,hu,h⟩
    exact ⟨u,hu,(hb hnm).trans h⟩))]
  conv_rhs => rhs; rhs; equals ⋃ n, {p | b n < p T} =>
    ext p
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact ⟨n,by linarith⟩
    · rintro ⟨n,hn⟩
      have hp : 0 < 1/((n : ℝ)+1) := by positivity
      linarith
  rw [ht.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_congr
  intro n
  exact brownianPath_runningMaximum_reflection P hB _ (by positivity) T hT

/-- The barrier probability equals the probability that the terminal normal lies in a symmetric interval. -/
theorem brownianPath_barrier_probability_interval (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) :
    P {p | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} = P {p | p T ∈ Icc (-β) β} := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  conv_rhs => rhs; equals ({p | p T < -β} ∪ {p | β < p T})ᶜ =>
    ext p
    simp only [mem_ofPred_eq,mem_Icc,mem_compl_iff,mem_union,not_or,not_lt]
  rw [measure_compl
    ((measurableSet_lt (ContinuousMap.measurable_eval T) measurable_const).union
      (measurableSet_lt measurable_const (ContinuousMap.measurable_eval T))) (measure_ne_top _ _),
    measure_univ, measure_union (by
    apply disjoint_left.mpr
    intro p hl hu
    have hh := hu.trans hl
    linarith) (measurableSet_lt measurable_const (ContinuousMap.measurable_eval T)), show P {p | p T < -β} = P {p | β < p T} by
    have he := Measure.map_apply (μ := P) measurable_neg (measurableSet_lt (ContinuousMap.measurable_eval T) (measurable_const (a := -β)))
    rw [brownianPath_neg_map P hB] at he
    simpa using he,
    ← two_mul]
  /- The continuous-path barrier probability is the complement of twice a Gaussian upper tail. -/
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  conv_lhs => arg 2; equals {p : BrownianPath | ∃ u ≤ T, β < p u}ᶜ =>
    ext p
    simp only [mem_ofPred_eq,mem_compl_iff,not_exists,not_and,not_lt]
  rw [measure_compl
    ((brownianRawFiltration _ ContinuousMap.measurable_eval).le T _
      (measurableSet_brownianPath_strict_crossing T β)) (measure_ne_top _ _),
    measure_univ, brownianPath_strict_runningMaximum_reflection P hB β hβ T hT]

/-- The normalization from the two half-normal integrals equals the coefficient of
`DOZZ.brownian_zeroDrift_barrier_bound`. -/
theorem brownian_gaussian_normalization :
    2*(Real.sqrt (2*Real.pi))⁻¹ = Real.sqrt (2/Real.pi) := by
  rw [Real.sqrt_div (by norm_num),Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  grind

/-- The centered standard Gaussian mass of a symmetric interval is the half-normal integral. -/
theorem gaussianReal_symmetric_interval (a : ℝ) (ha : 0 ≤ a) :
    gaussianReal 0 1 (Icc (-a) a) =
      ENNReal.ofReal (Real.sqrt (2/Real.pi)*∫ x in Icc (0 : ℝ) a, Real.exp (-x^2/2)) := by
  let f : ℝ → ℝ := fun x => Real.exp (-x^2/2)
  have hf : Continuous f := by fun_prop
  rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [show gaussianPDFReal 0 1 = ((Real.sqrt (2*Real.pi))⁻¹*f ·) by
    funext x
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,f],
    integral_const_mul]
  conv_lhs => rhs; rhs; equals 2*∫ x in Icc 0 a, f x =>
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ 0)
      (hf.intervalIntegrable 0 a), show (∫ x in (-a)..0, f x) = ∫ x in (0 : ℝ)..a, f x by
      simpa only [f,neg_sq,neg_zero] using (intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := a)).symm,
      two_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
  congr 1
  rw [← mul_assoc,mul_comm _ 2,brownian_gaussian_normalization]

/-- Scaling by the standard deviation converts a centered Gaussian interval to variance one. -/
theorem gaussianReal_interval_scale (T : ℝ≥0) (hT : T ≠ 0) (β : ℝ) :
    gaussianReal 0 T (Icc (-β) β) =
      gaussianReal 0 1 (Icc (-(β/Real.sqrt T)) (β/Real.sqrt T)) := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT))
  have hv : (NNReal.mk ((Real.sqrt (T : ℝ))^2) (sq_nonneg _) : ℝ≥0) = T := by
    apply NNReal.eq_iff.mpr
    exact Real.sq_sqrt T.coe_nonneg
  have he := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (T : ℝ))
  simp only [mul_zero,mul_one,hv] at he
  rw [← he,Measure.map_apply (show Measurable (fun x : ℝ => Real.sqrt (T : ℝ)*x) from measurable_const.mul measurable_id) measurableSet_Icc]
  congr 1
  ext x
  simp [mem_preimage, mem_Icc, mul_comm, ← div_le_iff₀ hs, ← le_div_iff₀ hs, neg_div]

/-- The normal interval probability in the integral normalization of
`DOZZ.brownian_zeroDrift_barrier_bound`. -/
theorem gaussianReal_barrier_integral (T : ℝ≥0) (hT : T ≠ 0) (β : ℝ) (hβ : 0 ≤ β) :
    gaussianReal 0 T (Icc (-β) β) =
      ENNReal.ofReal (Real.sqrt (2/Real.pi)*
        ∫ x in Icc 0 (β/Real.sqrt T), Real.exp (-x^2/2)) := by
  exact gaussianReal_interval_scale T hT β ▸ gaussianReal_symmetric_interval _ (div_nonneg hβ (Real.sqrt_nonneg _))

/-- The standard half-normal integral is bounded by the interval length. -/
theorem integral_halfGaussian_le (a : ℝ) (ha : 0 ≤ a) :
    (∫ x in Icc 0 a, Real.exp (-x^2/2)) ≤ a := by
  calc
    _ ≤ ∫ x in Icc (0 : ℝ) a, (1 : ℝ) := by
      apply setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop)) (integrableOn_const (measure_Icc_lt_top).ne) measurableSet_Icc
      intro x hx
      simpa using div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)
    _ = a := by simp [ha]
/-- The running maximum has no positive atom; the closed and open reflection tails agree. -/
theorem brownianPath_runningMaximum_atom_zero (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) :
    P {p | (⨆ u : Iic T, p u) = β} = 0 := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let M : BrownianPath → ℝ := fun p => ⨆ u : Iic T, p u
  have hgt : {p : BrownianPath | β < M p} = {p | ∃ u ≤ T, β < p u} := by
    ext p
    exact brownianPath_runningMaximum_gt_iff p T β
  conv_lhs => rhs; equals {p | β ≤ M p} \ {p | β < M p} =>
    ext p
    simpa using ⟨fun h => ⟨h.ge,h.le⟩,fun h => le_antisymm h.2 h.1⟩
  rw [measure_sdiff (by
    intro p h
    change β ≤ M p
    change β < M p at h
    exact h.le) (measurableSet_lt measurable_const ((measurable_brownianPath_runningMaximum T).mono
    ((brownianRawFiltration _ ContinuousMap.measurable_eval).le T) le_rfl)).nullMeasurableSet
    (measure_ne_top _ _)]
  conv_lhs => lhs; rhs; equals {p | ∃ u ≤ T, β ≤ p u} =>
    ext p
    constructor
    · intro h
      obtain ⟨u,hu⟩ := brownianPath_runningMaximum_attained p T
      grind
    · rintro ⟨u,hu,h⟩
      exact h.trans (le_ciSup (brownianPath_Iic_bddAbove p T) ⟨u,hu⟩)
  rw [hgt, brownianPath_runningMaximum_reflection P hB β hβ T hT,
    brownianPath_strict_runningMaximum_reflection P hB β hβ T hT, tsub_self]

/-- Proof of `DOZZ.brownian_zeroDrift_barrier_bound`. -/
theorem brownian_zeroDrift_barrier_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : ProbabilityTheory.IsBrownianReal B P) (β t : ℝ)
    (hβ : 0 < β) (ht : 0 < t) :
    P {ω | ∀ u : ℝ≥0, u ≤ t → B u ω ≤ β} =
        ENNReal.ofReal (Real.sqrt (2 / Real.pi) *
          ∫ u in Set.Icc 0 (β / Real.sqrt t), Real.exp (-u ^ 2 / 2)) ∧
      P {ω | ∀ u : ℝ≥0, u ≤ t → B u ω ≤ β} ≤
        ENNReal.ofReal (Real.sqrt (2 / Real.pi) * β / Real.sqrt t) := by
  let T : ℝ≥0 := ⟨t,ht.le⟩
  have hT : T ≠ 0 := by
    intro he
    have ht0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) he
    exact ht.ne' ht0
  have htime (u : ℝ≥0) : u ≤ t ↔ u ≤ T := Iff.rfl
  have he : P {ω | ∀ u : ℝ≥0, u ≤ t → B u ω ≤ β} =
      ENNReal.ofReal (Real.sqrt (2/Real.pi)*
        ∫ x in Icc 0 (β/Real.sqrt t), Real.exp (-x^2/2)) := by
    /- Transport the barrier probability to the centered Gaussian endpoint law without extra hypotheses. -/
    conv_lhs => arg 2; equals {ω | ∀ u : ℝ≥0, u ≤ T → B u ω ≤ β} =>
      ext ω
      simp only [mem_ofPred_eq,htime]
    conv_lhs => equals gaussianReal 0 T (Icc (-β) β) =>
      let X := brownianContinuousPath B
      have hm : AEMeasurable X P := aemeasurable_brownianContinuousPath hB
      have hcross : P {ω | ∀ u : ℝ≥0, u ≤ T → B u ω ≤ β} =
          (P.map X) {p | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} := by
        rw [Measure.map_apply_of_aemeasurable hm
          ((brownianRawFiltration _ (fun t => ContinuousMap.measurable_eval t)).le T _
            (measurableSet_brownianPath_barrier T β))]
        apply measure_congr
        filter_upwards [brownianContinuousPath_eval_ae hB] with ω hω
        apply propext
        simp only [mem_ofPred_eq,mem_preimage,X,hω]
      rw [hcross,brownianPath_barrier_probability_interval _ (brownianContinuousPath_isBrownian hB) β hβ T hT]
      exact ((brownianContinuousPath_isBrownian hB).hasLaw_eval T).measure_eq measurableSet_Icc
    exact gaussianReal_barrier_integral T hT β hβ.le
  refine ⟨he,?_⟩
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (integral_halfGaussian_le _ (by positivity)) (Real.sqrt_nonneg _)) ?_
  ring

/-!
# Gaussian endpoint estimates and drifted maximum upper bounds

Independent Gaussian increments give the exponential moment of any weighted
pair of ordered Brownian values. Applying this moment to the kink and terminal
constraints proves both piecewise-drift bounds directly.

A capped hit of a drifted continuous path is a genuine stopping time of the raw
Brownian history. Bounded optional stopping then bounds its crossing probability;
countable horizon exhaustion gives the sharp all-time exponential upper bound.
That bound is also valid at level zero and on arbitrary Brownian sample spaces.
The matching lower bound required by the maximum-tail estimate remains separate.
-/

/-- Every linear combination of a Brownian value and a later independent increment has its Gaussian law. -/
theorem brownian_twoTime_linear_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (s d : ℝ≥0) (a b : ℝ) :
    HasLaw (fun ω => a*B s ω+b*(B (s+d) ω-B s ω))
      (gaussianReal 0 (NNReal.mk (a^2) (sq_nonneg _)*s+NNReal.mk (b^2) (sq_nonneg _)*d)) P := by
  have hx := gaussianReal_const_mul (hB.hasLaw_eval s) a
  have hy := gaussianReal_const_mul ((hB.shift s).hasLaw_eval d) b
  simp only [mul_zero] at hx hy
  refine ⟨hx.aemeasurable.add hy.aemeasurable,?_⟩
  simpa [Pi.add_def,Pi.add_apply,zero_add] using gaussianReal_add_gaussianReal_of_indepFun (by
    simpa only [Function.comp_def] using
      ((hB.indepFun_shift s).comp (measurable_pi_apply d)
        (measurable_pi_apply (⟨s,le_rfl⟩ : Iic s))).symm.comp
        (by fun_prop) (by fun_prop)) hx hy

/-- A measurable exponential test bounds any event on which its exponent has a lower bound. -/
theorem brownian_exp_event_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable (fun ω => Real.exp (X ω)) P)
    (A : Set Ω) (c : ℝ) (hA : ∀ ω ∈ A, c ≤ X ω) :
    P A ≤ ENNReal.ofReal (Real.exp (-c)*(∫ ω, Real.exp (X ω) ∂P)) := by
  trans ENNReal.ofReal (P.real {ω | c ≤ X ω})
  · exact le_of_le_of_eq (measure_mono hA) (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  apply ENNReal.ofReal_le_ofReal
  simpa [mgf,one_mul,neg_mul] using measure_ge_le_exp_mul_mgf (t := 1) c (by norm_num)
    (by simpa using hX)
/-- The exponential moment of a weighted value at two ordered times. -/
theorem brownian_weighted_twoTime_exp_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (s r : ℝ≥0) (hsr : s ≤ r) (a b : ℝ) :
    (∫ ω, Real.exp (a*B s ω+b*B r ω) ∂P) =
      Real.exp (((a+b)^2*s+b^2*(r-s))/2) := by
  /- The two-time Gaussian exponential has a literal quadratic variance. -/
  have brownian_twoTime_exp_integral (s d : ℝ≥0) (a b : ℝ) :
      (∫ ω, Real.exp (a*B s ω+b*(B (s+d) ω-B s ω)) ∂P) =
        Real.exp ((a^2*s+b^2*d)/2) := by
    simpa only [mgf,one_mul,one_pow,mul_one,zero_mul,zero_add,
      NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mk] using mgf_gaussianReal (brownian_twoTime_linear_hasLaw hB s d a b) 1
  have he (ω : Ω) : a*B s ω+b*B r ω =
      (a+b)*B s ω+b*(B (s+(r-s)) ω-B s ω) := by
    rw [add_tsub_cancel_of_le hsr]
    ring
  simp_rw [he]
  rw [brownian_twoTime_exp_integral s _ _ b,NNReal.coe_sub hsr]

/-- Endpoint Chernoff bound for any event with a weighted two-time upper constraint. -/
theorem brownian_weighted_twoTime_event_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (s r : ℝ≥0) (hsr : s ≤ r) (a b c : ℝ) (A : Set Ω)
    (hA : ∀ ω ∈ A, a*B s ω+b*B r ω ≤ c) :
    P A ≤ ENNReal.ofReal (Real.exp (c+((a+b)^2*s+b^2*(r-s))/2)) := by
  /- Integrability of the weighted two-time exponential. -/
  have brownian_weighted_twoTime_exp_integrable (a b : ℝ) :
      Integrable (fun ω => Real.exp (a*B s ω+b*B r ω)) P := by
    have brownian_twoTime_exp_integrable (s d : ℝ≥0) (a b : ℝ) :
        Integrable (fun ω => Real.exp (a*B s ω+b*(B (s+d) ω-B s ω))) P := by
      simpa [one_mul,Function.comp_def] using (brownian_twoTime_linear_hasLaw hB s d a b).integrable_comp
        (integrable_exp_mul_gaussianReal
          1)
    have he : (fun ω => Real.exp (a*B s ω+b*B r ω)) =
        (fun ω => Real.exp ((a+b)*B s ω+b*(B (s+(r-s)) ω-B s ω))) := by
      funext ω
      rw [add_tsub_cancel_of_le hsr]
      congr 1
      ring
    exact he ▸ brownian_twoTime_exp_integrable s _ _ b
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have he := brownian_exp_event_bound
    (brownian_weighted_twoTime_exp_integrable (-a) (-b)) A (-c)
    (fun ω hω => by grind)
  rw [brownian_weighted_twoTime_exp_integral hB s r hsr _ _,← Real.exp_add] at he
  convert he using 1
  congr 2
  ring

/-- An endpoint alone gives the constant-drift Gaussian Chernoff estimate. -/
theorem brownian_terminal_event_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (r : ℝ≥0) (a c : ℝ) (A : Set Ω) (hA : ∀ ω ∈ A, a*B r ω ≤ c) :
    P A ≤ ENNReal.ofReal (Real.exp (c+a^2*r/2)) := by
  have he := brownian_weighted_twoTime_event_bound hB 0 r (zero_le) 0 a c A
    (by simpa using hA)
  grind
/-! ## Drift translation and capped stopping times -/

/-- Add a deterministic linear drift to a literal continuous Brownian path. -/
def brownianDriftPath (δ : ℝ) (p : BrownianPath) : BrownianPath :=
  ⟨fun t => p t+δ*(t : ℝ),p.continuous.add (continuous_const.mul NNReal.continuous_coe)⟩

/-- Drift translation is jointly continuous in the path and in its scalar drift. -/
theorem continuous_brownianDriftPath :
    Continuous (fun z : ℝ × BrownianPath => brownianDriftPath z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ℝ × BrownianPath) × ℝ≥0 => z.1.2 z.2+z.1.1*z.2)
  fun_prop

/-- Deterministic drift translation preserves measurability in each raw history sigma algebra. -/
theorem measurable_brownianDriftPath_history (δ : ℝ) (s : ℝ≥0) :
    Measurable[brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval s,
      brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval s] (brownianDriftPath δ) := by
  rw [measurable_iff_comap_le]
  conv_lhs => rhs; change (⨆ t : ℝ≥0, ⨆ (_ : t ≤ s), MeasurableSpace.comap (· t) inferInstance)
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro ht
  rw [MeasurableSpace.comap_comp]
  have hm : Measurable[brownianRawFiltration (fun t (p : BrownianPath) => p t)
      ContinuousMap.measurable_eval s] (· t) := by
    apply Measurable.of_comap_le
    exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  exact (hm.add_const (δ*t)).comap_le

/-- A bounded hit by the negative-drift path has the exponential-martingale upper tail bound. -/
theorem brownianPath_negativeDrift_cappedHit_le (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν x : ℝ) (hx : 0 < x)
    (T : ℝ≥0) :
    P {p | cappedBrownianFirstPassage x T (brownianDriftPath (-ν) p) < T} ≤
      ENNReal.ofReal (Real.exp (-2*ν*x)) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let τ : BrownianPath → ℝ≥0 :=
    fun p => cappedBrownianFirstPassage x T (brownianDriftPath (-ν) p)
  have he := brownian_exponential_bounded_optional_stopping hB
    (fun t => ContinuousMap.measurable_eval t) (2*ν) T τ (by
        intro s
        exact (cappedBrownianFirstPassage_isStoppingTime x T s).preimage
          (measurable_brownianDriftPath_history (-ν) s)) (fun p => cappedBrownianFirstPassage_le x T _)
  let A := {p | τ p < T ∧ p 0 = 0}
  have hc : ∀ p ∈ A, 2*ν*x ≤ (2*ν)*p (τ p)-(2*ν)^2*τ p/2 := by
    intro p hp
    have hv := cappedBrownianFirstPassage_value x T _ (by
      change p 0+(-ν)*0 < x
      simpa only [mul_zero,add_zero,hp.2] using hx) hp.1
    change p (τ p)+(-ν)*τ p = x at hv
    have hval : (2*ν)*p (τ p)-(2*ν)^2*τ p/2 = 2*ν*x := by
      rw [← hv]
      ring
    exact hval.ge
  have hb := brownian_exp_event_bound (integrable_of_integral_eq_one he) A (2*ν*x) hc
  rw [he,mul_one] at hb
  have hA : {p : BrownianPath | τ p < T} =ᵐ[P] A := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
    apply propext
    simp only [A,mem_ofPred_eq,hp,and_true]
  rw [measure_congr hA]
  convert hb using 1
  congr 2
  ring
/-! ## Exhaustion to the entire-time maximum -/

/-- A strict crossing at any earlier time forces the capped first hit before the terminal horizon. -/
theorem cappedBrownianFirstPassage_lt_of_strict_crossing (x : ℝ) (T : ℝ≥0)
    (p : BrownianPath) (h0 : p 0 < x) (u : ℝ≥0) (hu : u ≤ T) (hx : x < p u) :
    cappedBrownianFirstPassage x T p < T := by
  obtain ⟨v,hv,hpv⟩ := intermediate_value_Icc (a := (0 : ℝ≥0)) (b := u)
    (f := fun t : ℝ≥0 => p t) zero_le p.continuous.continuousOn ⟨h0.le,hx.le⟩
  have hvu := lt_of_le_of_ne hv.2 (by intro he; grind)
  have hτv : cappedBrownianFirstPassage x T p ≤ v :=
    csInf_le (OrderBot.bddBelow _)
      (Or.inl ⟨hv.2.trans hu,hpv ▸ le_rfl⟩)
  bound

/-- Every finite-horizon strict crossing of a negative-drift path obeys the exponential upper bound. -/
theorem brownianPath_negativeDrift_finiteMaximum_le (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν x : ℝ) (hx : 0 < x)
    (T : ℝ≥0) :
    P {p | ∃ u ≤ T, x < p u-ν*u} ≤ ENNReal.ofReal (Real.exp (-2*ν*x)) := by
  refine (measure_mono_ae ?_).trans
    (brownianPath_negativeDrift_cappedHit_le P hB ν x hx T)
  filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
  rintro ⟨u,hu,hxu⟩
  apply cappedBrownianFirstPassage_lt_of_strict_crossing x T _ (by
    change p 0+(-ν)*0 < x
    simpa only [mul_zero,add_zero,hp] using hx) u hu
  change x < _+_
  simpa only [sub_eq_add_neg,neg_mul] using hxu

/-- The entire-time crossing event is a countable increasing union of finite-horizon crossings. -/
theorem brownianPath_drift_crossing_eq_iUnion (δ x : ℝ) :
    {p : BrownianPath | ∃ t : ℝ≥0, x < p t+δ*t} =
      ⋃ n : ℕ, {p | ∃ t ≤ (n : ℝ≥0), x < p t+δ*t} := by
  ext p
  simp only [mem_ofPred_eq,mem_iUnion]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨n,hn⟩ := exists_nat_ge (t : ℝ)
    exact ⟨n,t,by exact_mod_cast hn,ht⟩
  · grind

/-- Infinite-horizon drift crossing events are measurable on the continuous-path carrier. -/
theorem measurableSet_brownianPath_drift_crossing (δ x : ℝ) :
    MeasurableSet {p : BrownianPath | ∃ t : ℝ≥0, x < p t+δ*t} := by
  rw [brownianPath_drift_crossing_eq_iUnion]
  exact MeasurableSet.iUnion (fun n => by
      exact ((brownianRawFiltration _ ContinuousMap.measurable_eval).le n _
        (measurableSet_brownianPath_strict_crossing n x)).preimage (continuous_brownianDriftPath.measurable.comp (measurable_const.prodMk measurable_id)))

end DOZZ.Proofs
