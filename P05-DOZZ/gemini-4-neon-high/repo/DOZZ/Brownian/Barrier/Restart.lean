/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.Brownian.Foundations
public import DOZZ.Statements.Brownian.BrownianPath
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal
namespace DOZZ.Proofs

/-- Every finite raw stopping time is a measurable real-time random variable. -/
theorem measurable_finite_brownian_stoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (𝓕 : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0))) : Measurable τ :=
  measurable_of_Iic fun s => by
    simpa only [Set.preimage, mem_Iic, WithTop.coe_le_coe] using 𝓕.le s _ (hτ.measurableSet_le s)

/-- Deterministic Brownian restart preserves the full evaluation-generated process law. -/
theorem brownian_shift_process_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) (s : ℝ≥0) :
    P.map (fun ω t => B (s + t) ω - B s ω) = P.map (fun ω t => B t ω) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact (map_eq_iff_forall_finset_map_restrict_eq
    (Measurable.of_eval fun t => (hm (s + t)).sub (hm s)).aemeasurable
    (Measurable.of_eval hm).aemeasurable).mpr fun I =>
      ((hB.shift s).hasLaw I).map_eq.trans (hB.hasLaw I).map_eq.symm

private theorem brownian_bounded_stopped_process_restrict_map {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ s, Measurable (B s)) (hBm : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime (brownianRawFiltration B hm) (fun ω => (τ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) (A : Set Ω) (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map (fun ω t => B (τ ω + t) ω - B (τ ω) ω) =
      P A • P.map (fun ω t => B t ω) := by
  classical
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hinc : ∀ (σ : Ω → ℝ≥0), Measurable σ → ∀ t, Measurable fun ω => B (σ ω + t) ω - B (σ ω) ω :=
    fun σ hσ t => (hBm.comp ((hσ.add_const t).prodMk measurable_id)).sub (hBm.comp (hσ.prodMk measurable_id))
  have hV := Measurable.of_eval fun t => hinc τ (measurable_finite_brownian_stoppingTime _ τ hτ) t
  let K (I : Finset ℝ≥0) : Measure (I → ℝ) := P A • P.map (fun ω (i : I) => B i ω)
  have _ : ∀ I, IsFiniteMeasure (K I) := fun I => Measure.smul_finite _ (measure_ne_top P A)
  refine IsProjectiveLimit.unique (P := K) (fun I => ?_) fun I => by
    rw [Measure.map_smul (P A) (Finset.measurable_restrict I).aemeasurable,
      Measure.map_map (Finset.measurable_restrict I) (Measurable.of_eval hm)]; rfl
  rw [Measure.map_map (Finset.measurable_restrict I) hV]
  have hVI : Measurable (fun ω (i : I) => B (τ ω + i) ω - B (τ ω) ω) :=
    Measurable.of_eval fun i => hinc τ (measurable_finite_brownian_stoppingTime _ τ hτ) i
  have hUI : Measurable (fun ω (i : I) => B i ω) := Measurable.of_eval fun i => hm i
  let _ := Measure.smul_finite (P.map (fun ω (i : I) => B i ω)) (measure_ne_top P A)
  change (P.restrict A).map (fun ω (i : I) => B (τ ω + i) ω - B (τ ω) ω) = P A • P.map (fun ω (i : I) => B i ω)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_map hVI.aemeasurable F.continuous.measurable.aestronglyMeasurable,
    integral_smul_measure, integral_map hUI.aemeasurable F.continuous.measurable.aestronglyMeasurable]
  simp only [smul_eq_mul]
  obtain ⟨hτn, _, hτnlim, _⟩ := brownian_dyadicCeiling_properties (brownianRawFiltration B hm) τ hτ T hτT
  have hdet (s : ℝ≥0) (S : Set Ω) (hS : MeasurableSet[brownianRawFiltration B hm s] S) :
      (∫ ω in S, F (fun i : I => B (s + i) ω - B s ω) ∂P) = P.real S * ∫ ω, F (fun i : I => B i ω) ∂P := by
    let G : (ℝ≥0 → ℝ) → ℝ := fun f => F (fun i : I => f i)
    have hG : Measurable G := F.continuous.measurable.comp (Measurable.of_eval fun i : I => measurable_pi_apply i.1)
    have hind := (IndepFun_iff_Indep _ _ P).mp (hB.toIsPreBrownianReal.indepFun_shift s).symm
    rw [brownianHistorySigma_eq B s] at hind
    rw [hind.setIntegral_eq_mul ((brownianRawFiltration B hm).le s)
      (Measurable.of_eval fun t => (hm (s + t)).sub (hm s)).aemeasurable hS hG.aestronglyMeasurable]
    congr 1
    calc _ = ∫ f, G f ∂P.map (fun ω t => B (s + t) ω - B s ω) := by
            simpa only [Pi.sub_apply] using (integral_map (Measurable.of_eval fun t => (hm (s + t)).sub (hm s)).aemeasurable
              hG.aestronglyMeasurable).symm
      _ = ∫ f, G f ∂P.map (fun ω t => B t ω) := by rw [brownian_shift_process_map_eq hB.toIsPreBrownianReal hm s]
      _ = _ := integral_map (Measurable.of_eval hm).aemeasurable hG.aestronglyMeasurable
  have hmean (n : ℕ) : (∫ ω in A, F (fun i : I => B (brownianDyadicCeiling τ n ω + i) ω - B (brownianDyadicCeiling τ n ω) ω) ∂P) =
      P.real A * ∫ ω, F (fun i : I => B i ω) ∂P := by
    let σ := brownianDyadicCeiling τ n
    have hAn : MeasurableSet[(hτn n).measurableSpace] A :=
      hτ.measurableSpace_mono (hτn n) (fun ω => WithTop.coe_le_coe.mpr
        ((le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ≥0) < 2) n)).mpr (Nat.le_ceil _))) _ hA
    have hc : (range σ).Countable := (Set.countable_range fun k : ℕ => (k : ℝ≥0) / brownianDyadicMesh n).mono
      fun _ hs => by rcases hs with ⟨ω, rfl⟩; exact ⟨Nat.ceil (τ ω * brownianDyadicMesh n), rfl⟩
    let _ := hc.to_subtype
    let S (s : range σ) : Set Ω := A ∩ {ω | σ ω = s.1}
    have hs (s : range σ) : MeasurableSet[(brownianRawFiltration B hm) s.1] (S s) := by
      simpa only [WithTop.coe_eq_coe] using ((hτn n).measurableSet_inter_eq_iff A s.1).mp (hAn.inter ((hτn n).measurableSet_eq' s.1))
    have hsm (s : range σ) : MeasurableSet (S s) := (brownianRawFiltration B hm).le s.1 _ (hs s)
    have hunion : (⋃ s : range σ, S s) = A := Set.ext fun ω => by
      simp only [mem_iUnion, S, mem_inter_iff, mem_ofPred_eq]; exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨⟨σ ω, mem_range_self ω⟩, h, rfl⟩⟩
    have hdis : Pairwise fun s u => Disjoint (S s) (S u) := fun s u hsu =>
      disjoint_left.mpr fun _ h1 h2 => hsu (Subtype.ext (h1.2.symm.trans h2.2))
    let L := ∫ ω, F (fun i : I => B i ω) ∂P
    have hGm : Measurable (fun ω => F (fun i : I => B (σ ω + i) ω - B (σ ω) ω)) :=
      F.continuous.measurable.comp (Measurable.of_eval fun i => hinc σ (measurable_finite_brownian_stoppingTime _ σ (hτn n)) i)
    have hGi : Integrable (fun ω => F (fun i : I => B (σ ω + i) ω - B (σ ω) ω)) P :=
      Integrable.of_bound hGm.aestronglyMeasurable ‖F‖ (ae_of_all P fun _ => F.norm_coe_le_norm _)
    calc _ = ∑' s : range σ, ∫ ω in S s, F (fun i : I => B (σ ω + i) ω - B (σ ω) ω) ∂P := by
            rw [← hunion]; exact integral_iUnion hsm hdis hGi.integrableOn
      _ = ∑' s : range σ, ∫ _ in S s, L ∂P := tsum_congr fun s =>
            (setIntegral_congr_fun (hsm s) fun ω hω => by rw [hω.2]).trans
              ((hdet s.1 (S s) (hs s)).trans (setIntegral_const L).symm)
      _ = ∫ _ in A, L ∂P := by rw [← hunion]; exact (integral_iUnion hsm hdis (integrable_const L).integrableOn).symm
      _ = _ := setIntegral_const L
  have ht := tendsto_integral_of_dominated_convergence (μ := P.restrict A)
    (F := fun n ω => F (fun i : I => B (brownianDyadicCeiling τ n ω + i) ω - B (brownianDyadicCeiling τ n ω) ω))
    (f := fun ω => F (fun i : I => B (τ ω + i) ω - B (τ ω) ω)) (fun _ => ‖F‖)
    (fun n => (F.continuous.measurable.comp (Measurable.of_eval fun i =>
      hinc _ (measurable_finite_brownian_stoppingTime _ _ (hτn n)) i)).aestronglyMeasurable)
    (integrable_const ‖F‖) (fun _ => ae_of_all _ fun _ => F.norm_coe_le_norm _)
    ((ae_restrict_of_ae hB.cont).mono fun ω hω => (F.continuous.tendsto _).comp (tendsto_pi_nhds.mpr fun i =>
      ((hω.tendsto (τ ω + i)).comp ((hτnlim ω).add_const i.1)).sub ((hω.tendsto (τ ω)).comp (hτnlim ω))))
  simp_rw [hmean] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The raw stopped sigma algebra is independent of the entire future process after bounded restart. -/
theorem brownian_bounded_stopped_process_indep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ s, Measurable (B s)) (hBm : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime (brownianRawFiltration B hm) (fun ω => (τ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) :
    Indep hτ.measurableSpace
      (MeasurableSpace.comap (fun ω t => B (τ ω + t) ω - B (τ ω) ω) MeasurableSpace.pi) P := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hV : Measurable (fun ω t => B (τ ω + t) ω - B (τ ω) ω) :=
    Measurable.of_eval fun t => (hBm.comp (((measurable_finite_brownian_stoppingTime _ τ hτ).add_const t).prodMk measurable_id)).sub
      (hBm.comp ((measurable_finite_brownian_stoppingTime _ τ hτ).prodMk measurable_id))
  refine (Indep_iff _ _ P).mpr fun A _ hA ⟨S, hS, hE⟩ => ?_
  subst hE
  have he := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ S)
    (brownian_bounded_stopped_process_restrict_map hB hm hBm τ hτ T hτT A hA)
  rw [Measure.map_apply hV hS, Measure.restrict_apply (hS.preimage hV), Measure.smul_apply, inter_comm] at he
  have hmap : P.map (fun ω t => B (τ ω + t) ω - B (τ ω) ω) = P.map (fun ω t => B t ω) := by
    simpa only [Measure.restrict_univ, measure_univ, one_smul] using
      brownian_bounded_stopped_process_restrict_map hB hm hBm τ hτ T hτT univ MeasurableSet.univ
  rw [← Measure.map_apply hV hS, hmap]; exact he

/-- The continuous-path sigma algebra is the pullback of the evaluation-generated process sigma algebra. -/
theorem brownianPath_measurableSpace_eq_comap :
    (inferInstance : MeasurableSpace BrownianPath) =
      MeasurableSpace.comap (fun p : BrownianPath => fun t => p t) MeasurableSpace.pi := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_process_pi]

/-- Equality of process laws determines equality of the actual continuous-path laws. -/
theorem brownianPath_measure_eq_of_process_map_eq (P Q : Measure BrownianPath)
    (h : P.map (fun p t => p t) = Q.map (fun p t => p t)) : P = Q := by
  have hm : Measurable (fun p : BrownianPath => fun t => p t) :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  refine Measure.ext fun S hS => ?_
  obtain ⟨A, hA, rfl⟩ := brownianPath_measurableSpace_eq_comap.le S hS
  rw [← Measure.map_apply hm hA, ← Measure.map_apply hm hA, h]

/-- The literal future increment path on the continuous-path carrier. -/
noncomputable def brownianShiftPath (s : ℝ≥0) (p : BrownianPath) : BrownianPath :=
  ⟨fun t => p (s + t) - p s, (p.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

/-- Joint shift evaluation is continuous, including variation of the initial path. -/
theorem continuous_brownianShiftPath : Continuous (fun z : ℝ≥0 × BrownianPath => brownianShiftPath z.1 z.2) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_eval.comp (continuous_fst.snd.prodMk (continuous_fst.fst.add continuous_snd))).sub
      (continuous_eval.comp (continuous_fst.snd.prodMk continuous_fst.fst)))

/-- Canonical Brownian path evaluation is jointly measurable. -/
theorem measurable_brownianPath_evaluation :
    Measurable (fun z : ℝ≥0 × BrownianPath => z.2 z.1) :=
  (continuous_eval.comp continuous_swap).measurable

/-- Bounded dyadic restart preserves the actual law on the continuous-path carrier. -/
theorem brownianPath_bounded_restart_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (τ : BrownianPath → ℝ≥0)
    (hτ : IsStoppingTime (brownianRawFiltration (fun (t : ℝ≥0) (p : BrownianPath) => p t)
      (fun t => ContinuousMap.measurable_eval t)) (fun p => (τ p : WithTop ℝ≥0)))
    (T : ℝ≥0) (hτT : ∀ p, τ p ≤ T) :
    P.map (fun p => brownianShiftPath (τ p) p) = P := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hm : Measurable (fun p => brownianShiftPath (τ p) p) :=
    continuous_brownianShiftPath.measurable.comp ((measurable_finite_brownian_stoppingTime _ τ hτ).prodMk measurable_id)
  refine brownianPath_measure_eq_of_process_map_eq _ _ ?_
  rw [Measure.map_map (Measurable.of_eval fun t => ContinuousMap.measurable_eval t) hm]
  change P.map (fun ω t => ω (τ ω + t) - ω (τ ω)) = P.map (fun p t => p t)
  simpa only [Measure.restrict_univ, measure_univ, one_smul] using
    brownian_bounded_stopped_process_restrict_map hB (fun t => ContinuousMap.measurable_eval t)
      measurable_brownianPath_evaluation τ hτ T hτT univ MeasurableSet.univ

end DOZZ.Proofs
