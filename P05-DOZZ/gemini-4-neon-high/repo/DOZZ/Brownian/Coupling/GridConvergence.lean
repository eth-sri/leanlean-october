/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Coupling.Interpolation
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal Topology Classical

namespace DOZZ.Proofs

/-- The positive sampling time at grid index `k`. -/
noncomputable def couplingGridSampleTime (δ : ℝ) (hδ : 0 < δ) (k : ℕ) : ℝ≥0 :=
  ⟨((k : ℝ) + 1) * δ, by positivity⟩

theorem couplingGridSampleTime_coe (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    (couplingGridSampleTime δ hδ k : ℝ) = ((k : ℝ) + 1) * δ := rfl

/-- Sample a path in the positive finite-grid carrier, using a harmless fixed value whenever
one of its finitely many evaluations is nonpositive. -/
noncomputable def couplingPositivePathSamples (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (p : BrownianPath) : ConditionedEntranceGridPath n :=
  fun i => if hp : 0 < p (couplingGridSampleTime δ hδ i.val) then
    ⟨p (couplingGridSampleTime δ hδ i.val), hp⟩ else ⟨1, by norm_num⟩

theorem couplingPositivePathSamples_eq {δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    (p : BrownianPath) (i : Fin (n + 1))
    (hp : 0 < p (couplingGridSampleTime δ hδ i.val)) :
    (couplingPositivePathSamples δ hδ n p i).1 = p (couplingGridSampleTime δ hδ i.val) := by
  rw [couplingPositivePathSamples, dite_eq_left hp]

theorem measurable_couplingPositivePathSamples {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Measurable (couplingPositivePathSamples δ hδ n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  let f : BrownianPath → ℝ := fun p => if 0 < p (couplingGridSampleTime δ hδ i.val) then p (couplingGridSampleTime δ hδ i.val) else 1
  have hpos (p : BrownianPath) : 0 < f p := by dsimp [f]; split_ifs with hp; exact hp; norm_num
  have hms : Measurable (fun p => (⟨f p, hpos p⟩ : ConditionedPositiveState)) :=
    ((ContinuousMap.measurable_eval _).ite (measurableSet_lt measurable_const (ContinuousMap.measurable_eval _)) measurable_const).subtype_mk
  exact hms.congr fun p => Subtype.ext (by dsimp only [couplingPositivePathSamples, f]; split_ifs <;> rfl)

/-- The positive unconditional Rogers--Pitman candidate as a path probability law. -/
noncomputable def rogersPitmanWienerProbability (a : ℝ) : ProbabilityMeasure BrownianPath :=
  ProbabilityMeasure.map (⟨wienerTripleMeasure, inferInstance⟩ : ProbabilityMeasure BrownianTriple)
    (rogersPitmanPath a)

/-- The entire countable collection of sampled radial evaluations is positive on one event. -/
theorem rogersPitmanWienerProbability_samples_positive_ae
    (a : ℝ) (δ : ℕ → ℝ) (hδ : ∀ m, 0 < δ m) (N : ℕ → ℕ) :
    ∀ᵐ p ∂(rogersPitmanWienerProbability a : Measure BrownianPath),
      ∀ m (i : Fin (N m + 1)), 0 < p (couplingGridSampleTime (δ m) (hδ m) i.val) := by
  refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun i => ?_
  have ht : (0 : ℝ≥0) < couplingGridSampleTime (δ m) (hδ m) i.val := mul_pos (by positivity) (hδ m)
  let _ := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) ht.ne'
  have hnz : ∀ᵐ V ∂wienerTripleMeasure, V (1 : Fin 3) (couplingGridSampleTime (δ m) (hδ m) i.val) ≠ 0 := by
    refine ae_iff.mpr ?_
    simpa only [not_not] using (((wienerTriple_coordinate_isBrownian (1 : Fin 3)).hasLaw_eval _).measure_eq
      (measurableSet_singleton (0 : ℝ))).trans (measure_singleton 0)
  refine (ae_map_iff (measurable_rogersPitmanPath a).aemeasurable
    (measurableSet_lt measurable_const (ContinuousMap.measurable_eval _))).mpr (hnz.mono fun V hV => ?_)
  exact norm_pos_iff.mpr fun h0 => hV (by simpa [rogersPitmanVectorAt] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z (1 : Fin 3)) h0)

/-- The actual common-quantile interpolants have an ordered joint subsequential limit with the
prescribed unconditional radial marginals, conditional only on the finite sampled-law identity. -/
theorem exists_ordered_radial_countable_family_of_sample_law
    (v : ℕ → ℝ≥0) (δ : ℕ → ℝ) (hδ : ∀ m, 0 < δ m) (N : ℕ → ℕ)
    (hmesh : Tendsto δ atTop (𝓝 0))
    (hhorizon : Tendsto (fun m => ((N m : ℝ) + 1) * δ m) atTop atTop)
    (hsampled : ∀ m j,
      conditionedPositiveEntranceGridMeasure (v j) (δ m) (fun _ => δ m)
        (NNReal.coe_nonneg (v j)) (hδ m) (fun _ => hδ m) (N m) =
      (rogersPitmanWienerProbability (v j) : Measure BrownianPath).map
        (couplingPositivePathSamples (δ m) (hδ m) (N m))) :
    ∃ Q : ProbabilityMeasure (ℕ → BrownianPath),
      (∀ j, Q.map (fun F => F j) = negativeRogersPitmanWienerProbability (v j)) ∧
      ∀ᵐ F ∂(Q : Measure (ℕ → BrownianPath)),
        F ∈ negativeEntranceOrderSet (fun j => (v j : ℝ)) := by
  have herr : ∀ {δ' ε : ℝ} (hδ' : 0 < δ') (p : BrownianPath) (_ : p 0 = 0) (n : ℕ)
      (x : ConditionedEntranceGridPath n) (_ : ∀ i : Fin (n + 1), (x i).1 = p (couplingGridSampleTime δ' hδ' i.val))
      (t : ℝ≥0) (_ : (t : ℝ) ≤ ((n : ℝ) + 1) * δ') (_ : ∀ s : ℝ≥0, |(s : ℝ) - (t : ℝ)| ≤ δ' → |p s - p t| ≤ ε),
      |couplingGridInterpolant δ' n x t - p t| ≤ ε := fun {δ' ε} hδ' p hp0 n x hsamp t ht hmod => by
    have hcvx : ∀ {x y b r : ℝ}, 0 ≤ r → r ≤ 1 → |x - b| ≤ ε → |y - b| ≤ ε → |(1 - r) * x + r * y - b| ≤ ε :=
      fun hr0 hr1 hx hy => by
        obtain ⟨_, _⟩ := abs_le.mp hx; obtain ⟨_, _⟩ := abs_le.mp hy
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    induction n with
    | zero =>
      have h0 := hp0 ▸ hmod 0 (by rw [abs_le]; constructor <;> linarith [NNReal.coe_nonneg t, (by simpa using ht : (t : ℝ) ≤ δ')])
      have h1 := (by simpa using hsamp 0 : (x 0).1 = p (couplingGridSampleTime δ' hδ' 0)) ▸ hmod (couplingGridSampleTime δ' hδ' 0)
        (by rw [couplingGridSampleTime_coe, abs_le]; constructor <;> linarith [NNReal.coe_nonneg t, (by simpa using ht : (t : ℝ) ≤ δ')])
      have h := hcvx (couplingRamp_nonneg 0 δ' t) (couplingRamp_le_one 0 δ' t) h0 h1
      simpa [show (x 0).1 * couplingRamp 0 δ' (t : ℝ) = (1 - couplingRamp 0 δ' t) * 0 + couplingRamp 0 δ' t * (x 0).1 by ring] using h
    | succ n ih =>
      by_cases hbef : (t : ℝ) ≤ ((n : ℝ) + 1) * δ'
      · rw [couplingGridInterpolant_before_append hδ' n x t hbef]
        exact ih (Fin.init x) (fun i => hsamp i.castSucc) hbef
      · have haft : ((n : ℝ) + 1) * δ' ≤ (t : ℝ) := le_of_not_ge hbef
        have hold := (by simpa using hsamp (Fin.last n).castSucc) ▸ hmod (couplingGridSampleTime δ' hδ' n)
          (by rw [couplingGridSampleTime_coe, abs_le]; push_cast at ht; constructor <;> nlinarith)
        have hnew := (by simpa using hsamp (Fin.last (n + 1))) ▸ hmod (couplingGridSampleTime δ' hδ' (n + 1))
          (by rw [couplingGridSampleTime_coe, abs_le]; push_cast at ht ⊢; constructor <;> nlinarith)
        rw [couplingGridInterpolant_after_append hδ' n x t haft]
        exact hcvx (couplingRamp_nonneg _ _ _) (couplingRamp_le_one _ _ _) hold hnew
  refine conditioned_countable_ordered_path_limit (fun j => (v j : ℝ))
    (fun m => couplingInterpolatedGridProbability v (δ m) (hδ m) (N m))
    (fun j => negativeRogersPitmanWienerProbability (v j)) (fun j => ?_)
    (fun m => couplingInterpolatedGridMeasure_order_ae v (δ m) (hδ m) (N m))
  have hpos_lim : Tendsto (fun m => (rogersPitmanWienerProbability (v j)).map (fun p =>
      couplingGridInterpolant (δ m) (N m) (couplingPositivePathSamples (δ m) (hδ m) (N m) p)))
      atTop (𝓝 (rogersPitmanWienerProbability (v j))) := by
    have hlim := coupling_probabilityMap_tendsto_of_ae (rogersPitmanWienerProbability (v j))
      (fun m p => couplingGridInterpolant (δ m) (N m) (couplingPositivePathSamples (δ m) (hδ m) (N m) p)) id
      (fun m => (measurable_couplingGridInterpolant (δ m) (N m)).comp (measurable_couplingPositivePathSamples (hδ m) (N m)))
      measurable_id (by
        filter_upwards [rogersPitmanWienerMeasure_zero_ae (v j),
          rogersPitmanWienerProbability_samples_positive_ae (v j) δ hδ N] with p hp0 hp
        refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun K hK => ?_
        obtain ⟨T, _, hT⟩ := compact_nonnegative_times_bounded K hK
        let B : ℝ≥0 := ⟨T + 1, by positivity⟩
        have hunif := isCompact_Icc.uniformContinuousOn_of_continuous p.continuous.continuousOn (a := 0) (b := B)
        refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
        obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff_le.mp hunif (ε / 2) (by positivity)
        filter_upwards [hmesh.eventually (gt_mem_nhds hηpos),
          hmesh.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
          tendsto_atTop.1 hhorizon T] with m hm hm1 hmT t ht
        rw [Real.dist_eq, abs_sub_comm]
        exact (herr (hδ m) p hp0 (N m) _ (fun i => couplingPositivePathSamples_eq (hδ m) (N m) p i (hp m i))
          t ((hT t ht).trans hmT) fun s hs => by
            simpa only [Real.dist_eq] using hη s ⟨zero_le, by change (s : ℝ) ≤ T + 1; linarith [(abs_le.mp hs).2, hT t ht]⟩
              t ⟨zero_le, by change (t : ℝ) ≤ T + 1; linarith [hT t ht]⟩ (hs.trans hm.le)).trans_lt (half_lt_self hε))
    rwa [show (rogersPitmanWienerProbability (v j)).map id = rogersPitmanWienerProbability (v j) from Subtype.ext Measure.map_id] at hlim
  have hneg_lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hpos_lim (continuous_neg : Continuous fun p : BrownianPath => -p)
  rw [show (rogersPitmanWienerProbability (v j)).map (fun p => -p) = negativeRogersPitmanWienerProbability (v j) from
    Subtype.ext (by change (wienerTripleMeasure.map _).map _ = _; rw [Measure.map_map measurable_neg (measurable_rogersPitmanPath _)]; rfl)] at hneg_lim
  refine hneg_lim.congr fun m => Subtype.ext ?_
  change ((rogersPitmanWienerProbability (v j) : Measure BrownianPath).map _).map _ =
    (couplingInterpolatedGridMeasure v (δ m) (hδ m) (N m)).map (fun F => F j)
  rw [couplingInterpolatedGridMeasure_coordinate_map, hsampled m j,
    Measure.map_map measurable_neg ((measurable_couplingGridInterpolant (δ m) (N m)).comp (measurable_couplingPositivePathSamples (hδ m) (N m))),
    Measure.map_map (measurable_couplingGridInterpolant (δ m) (N m)).neg (measurable_couplingPositivePathSamples (hδ m) (N m))]
  rfl

/-- The dyadic mesh `(1/2)^m`. -/
noncomputable def couplingDyadicMesh (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m

/-- Sample through horizon `m+1`, then use the constant terminal extension. -/
def couplingDyadicLastIndex (m : ℕ) : ℕ := (m + 1) * 2 ^ m - 1

theorem couplingDyadicMesh_pos (m : ℕ) : 0 < couplingDyadicMesh m := by
  unfold couplingDyadicMesh; positivity

theorem couplingDyadicMesh_tendsto : Tendsto couplingDyadicMesh atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem couplingDyadicHorizon_tendsto :
    Tendsto (fun m => ((couplingDyadicLastIndex m : ℝ) + 1) * couplingDyadicMesh m) atTop atTop := by
  have heq (m : ℕ) : ((couplingDyadicLastIndex m : ℝ) + 1) * couplingDyadicMesh m = (m : ℝ) + 1 := by
    have hc : (couplingDyadicLastIndex m : ℝ) + 1 = ((m : ℝ) + 1) * (2 : ℝ) ^ m := by
      exact_mod_cast Nat.sub_add_cancel (show 1 ≤ (m + 1) * 2 ^ m by positivity)
    rw [hc, couplingDyadicMesh, mul_assoc, ← mul_pow]; norm_num
  simp_rw [heq]
  exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

end DOZZ.Proofs
