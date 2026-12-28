module

public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Brownian.Coupling.RationalExtension
import DOZZ.Brownian.ReflectionExponentBounds
import DOZZ.Brownian.ConditionedKernelGridComparison
import DOZZ.Brownian.ConditionedFDDUniqueness
import DOZZ.Brownian.ConditionedKernelProbability
import DOZZ.Brownian.ConditionedKernelShiftedRatio
import DOZZ.Brownian.ConditionedKernelShiftedStart
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DOZZ.Brownian.ConditionedEntranceProbability
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.ConditionedEntranceShift
public import DOZZ.Brownian.ReflectionRLimit

@[expose] public noncomputable section

section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set

open scoped ENNReal NNReal Topology Classical

attribute [local instance] Measure.Subtype.measureSpace

namespace DOZZ.Proofs

abbrev CoupledEntranceGridPath (J : Type*) (n : ℕ) := J → ConditionedEntranceGridPath n

/-- The shared scalar driving input is uniform on the open unit interval. -/
theorem coupling_unitInput_isProbabilityMeasure :
    IsProbabilityMeasure (volume : Measure ConditionedUnitInput) := by
  have hcoe : (volume : Measure ConditionedUnitInput).map Subtype.val = uniformOpenUnit := by
    rw [MeasurableSet.map_coe_volume measurableSet_Ioo, uniformOpenUnit]
  constructor
  calc
    _ =
        ((volume : Measure ConditionedUnitInput).map Subtype.val) univ := by
      simp [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
    _ = uniformOpenUnit univ := by grind
    _ = 1 := by simp

/-- The first states at all drifts, sampled with one common uniform variable. -/
def coupledEntranceGridInitial {J : Type*}
    (v : J → ℝ≥0) (t₀ : ℝ) (ht₀ : 0 < t₀) (u : ConditionedUnitInput) :
    CoupledEntranceGridPath J 0 :=
  fun j _ => conditionedPositiveEntranceQuantileOnSubtype (v j) t₀ (NNReal.coe_nonneg (v j)) ht₀ u

theorem measurable_coupledEntranceGridInitial {J : Type*}
    (v : J → ℝ≥0) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    Measurable (coupledEntranceGridInitial v t₀ ht₀) := by
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_conditionedPositiveEntranceQuantileWalkOn
    _ t₀ (fun _ => 1) (NNReal.coe_nonneg _) ht₀  fun _ => by norm_num  0).comp (measurable_pi_iff.mpr fun _ => measurable_id)

/-- Append each coordinate's explicit transition quantile using the same new uniform. -/
def coupledEntranceGridAppend {J : Type*}
    (v : J → ℝ≥0) (dt : ℕ → ℝ) (hdt : ∀ n, 0 < dt n) (n : ℕ)
    (z : CoupledEntranceGridPath J n × ConditionedUnitInput) :
    CoupledEntranceGridPath J (n + 1) :=
  fun j => conditionedPositiveEntranceGridAppend (v j) dt (NNReal.coe_nonneg (v j)) hdt n (z.1 j, z.2)

/-- Scalar append measurability, isolated before composing with the drift-family projections. -/
theorem coupling_measurable_scalarAppend (ν : ℝ) (hν : 0 ≤ ν)
    (dt : ℕ → ℝ) (hdt : ∀ n, 0 < dt n) (n : ℕ) :
    Measurable (conditionedPositiveEntranceGridAppend ν dt hν hdt n) := by
  have hstep : Measurable  fun z : _ × ConditionedUnitInput =>
      conditionedPositiveEntranceGridStep ν dt hν hdt n z.1 z.2  :=
    (measurable_conditionedTransitionQuantileOn hν (hdt n)).subtype_mk.comp (by fun_prop)
  apply measurable_pi_iff.mpr
  intro i
  induction i using Fin.lastCases with
  | last =>
      rw [show (fun z  =>
          conditionedPositiveEntranceGridAppend ν dt hν hdt ..) =
           fun z => conditionedPositiveEntranceGridStep ν dt hν hdt n z.1 z.2  by
          grind [conditionedPositiveEntranceGridAppend_last]]
      assumption
  | cast i =>
      rw [show (fun z  =>
          conditionedPositiveEntranceGridAppend ν dt hν hdt ..) =
           fun z => z.1 i  by
          grind [conditionedPositiveEntranceGridAppend_castSucc]]
      fun_prop

theorem measurable_coupledEntranceGridAppend {J : Type*}
    (v : J → ℝ≥0) (dt : ℕ → ℝ) (hdt : ∀ n, 0 < dt n) (n : ℕ) :
    Measurable (coupledEntranceGridAppend v dt hdt n) := by
  apply measurable_pi_iff.mpr
  intro j
  exact (coupling_measurable_scalarAppend _ (NNReal.coe_nonneg _) dt hdt n).comp (by fun_prop)

/-- The actual joint finite-grid law, built by ordinary finite product extensions. -/
def coupledEntranceGridMeasure {J : Type*}
    (v : J → ℝ≥0) (t₀ : ℝ) (dt : ℕ → ℝ) (ht₀ : 0 < t₀) (hdt : ∀ n, 0 < dt n) :
    (n : ℕ) → Measure (CoupledEntranceGridPath J n)
  | 0 => (volume : Measure ConditionedUnitInput).map (coupledEntranceGridInitial v t₀ ht₀)
  | n + 1 => ((coupledEntranceGridMeasure v t₀ dt ht₀ hdt n).prod
      (volume : Measure ConditionedUnitInput)).map (coupledEntranceGridAppend v dt hdt n)

/-- Every joint grid stage is a probability law, with no path-law existence premise. -/
theorem coupledEntranceGridMeasure_isProbabilityMeasure {J : Type*}
    (v : J → ℝ≥0) (t₀ : ℝ) (dt : ℕ → ℝ) (ht₀ : 0 < t₀) (hdt : ∀ n, 0 < dt n)
    (n : ℕ) : IsProbabilityMeasure (coupledEntranceGridMeasure v t₀ dt ht₀ hdt n) := by
  let _ := coupling_unitInput_isProbabilityMeasure
  induction n with
  | zero =>
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_coupledEntranceGridInitial v t₀ ht₀).aemeasurable).mpr inferInstance
  | succ n ih =>
      let _ := ih
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_coupledEntranceGridAppend v dt hdt n).aemeasurable).mpr inferInstance

/-- A coordinate marginal is exactly the previously constructed entrance/transition chain. -/
theorem coupledEntranceGridMeasure_coordinate_map {J : Type*}
    (v : J → ℝ≥0) (t₀ : ℝ) (dt : ℕ → ℝ) (ht₀ : 0 < t₀) (hdt : ∀ n, 0 < dt n)
    (j : J) (n : ℕ) :
    (coupledEntranceGridMeasure v t₀ dt ht₀ hdt n).map (fun x => x j) =
      conditionedPositiveEntranceGridMeasure (v j) t₀ dt (NNReal.coe_nonneg (v j)) ht₀ hdt n := by
  let _ := coupling_unitInput_isProbabilityMeasure
  induction n with
  | zero =>
      rw [coupledEntranceGridMeasure,
        Measure.map_map (measurable_pi_apply j) (measurable_coupledEntranceGridInitial v t₀ ht₀)]
      rfl
  | succ n ih =>
      let μ := coupledEntranceGridMeasure v t₀ dt ht₀ hdt n
      let _  :=
        coupledEntranceGridMeasure_isProbabilityMeasure v t₀ dt ht₀ hdt n
      have happend : Measurable
          (conditionedPositiveEntranceGridAppend _ dt _ hdt n) := (measurable_pi_apply ()).comp ((measurable_coupledEntranceGridAppend (fun _  => v j) dt hdt n).comp ((measurable_pi_iff.mpr fun _ => measurable_fst).prodMk measurable_snd))
      rw [coupledEntranceGridMeasure,
        Measure.map_map (measurable_pi_apply j) (measurable_coupledEntranceGridAppend v dt hdt n)]
      change (μ.prod volume).map
        (_ ∘
          (fun z => (_, z.2))) = _
      rw [← Measure.map_map happend (by fun_prop), show (μ.prod volume).map _ =
          (μ.map _).prod volume by
          change (μ.prod volume).map (Prod.map (fun x => x j) id) = _
          rw [← Measure.map_prod_map μ volume (measurable_pi_apply j) measurable_id, Measure.map_id], ih]
      rfl

/-- Elapsed time at a grid coordinate, including the first entrance sampling time. -/
def coupledEntranceGridTime (t₀ : ℝ) (dt : ℕ → ℝ) (n : ℕ) : ℝ :=
  t₀ + ∑ k ∈ Finset.range n, dt k

theorem coupledEntranceGridTime_succ (t₀ : ℝ) (dt : ℕ → ℝ) (n : ℕ) :
    coupledEntranceGridTime t₀ dt (n + 1) = coupledEntranceGridTime t₀ dt n + dt n := by
  grind [coupledEntranceGridTime, Finset.sum_range_succ]

/-- The joint order set on the sampled positive paths. -/
def coupledEntranceGridOrderSet {J : Type*} (v : J → ℝ≥0) (t₀ : ℝ) (dt : ℕ → ℝ)
    (n : ℕ) : Set (CoupledEntranceGridPath J n) :=
  {x | ∀ j k, v j ≤ v k → ∀ i : Fin (n + 1),
    (x j i).1 ≤ (x k i).1 ∧ (x k i).1 ≤
      (x j i).1 + ((v k : ℝ) - (v j : ℝ)) * coupledEntranceGridTime t₀ dt i.1}

/-- The finite-grid constraints are closed in the countable product of finite path carriers. -/
theorem isClosed_coupledEntranceGridOrderSet {J : Type*}
    (v : J → ℝ≥0) (t₀ : ℝ) (dt : ℕ → ℝ) (n : ℕ) :
    IsClosed (coupledEntranceGridOrderSet v t₀ dt n) := by
  simp only [coupledEntranceGridOrderSet, ofPred_forall]
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro k
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro i
  have hj : Continuous  fun x : CoupledEntranceGridPath .. => (x j i).1  :=
    continuous_subtype_val.comp (by fun_prop)
  have hk : Continuous  fun x : CoupledEntranceGridPath .. => (x k i).1  :=
    continuous_subtype_val.comp (by fun_prop)
  exact (isClosed_le hj hk).inter (isClosed_le hk (hj.add continuous_const))

/-- One common full-probability event carries every drift pair and every finite grid coordinate. -/
theorem coupledEntranceGridMeasure_order_ae {J : Type*} [Countable J]
    (v : J → ℝ≥0) (t₀ : ℝ) (dt : ℕ → ℝ) (ht₀ : 0 < t₀) (hdt : ∀ n, 0 < dt n)
    (n : ℕ) :
    ∀ᵐ x ∂coupledEntranceGridMeasure v t₀ dt ht₀ hdt n,
      x ∈ coupledEntranceGridOrderSet v t₀ dt n := by
  let _ := coupling_unitInput_isProbabilityMeasure
  induction n with
  | zero =>
      apply (ae_map_iff (measurable_coupledEntranceGridInitial v t₀ ht₀).aemeasurable
        (isClosed_coupledEntranceGridOrderSet ..).measurableSet).mpr
      exact ae_of_all _ (by
          intro u j k hjk i
          have hij : (v j : ℝ) ≤ (v k : ℝ) := hjk
          have hle := conditionedPositiveEntranceQuantile_drift_le (NNReal.coe_nonneg _) hij ht₀ u.2.1 u.2.2
          have hadd := conditionedPositiveEntranceQuantile_drift_add (NNReal.coe_nonneg _) hij ht₀ u.2.1 u.2.2
          change cdfGeneralizedQuantile _ u.1 ≤
              cdfGeneralizedQuantile _ u.1 ∧
            cdfGeneralizedQuantile _ u.1 ≤
              cdfGeneralizedQuantile _ u.1 +
                _
          simp_all [coupledEntranceGridTime])
  | succ n ih =>
      apply (ae_map_iff (measurable_coupledEntranceGridAppend v dt hdt n).aemeasurable
        (isClosed_coupledEntranceGridOrderSet ..).measurableSet).mpr
      exact ((measurePreserving_fst

).quasiMeasurePreserving.ae ih).mono fun z =>  by
          intro hx j k hjk i
          induction i using Fin.lastCases with
          | cast i =>
              dsimp only [coupledEntranceGridAppend]
              rw [conditionedPositiveEntranceGridAppend_castSucc,
                conditionedPositiveEntranceGridAppend_castSucc]
              exact hx j k hjk i
          | last =>
              have hprev := hx j k hjk (Fin.last n)
              have hij : _ ≤ (v k : ℝ) := hjk
              have hloDrift : conditionedTransitionQuantile .. ≤ conditionedTransitionQuantile .. := conditionedPositiveTransitionQuantile_drift_le (NNReal.coe_nonneg _) (hdt n) (z.1 j (Fin.last n)).2 z.2.2.1 z.2.2.2 hij
              have hloStart : conditionedTransitionQuantile  ↑(v k)  (dt n)  ↑(z.1 j (Fin.last n))   ↑z.2  ≤ conditionedTransitionQuantile  ↑(v k)  (dt n)  ↑(z.1 k (Fin.last n))   ↑z.2  := by apply conditionedPositiveTransitionQuantile_start_le <;> grind
              have hhiStart := conditionedTransitionQuantile_start_add (NNReal.coe_nonneg (v k)) (hdt n)
                (z.1 j _).2 hprev.1 z.2.2.1 z.2.2.2
              have hhiDrift := conditionedTransitionQuantile_drift_add (NNReal.coe_nonneg _) hij (hdt n)
                (z.1 j (Fin.last n)).2 z.2.2.1 z.2.2.2
              dsimp only [coupledEntranceGridAppend]
              rw [conditionedPositiveEntranceGridAppend_last, conditionedPositiveEntranceGridAppend_last]
              change conditionedTransitionQuantile _ _ _ z.2.1 ≤
                  conditionedTransitionQuantile _ _ _ z.2.1 ∧
                conditionedTransitionQuantile _ _ _ z.2.1 ≤
                  conditionedTransitionQuantile _ _ _ z.2.1 +
                    _ * coupledEntranceGridTime t₀ dt (n + 1)
              rw [coupledEntranceGridTime_succ]
              grind 

end DOZZ.Proofs

end
