module

public import DOZZ.Brownian.Coupling.FiniteGrid
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Brownian.ReflectionJointInputLaw
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal Classical

namespace DOZZ.Proofs

/-- A clipped affine ramp joining zero at `a` to one at `a + δ`. -/
def couplingRamp (a δ t : ℝ) : ℝ := min 1 (max 0 ((t - a) / δ))

variable {J : Type*} {a δ : ℝ} (v : J → ℝ≥0) (hδ : 0 < δ) (n : ℕ)
  (x : ConditionedEntranceGridPath (n + 1)) {t : ℝ≥0} (ht : ((n : ℝ) + 1) * δ ≤ (t : ℝ))

theorem continuous_couplingRamp : Continuous (couplingRamp a δ) := by
  unfold couplingRamp
  fun_prop

theorem couplingRamp_nonneg (t : ℝ) : 0 ≤ couplingRamp a δ t :=
  le_min zero_le_one (by positivity)

theorem couplingRamp_le_one (t : ℝ) : couplingRamp a δ t ≤ 1 := min_le_left _ _

include hδ in
theorem couplingRamp_eq_one {t : ℝ} (ht : a + δ ≤ t) :
    couplingRamp a δ t = 1 := min_eq_left (((le_div_iff₀ hδ).mpr (by linarith)).trans (le_max_right _ _))

include hδ in
/-- The ramp's contribution to elapsed time never exceeds the elapsed time itself. -/
theorem couplingRamp_time_budget {t : ℝ} (hat : a ≤ t) :
    couplingRamp a δ t * δ ≤ t - a := by
  rw [couplingRamp, max_eq_right (by positivity)]
  exact (mul_le_mul_of_nonneg_right (by simp) hδ.le).trans_eq (div_mul_cancel₀ _ hδ.ne')

/-- Regard the ramp as an actual continuous path on nonnegative time. -/
def couplingRampPath (a δ : ℝ) : BrownianPath :=
  ⟨fun t => couplingRamp a δ t, (continuous_couplingRamp (a := a) (δ := δ)).comp NNReal.continuous_coe⟩

/-- Linearly interpolate positive finite entrance samples at times `(i+1)δ`. -/
def couplingGridInterpolant (δ : ℝ) :
    (n : ℕ) → ConditionedEntranceGridPath n → BrownianPath
  | 0, x => (ContinuousMap.const _ (x 0).1) * couplingRampPath 0 δ
  | n + 1, x => couplingGridInterpolant δ n (Fin.init x) +
      (ContinuousMap.const _ ((x (Fin.last (n + 1))).1 - (x (Fin.last n).castSucc).1)) *
        couplingRampPath (((n : ℝ) + 1) * δ) δ

/-- The interpolated path depends measurably on every finite vector of sampled values. -/
theorem measurable_couplingGridInterpolant :
    Measurable (couplingGridInterpolant δ n) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  induction n with
  | zero =>
      change Measurable fun x : _ =>
       _ * couplingRamp ..
      fun_prop
  | succ n ih =>
      change Measurable fun x : _ =>
       _ +
         _ *
           couplingRamp ..
      fun_prop

include hδ ht in
/-- Beyond the terminal grid time, the interpolant is exactly its last sampled value. -/
theorem couplingGridInterpolant_terminal {x : ConditionedEntranceGridPath n} :
    couplingGridInterpolant δ n x t = (x (Fin.last n)).1 := by
  induction n with
  | zero =>
      change (x 0).1 * couplingRamp 0 δ _ = (x _).1
      rw [couplingRamp_eq_one hδ (by grind), mul_one]
      rfl
  | succ n ih =>
      change couplingGridInterpolant δ n _ t +
        ((x _).1 - (x _).1) *
          couplingRamp _ δ _ = _
      rw [ih (by grind), couplingRamp_eq_one hδ (by grind), mul_one]
      change (x _).1 +
        ((x _).1 - (x _).1) = _
      ring

include hδ in
/-- Before a new segment begins, appending it leaves the old interpolation unchanged. -/
theorem couplingGridInterpolant_before_append (ht : t ≤ (n + 1) * δ) :
    couplingGridInterpolant δ (n + 1) x t = couplingGridInterpolant δ n (Fin.init x) t := by
  change couplingGridInterpolant δ n _ t + _ *
    couplingRamp .. = _
  rw [show couplingRamp _ δ _ = 0 by
      rw [couplingRamp, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le)]
      norm_num, mul_zero, add_zero]

include hδ ht in
/-- On the new segment the interpolant is a convex combination of its two endpoint values. -/
theorem couplingGridInterpolant_after_append :
    couplingGridInterpolant δ (n + 1) x t =
      (1 - couplingRamp ((n + 1) * δ) δ t) * (x (Fin.last n).castSucc).1 +
        couplingRamp ((n + 1) * δ) δ t * (x (Fin.last (n + 1))).1 := by
  change couplingGridInterpolant δ n _ t + _ *
    couplingRamp .. = _
  rw [couplingGridInterpolant_terminal hδ n ht]
  simp
  change (x _).1 +
    _ = _
  ring

include hδ in
/-- Grid interpolation preserves the two quantitative drift inequalities at every real time. -/
theorem couplingGridInterpolant_order {d : ℝ} (hd : 0 ≤ d) {x y : ConditionedEntranceGridPath n} (hxy : ∀ i : Fin (n + 1), (x i).1 ≤ (y i).1 ∧
      (y i).1 ≤ (x i).1 + d * (((i.val : ℝ) + 1) * δ)) : couplingGridInterpolant δ n x t ≤ couplingGridInterpolant δ n y t ∧
      couplingGridInterpolant δ n y t ≤ couplingGridInterpolant δ n x t + d * (t : ℝ) := by
  induction n with
  | zero =>
      have hx0 := hxy 0
      have hramp0 := couplingRamp_nonneg (a := 0) (δ := δ) (t : ℝ)
      change (x 0).1 * couplingRamp 0 δ _ ≤
          (y 0).1 * couplingRamp 0 δ _ ∧
        (y 0).1 * couplingRamp 0 δ _ ≤
          (x 0).1 * couplingRamp 0 δ _ + d * (t : ℝ)
      have hupper := mul_le_mul_of_nonneg_right hx0.2 hramp0
      have hbudget' := mul_le_mul_of_nonneg_left (couplingRamp_time_budget hδ t.2) hd
      simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, sub_zero] at hupper hbudget'
      constructor
      · exact mul_le_mul_of_nonneg_right hx0.1 hramp0
      · calc
          _ ≤ (x 0).1 * couplingRamp 0 δ (t : ℝ) +
              d * (couplingRamp 0 δ (t : ℝ) * δ) := hupper.trans_eq (by ring)
          _ ≤ _ := add_le_add_right hbudget' _
  | succ n ih =>
      by_cases ht : t ≤ (n + 1) * δ
      · rw [couplingGridInterpolant_before_append hδ n x ht,
          couplingGridInterpolant_before_append hδ n y ht]
        exact ih fun i => hxy i.castSucc
      · have ht' :=  le_of_not_ge ht 
        rw [couplingGridInterpolant_after_append hδ n x ht',
          couplingGridInterpolant_after_append hδ n y ht']
        have hold := hxy (Fin.last n).castSucc
        have hnew := hxy (Fin.last (n + 1))
        simp only [Fin.val_last, Nat.cast_add, Nat.cast_one] at hold hnew
        have hramp0 := couplingRamp_nonneg (a := (((n : ℝ) + 1) * δ)) (δ := δ) (t : ℝ)
        have hramp1 := couplingRamp_le_one (a := (((n : ℝ) + 1) * δ)) (δ := δ) (t : ℝ)
        have hlold := mul_le_mul_of_nonneg_left hold.1 (sub_nonneg.mpr hramp1)
        have hlnew := mul_le_mul_of_nonneg_left hnew.1 hramp0
        have huold := mul_le_mul_of_nonneg_left hold.2 (sub_nonneg.mpr hramp1)
        have hunew := mul_le_mul_of_nonneg_left hnew.2 hramp0
        have hbudget' := mul_le_mul_of_nonneg_left (couplingRamp_time_budget hδ ht') hd
        grind

/-- Uniform-grid elapsed times match the affine interpolation endpoints exactly. -/
theorem coupledEntranceGridTime_uniform :
    coupledEntranceGridTime δ (fun _ => δ) n = (n + 1) * δ := by
  simp only [coupledEntranceGridTime, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Reflect all finite-grid interpolants into the negative path convention. -/
def couplingInterpolatedFamily {J : Type*} (δ : ℝ) (n : ℕ)
    (x : CoupledEntranceGridPath J n) : J → BrownianPath :=
  fun j => -(couplingGridInterpolant δ n (x j))

theorem measurable_couplingInterpolatedFamily :
    Measurable (couplingInterpolatedFamily (J := J) δ n) :=
  measurable_pi_iff.mpr fun j =>
    ((measurable_couplingGridInterpolant  n).comp (measurable_pi_apply j)).neg

/-- The actual continuous-path joint grid law. -/
def couplingInterpolatedGridMeasure {J : Type*}
    (v : J → ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : Measure (J → BrownianPath) :=
  (coupledEntranceGridMeasure v δ (fun _ => δ) hδ (fun _ => hδ) n).map
    (couplingInterpolatedFamily δ n)

theorem couplingInterpolatedGridMeasure_isProbabilityMeasure :
    IsProbabilityMeasure (couplingInterpolatedGridMeasure v δ hδ n) := by
  let _ := coupledEntranceGridMeasure_isProbabilityMeasure v δ (fun _ => δ) hδ (fun _ => hδ) n
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_couplingInterpolatedFamily  n).aemeasurable).mpr inferInstance

/-- Continuous interpolation introduces no error into the full marginal finite-grid law. -/
theorem couplingInterpolatedGridMeasure_coordinate_map (j : J) :
    (couplingInterpolatedGridMeasure v δ hδ n).map (fun F => F j) =
    (conditionedPositiveEntranceGridMeasure (v j) δ (fun _ => δ) (NNReal.coe_nonneg (v j))
      hδ (fun _ => hδ) n).map  fun x => - couplingGridInterpolant δ n x   := by
  rw [couplingInterpolatedGridMeasure, Measure.map_map (measurable_pi_apply j)
    (measurable_couplingInterpolatedFamily (δ := δ) n)]
  change (coupledEntranceGridMeasure v δ _ hδ ..).map
    ((fun x => - _ ) ∘  _ ) = _
  have hnegative : Measurable  fun x : _ =>
      - couplingGridInterpolant δ n x   := (measurable_couplingGridInterpolant (δ := δ) n).neg
  rw [← Measure.map_map hnegative (measurable_pi_apply j),
    coupledEntranceGridMeasure_coordinate_map]

/-- The common all-time order event is preserved by the actual interpolation pushforward. -/
theorem couplingInterpolatedGridMeasure_order_ae [Countable J] :
    ∀ᵐ F ∂couplingInterpolatedGridMeasure v δ hδ n,
      F ∈ negativeEntranceOrderSet  fun j =>  v j   := by
  apply (ae_map_iff (measurable_couplingInterpolatedFamily  n).aemeasurable
    (isClosed_negativeEntranceOrderSet fun j =>  v j ).measurableSet).mpr
  exact (coupledEntranceGridMeasure_order_ae v δ _ hδ ..).mono
    fun x =>  by
      intro hx j k _ hjk t
      obtain ⟨hlo, hhi⟩ := couplingGridInterpolant_order (t := t) hδ n (sub_nonneg.mpr hjk) (by
          intro i
          simpa only [coupledEntranceGridTime_uniform] using hx j k hjk i)
      change -couplingGridInterpolant δ n _ t ≤ -couplingGridInterpolant δ n _ t ∧
        -couplingGridInterpolant δ n _ t ≤
          -couplingGridInterpolant δ n _ t + ((v k : ℝ) - (v j : ℝ)) * _
      grind 

/-- The joint interpolation law in the probability-measure carrier used by Prokhorov. -/
def couplingInterpolatedGridProbability {J : Type*}
    (v : J → ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : ProbabilityMeasure (J → BrownianPath) :=
  ⟨couplingInterpolatedGridMeasure v δ hδ n,
    couplingInterpolatedGridMeasure_isProbabilityMeasure v hδ n⟩

end DOZZ.Proofs
