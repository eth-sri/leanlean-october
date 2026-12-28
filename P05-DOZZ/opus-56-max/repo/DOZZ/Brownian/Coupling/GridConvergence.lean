module

public import DOZZ.Brownian.Coupling.Interpolation
public import Mathlib.Topology.UniformSpace.HeineCantor
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Brownian.Coupling.RationalExtension
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal Classical

namespace DOZZ.Proofs

/-- The positive sampling time at grid index `k`. -/
def couplingGridSampleTime (δ : ℝ) (hδ : 0 < δ) (k : ℕ) : ℝ≥0 :=
  ⟨((k : ℝ) + 1) * δ, by positivity⟩

variable {δ : ℝ} (a : ℝ) {ε : ℝ} {p : BrownianPath} {t : ℝ≥0} (n : ℕ) (hδ : 0 < δ)

theorem couplingGridSampleTime_coe (k : ℕ) :
     couplingGridSampleTime δ hδ k  = (k + 1) * δ := rfl

/-- Convex interpolation retains a common endpoint error bound. -/
theorem coupling_convex_error {x y b r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx : |x - b| ≤ ε) (hy : |y - b| ≤ ε) :
    |(1 - r) * x + r * y - b| ≤ ε := by
  obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
  obtain ⟨hylo, hyhi⟩ := abs_le.mp hy
  have hlo0 := mul_le_mul_of_nonneg_left hxlo (sub_nonneg.mpr hr1)
  have hlo1 := mul_le_mul_of_nonneg_left hylo hr0
  have hhi0 := mul_le_mul_of_nonneg_left hxhi (sub_nonneg.mpr hr1)
  have hhi1 := mul_le_mul_of_nonneg_left hyhi hr0
  grind

/-- Interpolation error is bounded by the sampled path's modulus over one grid cell. -/
theorem couplingGridInterpolant_error (hp0 : p 0 = 0) {x : ConditionedEntranceGridPath n} (hsample : ∀ i , (x i).1 = p (couplingGridSampleTime δ hδ i.val)) (ht : t ≤ (n + 1) * δ) (hmodulus : ∀ s : ℝ≥0, |(s : ℝ) - t| ≤ δ → |p s - p t| ≤ ε) :
    |couplingGridInterpolant δ n x t - p t| ≤ ε := by
  induction n with
  | zero =>
      have hzero := hmodulus 0 (by
        simp_all)
      have hfirst := hmodulus (couplingGridSampleTime δ hδ 0) (by
        grind [couplingGridSampleTime_coe, NNReal.coe_nonneg])
      rw [hp0] at hzero
      have hs0 := hsample 0
      simp only [Fin.val_zero] at hs0
      rw [← hs0] at hfirst
      have h := coupling_convex_error (couplingRamp_nonneg (a := 0) (δ := δ) t)
        (couplingRamp_le_one (a := 0) (δ := δ) t) hzero hfirst
      change |(x 0).1 * couplingRamp .. - _| ≤ ε
      grind
  | succ n ih =>
      by_cases hbefore : t ≤ (n + 1) * δ
      · rw [couplingGridInterpolant_before_append hδ n x hbefore]
        bound
      · have hold : |p (couplingGridSampleTime δ hδ n) - _| ≤ ε := hmodulus _ (by
          rw [couplingGridSampleTime_coe]
          grind)
        have hnew : |p (couplingGridSampleTime δ hδ (n + 1)) - _| ≤ ε := hmodulus _ (by
          rw [couplingGridSampleTime_coe]
          grind)
        grind [couplingGridInterpolant_after_append, coupling_convex_error, couplingRamp_nonneg, couplingRamp_le_one]

/-- Sample a path in the positive finite-grid carrier, using a harmless fixed value whenever
one of its finitely many evaluations is nonpositive. -/
def couplingPositivePathSamples (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (p : BrownianPath) : ConditionedEntranceGridPath n :=
  fun i => if hp : 0 < p (couplingGridSampleTime δ hδ i.val) then
    ⟨p (couplingGridSampleTime δ hδ i.val), hp⟩ else ⟨1, by norm_num⟩

theorem couplingPositivePathSamples_eq {i : Fin (n + 1)} (hp : 0 < p (couplingGridSampleTime δ hδ i.val)) :
    (couplingPositivePathSamples δ hδ n p i).1 = p (couplingGridSampleTime δ hδ i.val) := by
  rw [couplingPositivePathSamples, dite_eq_left hp]

theorem measurable_couplingPositivePathSamples :
    Measurable (couplingPositivePathSamples δ hδ n) := by
  apply measurable_pi_iff.mpr
  intro i
  let f (p : BrownianPath) := if 0 < p (couplingGridSampleTime δ hδ i.val) then
                                p (couplingGridSampleTime δ hδ i.val) else 1
  have hpos p : 0 < f p := by
    grind
  have hms : Measurable  fun p => (⟨_, hpos p⟩ : ConditionedPositiveState)  := ((ContinuousMap.measurable_eval _).ite
                                                          (measurableSet_lt measurable_const (ContinuousMap.measurable_eval _)) measurable_const).subtype_mk
  rw [show (fun p  => couplingPositivePathSamples δ hδ ..) =
       fun p => ⟨f p, hpos p⟩  by
      grind [couplingPositivePathSamples]]
  assumption

/-- The sampled interpolant is an actual measurable whole-path random variable. -/
theorem measurable_couplingSampledInterpolant :
    Measurable  fun p => couplingGridInterpolant δ n (couplingPositivePathSamples δ hδ n p)  :=
  (measurable_couplingGridInterpolant  n).comp (measurable_couplingPositivePathSamples n hδ)

/-- The positive unconditional Rogers--Pitman candidate as a path probability law. -/
def rogersPitmanWienerProbability (a : ℝ) : ProbabilityMeasure BrownianPath :=
  ProbabilityMeasure.map (⟨wienerTripleMeasure, inferInstance⟩ : ProbabilityMeasure BrownianTriple)
    (rogersPitmanPath a)

/-- A single positive-time radial evaluation is strictly positive almost surely. A drift-free
coordinate already rules out the zero vector; no all-time polarity theorem is used. -/
theorem rogersPitmanWienerProbability_eval_positive_ae (ht : 0 < t) :
    ∀ᵐ p ∂(rogersPitmanWienerProbability a : Measure BrownianPath), 0 < p t := by
  let _ := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) ht.ne'
  have hnonzero : ∀ᵐ V ∂wienerTripleMeasure, V (1 : Fin 3) t ≠ 0 := by
    have hmeasure : wienerTripleMeasure {V | V (1 : _) t = 0} = 0 :=
      (((wienerTriple_coordinate_isBrownian _).hasLaw_eval t).measure_eq (measurableSet_singleton _)).trans (measure_singleton 0)
    apply ae_iff.mpr
    grind
  apply (ae_map_iff (measurable_rogersPitmanPath a).aemeasurable
    (measurableSet_lt measurable_const (ContinuousMap.measurable_eval t))).mpr
  filter_upwards [hnonzero] with V hV
  change 0 < ‖rogersPitmanVectorAt ..‖
  apply norm_pos_iff.mpr
  intro hzero
  apply hV
  simpa [rogersPitmanVectorAt] using (congrArg (fun z  => z (1 : Fin 3)) hzero)

/-- The entire countable collection of sampled radial evaluations is positive on one event. -/
theorem rogersPitmanWienerProbability_samples_positive_ae {δ : ℕ → ℝ} (hδ : ∀ m, 0 < δ m) (N : ℕ → ℕ) :
    ∀ᵐ p ∂(rogersPitmanWienerProbability a : Measure BrownianPath),
      ∀ m (i : Fin (N m + 1)), 0 < p (couplingGridSampleTime (δ m) (hδ m) i.val) := by
  apply ae_all_iff.mpr
  intro m
  apply ae_all_iff.mpr
  intro i
  apply rogersPitmanWienerProbability_eval_positive_ae
  change (0 : ℝ) < _ * _
  bound

/-- Reflecting the positive path law gives exactly the negative radial candidate. -/
theorem rogersPitmanWienerProbability_map_neg :
    (rogersPitmanWienerProbability a).map (fun p => -p) =
      negativeRogersPitmanWienerProbability a := by
  apply Subtype.ext
  change (wienerTripleMeasure.map _).map _ =
    wienerTripleMeasure.map _
  rw [Measure.map_map measurable_neg (measurable_rogersPitmanPath a)]
  rfl

/-- The dyadic mesh `(1/2)^m`. -/
def couplingDyadicMesh (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m

/-- Sample through horizon `m+1`, then use the constant terminal extension. -/
def couplingDyadicLastIndex (m : ℕ) : ℕ := (m + 1) * 2 ^ m - 1

theorem couplingDyadicMesh_pos (m : ℕ) : 0 < couplingDyadicMesh m := by
  unfold couplingDyadicMesh
  positivity

/-- The terminal sample time is exactly the growing horizon, including the initial dyadic level. -/
theorem couplingDyadicHorizon (m : ℕ) :
    ( couplingDyadicLastIndex m  + 1) * couplingDyadicMesh m = m + 1 := by
  rw [show  couplingDyadicLastIndex m  + 1 = (m + 1) * (2 : ℝ) ^ m by
      exact_mod_cast  by
          apply Nat.sub_add_cancel
          grind , couplingDyadicMesh]
  simp

end DOZZ.Proofs
