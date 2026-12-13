/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ConditionedEntranceFiniteChain
public import DOZZ.Brownian.Williams.StoppedPreterminalCylinders
public import DOZZ.GMC.Construction.GMCGeneralTilt
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.CompMap
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Topology.Order.Basic

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# A Wiener path law from the concrete equator GFF

The concrete scale-space white noise carries the equator GFF. Its continuous circle averages at
the origin give a real Brownian motion, which is pushed onto the continuous-path carrier
`BrownianPath`. The product of three copies supplies the independent coordinates for the
Rogers--Pitman map.
-/

/-- The concrete equator GFF supplies an unconditional Wiener probability law on paths. -/
theorem exists_wienerPathMeasure :
    ∃ W : Measure BrownianPath, IsProbabilityMeasure W ∧
      IsBrownianReal (fun t p => p t) W := by
  let P := GaussianFields.scaleSpaceWhiteNoiseMeasure 2
  have hX := isEquatorGFF_equatorGFFDistribution
  let _ := hX.1
  obtain ⟨Xc, hc⟩ := exists_equatorGFF_circle_average_witness equatorGFFDistribution hX
  obtain ⟨Y, hY, _, hYcont, _⟩ :=
    exists_continuous_circleAverage P equatorGFFDistribution Xc hX hc
  have hB := (circleAverage_origin_brownian P equatorGFFDistribution Y hX hY hYcont).1
  refine ⟨P.map (brownianContinuousPath (fun (t : ℝ≥0) ω => Y ω 0 (t : ℝ))),
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_brownianContinuousPath hB)).mpr inferInstance, ?_⟩
  exact brownianContinuousPath_isBrownian hB

/-- A fixed representative of the proved Wiener path law. -/
def wienerPathMeasure : Measure BrownianPath :=
  Classical.choose exists_wienerPathMeasure

instance isProbabilityMeasure_wienerPathMeasure : IsProbabilityMeasure wienerPathMeasure :=
  (Classical.choose_spec exists_wienerPathMeasure).1

/-- The canonical path evaluations under the chosen Wiener law are Brownian. -/
theorem wienerPathMeasure_isBrownian :
    IsBrownianReal (fun t p => p t) wienerPathMeasure :=
  (Classical.choose_spec exists_wienerPathMeasure).2

/-- The three-coordinate probability space for the unconditional radial construction. -/
def wienerTripleMeasure : Measure BrownianTriple :=
  brownianTripleMeasure wienerPathMeasure

instance isProbabilityMeasure_wienerTripleMeasure : IsProbabilityMeasure wienerTripleMeasure :=
  inferInstanceAs (IsProbabilityMeasure (brownianTripleMeasure wienerPathMeasure))

/-- Each of the three coordinate processes is a continuous real Brownian motion. -/
theorem wienerTriple_coordinate_isBrownian (i : Fin 3) :
    IsBrownianReal (fun t V => (V i) t) wienerTripleMeasure :=
  by
  /- Each coordinate process in the product construction is a Brownian motion with continuous
  paths. Its finite-dimensional laws follow by transporting Mathlib's Brownian law along the
  coordinate projection, while path continuity is part of the `BrownianPath` carrier. -/
  refine { toIsPreBrownianReal := ?_, cont := ?_ }
  · refine ⟨?_⟩
    intro I
    exact (wienerPathMeasure_isBrownian.toIsPreBrownianReal.hasLaw I).comp (brownianTriple_coordinatePath_hasLaw wienerPathMeasure i)
  · exact ae_of_all _ fun V => (V i).continuous

/-- The coordinate paths are mutually independent as whole random continuous paths. -/
theorem wienerTriple_coordinatePaths_independent :
    iIndepFun (fun i => (· i)) wienerTripleMeasure :=
  by
  /- The coordinate paths in the three-fold product are mutually independent. -/
  exact iIndepFun_pi (fun _ => measurable_id.aemeasurable)

/-- All three coordinates start from zero on a single full-probability event. -/
theorem wienerTriple_zero_ae :
    ∀ᵐ V ∂wienerTripleMeasure, ∀ i : Fin 3, V i 0 = 0 := by
  apply ae_all_iff.mpr
  intro i
  exact (wienerTriple_coordinate_isBrownian i).eval_zero_ae_eq_zero

/-- Applying the radial map now gives an unconditional continuous-path probability candidate.
Its entrance FDD characterization is a separate analytic identification. -/
def rogersPitmanWienerMeasure (μ : ℝ) : Measure BrownianPath :=
  rogersPitmanEntranceMeasure μ wienerPathMeasure

/-- Reflection of the unconditional radial construction. -/
def negativeRogersPitmanWienerMeasure (μ : ℝ) : Measure BrownianPath :=
  negativeRogersPitmanEntranceMeasure μ wienerPathMeasure

instance isProbabilityMeasure_negativeRogersPitmanWienerMeasure (μ : ℝ) :
    IsProbabilityMeasure (negativeRogersPitmanWienerMeasure μ) :=
  inferInstanceAs
    (IsProbabilityMeasure (negativeRogersPitmanEntranceMeasure μ wienerPathMeasure))

/-- Fixed-time coordinate evaluations have the product of three centered Gaussian laws. -/
theorem wienerTriple_eval_hasLaw (t : ℝ≥0) :
    HasLaw (fun V => (V · t))
      (Measure.pi (fun _ => gaussianReal 0 t)) wienerTripleMeasure := (wienerTriple_coordinatePaths_independent.comp
    _ (fun _ => ContinuousMap.measurable_eval t)).hasLaw_pi (fun i => (wienerTriple_coordinate_isBrownian i).hasLaw_eval t)

/-- The drifted Gaussian coordinates at a fixed time remain mutually independent. -/
theorem wienerTriple_drifted_eval_hasLaw (a : ℝ) (t : ℝ≥0) :
    HasLaw (fun V => fun i =>
      V i t + (if i = 0 then a * t else 0))
      (Measure.pi (fun i => gaussianReal (if i = 0 then a * t else 0) t))
      wienerTripleMeasure := by
  apply (wienerTriple_coordinatePaths_independent.comp
    (fun i p => p t + (if i = 0 then a * t else 0))
    (fun _ => (ContinuousMap.measurable_eval t).add_const _)).hasLaw_pi
  intro i
  simpa only [zero_add, Function.comp_def] using gaussianReal_add_const
    ((wienerTriple_coordinate_isBrownian i).hasLaw_eval t)
    _

/-- The unconditional radial evaluation has an explicit Gaussian-norm pushforward law.
Identifying this pushforward with the entrance density is the analytic spherical-integration step. -/
theorem rogersPitmanWienerMeasure_eval_map (a : ℝ) (t : ℝ≥0) :
    (rogersPitmanWienerMeasure a).map (· t) =
      (Measure.pi (fun i : Fin 3 => gaussianReal
        (if i = 0 then a * t else 0) t)).map
          (‖WithLp.toLp 2 ·‖) := by
  rw [rogersPitmanWienerMeasure, rogersPitmanEntranceMeasure,
    Measure.map_map (ContinuousMap.measurable_eval t) (measurable_rogersPitmanPath a),
    ← (wienerTriple_drifted_eval_hasLaw a t).map_eq]
  symm
  exact Measure.map_map (PiLp.continuous_toLp 2 _).norm.measurable
    (measurable_pi_iff.mpr fun i =>
      ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)).add_const _)

/-!
# Reflection input-law reduction to the lateral marginal

The two-sided conditioned path law is fixed by the one-sided entrance FDDs and path independence.
Together with independence of the lateral measure, this reduces reflection-moment transport to
uniqueness of the lateral-measure marginal law.
-/

/-- Two independent conditioned path pairs with the same drift parameter have the same pair law.
The one-path marginals agree by FDD uniqueness; independence then determines the pair law. -/
theorem twoSidedConditionedPathPair_law_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω')
    (B : Ω → BrownianPath × BrownianPath)
    (B' : Ω' → BrownianPath × BrownianPath) (ν : ℝ)
    (hB : IsTwoSidedConditionedBrownianProcess P B ν)
    (hB' : IsTwoSidedConditionedBrownianProcess P' B' ν) :
    P.map B = P'.map B' := by
  rcases hB with ⟨hB₁, hB₂, hBInd⟩
  rcases hB' with ⟨hB₁', hB₂', hB'Ind⟩
  rcases hB₁ with ⟨hB₁m, hB₁law⟩
  rcases hB₂ with ⟨hB₂m, hB₂law⟩
  rcases hB₁' with ⟨hB₁'m, hB₁'law⟩
  rcases hB₂' with ⟨hB₂'m, hB₂'law⟩
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hB₁m).1 hB₁law.2.1
  let : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff hB₁'m).1 hB₁'law.2.1
  refine Eq.trans (by
    simpa only [Prod.eta] using (indepFun_iff_map_prod_eq_prod_map_map hB₁m hB₂m).1 hBInd) ?_
  rw [isNegativeConditionedBrownianLaw_eq ν hB₁law hB₁'law, isNegativeConditionedBrownianLaw_eq ν hB₂law hB₂'law]
  exact ((indepFun_iff_map_prod_eq_prod_map_map hB₁'m hB₂'m).mp hB'Ind).symm

/-- For reflection data, equality of the lateral-measure marginals implies equality of the full
joint input laws. The conditioned path-pair marginal is fixed by the explicit entrance FDDs. -/
theorem reflection_jointInputLaw_eq_of_lateralLaw_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (γ α : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (B' : Ω' → BrownianPath × BrownianPath) (Z' : Ω' → Measure ℝ)
    (hData : IsReflectionData P γ α B Z)
    (hData' : IsReflectionData P' γ α B' Z')
    (hZlaw : P.map Z = P'.map Z') :
    P.map (fun ω => (B ω, Z ω)) = P'.map (fun ω => (B' ω, Z' ω)) := by
  rcases hData with ⟨hB, hZ, hBInd⟩
  rcases hData' with ⟨hB', hZ', hB'Ind⟩
  let : IsProbabilityMeasure P := hZ.2.2.1
  let : IsProbabilityMeasure P' := hZ'.2.2.1
  have hBlaw := twoSidedConditionedPathPair_law_eq P P' B B'
    (Q γ - α) hB hB'
  rcases hB with ⟨hB₁, hB₂, _⟩
  rcases hB' with ⟨hB₁', hB₂', _⟩
  rcases hB₁ with ⟨hB₁m, _⟩
  rcases hB₂ with ⟨hB₂m, _⟩
  rcases hB₁' with ⟨hB₁'m, _⟩
  rcases hB₂' with ⟨hB₂'m, _⟩
  have hZm := hZ.2.2.2.1
  refine Eq.trans ((indepFun_iff_map_prod_eq_prod_map_map ?_ hZm).1 hBInd) ?_
  · have hm := hB₁m.prodMk hB₂m
    simpa only [Prod.eta] using hm
  rw [hBlaw, hZlaw]
  exact ((indepFun_iff_map_prod_eq_prod_map_map (AEMeasurable.prodMk hB₁'m hB₂'m) hZ'.2.2.2.1).1 hB'Ind).symm

/-!
# Parameter bounds for the Brownian reflection moment

The physical charge interval is exactly the positive subcritical moment range for the
reflection mass, with drift `ν = Q - α`.
-/

/-- On the physical charge interval, the associated conditioned drift is positive and the
reflection exponent is a positive subcritical moment order. -/
theorem reflectionExponent_in_subcritical_range
    (γ α : ℝ) (hγ : 0 < γ) (hα : γ / 2 < α ∧ α < Q γ) :
    0 < Q γ - α ∧ 0 < reflectionExponent γ α ∧
      reflectionExponent γ α < 4 / γ ^ 2 := by
  have hsub : Q γ - α < 2 / γ := by
    dsimp [Q]
    nlinarith [hα.1]
  have hp : 0 < reflectionExponent γ α := div_pos (mul_pos (by norm_num) (sub_pos.mpr hα.2)) hγ
  have hpupper : reflectionExponent γ α < 4 / γ ^ 2 := by
    unfold reflectionExponent
    refine lt_of_lt_of_eq (b := 2 * (2 / γ) / γ) ?_ ?_
    · gcongr
    ring
  grind

/-- The Brownian reflection moment order tends to zero as the charge tends to `Q`. -/
theorem tendsto_reflectionExponent_at_Q (γ : ℝ) :
    Tendsto (reflectionExponent γ) (𝓝 (Q γ)) (𝓝 0) := by
  have hcont : ContinuousAt (reflectionExponent γ) (Q γ) := by
    unfold reflectionExponent
    fun_prop
  simpa [reflectionExponent] using hcont.tendsto

/-!
# Analytic endpoint reduction for the reflection coefficient

The full zero-drift theorem supplies the small-power moment limit. This file proves the remaining
scalar limit: that moment limit forces the Brownian reflection coefficient to tend to `-1`.
-/

/-- If the unit-volume reflection moment tends to one at `Q`, then the full probabilistic
reflection coefficient tends to `-1`. -/
theorem reflectionR_tendsto_Q_of_reflectionBarR
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ μ : ℝ)
    (hγ : 0 < γ) (hμ : 0 < μ)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hBar : Tendsto
      (fun α : ℝ => reflectionBarR P γ α (B α) Z)
      (𝓝[<] (Q γ)) (𝓝 1)) :
    Tendsto (fun α : ℝ => reflectionR P γ μ α (B α) Z)
      (𝓝[<] (Q γ)) (𝓝 (-1)) := by
  let p : ℝ → ℝ := reflectionExponent γ
  have hp0 : Tendsto p (𝓝[<] (Q γ)) (𝓝 0) := by
    simpa [p] using
      (tendsto_reflectionExponent_at_Q γ).mono_left nhdsWithin_le_nhds
  have hpPos : ∀ᶠ α : ℝ in 𝓝[<] (Q γ), 0 < p α := by
    filter_upwards [self_mem_nhdsWithin] with α hα
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hα)) hγ
  have hnegp : Tendsto (fun α : ℝ => ((-p α : ℝ) : ℂ))
      (𝓝[<] (Q γ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun x => ((-x : ℝ) : ℂ)) := by fun_prop
      convert hcont.continuousAt.tendsto.comp hp0 using 1
      · ext α
        rfl
      · simp
    · filter_upwards [hpPos] with α hα
      exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hα.ne')
  have hgammaNegReal : Tendsto
      (fun α => -(p α * Real.Gamma (-p α)))
      (𝓝[<] (Q γ)) (𝓝 1) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp (Complex.tendsto_self_mul_Gamma_nhds_zero.comp hnegp)
    have hre' : Tendsto (fun α : ℝ => Complex.re
        (((-p α : ℝ) : ℂ) * Complex.Gamma ((-p α : ℝ) : ℂ)))
        (𝓝[<] (Q γ)) (𝓝 1) := hre
    conv at hre' => arg 1; ext α; rw [Complex.Gamma_ofReal]; simp
    exact hre'
  have hgammaReal : Tendsto
      (fun α => p α * Real.Gamma (-p α))
      (𝓝[<] (Q γ)) (𝓝 (-1)) := by
    have h := hgammaNegReal.neg
    simpa using h
  conv => arg 1; equals (fun α => μ ^ p α * (p α * Real.Gamma (-p α)) *
    reflectionBarR P γ α (B α) Z) =>
    funext α
    simp [reflectionR, p, reflectionExponent, mul_comm, mul_left_comm]
  have h := (((Real.continuousAt_const_rpow hμ.ne').tendsto.comp hp0).mul hgammaReal).mul hBar
  simpa using h

/-- The zero-drift moment limit (`DOZZ.reflectionMoment_zeroDrift_tendsto_one`),
reparameterized by `ν = Q γ - α`, implies the endpoint limit for the full reflection
coefficient. -/
theorem reflectionR_tendsto_Q_of_zeroDriftMoment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ μ : ℝ)
    (hγ : 0 < γ) (hμ : 0 < μ)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hMoment : Tendsto
      (fun ν =>
        (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ
          (B (Q γ - ν)) Z ω) (2 * ν / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun α : ℝ => reflectionR P γ μ α (B α) Z)
      (𝓝[<] (Q γ)) (𝓝 (-1)) := by
  have hQsub : Tendsto (Q γ - ·)
      (𝓝[<] (Q γ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (Q γ - ·) (Q γ) := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact sub_pos.mpr hα
  apply reflectionR_tendsto_Q_of_reflectionBarR P γ μ hγ hμ B Z
  have hEq : (fun α : ℝ => reflectionBarR P γ α (B α) Z) =
      (fun α =>
        (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ
          (B (Q γ - (Q γ - α))) Z ω)
          (2 * (Q γ - α) / γ) ∂P).toReal) := by
    funext α
    simp [reflectionBarR, reflectionExponent]
  exact hEq ▸ hMoment.comp hQsub

/-!
# Brownian reflection coefficient algebraic bridge

This module isolates the scalar reduction from the full reflection coefficient to its unit-volume
moment. It uses only definition modules; witness independence is proved separately.
-/

/-!
# Positivity of reflection moments from lateral intensity

Positive lateral intensity on one bounded interval gives positive probability of nonzero interval
mass. The Brownian exponential weight is strictly positive at every point, so the two-sided mass,
and each positive power of it, is positive on a set of positive probability. This proves strict
positivity of the moment without assuming that the lateral interval mass is positive almost surely.
-/

private theorem twoSidedReflectionMass_pos_of_Ioc_mass_pos
    {Ω : Type*} [MeasurableSpace Ω]
    (γ : ℝ) (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (ω : Ω) (hZ : 0 < Z ω (Set.Ioc 0 1)) :
    0 < twoSidedReflectionMass γ B Z ω := by
  let I : Set ℝ := Set.Ioc 0 1
  let f : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s))
  let K : Set ℝ≥0 := Set.Icc 0 1
  let g : ℝ≥0 → ℝ := (γ * (B ω).1 ·)
  have hg : Continuous g := by fun_prop
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ≥0) ≤ 1)) hg.continuousOn
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (g s₀))
  have hc₀ : 0 < c₀ := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hlower : ∀ s ∈ I, c₀ ≤ f s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    let t : ℝ≥0 := ⟨s, hs0.le⟩
    have htK : t ∈ K := by
      refine ⟨t.property, ?_⟩
      exact_mod_cast hs.2
    have hvalue : twoSidedConditionedValue B ω s = (B ω).1 t := by
      simp [twoSidedConditionedValue, t, hs0.le]
    have hExp : Real.exp (g s₀) ≤ Real.exp (g t) :=
      Real.exp_le_exp.mpr (hmin htK)
    simp [f, c₀, hvalue]
    exact ENNReal.ofReal_le_ofReal hExp
  have hset : c₀ * Z ω I ≤ ∫⁻ s in I, f s ∂Z ω := by
    refine le_of_eq_of_le (b := ∫⁻ s in I, c₀ ∂Z ω) ?_ ?_
    · simp
    apply setLIntegral_mono' measurableSet_Ioc
    assumption
  have hIpos : 0 < ∫⁻ s in I, f s ∂Z ω :=
    lt_of_lt_of_le (ENNReal.mul_pos (ne_of_gt hc₀) (ne_of_gt hZ)) hset
  have hfull : twoSidedReflectionMass γ B Z ω = ∫⁻ s, f s ∂Z ω := rfl
  exact hfull ▸ lt_of_lt_of_le hIpos (by
    rw [← lintegral_indicator measurableSet_Ioc]
    apply lintegral_mono
    intro s
    by_cases hs : s ∈ I
    · simp [I, hs]
    · simp [I, hs])

/-- For source-characterized reflection data, the lateral first-moment intensity already implies
strict positivity of the reflection coefficient whenever its defining moment is finite. The only
remaining hypothesis is the subcritical moment bound; it is not hidden in the source predicate. -/
theorem reflectionBarR_pos_of_reflectionData_of_moment_finite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ α : ℝ)
    (hγ : 0 < γ) (_hγ2 : γ < 2) (hα : γ / 2 < α ∧ α < Q γ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α B Z)
    (hMoment : (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω)
      (reflectionExponent γ α) ∂P) < ⊤) :
    0 < reflectionBarR P γ α B Z ∧
      (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω)
        (reflectionExponent γ α) ∂P) < ⊤ := by
  rcases hData with ⟨hBrownian, hLateral, _hIndependent⟩
  rcases hBrownian with ⟨⟨hB₁, _hLaw₁⟩, ⟨hB₂, _hLaw₂⟩, _hIndependentSides⟩
  rcases hLateral with ⟨_hγpos, _hγlt, _hP, hZ, hZlocal, _hTranslation,
    _hReflection, hIntensity, _hSource⟩
  have hPair := (hB₁.prodMk hB₂).prodMk hZ
  have hMass := by
    refine (aemeasurable_reflectionMassInput_map_of_locallyFinite P γ
      _ hPair ?_).comp_aemeasurable hPair
    filter_upwards [hZlocal] with ω hω
    intro n
    simpa [LocallyFiniteOnTranslationWindows, translationWindow] using
      hω _ n
  /- Positive interval intensity implies a positive reflection moment of every positive order. -/
  have hMomentPos :
      0 < ∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) (reflectionExponent γ α) ∂P := by
    let V : Ω → ℝ≥0∞ := (Z · (Set.Ioc 0 1))
    have hV : AEMeasurable V P :=
      (Measure.measurable_coe measurableSet_Ioc).comp_aemeasurable hZ
    let Vm : Ω → ℝ≥0∞ := hV.mk V
    have hVm : Measurable Vm := hV.measurable_mk
    have hVtoVm : V =ᵐ[P] Vm := hV.ae_eq_mk
    let S : Set Ω := {ω | 0 < Vm ω}
    have hSmeas : MeasurableSet S := measurableSet_lt measurable_const hVm
    have hVint : 0 < ∫⁻ ω, Vm ω ∂P := by
      rw [← lintegral_congr_ae hVtoVm]
      exact (hIntensity 0 1 (by norm_num) ▸ ENNReal.ofReal_pos.mpr (by positivity))
    have hsuppV : Function.support Vm = S := by
      ext ω
      simp [Function.mem_support, S, pos_iff_ne_zero]
    have hSpos : 0 < P S := by
      exact hsuppV.symm ▸ (lintegral_pos_iff_support hVm).mp hVint
    let F : Ω → ℝ≥0∞ := fun ω =>
      ENNReal.rpow (twoSidedReflectionMass γ B Z ω) (reflectionExponent γ α)
    have hF : AEMeasurable F P := by
      exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hMass
    let Fm : Ω → ℝ≥0∞ := hF.mk F
    have hFm : Measurable Fm := hF.measurable_mk
    have hFtoFm : F =ᵐ[P] Fm := hF.ae_eq_mk
    have hSsupport : ∀ᵐ ω ∂P, ω ∈ S → ω ∈ Function.support Fm := by
      filter_upwards [hVtoVm, hFtoFm] with ω hVω hFω
      intro hSω
      have hVpositive : 0 < V ω := by exact hVω ▸ hSω
      have hMasspositive : 0 < twoSidedReflectionMass γ B Z ω :=
        twoSidedReflectionMass_pos_of_Ioc_mass_pos γ B Z ω (by assumption)
      have hFpositive : 0 < F ω :=
        ENNReal.rpow_pos_of_nonneg hMasspositive (le_of_lt (reflectionExponent_in_subcritical_range γ α hγ hα).2.1)
      change _ ≠ 0
      exact hFω.symm ▸ ne_of_gt hFpositive
    have hFsupportPositive : 0 < P (Function.support Fm) :=
      lt_of_lt_of_le hSpos (measure_mono_ae hSsupport)
    have hFmint : 0 < ∫⁻ ω, Fm ω ∂P :=
      (lintegral_pos_iff_support hFm).2 hFsupportPositive
    exact lt_of_lt_of_eq hFmint (lintegral_congr_ae hFtoFm).symm
  have htoRealPos :=
    ENNReal.toReal_pos (ne_of_gt hMomentPos) hMoment.ne
  exact ⟨(by assumption), hMoment⟩

/-!
# Full-history conditional expectation for rational future avoidance

The full rational future is already disintegrated by the deterministic-time endpoint kernel.
This file records the avoidance event as a decreasing sequence of finite rational cylinders and
passes its conditional expectations to the all-rational event in `L¹`.
-/

/-- A rational future-coordinate constraint, vacuous at nonpositive relative times. -/
def conditionedPositiveFutureAvoidanceCoordinate (t c : ℝ≥0) (q : ℚ) : Set BrownianPath :=
  if _hq : 0 < (q : ℝ) then
    {p | c < conditionedPositiveFutureRationalEvals t p q}
  else Set.univ

/-- Strict avoidance on every positive rational future offset. -/
def conditionedPositiveFutureRationalAvoidance (t c : ℝ≥0) : Set BrownianPath :=
  ⋂ q : ℚ, conditionedPositiveFutureAvoidanceCoordinate t c q

theorem measurableSet_conditionedPositiveFutureAvoidanceCoordinate
    (t c : ℝ≥0) (q : ℚ) :
    MeasurableSet (conditionedPositiveFutureAvoidanceCoordinate t c q) := by
  by_cases hq : 0 < (q : ℝ)
  · simp only [conditionedPositiveFutureAvoidanceCoordinate, hq]
    exact measurableSet_lt measurable_const
      ((measurable_pi_apply q).comp (measurable_conditionedPositiveFutureRationalEvals t))
  · simp [conditionedPositiveFutureAvoidanceCoordinate, hq]

/-- Sequence-space version of the rational future avoidance event, used in endpoint-kernel
integrals. -/
def conditionedPositiveFutureAvoidanceSequence (c : ℝ≥0) : Set (ℚ → ℝ) :=
  {y | ∀ q : ℚ, 0 < (q : ℝ) → c < y q}

/-- The full-history conditional expectation of a rational-future test restricted to strict
rational avoidance is the endpoint-kernel integral. This applies to arbitrary strongly measurable
future tests, not only cylinders. -/
theorem conditionedPositiveHistory_condExp_rationalFuture_avoidance
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (t : ℝ≥0) (ht : 0 < t) (c : ℝ≥0)
    (G : (ℚ → ℝ) → ℝ) (hG : StronglyMeasurable G)
    (hGint : Integrable (fun p => G (conditionedPositiveFutureRationalEvals t p)) P) :
    P[fun p => (conditionedPositiveFutureRationalAvoidance t c).indicator
        (fun p => G (conditionedPositiveFutureRationalEvals t p)) p |
        conditionedPositiveNaturalFiltration t] =ᵐ[P]
      fun p => ∫ y, (conditionedPositiveFutureAvoidanceSequence c).indicator G y ∂
        conditionedPositiveEndpointFutureKernel t P (conditionedPositiveHistory t p) := by
  let A := conditionedPositiveFutureAvoidanceSequence c
  have hA : MeasurableSet A := by
    have hrepr : ({y : ℚ → ℝ | ∀ q : ℚ, 0 < (q : ℝ) → (c : ℝ) < y q} : Set (ℚ → ℝ)) =
        ⋂ q : ℚ, {y : ℚ → ℝ | 0 < (q : ℝ) → (c : ℝ) < y q} := by
      ext y
      simp
    change MeasurableSet
      {y : ℚ → ℝ | ∀ q : ℚ, 0 < (q : ℝ) → c < y q}
    rw [hrepr]
    apply MeasurableSet.iInter
    intro q
    conv => rhs; equals if hq : 0 < (q : ℝ) then {y : ℚ → ℝ | (c : ℝ) < y q} else Set.univ => grind
    split_ifs with hq
    · exact measurableSet_lt measurable_const (measurable_pi_apply q)
    · exact MeasurableSet.univ
  have hcond := conditionedPositiveHistory_condExp_rationalFuture hP t ht
    (A.indicator G) (hG.indicator hA) (hGint.indicator (hA.preimage (measurable_conditionedPositiveFutureRationalEvals t)))
  have hpath : (conditionedPositiveFutureRationalAvoidance t c).indicator
      (fun p => G (conditionedPositiveFutureRationalEvals t p)) =
      fun p => A.indicator G (conditionedPositiveFutureRationalEvals t p) := by
    funext p
    have hmem : p ∈ conditionedPositiveFutureRationalAvoidance t c ↔
        conditionedPositiveFutureRationalEvals t p ∈ A := by
      rw [show conditionedPositiveFutureRationalAvoidance t c =
          (conditionedPositiveFutureRationalEvals t) ⁻¹' A by
        ext p
        simp only [conditionedPositiveFutureRationalAvoidance, Set.mem_iInter,
          conditionedPositiveFutureAvoidanceCoordinate, Set.mem_preimage, A,
          ]
        constructor
        · intro h q hq
          grind
        · intro h q
          by_cases hq : 0 < (q : ℝ)
          · simpa [hq] using h q hq
          · simp [hq]]
      rfl
    by_cases hp : p ∈ conditionedPositiveFutureRationalAvoidance t c
    · have hp' := hmem.mp hp
      simp [hp, hp']
    · have hp' : conditionedPositiveFutureRationalEvals t p ∉ A := fun h => hp (hmem.mpr h)
      simp [hp, hp']
  rwa [hpath]

/-!
# A finite conditioned past and one later state

The exact finite past/future density is transported from the one-coordinate future vector to
its real coordinate. This is the deterministic-time factorization used for marked last exits.
-/

/-- The one-state transition kernel after a finite past, with its literal zero density at
nonpositive past endpoints. -/
def conditionedPastStateKernel (ν dt : ℝ) (k : ℕ) :
    Kernel (Fin (k+1) → ℝ) ℝ :=
  (Kernel.const (Fin (k+1) → ℝ) (volume : Measure ℝ)).withDensity
    (fun x y => ENNReal.ofReal (max 0
      (conditionedPositiveTransitionDensity ν dt (x (Fin.last k)) y)))

theorem measurable_conditionedPastStateKernel_density (ν dt : ℝ) (k : ℕ) :
    Measurable (fun z : (Fin (k+1) → ℝ) × ℝ => ENNReal.ofReal (max 0
      (conditionedPositiveTransitionDensity ν dt (z.1 (Fin.last k)) z.2))) := by
  have hp : Measurable (fun z : (Fin (k+1) → ℝ) × ℝ =>
      conditionedPositiveTransitionDensity ν dt (z.1 (Fin.last k)) z.2) := by
    have hpair : Measurable (fun z : (Fin (k+1) → ℝ) × ℝ =>
        (z.1 (Fin.last k), z.2)) :=
      ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
    exact (measurable_conditionedPositiveTransitionDensity_pair ν dt).comp hpair
  fun_prop

instance (ν dt : ℝ) (k : ℕ) : IsSFiniteKernel (conditionedPastStateKernel ν dt k) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro x y
  exact ENNReal.ofReal_ne_top

/-!
# Deterministic entrance marginals

The finite-dimensional characterization identifies the positive-coordinate state at each
positive deterministic time with the explicit entrance measure. This is the marginal input for
the large-time last-exit estimates.
-/

/-- The positive-coordinate state at a deterministic positive time has the entrance law. -/
theorem conditionedPositiveStateAt_map_eq_entranceMeasure
    {ν : ℝ} {P : Measure BrownianPath}
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (t : ℝ≥0) (ht : 0 < t) :
    P.map (fun p => -p t) = conditionedPositiveEntranceMeasure ν t := by
  let X : BrownianPath → ℝ := fun p => -p t
  let Y : BrownianPath → ℝ := fun p => -p (t + 1)
  have hX : Measurable X := (ContinuousMap.measurable_eval t).neg
  have hY : Measurable Y := (ContinuousMap.measurable_eval (t + 1)).neg
  have hpair := negativeConditionedLaw_twoTime_compProd hP t 1 ht (by norm_num)
  have hpair' : P.map (fun p => (X p, Y p)) =
      conditionedPositiveEntranceMeasure ν t ⊗ₘ
        conditionedPositiveTransitionKernelOnReal ν 1 := by
    assumption
  have : IsProbabilityMeasure (conditionedPositiveEntranceMeasure ν t) :=
    isProbabilityMeasure_conditionedPositiveEntranceMeasure ν _ hP.1 ht
  have : IsMarkovKernel (conditionedPositiveTransitionKernelOnReal ν 1) :=
    by
    refine ⟨fun x => ?_⟩
    by_cases hx : 0 < x
    · exact conditionedPositiveTransitionKernelOnReal_apply_of_pos hx ▸ isProbabilityMeasure_conditionedPositiveTransitionMeasure ν 1 x hP.1 (by norm_num) hx
    · exact conditionedPositiveTransitionKernelOnReal_apply_of_nonpos (le_of_not_gt hx) ▸ isProbabilityMeasure_conditionedPositiveEntranceMeasure ν 1 hP.1 (by norm_num)
  have hstate : P.map X = (P.map fun p => (X p, Y p)).fst := by
    rw [Measure.fst_map_prodMk hX hY]
  refine Eq.trans hstate ?_
  exact congrArg Measure.fst hpair' ▸ Measure.fst_compProd _ _

/-- The state event has the corresponding real probability measure, hence its mass is the
entrance CDF. -/
theorem conditionedPositiveStateAt_measureReal_Iic
    {ν : ℝ} {P : Measure BrownianPath}
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (t : ℝ≥0) (ht : 0 < t) (z : ℝ) :
    P.real {p | -p t ≤ z} =
      ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t) z := by
  let X : BrownianPath → ℝ := fun p => -p t
  have : IsProbabilityMeasure P := hP.2.1
  have : IsProbabilityMeasure (conditionedPositiveEntranceMeasure ν t) :=
    isProbabilityMeasure_conditionedPositiveEntranceMeasure ν _ hP.1 ht
  erw [← map_measureReal_apply (ContinuousMap.measurable_eval t).neg measurableSet_Iic,
    conditionedPositiveStateAt_map_eq_entranceMeasure hP t ht,
    ProbabilityTheory.cdf_eq_real]

/-!
# Escape of deterministic entrance states

The explicit entrance density and its drift ordering show that the state tends to infinity in
probability. This is the one-time estimate used with the deterministic-time avoidance factor to
control late visits.
-/

private theorem conditionedPositiveZeroDriftCDF_le_power
    {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure 0 t) c ≤
      Real.sqrt (2 / Real.pi) * c ^ 3 / t ^ (3 / 2 : ℝ) := by
  let f := conditionedPositiveEntranceDensity 0 t
  let S := Set.Ioc 0 c
  let K : ℝ := Real.sqrt (2 / Real.pi) * c ^ 2 / t ^ (3 / 2 : ℝ)
  let g := S.indicator (fun _ => K)
  have hfg : ∀ y ∈ Set.Iic c, f y ≤ g y := by
    intro y hy
    by_cases hy0 : y ≤ 0
    · rw [show f y = 0 by
        simp [f, conditionedPositiveEntranceDensity, hy0]]
      simp [g, S, Set.indicator_of_notMem, hy0]
    · have hypos := lt_of_not_ge hy0
      have hyS : y ∈ S := ⟨hypos, hy⟩
      have hexp : Real.exp (-y ^ 2 / (2 * t)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        apply div_nonpos_of_nonpos_of_nonneg
        · exact neg_nonpos.mpr (sq_nonneg y)
        · positivity
      have hySq : y ^ 2 ≤ c ^ 2 := by
        have hprod :=
          mul_nonneg (sub_nonneg.mpr hy)
            (add_nonneg (le_of_lt hc) (le_of_lt hypos))
        nlinarith [hprod]
      have hsqrt : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
      have hcoeff : 0 ≤ Real.sqrt (2 / Real.pi) * c ^ 2 :=
        mul_nonneg hsqrt (sq_nonneg c)
      have hden : 0 < t ^ (3 / 2 : ℝ) := by positivity
      have hbound : f y ≤ K := by
        trans Real.sqrt (2 / Real.pi) * y ^ 2 / t ^ (3 / 2 : ℝ) *
          Real.exp (-y ^ 2 / (2 * t))
        · simp [f, conditionedPositiveEntranceDensity, ht, hypos]
        dsimp [K]
        refine le_of_eq_of_le (b := (Real.sqrt (2 / Real.pi) * y ^ 2 *
          Real.exp (-y ^ 2 / (2 * t))) * (t ^ (3 / 2 : ℝ))⁻¹) ?_ ?_
        · ring
        refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (by
          calc
            _ ≤ Real.sqrt (2 / Real.pi) * c ^ 2 * Real.exp (-y ^ 2 / (2 * t)) := by
              gcongr
            _ ≤ Real.sqrt (2 / Real.pi) * c ^ 2 := by
              bound) (inv_nonneg.mpr hden.le)) ?_
        ring
      simpa [g, Set.indicator_of_mem hyS] using hbound
  have hmono := setIntegral_mono_on (integrable_conditionedPositiveEntranceDensity (by norm_num) ht).integrableOn ((integrable_indicator_iff measurableSet_Ioc).2
    (integrableOn_const measure_Ioc_lt_top.ne)).integrableOn
    measurableSet_Iic hfg
  have hsubset : S ⊆ Set.Iic c := by
    intro y hy
    exact hy.2
  have hupper : (∫ y in Set.Iic c, g y) = K * c := by
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr hsubset, setIntegral_const, smul_eq_mul]
    rw [Real.volume_real_Ioc_of_le hc.le]
    ring
  rw [conditionedPositiveEntranceMeasure_cdf_eq_integral (by norm_num) ht]
  grind

/-- The lower tail of the entrance state tends to zero at large deterministic times. -/
theorem conditionedPositiveEntranceMeasure_cdf_tendsto_zero_atTop
    {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    Tendsto (fun t => ProbabilityTheory.cdf
      (conditionedPositiveEntranceMeasure ν t) c) atTop (𝓝 0) := by
  have hupper := by
        simpa only [mul_zero] using
          (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 2 : ℝ))).const_mul
            (Real.sqrt (2 / Real.pi) * c ^ 3)
  have hνbound : ∀ᶠ t : ℝ in atTop,
      0 ≤ ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t) c ∧
      ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t) c ≤
        Real.sqrt (2 / Real.pi) * c ^ 3 * t ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    constructor
    · exact ProbabilityTheory.cdf_nonneg _ _
    · rw [Real.rpow_neg (le_of_lt ht), ← div_eq_mul_inv]
      exact le_trans (by
        rw [conditionedPositiveEntranceMeasure_cdf_eq_integral
              hν.le ht,
          conditionedPositiveEntranceMeasure_cdf_eq_integral
              (ν := 0) (t := t) (z := c) (by norm_num) ht]
        exact conditionedPositiveEntranceDensity_drift_cdf_le
          (by norm_num) hν.le ht c) (conditionedPositiveZeroDriftCDF_le_power ht hc)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    hupper
    (Filter.Eventually.of_forall fun t =>
      ProbabilityTheory.cdf_nonneg _ c)
    (hνbound.mono fun _ h => h.2)

/-- The conditioned path's positive coordinate escapes every fixed lower interval in real
measure at large deterministic times. -/
theorem conditionedPositiveStateAt_measureReal_Iic_tendsto_zero_atTop
    {ν : ℝ} {P : Measure BrownianPath}
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hν : 0 < ν) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t => P.real {p | -p t ≤ c})
      atTop (𝓝 0) := by
  apply ((conditionedPositiveEntranceMeasure_cdf_tendsto_zero_atTop hν hc).comp (NNReal.tendsto_coe_atTop.mpr
    tendsto_id)).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (conditionedPositiveStateAt_measureReal_Iic
    hP t (by exact_mod_cast ht) c).symm

/-!
# Deterministic-time characterization of a last exit

The last-exit distribution is obtained by asking whether the future visits the level after a
deterministic time. This order-theoretic lemma isolates that event identity; probabilistic
conditioning is then applied at the deterministic time, never at the last exit itself.
-/

/-- If the set of visits to `-c` is bounded, the last-exit time is at most `t` exactly when the
path does not visit `-c` at any later time. -/
theorem negativeLastExitTime_le_iff_no_future_visit
    (p : BrownianPath) (c : ℝ) (t : ℝ≥0)
    (hbounded : BddAbove {u : ℝ≥0 | p u = -c}) :
    negativeLastExitTime p c ≤ t ↔ ∀ u : ℝ≥0, t < u → p u ≠ -c := by
  rw [negativeLastExitTime]
  let A := {u | p u = -c}
  by_cases hA : A.Nonempty
  · constructor
    · intro hlast u htu hu
      have hu_le := le_csSup hbounded hu
      grind
    · intro havoid
      apply csSup_le hA
      grind
  · constructor
    · intro _ u _ hu
      exact hA ⟨u, hu⟩
    · intro _
      simp [A, Set.not_nonempty_iff_eq_empty.mp hA]

/-- A finite last exit of a continuous path is attained. The hit set is closed, so its supremum
belongs to the set whenever it is nonempty and bounded above. -/
theorem negativeLastExitTime_mem_of_nonempty_bddAbove
    (p : BrownianPath) (c : ℝ)
    (hnonempty : ({u : ℝ≥0 | p u = -c}).Nonempty)
    (hbounded : BddAbove {u : ℝ≥0 | p u = -c}) :
    p (negativeLastExitTime p c) = -c := by
  have hclosed : IsClosed ({u | p u = -c}) := isClosed_singleton.preimage p.continuous
  exact hclosed.csSup_mem hnonempty hbounded

/-- Right endpoint of the dyadic mesh cell strictly containing a nonnegative last-exit time.
The strict upper endpoint convention avoids any ambiguity when the last exit itself is dyadic. -/
def dyadicLastExitCeilingTime (n : ℕ) (L : ℝ≥0) : ℝ≥0 :=
  ⟨((Nat.floor ((L : ℝ) * (2 : ℝ) ^ n) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩

/-- The deterministic dyadic ceiling lies strictly after `L` and less than one mesh width
after it. Thus it converges to `L`; each ceiling is a deterministic time on its corresponding
mesh cell. -/
theorem dyadicLastExitCeilingTime_bounds (n : ℕ) (L : ℝ≥0) :
    L < dyadicLastExitCeilingTime n L ∧
      dyadicLastExitCeilingTime n L ≤ L + 1 / 2 ^ n := by
  let a : ℝ := 2 ^ n
  have ha : 0 < a := by positivity
  have hfloor_le : Nat.floor (L * a) ≤ L * a :=
    Nat.floor_le (by positivity)
  constructor
  · change L <
      ((Nat.floor ((L : ℝ) * a) + 1 : ℕ) : ℝ) / a
    push_cast
    rw [lt_div_iff₀ ha]
    exact_mod_cast Nat.lt_floor_add_one _
  · change ((Nat.floor ((L : ℝ) * a) + 1 : ℕ) : ℝ) / a ≤
      (L : ℝ) + 1 / a
    rw [div_le_iff₀ ha]
    grind

/-- The deterministic dyadic ceiling times converge to the given nonnegative time. -/
theorem dyadicLastExitCeilingTime_coe_tendsto (L : ℝ≥0) :
    Tendsto (fun n : ℕ => (dyadicLastExitCeilingTime n L : ℝ)) atTop (𝓝 L) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
    (fun n => (dyadicLastExitCeilingTime_bounds n L).1.le)
    (fun n => (dyadicLastExitCeilingTime_bounds n L).2)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Function _root_.Set
open scoped _root_.NNReal

/-!
# Deterministic dyadic cells for the last-exit shift

The last-exit dyadic approximation uses a random last-exit time only to select a cell. Within
each cell its right endpoint is a deterministic mesh point. This module records that partition
and the endpoint identity needed when applying the deterministic-time avoidance formula cell by
cell.
-/

/-- The half-open dyadic cell indexed by the integer part of `2^n L`. -/
def dyadicLastExitCell (n k : ℕ) : Set ℝ≥0 :=
  {L | Nat.floor ((L : ℝ) * (2 : ℝ) ^ n) = k}

/-- The floor-indexed definition is exactly the usual left-closed, right-open dyadic interval. -/
theorem mem_dyadicLastExitCell_iff_interval (n k : ℕ) (L : ℝ≥0) :
    L ∈ dyadicLastExitCell n k ↔
      (k / 2 ^ n) ≤ (L : ℝ) ∧
        (L : ℝ) < ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  change Nat.floor ((L : ℝ) * (2 : ℝ) ^ n) = k ↔ _
  have ha : 0 < (2 : ℝ) ^ n := by positivity
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · rw [div_le_iff₀ ha]
      exact hlo
    · rw [lt_div_iff₀ ha]
      push_cast at hhi ⊢
      exact hhi
  · rintro ⟨hlo, hhi⟩
    constructor
    · rw [div_le_iff₀ ha] at hlo
      exact hlo
    · rw [lt_div_iff₀ ha] at hhi
      push_cast at hhi ⊢
      exact hhi

/-- On a fixed dyadic cell the random last-exit ceiling is one deterministic mesh endpoint. -/
theorem dyadicLastExitCeilingTime_eq_of_mem_cell
    (n k : ℕ) (L : ℝ≥0) (hL : L ∈ dyadicLastExitCell n k) :
    dyadicLastExitCeilingTime n L =
      ⟨(k + 1 : ℕ) / 2 ^ n, by positivity⟩ := by
  apply Subtype.ext
  simp only [dyadicLastExitCeilingTime, dyadicLastExitCell, Set.mem_ofPred_eq] at hL ⊢
  rw [hL]

/-- A last-exit dyadic cell is determined by deterministic-time visit information: the path
visits the level at or after the left endpoint, and has no visit at or after the right endpoint.
The last exit is never used as a Markov time. -/
theorem negativeLastExitTime_mem_Ico_iff_deterministic_visits
    (p : BrownianPath) (c : ℝ) (a b : ℝ≥0)
    (hnonempty : ({u : ℝ≥0 | p u = -c}).Nonempty)
    (hbounded : BddAbove {u : ℝ≥0 | p u = -c}) :
    negativeLastExitTime p c ∈ Set.Ico a b ↔
      (∃ u : ℝ≥0, a ≤ u ∧ p u = -c) ∧
        ∀ u : ℝ≥0, b ≤ u → p u ≠ -c := by
  have hlast :=
    negativeLastExitTime_mem_of_nonempty_bddAbove p c hnonempty hbounded
  constructor
  · intro h
    have hright := h.2
    refine ⟨⟨negativeLastExitTime p c, h.1, hlast⟩, ?_⟩
    intro u hu hhit
    have huL : u ≤ negativeLastExitTime p c := le_csSup hbounded hhit
    exact (not_le_of_gt hright) (le_trans hu huL)
  · rintro ⟨⟨u, hau, hhit⟩, havoid⟩
    constructor
    · exact hau.trans (le_csSup hbounded hhit)
    · by_contra hnot
      have hbL : b ≤ negativeLastExitTime p c := le_of_not_gt hnot
      grind

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# Large-state limit of the last-exit avoidance probability

The deterministic-time last-exit route uses the probability of avoiding a fixed level after the
current time. This file records its large-state limit, a scalar ingredient for sending the
terminal time to infinity after the finite-grid kernel cancellation.
-/

/-- From states tending to infinity, a positive-drift conditioned path avoids a fixed lower level
with probability tending to one. -/
theorem lastExitAvoidanceFactor_tendsto_one_atTop
    {ν c : ℝ} (hν : 0 < ν) :
    Tendsto (lastExitAvoidanceFactor ν c) atTop (𝓝 1) := by
  have hcoef : -2 * ν < 0 := by nlinarith
  have harg : Tendsto (fun y => -2 * ν * (y - c)) atTop atBot := by
    have hmul : Tendsto ((-2 * ν) * ·) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg hcoef
    convert tendsto_atBot_add_const_right _ (2 * ν * c) hmul using 1
    ext y
    ring
  have hexp :=
    Real.tendsto_exp_atBot.comp harg
  have hnum : Tendsto (fun y => 1 - Real.exp (-2 * ν * (y - c))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp
  have hden : Tendsto (fun y => 1 - Real.exp (-2 * ν * y)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hcoef))
  have hratio : Tendsto (fun y =>
      (1 - Real.exp (-2 * ν * (y - c))) / (1 - Real.exp (-2 * ν * y)))
      atTop (𝓝 1) := by
    convert hnum.div hden (by norm_num) using 1
    simp
  have heq : (lastExitAvoidanceFactor ν c) =ᶠ[atTop]
      (fun y => (1 - Real.exp (-2 * ν * (y - c))) /
        (1 - Real.exp (-2 * ν * y))) := by
    filter_upwards [eventually_gt_atTop c] with y hy
    simp [lastExitAvoidanceFactor, conditionedH, hν.ne', hy]
  exact hratio.congr' heq.symm

/-!
# Mean convergence of the deterministic-time avoidance factor

The entrance state escapes every fixed lower interval, and the avoidance factor tends to one as
its state grows. This file combines those two facts at the level of the conditioned path law.
-/

private theorem lastExitAvoidanceFactor_nonneg_le_one
    {ν c y : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    0 ≤ lastExitAvoidanceFactor ν c y ∧ lastExitAvoidanceFactor ν c y ≤ 1 := by
  by_cases hcy : c < y
  · have hyc := sub_pos.mpr hcy
    have hnumExp : Real.exp (-2 * ν * (y - c)) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      nlinarith
    have hdenExp : Real.exp (-2 * ν * y) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      nlinarith
    have hnum : 0 < 1 - Real.exp (-2 * ν * (y - c)) := by linarith
    have hden : 0 < 1 - Real.exp (-2 * ν * y) := by linarith
    have harg : -2 * ν * y ≤ -2 * ν * (y - c) := by
      nlinarith
    have hfactor : lastExitAvoidanceFactor ν c y =
        (1 - Real.exp (-2 * ν * (y - c))) /
          (1 - Real.exp (-2 * ν * y)) := by
      simp [lastExitAvoidanceFactor, conditionedH, hν.ne', hcy]
    exact hfactor ▸ ⟨(div_nonneg hnum.le hden.le), (div_le_one hden).2 (by
      have hexp := Real.exp_le_exp.mpr harg
      linarith)⟩
  · simp [lastExitAvoidanceFactor, hcy]

private theorem measurable_lastExitAvoidanceFactor
    (ν c : ℝ) : Measurable (lastExitAvoidanceFactor ν c) := by
  unfold lastExitAvoidanceFactor
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
  · have hH : Measurable (fun y : ℝ => conditionedH ν y) := by
      by_cases hzero : ν = 0
      · simp [conditionedH, hzero]
        fun_prop
      · simp [conditionedH, hzero]
        fun_prop
    exact (hH.comp (measurable_id.sub measurable_const)).div hH
  · exact measurable_const

/-- The expected avoidance probability at time `t` converges to one for a positive-drift
conditioned entrance path. -/
theorem tendsto_integral_lastExitAvoidanceFactor_atTop
    {ν : ℝ} {P : Measure BrownianPath}
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hν : 0 < ν) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ≥0 =>
      ∫ p, lastExitAvoidanceFactor ν c (-(p t)) ∂P) atTop (𝓝 1) := by
  let : IsProbabilityMeasure P := hP.2.1
  have hfactorlim := lastExitAvoidanceFactor_tendsto_one_atTop (ν := ν) (c := c) hν
  have hstate := conditionedPositiveStateAt_measureReal_Iic_tendsto_zero_atTop
    hP hν
  have hmeasFactor :=
    measurable_lastExitAvoidanceFactor ν c
  have hfactorBound (x : ℝ) :
      0 ≤ lastExitAvoidanceFactor ν c x ∧ lastExitAvoidanceFactor ν c x ≤ 1 :=
    lastExitAvoidanceFactor_nonneg_le_one hν hc
  have hX (t : ℝ≥0) : Measurable (fun p : BrownianPath => -p t) :=
    (ContinuousMap.measurable_eval t).neg
  have hInt (t : ℝ≥0) : Integrable
      (fun p => lastExitAvoidanceFactor ν c (-p t)) P := by
    apply Integrable.mono' (integrable_const 1)
      (hmeasFactor.comp (hX t)).aestronglyMeasurable
    filter_upwards [] with p
    erw [Real.norm_eq_abs, abs_of_nonneg (hfactorBound (-(p t))).1]
    simpa using (hfactorBound (-p t)).2
  have hIntegralBound (t : ℝ≥0) :
      0 ≤ (∫ p, lastExitAvoidanceFactor ν c (-p t) ∂P) ∧
      (∫ p, lastExitAvoidanceFactor ν c (-p t) ∂P) ≤ 1 := by
    constructor
    · exact integral_nonneg (fun p => (hfactorBound (-p t)).1)
    · refine le_of_le_of_eq (integral_mono (hInt t) (integrable_const 1)
        (fun p => (hfactorBound (-p t)).2)) ?_
      simp
  have hsmall (M : ℝ) (hM : 0 < M) :=
    conditionedPositiveStateAt_measureReal_Iic_tendsto_zero_atTop hP hν M hM
  have hLower : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop,
      1 - ε ≤ ∫ p, lastExitAvoidanceFactor ν c (-p t) ∂P := by
    intro ε hε
    let δ := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hlarge : ∀ᶠ y : ℝ in atTop,
        1 - δ < lastExitAvoidanceFactor ν c y :=
      hfactorlim.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨M₀, hM₀⟩ := (eventually_atTop.1 hlarge)
    let M := max M₀ (max c 1)
    have hsmallM := hsmall M (by positivity)
    filter_upwards [hsmallM.eventually (Iio_mem_nhds hδ)] with t ht
    have hA : MeasurableSet {p : BrownianPath | -p t ≤ M} :=
      measurableSet_le (hX t) measurable_const
    let f : BrownianPath → ℝ := fun p => 1 - lastExitAvoidanceFactor ν c (-p t)
    let g : BrownianPath → ℝ := fun p =>
      ({p : BrownianPath | -p t ≤ M}).indicator (fun _ => 1) p + δ
    have hf : Integrable f P := by
      have hsub := (integrable_const 1).sub (hInt t)
      exact hsub.congr (Filter.Eventually.of_forall fun p => by rfl)
    have hfg : f ≤ g := by
      intro p
      by_cases hp : -p t ≤ M
      · have hnonneg := (hfactorBound (-p t)).1
        simp [f, g, hp]
        linarith
      · have hyM := le_trans (le_max_left _ _) (lt_of_not_ge hp).le
        have hlarg := hM₀ _ hyM
        simp [f, g, hp]
        linarith
    have hbound : ∫ p, f p ∂P ≤ P.real {p | -p t ≤ M} + δ := by
      refine le_of_le_of_eq (integral_mono hf (by fun_prop) hfg) ?_
      rw [integral_add ((integrable_const (1 : ℝ)).indicator hA)
        (integrable_const δ)]
      have hInd :
          (∫ p, ({p : BrownianPath | -p t ≤ M}.indicator
            (fun _ => 1)) p ∂P) = P.real {p | -p t ≤ M} := by
        calc
          _ = ∫ p, ({p : BrownianPath | -(p t) ≤ M}.indicator
              (1 : BrownianPath → ℝ)) p ∂P := by
                congr 1
          _ = P.real {p | -p t ≤ M} := integral_indicator_one hA
      simp [hInd]
    conv at hbound => lhs; equals 1 - ∫ p, lastExitAvoidanceFactor ν c (-p t) ∂P =>
      refine Eq.trans rfl ?_
      refine Eq.trans (integral_sub (integrable_const 1) (hInt t)) ?_
      simp
    dsimp [δ] at hbound ht hδ
    nlinarith [ht, hbound]
  have htop : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop,
      (∫ p, lastExitAvoidanceFactor ν c (-p t) ∂P) < 1 + ε := by
    intro ε hε
    exact Filter.Eventually.of_forall fun t => by
      linarith [(hIntegralBound t).2]
  apply tendsto_order.2
  constructor
  · intro a ha
    have hε : 0 < (1 - a) / 2 := by linarith
    filter_upwards [hLower _ hε] with t ht
    linarith
  · intro a ha
    filter_upwards [htop (a - 1) (by linarith)] with t ht
    linarith

/-!
# Measurability of the recentered post-last-exit path

The literal last-exit time is measurable on the continuous-path carrier. Joint continuity of path
evaluation then makes the path shifted to that time measurable, with the level added back.
-/

/-- Shift a continuous path by a nonnegative time and add a fixed level to all its values. -/
def shiftPathAddConstant (c : ℝ) (z : ℝ≥0 × BrownianPath) : BrownianPath :=
  ⟨fun t => z.2 (z.1 + t) + c, by
    exact (z.2.continuous.comp (continuous_const.add continuous_id)).add continuous_const⟩

/-- Joint continuity of shifting a path and adding a fixed level. -/
theorem continuous_shiftPathAddConstant (c : ℝ) :
    Continuous (shiftPathAddConstant c) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ℝ≥0 × BrownianPath) × ℝ≥0 => z.1.2 (z.1.1 + z.2) + c)
  fun_prop

/-- The last-exit recentering map is measurable for every fixed level. -/
theorem measurable_negativeConditionedPostLastExitPath (c : ℝ) :
    Measurable (negativeConditionedPostLastExitPath c) := by
  have hmap :=
    (continuous_shiftPathAddConstant c).measurable.comp ((measurable_negativeLastExitTime_joint.comp
      ((measurable_const (a := c)).prodMk measurable_id)).prodMk measurable_id)
  assumption

/-!
# Dominated convergence for dyadic post-last-exit shifts

For paths with a finite attained last visit, the dyadic shifts converge in continuous-path
topology to the recentered post-last-exit path. This module passes that pathwise limit through
bounded continuous tests and expectation. The probabilistic last-exit cell identity is a separate
input to the last-exit decomposition.
-/

/-- The dyadic ceiling map is measurable as a function of the last-exit time. -/
theorem measurable_dyadicLastExitCeilingTime (n : ℕ) :
    Measurable (dyadicLastExitCeilingTime n) := by
  unfold dyadicLastExitCeilingTime
  fun_prop

/-!
# Gaussian half-line primitives for the last-exit density

The explicit heat-kernel primitive evaluates the boundary terms in the deterministic-time
last-exit calculation. Its time derivative is the Gaussian boundary flux.
-/

/-- The standard heat-kernel upper tail, expressed by its finite-interval primitive. -/
def brownianStandardHeatTail (z : ℝ) : ℝ :=
  (∫ y in Ioi (0 : ℝ), brownianHeatDensity 1 y) - ∫ y in (0 : ℝ)..z, brownianHeatDensity 1 y

/-- The upper heat-kernel tail at variance `t`. -/
def brownianHeatTail (t z : ℝ) : ℝ :=
  brownianStandardHeatTail (z / Real.sqrt t)

theorem continuous_brownianHeatDensity {t : ℝ} (ht : 0 < t) :
    Continuous (brownianHeatDensity t) := by
  change Continuous (fun x => if 0 < t then
    Real.exp (-(x ^ 2) / (2 * t)) / Real.sqrt (2 * Real.pi * t) else 0)
  simp only [ite_eq_left ht]
  fun_prop

/-- The spatial derivative of the standard Gaussian upper tail. -/
theorem hasDerivAt_brownianStandardHeatTail (z : ℝ) :
    HasDerivAt brownianStandardHeatTail (-brownianHeatDensity 1 z) z := by
  convert (hasDerivAt_const z (∫ y in Ioi (0 : ℝ), brownianHeatDensity 1 y)).sub
    ((continuous_brownianHeatDensity (by norm_num : (0 : ℝ) < 1)).integral_hasStrictDerivAt 0 z).hasDerivAt using 1
  · funext u
    rfl
  · simp

/-- Scaling the Gaussian density by its standard deviation. -/
theorem brownianHeatDensity_standard_scale {t : ℝ} (ht : 0 < t) (z : ℝ) :
    brownianHeatDensity 1 (z / Real.sqrt t) / Real.sqrt t = brownianHeatDensity t z := by
  simp only [brownianHeatDensity, ite_eq_left (by norm_num : (0 : ℝ) < 1), ite_eq_left ht]
  conv_lhs => lhs; lhs; rhs; equals -z^2 / (2*t) =>
    rw [div_pow, Real.sq_sqrt ht.le]
    field_simp
  conv_rhs => rhs; rhs; lhs; lhs; ring
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  field_simp
  rw [Real.sqrt_one, mul_one]
  conv_lhs => rhs; equals 2*Real.pi*t => ring
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi)]

/-- The heat tail is the actual half-line integral of the explicit density. -/
theorem brownianHeatTail_eq_integral {t : ℝ} (ht : 0 < t) (z : ℝ) :
    brownianHeatTail t z = ∫ y in Ioi z, brownianHeatDensity t y := by
  have hhalf (u : ℝ) (hu : 0 < u) :
      (∫ y in Ioi (0 : ℝ), brownianHeatDensity u y) = (1/2 : ℝ) := by
    have h := integral_brownianHeatDensity_halfline_pair (t := u) (a := 0) hu
    simp only [sub_zero, add_zero] at h
    linarith
  have hscale : (∫ y in (0 : ℝ)..z, brownianHeatDensity t y) =
      ∫ y in (0 : ℝ)..(z / Real.sqrt t), brownianHeatDensity 1 y := by
    simp_rw [← brownianHeatDensity_standard_scale ht]
    simp [smul_eq_mul, (Real.sqrt_pos.2 ht).ne']
  have hi := intervalIntegral.integral_Ioi_sub_Ioi'
    (a := (0 : ℝ)) (b := z)
    (integrable_brownianHeatDensity ht).integrableOn
    (integrable_brownianHeatDensity ht).integrableOn
  unfold brownianHeatTail brownianStandardHeatTail
  grind

/-- A translated heat density is integrable on the full real line. -/
theorem integrable_brownianHeatDensity_sub_const {t : ℝ} (ht : 0 < t) (a : ℝ) :
    Integrable (fun y => brownianHeatDensity t (y-a)) volume := by
  have hi : Integrable (brownianHeatDensity t)
      (volume.map (· + -a)) := by
    rw [Measure.IsAddRightInvariant.map_add_right_eq_self (-a)]
    exact integrable_brownianHeatDensity ht
  exact (Homeomorph.addRight (-a)).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hi

/-- Translation of a Gaussian half-line integral is its shifted upper tail. -/
theorem integral_brownianHeatDensity_sub_const_Ioi {t : ℝ} (ht : 0 < t) (a c : ℝ) :
    (∫ y in Ioi c, brownianHeatDensity t (y-a)) = brownianHeatTail t (c-a) := by
  have he : MeasurableEmbedding (fun y : ℝ => y + -a) :=
    (Homeomorph.addRight (-a)).isClosedEmbedding.measurableEmbedding
  have hm : (volume : Measure ℝ).map (fun y : ℝ => y + -a) = volume :=
    Measure.IsAddRightInvariant.map_add_right_eq_self (-a)
  have h := he.setIntegral_map (μ := (volume : Measure ℝ))
    (brownianHeatDensity t) (Ioi (c-a))
  rw [hm] at h
  conv at h => rhs; lhs; rhs; equals Ioi c =>
    ext y
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [brownianHeatTail_eq_integral ht]
  exact h.symm

/-- Time differentiation of a Gaussian tail with an affine moving boundary. -/
theorem hasDerivAt_brownianHeatTail_affine (a b t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => brownianHeatTail u (a + b*u))
      (brownianHeatDensity t (a+b*t) * (a/(2*t)-b/2)) t := by
  have hs0 := (Real.sqrt_pos.2 ht).ne'
  have hn : HasDerivAt (a+b*·) b t := by
    convert (hasDerivAt_id t).const_mul b |>.const_add a using 1 <;> simp
  convert (hasDerivAt_brownianStandardHeatTail ((a+b*t)/Real.sqrt t)).comp t (hn.div (Real.hasDerivAt_sqrt ht.ne') hs0) using 1
  · rfl
  · rw [← brownianHeatDensity_standard_scale ht (a+b*t)]
    field_simp [hs0, ht.ne']
    rw [Real.sq_sqrt ht.le]
    ring

/-!
# Random translation of locally finite lateral measures

The measurable action is first extended to all measures by a countable disjoint exhaustion. It
agrees with ordinary pushforward on locally finite measures, which is the almost-sure domain of
the lateral GMC carrier.
-/

private theorem measurable_fixedLocallyFiniteTranslation (t : ℝ) :
    Measurable (fun μ => locallyFiniteTranslation (t, μ)) := measurable_locallyFiniteTranslation.comp (measurable_const.prodMk measurable_id)

/-- A random measurable translation of one coordinate preserves a product law when every fixed
translation preserves the second marginal. -/
private theorem product_randomTranslation_invariant
    {A : Type*} [MeasurableSpace A]
    (μA : Measure A) (μB : Measure (Measure ℝ))
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    (hstat : ∀ t : ℝ, μB.map (fun μ => locallyFiniteTranslation (t, μ)) = μB)
    (T : A → ℝ) (hT : Measurable T) :
    (μA.prod μB).map (fun z : A × Measure ℝ =>
      (z.1, locallyFiniteTranslation (T z.1, z.2))) =
      μA.prod μB := by
  let G : A × Measure ℝ → A × Measure ℝ :=
    fun z => (z.1, locallyFiniteTranslation (T z.1, z.2))
  have hG : Measurable G := measurable_fst.prodMk
    (measurable_locallyFiniteTranslation.comp ((hT.comp measurable_fst).prodMk measurable_snd))
  symm
  apply Measure.prod_eq
  intro S U hS hU
  rw [Measure.map_apply hG (hS.prod hU), Measure.prod_apply (hG (hS.prod hU))]
  have hsection (a : A) :
      μB ((Prod.mk a) ⁻¹' G ⁻¹' (S ×ˢ U)) =
        (S.indicator (fun _ => μB U)) a := by
    by_cases ha : a ∈ S
    · conv_lhs => rhs; equals (fun b => locallyFiniteTranslation (T a, b)) ⁻¹' U =>
        ext b
        simp [G, ha]
      rw [← Measure.map_apply (measurable_fixedLocallyFiniteTranslation _) hU, hstat,
        Set.indicator_of_mem ha]
    · conv_lhs => arg 2; equals ∅ =>
        ext b
        simp [G, ha]
      rw [measure_empty, Set.indicator_of_notMem ha]
  rw [← mul_comm, ← lintegral_indicator_const hS]
  apply lintegral_congr
  assumption

/-- Proof of the complete random-translation statement `DOZZ.lateralGMC_random_translation`:
independence replaces the input law by a product, while deterministic stationarity preserves the
second marginal in every section. -/
theorem lateralGMC_random_translation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ) (Z : Ω → Measure ℝ)
    (hZ : IsLateralGMCOf P γ Z) (D : Ω → BrownianPath) (hD : AEMeasurable D P)
    (hInd : IndepFun D Z P) (T : BrownianPath → ℝ) (hT : Measurable T) :
    AEMeasurable (fun ω => (Z ω).map (fun s => s + T (D ω))) P ∧
      P.map (fun ω => (Z ω).map (fun s => s + T (D ω))) = P.map Z ∧
      IndepFun D (fun ω => (Z ω).map (fun s => s + T (D ω))) P := by
  let Y : Ω → Measure ℝ := fun ω => (Z ω).map (· + T (D ω))
  let μD := P.map D
  let μZ := P.map Z
  have hZA := hZ.2.2.2.1
  /- The random translated lateral measure is almost-everywhere measurable. -/
  have hY : AEMeasurable (fun ω => (Z ω).map (· + T (D ω))) P := by
    exact (aemeasurable_congr (by
      filter_upwards [hZ.2.2.2.2.1] with ω hloc
      exact (locallyFiniteTranslation_eq_map _ _ (by
        intro n
        exact hloc _ n)).symm)).2 (measurable_locallyFiniteTranslation.comp_aemeasurable (AEMeasurable.prodMk (hT.comp_aemeasurable hD) hZ.2.2.2.1))
  have : IsProbabilityMeasure P := hZ.2.2.1
  have : IsProbabilityMeasure μD := (Measure.isProbabilityMeasure_map_iff hD).2 inferInstance
  have : IsProbabilityMeasure μZ := (Measure.isProbabilityMeasure_map_iff hZA).2 inferInstance
  have hpairLaw : P.map (fun ω => (D ω, Y ω)) = μD.prod μZ := by
    rw [Measure.map_congr (Filter.EventuallyEq.prodMk Filter.EventuallyEq.rfl (by
      filter_upwards [hZ.2.2.2.2.1] with ω hloc
      exact (locallyFiniteTranslation_eq_map _ _ (by
        intro n
        exact hloc _ n)).symm))]
    refine Eq.trans ?_ (product_randomTranslation_invariant μD μZ (by
      intro t
      /- Deterministic stationarity of the original lateral measure transfers to the measurable
extension of translation on its locally finite carrier. -/
      rw [AEMeasurable.map_map_of_aemeasurable
        (measurable_fixedLocallyFiniteTranslation t).aemeasurable hZA]
      exact Eq.trans (Measure.map_congr (by
        filter_upwards [hZ.2.2.2.2.1] with ω hfinite
        apply locallyFiniteTranslation_eq_map t _
        intro n
        exact hfinite _ n)) (hZ.2.2.2.2.2.1 t)) T hT)
    refine Eq.trans ?_ (congrArg (·.map (fun z =>
      (z.1, locallyFiniteTranslation (T z.1, z.2)))) ((indepFun_iff_map_prod_eq_prod_map_map hD hZA).1 hInd))
    symm
    exact AEMeasurable.map_map_of_aemeasurable (measurable_fst.prodMk
      (measurable_locallyFiniteTranslation.comp ((hT.comp measurable_fst).prodMk measurable_snd))).aemeasurable (hD.prodMk hZA)
  have hYlaw : P.map Y = μZ := by
    trans (μD.prod μZ).map Prod.snd
    · refine Eq.trans ?_ (congrArg _ hpairLaw)
      symm
      exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hD.prodMk hY)
    simp
  refine ⟨hY, hYlaw, ?_⟩
  apply (indepFun_iff_map_prod_eq_prod_map_map hD hY).2
  exact hYlaw ▸ hpairLaw

end DOZZ.Proofs
