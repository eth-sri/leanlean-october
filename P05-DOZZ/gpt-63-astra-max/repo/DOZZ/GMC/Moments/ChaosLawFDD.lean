/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FiniteGaussianTilt
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

@[expose] public noncomputable section

namespace DOZZ.Proofs

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! Scalar Gaussian calculation in the exact-scale moment identity. -/

/-- The exponential moment of a centered Gaussian, in the normalization used by GMC scaling. -/
theorem gaussian_exponential_moment_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℝ}
    {v : ℝ≥0} (hW : HasLaw W (gaussianReal 0 v) P) (t : ℝ) :
    (∫ ω, Real.exp (t * W ω) ∂P) =
      Real.exp (v * t ^ 2 / 2) := by
  simpa [mgf, NNReal.coe_zero, zero_mul, zero_add] using mgf_gaussianReal hW t

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter Function MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! Transfer of laws through empirical approximations.

This is the limit step: once finite sampled chaos approximants have the same law and converge almost
surely to the Wick integrals, bounded continuous tests pass to the limit by dominated
convergence. -/

/-- Pointwise normalization of a Wick exponential under a centered Gaussian law. -/
theorem wickScalar_integrable_expectation_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → ℝ)
    (v : ℝ≥0) (hW : HasLaw W (gaussianReal 0 v) P) (γ : ℝ) :
    Integrable (fun ω => Real.exp (γ * W ω - γ ^ 2 / 2 * v)) P ∧
      (∫ ω, Real.exp (γ * W ω - γ ^ 2 / 2 * v) ∂P) = 1 := by
  have hExpMap := hW.map_eq ▸ integrable_exp_mul_gaussianReal γ
  have hWick : Integrable
      (fun ω => Real.exp (γ * W ω - γ ^ 2 / 2 * v)) P := by
    convert Integrable.const_mul (by
      simpa only [Function.comp_def] using
        (integrable_map_measure hExpMap.aestronglyMeasurable hW.aemeasurable).mp hExpMap) (Real.exp (-(γ ^ 2 / 2 * v))) using 1
    ext ω
    conv_lhs => arg 1; equals -(γ ^ 2 / 2 * v) + γ * W ω => ring
    rw [Real.exp_add]
  refine ⟨hWick, ?_⟩
  calc
    (∫ ω, Real.exp (γ * W ω - γ ^ 2 / 2 * v) ∂P) =
        ∫ ω, Real.exp (-(γ ^ 2 / 2 * v)) * Real.exp (γ * W ω) ∂P := by
          apply integral_congr_ae
          filter_upwards [] with ω
          conv_lhs => arg 1; equals -(γ ^ 2 / 2 * v) + γ * W ω => ring
          rw [← Real.exp_add]
    _ = Real.exp (-(γ ^ 2 / 2 * v)) *
          (∫ ω, Real.exp (γ * W ω) ∂P) := integral_const_mul _ _
    _ = Real.exp (v * γ ^ 2 / 2 - γ ^ 2 / 2 * v) := by
          rw [gaussian_exponential_moment_of_hasLaw hW γ, ← Real.exp_add]
          congr 1
          ring
  conv_lhs => arg 1; equals 0 => ring
  rw [Real.exp_zero]

/-- Scalar spatial weights preserve integrability and multiply the Wick mean by their value. -/
theorem weightedWick_integrable_expectation_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → ℝ)
    (v : ℝ≥0) (hW : HasLaw W (gaussianReal 0 v) P) (γ w : ℝ) :
    Integrable (fun ω => w * Real.exp (γ * W ω - γ ^ 2 / 2 * v)) P ∧
      (∫ ω, w * Real.exp (γ * W ω - γ ^ 2 / 2 * v) ∂P) = w := by
  obtain ⟨hInt, hMean⟩ := wickScalar_integrable_expectation_of_hasLaw P W v hW γ
  refine ⟨(by fun_prop), ?_⟩
  trans ∫ ω, Real.exp (γ * W ω - γ ^ 2 / 2 * v) * w ∂P
  · ring
  rw [integral_mul_const, hMean]; ring

/-- An integrable nonnegative spatial weight times a Wick exponential has integrable spatial
sections almost surely. This is the Tonelli input for sampled-law transfer. -/
theorem ae_integrable_weighted_wick_sections
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure S) [IsProbabilityMeasure ν]
    (W : Ω → S → ℝ) (v : S → ℝ≥0) (w : S → ℝ) (γ : ℝ)
    (hW : Measurable (fun p : Ω × S => W p.1 p.2))
    (hv : Measurable v) (hw : Measurable w)
    (hLaw : ∀ x, HasLaw (W · x) (gaussianReal 0 (v x)) P)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_int : Integrable w ν) :
    ∀ᵐ ω ∂P, Integrable (fun x => w x *
      Real.exp (γ * W ω x - γ ^ 2 / 2 * v x)) ν := by
  let g : Ω × S → ℝ := fun p => w p.2 *
    Real.exp (γ * W p.1 p.2 - γ ^ 2 / 2 * v p.2)
  have hpoint (x : S) : Integrable (fun ω => g (ω, x)) P ∧
      (∫ ω, g (ω, x) ∂P) = w x := by
    simpa [g] using
      (weightedWick_integrable_expectation_of_hasLaw P _ _
        (hLaw x) γ _)
  have hnorm (x : S) : (∫ ω, ‖g (ω, x)‖ ∂P) = w x := by
    have hnonneg : ∀ ω, 0 ≤ g (ω, x) := by
      intro ω
      exact mul_nonneg (hw_nonneg x) (le_of_lt (Real.exp_pos _))
    refine Eq.trans ?_ (hpoint x).2
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => by
      simp [Real.norm_eq_abs, abs_of_nonneg (hnonneg ω)]
  have hprod : Integrable g (P.prod ν) := by
    apply (integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))).2
    refine ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun x => (hpoint x).1
    · exact hw_int.congr (Filter.Eventually.of_forall fun x => (hnorm x).symm)
  have hsections := hprod.prod_right_ae
  assumption

/-- Equality of the conditional laws at every sample point gives equality of the joint laws after
adjoining an independent sample from a common finite measure. -/
theorem map_prod_eq_of_section_maps
    {Ω Ω' S E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace S] [MeasurableSpace E]
    (P : Measure Ω) (P' : Measure Ω') (ν : Measure S)
    [IsFiniteMeasure P] [IsFiniteMeasure P'] [IsFiniteMeasure ν]
    (F : Ω → S → E) (G : Ω' → S → E)
    (hF : Measurable (fun p : Ω × S => F p.1 p.2))
    (hG : Measurable (fun p : Ω' × S => G p.1 p.2))
    (hsec : ∀ s, Measure.map (F · s) P = Measure.map (G · s) P') :
    Measure.map (fun p : Ω × S => F p.1 p.2) (P.prod ν) =
      Measure.map (fun p : Ω' × S => G p.1 p.2) (P'.prod ν) := by
  apply Measure.ext
  intro t ht
  rw [Measure.map_apply hF ht, Measure.map_apply hG ht,
    Measure.prod_apply_symm (hF ht),
    Measure.prod_apply_symm (hG ht)]
  apply lintegral_congr
  intro s
  refine Eq.trans (Measure.map_apply (hF.comp (measurable_id.prodMk measurable_const)) ht).symm ?_
  exact Eq.trans (congrArg (· t) (hsec s)) (Measure.map_apply (hG.comp (measurable_id.prodMk measurable_const)) ht)

private theorem ae_empirical_average_tendsto
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ν]
    (f : Ω → S → ℝ)
    (hjoint : Measurable (fun p : Ω × S => f p.1 p.2))
    (hint : ∀ᵐ ω ∂P, Integrable (f ω) ν) :
    ∀ᵐ p ∂P.prod (Measure.infinitePi (fun _ : ℕ => ν)),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f p.1 (p.2 i.val))
        atTop (𝓝 (∫ x, f p.1 x ∂ν)) := by
  let Q : Measure (ℕ → S) := Measure.infinitePi (fun _ : ℕ => ν)
  have hQ : IsProbabilityMeasure Q := by infer_instance
  have hEvalIdent (i : ℕ) : IdentDistrib (fun q : ℕ → S => q i) id Q ν := by
    refine ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, ?_⟩
    simpa [Q] using (Measure.infinitePi_map_eval (fun _ : ℕ => ν) i)
  have hCoordIdent (i : ℕ) :
      IdentDistrib (fun q : ℕ → S => q i) (fun q => q 0) Q Q := by
    exact (hEvalIdent i).trans (hEvalIdent 0).symm
  have hindepCoord : iIndepFun (fun i (q : ℕ → S) => q i) Q := by
    simpa [Q] using
      (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ : ℕ => id)
        (by fun_prop))
  have hInner (ω : Ω) (hω : Integrable (f ω) ν) :
      ∀ᵐ q ∂Q,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f ω (q i.val))
          atTop (𝓝 (∫ x, f ω x ∂ν)) := by
    have hfmeas : Measurable (f ω) := by
      exact hjoint.comp (by fun_prop : Measurable fun x : S => (ω, x))
    have hindep := hindepCoord.comp (fun _ => f ω) (fun _ => hfmeas)
    have hindep' : Pairwise (fun i j =>
        (fun q => f ω (q i)) ⟂ᵢ[Q] (fun q => f ω (q j))) := by
      intro i j hij
      exact hindep.indepFun hij
    have hident : ∀ i, IdentDistrib (fun q => f ω (q i)) (fun q => f ω (q 0)) Q Q := by
      intro i
      exact (hCoordIdent i).comp hfmeas
    have hsampleIdent : IdentDistrib (fun q => f ω (q 0)) (f ω) Q ν :=
      (hEvalIdent 0).comp hfmeas
    have hsampleInt : Integrable (fun q => f ω (q 0)) Q :=
      hsampleIdent.integrable_iff.mpr hω
    have hmean : (∫ q, f ω (q 0) ∂Q) = ∫ x, f ω x ∂ν :=
      hsampleIdent.integral_eq
    have hlln := ProbabilityTheory.strong_law_ae (μ := Q)
      (fun i (q : ℕ → S) => f ω (q i)) hsampleInt hindep' hident
    filter_upwards [hlln] with q hq
    simpa only [smul_eq_mul, ← Fin.sum_univ_eq_sum_range, hmean] using hq
  have hIter : ∀ᵐ ω ∂P, ∀ᵐ q ∂Q,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f ω (q i.val))
        atTop (𝓝 (∫ x, f ω x ∂ν)) := by
    filter_upwards [hint] with ω hω
    exact hInner ω hω
  have hsequence : ∀ n : ℕ, Measurable (fun p : Ω × (ℕ → S) =>
      (n : ℝ)⁻¹ * ∑ i : Fin n, f p.1 (p.2 i.val)) := by
    intro n
    fun_prop
  have hlimit : Measurable (fun p : Ω × (ℕ → S) => ∫ x, f p.1 x ∂ν) := by
    exact (hjoint.stronglyMeasurable.integral_prod_right').measurable.comp measurable_fst
  have hset : MeasurableSet {p : Ω × (ℕ → S) |
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        ∑ i : Fin n, f p.1 (p.2 i.val)) atTop
          (𝓝 (∫ x, f p.1 x ∂ν))} :=
    measurableSet_tendsto_fun (l := atTop) hsequence hlimit
  exact Measure.ae_prod_iff_ae_ae hset |>.2 hIter

/-- The vector of empirical weighted Wick sums associated with a finite list of sample points. -/
def empiricalWickVector {S : Type*} [MeasurableSpace S] {k m n : ℕ}
    (z : Fin m → S → ℝ → ℝ) (u : ℕ → S)
    (w : (Fin k → ℝ) × (Fin n → ℝ)) :
    (Fin k → ℝ) × (Fin m → ℝ) :=
  (w.1, fun j => (n : ℝ)⁻¹ * ∑ i : Fin n, z j (u i.val) (w.2 i))

/-- Finite dimensional laws determine the joint laws of the field coordinates and any finite
empirical vector of measurable weighted transforms. -/
theorem empiricalWick_map_eq_of_fdd
    {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (ν : Measure S) [IsProbabilityMeasure ν] {k m n : ℕ}
    (X : Ω → S → ℝ) (Y : Ω' → S → ℝ)
    (V : Ω → Fin k → ℝ) (V' : Ω' → Fin k → ℝ)
    (z : Fin m → S → ℝ → ℝ)
    (hV : Measurable V) (hV' : Measurable V')
    (hX : Measurable (fun p : Ω × S => X p.1 p.2))
    (hY : Measurable (fun p : Ω' × S => Y p.1 p.2))
    (hz : ∀ j, Measurable (fun p : S × ℝ => z j p.1 p.2))
    (hFDD : ∀ (r : ℕ) (xs : Fin r → S),
      Measure.map (fun ω => (V ω, fun i => X ω (xs i))) P =
        Measure.map (fun ω => (V' ω, fun i => Y ω (xs i))) P') :
    Measure.map (fun p : Ω × (ℕ → S) =>
      empiricalWickVector z p.2
          (V p.1, fun i : Fin n => X p.1 (p.2 i.val)))
        (P.prod (Measure.infinitePi (fun _ : ℕ => ν))) =
      Measure.map (fun p : Ω' × (ℕ → S) =>
      empiricalWickVector z p.2
          (V' p.1, fun i : Fin n => Y p.1 (p.2 i.val)))
        (P'.prod (Measure.infinitePi (fun _ : ℕ => ν))) := by
  let F : Ω → (ℕ → S) → (Fin k → ℝ) × (Fin m → ℝ) := fun ω u =>
    empiricalWickVector z u (V ω, fun i : Fin n => X ω (u i.val))
  let G : Ω' → (ℕ → S) → (Fin k → ℝ) × (Fin m → ℝ) := fun ω u =>
    empiricalWickVector z u (V' ω, fun i : Fin n => Y ω (u i.val))
  have hGjoint : Measurable (fun p : Ω' × (ℕ → S) => G p.1 p.2) := by
    apply Measurable.prodMk (hV'.comp measurable_fst)
    apply measurable_pi_iff.2
    intro j
    apply Measurable.mul measurable_const
    apply Finset.measurable_sum
    intro i hi
    have harg : Measurable (fun p : Ω' × (ℕ → S) =>
        (p.2 i.val, Y p.1 (p.2 i.val))) := by
      apply Measurable.prodMk
      · fun_prop
      · fun_prop
    exact (hz j).comp harg
  have hsection (u : ℕ → S) : Measure.map (F · u) P = Measure.map (G · u) P' := by
    have htransform :
        Measurable (empiricalWickVector z u :
          ((Fin k → ℝ) × (Fin n → ℝ)) → (Fin k → ℝ) × (Fin m → ℝ)) := by
      apply Measurable.prodMk measurable_fst
      apply measurable_pi_iff.2
      fun_prop
    trans (Measure.map (fun ω : Ω => (V ω, fun i : Fin n => X ω (u i.val))) P).map
      (empiricalWickVector z u)
    · change Measure.map
        (empiricalWickVector z u ∘ fun ω => (V ω, fun i => X ω (u i.val))) P = _
      rw [Measure.map_map htransform (by
        apply Measurable.prodMk hV
        apply measurable_pi_iff.2
        intro i
        exact hX.comp (measurable_id.prodMk measurable_const))]
    rw [hFDD n (fun i => u i.val)]
    change _ = Measure.map
      (empiricalWickVector z u ∘ fun ω => (V' ω, fun i => Y ω (u i.val))) P'
    rw [Measure.map_map htransform (by
      apply Measurable.prodMk hV'
      apply measurable_pi_iff.2
      intro i
      exact hY.comp (measurable_id.prodMk measurable_const))]
  refine map_prod_eq_of_section_maps P P' _ F G ?_ hGjoint hsection
  apply Measurable.prodMk (hV.comp measurable_fst)
  apply measurable_pi_iff.2
  intro j
  apply Measurable.mul measurable_const
  apply Finset.measurable_sum
  intro i hi
  have harg : Measurable (fun p : Ω × (ℕ → S) =>
      (p.2 i.val, X p.1 (p.2 i.val))) := by
    apply Measurable.prodMk
    · fun_prop
    · fun_prop
  exact (hz j).comp harg

/-- If two sequences of random vectors have the same law at every index and converge almost
everywhere on their respective finite measure spaces, then their limits agree in law as tested
by every bounded continuous real function. -/
theorem integral_bcf_eq_of_map_eq_of_ae_tendsto
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [PseudoEMetricSpace E] [BorelSpace E]
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P']
    (f : ℕ → Ω → E) (g : ℕ → Ω' → E) (fLimit : Ω → E) (gLimit : Ω' → E)
    (hf : ∀ n, AEMeasurable (f n) P) (hg : ∀ n, AEMeasurable (g n) P')
    (hmap : ∀ n, Measure.map (f n) P = Measure.map (g n) P')
    (hf_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (fLimit ω)))
    (hg_tendsto : ∀ᵐ ω ∂P', Tendsto (fun n => g n ω) atTop (𝓝 (gLimit ω)))
    (φ : BoundedContinuousFunction E ℝ) :
    (∫ ω, φ (fLimit ω) ∂P) = ∫ ω, φ (gLimit ω) ∂P' := by
  have hterms : ∀ n, (∫ ω, φ (f n ω) ∂P) = ∫ ω, φ (g n ω) ∂P' := by
    intro n
    refine Eq.trans (integral_map (hf n) φ.continuous.measurable.aestronglyMeasurable).symm ?_
    exact hmap n ▸ integral_map (hg n) φ.continuous.measurable.aestronglyMeasurable
  apply tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
    (by
      intro n
      exact φ.continuous.aestronglyMeasurable.comp_aemeasurable (hf n)) (integrable_const _) (by
      intro n
      exact Filter.Eventually.of_forall fun ω => φ.norm_coe_le_norm _) (by
      filter_upwards [hf_tendsto] with ω hω
      exact φ.continuous.continuousAt.tendsto.comp hω))
  exact (tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
    (by
      intro n
      exact φ.continuous.aestronglyMeasurable.comp_aemeasurable (hg n)) (integrable_const _) (by
      intro n
      exact Filter.Eventually.of_forall fun ω => φ.norm_coe_le_norm _) (by
      filter_upwards [hg_tendsto] with ω hω
      exact φ.continuous.continuousAt.tendsto.comp hω)).congr' (Filter.Eventually.of_forall fun n => (hterms n).symm)

/-- The law of finitely many Wick integrals, jointly with finitely many field coordinates, is
determined by the finite dimensional laws of a jointly measurable field. The weights and Wick
normalizations are encoded by the common measurable transforms `z`; the only analytic input is
almost-sure integrability of each transformed section. -/
theorem chaosLawFDD_of_integrable
    {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (ν : Measure S) [IsProbabilityMeasure ν] {k m : ℕ}
    (X : Ω → S → ℝ) (Y : Ω' → S → ℝ)
    (V : Ω → Fin k → ℝ) (V' : Ω' → Fin k → ℝ)
    (z : Fin m → S → ℝ → ℝ)
    (hV : Measurable V) (hV' : Measurable V')
    (hX : Measurable (fun p : Ω × S => X p.1 p.2))
    (hY : Measurable (fun p : Ω' × S => Y p.1 p.2))
    (hz : ∀ j, Measurable (fun p : S × ℝ => z j p.1 p.2))
    (hintX : ∀ j, ∀ᵐ ω ∂P, Integrable (fun x => z j x (X ω x)) ν)
    (hintY : ∀ j, ∀ᵐ ω ∂P', Integrable (fun x => z j x (Y ω x)) ν)
    (hFDD : ∀ (r : ℕ) (xs : Fin r → S),
      Measure.map (fun ω => (V ω, fun i => X ω (xs i))) P =
        Measure.map (fun ω => (V' ω, fun i => Y ω (xs i))) P')
    (φ : BoundedContinuousFunction ((Fin k → ℝ) × (Fin m → ℝ)) ℝ) :
    Measure.map (fun ω => (V ω, fun j => ∫ x, z j x (X ω x) ∂ν)) P =
      Measure.map (fun ω => (V' ω, fun j => ∫ x, z j x (Y ω x) ∂ν)) P' ∧
    (∫ ω, φ (V ω, fun j => ∫ x, z j x (X ω x) ∂ν) ∂P) =
      ∫ ω, φ (V' ω, fun j => ∫ x, z j x (Y ω x) ∂ν) ∂P' := by
  let Q : Measure (ℕ → S) := Measure.infinitePi (fun _ : ℕ => ν)
  let EX : ℕ → Ω × (ℕ → S) → (Fin k → ℝ) × (Fin m → ℝ) := fun r p =>
    empiricalWickVector z p.2
      (V p.1, fun i : Fin r => X p.1 (p.2 i.val))
  let EY : ℕ → Ω' × (ℕ → S) → (Fin k → ℝ) × (Fin m → ℝ) := fun r p =>
    empiricalWickVector z p.2
      (V' p.1, fun i : Fin r => Y p.1 (p.2 i.val))
  let LX : Ω → (Fin k → ℝ) × (Fin m → ℝ) := fun ω =>
    (V ω, fun j => ∫ x, z j x (X ω x) ∂ν)
  let LY : Ω' → (Fin k → ℝ) × (Fin m → ℝ) := fun ω =>
    (V' ω, fun j => ∫ x, z j x (Y ω x) ∂ν)
  have hXtransform : ∀ j, Measurable (fun p : Ω × S => z j p.2 (X p.1 p.2)) := by
    intro j
    exact (hz j).comp (measurable_snd.prodMk hX)
  have hYtransform : ∀ j, Measurable (fun p : Ω' × S => z j p.2 (Y p.1 p.2)) := by
    intro j
    exact (hz j).comp (measurable_snd.prodMk hY)
  have hEXmeas : ∀ r, Measurable (EX r) := by
    intro r
    change Measurable (fun p : Ω × (ℕ → S) =>
      empiricalWickVector z p.2
        (V p.1, fun i : Fin r => X p.1 (p.2 i.val)))
    apply Measurable.prodMk (hV.comp measurable_fst)
    apply measurable_pi_iff.2
    intro j
    apply Measurable.mul measurable_const
    apply Finset.measurable_sum
    intro i hi
    have harg : Measurable (fun p : Ω × (ℕ → S) =>
        (p.2 i.val, X p.1 (p.2 i.val))) := by
      apply Measurable.prodMk
      · exact (measurable_pi_apply i.val).comp measurable_snd
      · exact hX.comp
          (measurable_fst.prodMk ((measurable_pi_apply i.val).comp measurable_snd))
    exact (hz j).comp harg
  have hEYmeas : ∀ r, Measurable (EY r) := by
    intro r
    change Measurable (fun p : Ω' × (ℕ → S) =>
      empiricalWickVector z p.2
        (V' p.1, fun i : Fin r => Y p.1 (p.2 i.val)))
    apply Measurable.prodMk (hV'.comp measurable_fst)
    apply measurable_pi_iff.2
    intro j
    apply Measurable.mul measurable_const
    apply Finset.measurable_sum
    intro i hi
    have harg : Measurable (fun p : Ω' × (ℕ → S) =>
        (p.2 i.val, Y p.1 (p.2 i.val))) := by
      apply Measurable.prodMk
      · exact (measurable_pi_apply i.val).comp measurable_snd
      · exact hY.comp
          (measurable_fst.prodMk ((measurable_pi_apply i.val).comp measurable_snd))
    exact (hz j).comp harg
  have hmap : ∀ r,
      Measure.map (EX r) (P.prod Q) = Measure.map (EY r) (P'.prod Q) := by
    intro r
    exact empiricalWick_map_eq_of_fdd ν X Y V V' z hV hV' hX hY hz hFDD
  have hXscalar : ∀ j, ∀ᵐ p ∂P.prod Q,
      Tendsto (fun r : ℕ => (r : ℝ)⁻¹ *
        ∑ i : Fin r, z j (p.2 i.val) (X p.1 (p.2 i.val))) atTop
          (𝓝 (∫ x, z j x (X p.1 x) ∂ν)) := by
    intro j
    have hconv := ae_empirical_average_tendsto P ν
      (fun ω x => z j x (X ω x)) (hXtransform j) (hintX j)
    simpa [Q] using hconv
  have hYscalar : ∀ j, ∀ᵐ p ∂P'.prod Q,
      Tendsto (fun r : ℕ => (r : ℝ)⁻¹ *
        ∑ i : Fin r, z j (p.2 i.val) (Y p.1 (p.2 i.val))) atTop
          (𝓝 (∫ x, z j x (Y p.1 x) ∂ν)) := by
    intro j
    have hconv := ae_empirical_average_tendsto P' ν
      (fun ω x => z j x (Y ω x)) (hYtransform j) (hintY j)
    simpa [Q] using hconv
  have hXlim : ∀ᵐ p ∂P.prod Q, Tendsto (fun r => EX r p) atTop (𝓝 (LX p.1)) := by
    have hcoords : ∀ j, ∀ᵐ p ∂P.prod Q,
        Tendsto (fun r : ℕ => (r : ℝ)⁻¹ *
          ∑ i : Fin r, z j (p.2 i.val) (X p.1 (p.2 i.val))) atTop
            (𝓝 (∫ x, z j x (X p.1 x) ∂ν)) := hXscalar
    filter_upwards [ae_all_iff.2 hcoords] with p hp
    have hfirst : Tendsto (fun _ : ℕ => V p.1) atTop (𝓝 (V p.1)) := tendsto_const_nhds
    have hsecond : Tendsto
        (fun r : ℕ => fun j => (r : ℝ)⁻¹ *
          ∑ i : Fin r, z j (p.2 i.val) (X p.1 (p.2 i.val))) atTop
        (𝓝 (fun j => ∫ x, z j x (X p.1 x) ∂ν)) :=
      tendsto_pi_nhds.2 fun j => hp j
    have hpair : Tendsto (fun r : ℕ =>
        (V p.1, fun j => (r : ℝ)⁻¹ *
          ∑ i : Fin r, z j (p.2 i.val) (X p.1 (p.2 i.val)))) atTop
        (𝓝 (V p.1, fun j => ∫ x, z j x (X p.1 x) ∂ν)) :=
      (Prod.tendsto_iff (fun r : ℕ => (V p.1, fun j => (r : ℝ)⁻¹ *
          ∑ i : Fin r, z j (p.2 i.val) (X p.1 (p.2 i.val))))
        (V p.1, fun j => ∫ x, z j x (X p.1 x) ∂ν)).2 ⟨hfirst, hsecond⟩
    simpa [EX, LX, empiricalWickVector] using hpair
  have hYlim : ∀ᵐ p ∂P'.prod Q, Tendsto (fun r => EY r p) atTop (𝓝 (LY p.1)) := by
    have hcoords : ∀ j, ∀ᵐ p ∂P'.prod Q,
        Tendsto (fun r : ℕ => (r : ℝ)⁻¹ *
          ∑ i : Fin r, z j (p.2 i.val) (Y p.1 (p.2 i.val))) atTop
            (𝓝 (∫ x, z j x (Y p.1 x) ∂ν)) := hYscalar
    filter_upwards [ae_all_iff.2 hcoords] with p hp
    have hfirst : Tendsto (fun _ : ℕ => V' p.1) atTop (𝓝 (V' p.1)) := tendsto_const_nhds
    have hsecond : Tendsto
        (fun r : ℕ => fun j => (r : ℝ)⁻¹ *
          ∑ i : Fin r, z j (p.2 i.val) (Y p.1 (p.2 i.val))) atTop
        (𝓝 (fun j => ∫ x, z j x (Y p.1 x) ∂ν)) :=
      tendsto_pi_nhds.2 fun j => hp j
    have hpair : Tendsto (fun r : ℕ =>
        (V' p.1, fun j => (r : ℝ)⁻¹ *
          ∑ i : Fin r, z j (p.2 i.val) (Y p.1 (p.2 i.val)))) atTop
        (𝓝 (V' p.1, fun j => ∫ x, z j x (Y p.1 x) ∂ν)) :=
      (Prod.tendsto_iff (fun r : ℕ => (V' p.1, fun j => (r : ℝ)⁻¹ *
          ∑ i : Fin r, z j (p.2 i.val) (Y p.1 (p.2 i.val))))
        (V' p.1, fun j => ∫ x, z j x (Y p.1 x) ∂ν)).2 ⟨hfirst, hsecond⟩
    simpa [EY, LY, empiricalWickVector] using hpair
  have hLXmeas : Measurable LX := by
    apply Measurable.prodMk hV
    apply measurable_pi_iff.2
    intro j
    exact (hXtransform j).stronglyMeasurable.integral_prod_right'.measurable
  have hLYmeas : Measurable LY := by
    apply Measurable.prodMk hV'
    apply measurable_pi_iff.2
    intro j
    exact (hYtransform j).stronglyMeasurable.integral_prod_right'.measurable
  have htestAll : ∀ ψ : BoundedContinuousFunction
      ((Fin k → ℝ) × (Fin m → ℝ)) ℝ,
      (∫ ω, ψ (LX ω) ∂P) = ∫ ω, ψ (LY ω) ∂P' := by
    intro ψ
    have htest := integral_bcf_eq_of_map_eq_of_ae_tendsto EX EY
      (fun p => LX p.1) (fun p => LY p.1)
      (fun r => (hEXmeas r).aemeasurable) (fun r => (hEYmeas r).aemeasurable)
      hmap hXlim hYlim ψ
    have htestX : (∫ p, ψ (LX p.1) ∂P.prod Q) = ∫ ω, ψ (LX ω) ∂P := by
      have hφP : AEStronglyMeasurable (fun ω => ψ (LX ω)) P :=
        (ψ.continuous.measurable.comp hLXmeas).aestronglyMeasurable
      have hφ : AEStronglyMeasurable (fun ω => ψ (LX ω))
          (Measure.map Prod.fst (P.prod Q)) := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
        exact hφP
      have h := integral_map measurable_fst.aemeasurable hφ
      rw [Measure.map_fst_prod, measure_univ, one_smul] at h
      exact h.symm
    have htestY : (∫ p, ψ (LY p.1) ∂P'.prod Q) = ∫ ω, ψ (LY ω) ∂P' := by
      have hφP : AEStronglyMeasurable (fun ω => ψ (LY ω)) P' :=
        (ψ.continuous.measurable.comp hLYmeas).aestronglyMeasurable
      have hφ : AEStronglyMeasurable (fun ω => ψ (LY ω))
          (Measure.map Prod.fst (P'.prod Q)) := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
        exact hφP
      have h := integral_map measurable_fst.aemeasurable hφ
      rw [Measure.map_fst_prod, measure_univ, one_smul] at h
      exact h.symm
    calc
      (∫ ω, ψ (LX ω) ∂P) = ∫ p, ψ (LX p.1) ∂P.prod Q := htestX.symm
      _ = ∫ p, ψ (LY p.1) ∂P'.prod Q := htest
      _ = ∫ ω, ψ (LY ω) ∂P' := htestY
  have hmapLaw : Measure.map LX P = Measure.map LY P' := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro ψ
    calc
      (∫ y, ψ y ∂Measure.map LX P) = ∫ ω, ψ (LX ω) ∂P :=
        integral_map hLXmeas.aemeasurable ψ.continuous.measurable.aestronglyMeasurable
      _ = ∫ ω, ψ (LY ω) ∂P' := htestAll ψ
      _ = ∫ y, ψ y ∂Measure.map LY P' :=
        (integral_map hLYmeas.aemeasurable
          ψ.continuous.measurable.aestronglyMeasurable).symm
  exact ⟨by simpa [LX, LY] using hmapLaw, htestAll φ⟩

/-- Finite dimensional field laws determine jointly the law of any finite list of Wick
integrals, including an auxiliary finite vector. The weights may be unbounded provided the
resulting spatial integrals are almost surely integrable. -/
theorem chaosLawFDD_weightedWick
    {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (ν : Measure S) [IsProbabilityMeasure ν] {k m : ℕ}
    (X : Ω → S → ℝ) (Y : Ω' → S → ℝ)
    (V : Ω → Fin k → ℝ) (V' : Ω' → Fin k → ℝ)
    (variance : S → ℝ≥0) (weight : Fin m → S → ℝ) (γ : ℝ)
    (hV : Measurable V) (hV' : Measurable V')
    (hX : Measurable (fun p : Ω × S => X p.1 p.2))
    (hY : Measurable (fun p : Ω' × S => Y p.1 p.2))
    (hvariance : Measurable variance)
    (hweight : ∀ j, Measurable (weight j))
    (hweight_nonneg : ∀ j x, 0 ≤ weight j x)
    (hXlaw : ∀ x, HasLaw (X · x)
      (gaussianReal 0 (variance x)) P)
    (hYlaw : ∀ x, HasLaw (Y · x)
      (gaussianReal 0 (variance x)) P')
    (hintX : ∀ j, Integrable (weight j) ν)
    (hintY : ∀ j, Integrable (weight j) ν)
    (hFDD : ∀ (r : ℕ) (xs : Fin r → S),
      Measure.map (fun ω => (V ω, fun i => X ω (xs i))) P =
        Measure.map (fun ω => (V' ω, fun i => Y ω (xs i))) P')
    (φ : BoundedContinuousFunction ((Fin k → ℝ) × (Fin m → ℝ)) ℝ) :
    (∫ ω, φ (V ω, fun j => ∫ x, weight j x *
      Real.exp (γ * X ω x - γ ^ 2 / 2 * variance x) ∂ν) ∂P) =
      ∫ ω, φ (V' ω, fun j => ∫ x, weight j x *
      Real.exp (γ * Y ω x - γ ^ 2 / 2 * variance x) ∂ν) ∂P' := by
  let z : Fin m → S → ℝ → ℝ := fun j x t =>
    weight j x * Real.exp (γ * t - γ ^ 2 / 2 * variance x)
  have hz : ∀ j, Measurable (fun p : S × ℝ => z j p.1 p.2) := by
    intro j
    fun_prop
  have hIntX : ∀ j, ∀ᵐ ω ∂P, Integrable (fun x =>
      weight j x * Real.exp (γ * X ω x - γ ^ 2 / 2 * variance x)) ν := by
    intro j
    exact ae_integrable_weighted_wick_sections ν (W := X) variance _ γ hX
      hvariance (hweight j) hXlaw (hweight_nonneg j) (hintX j)
  have hIntY : ∀ j, ∀ᵐ ω ∂P', Integrable (fun x =>
      weight j x * Real.exp (γ * Y ω x - γ ^ 2 / 2 * variance x)) ν := by
    intro j
    exact ae_integrable_weighted_wick_sections ν (W := Y) variance _ γ hY
      hvariance (hweight j) hYlaw (hweight_nonneg j) (hintY j)
  exact (chaosLawFDD_of_integrable ν X Y V V' z hV hV' hX hY hz
    (by assumption) (by assumption) hFDD φ).2

/-- Finite reference measure version of `chaosLawFDD_weightedWick`. Sampling uses the normalized
probability measure; multiplying each weight by the total mass recovers the original integral. This
permits finite, non-probability reference spaces. -/
theorem chaosLawFDD_finiteReference
    {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (ν : FiniteMeasure S) [Nonempty S] {k m : ℕ}
    (X : Ω → S → ℝ) (Y : Ω' → S → ℝ)
    (V : Ω → Fin k → ℝ) (V' : Ω' → Fin k → ℝ)
    (variance : S → ℝ≥0) (weight : Fin m → S → ℝ) (γ : ℝ)
    (hV : Measurable V) (hV' : Measurable V')
    (hX : Measurable (fun p : Ω × S => X p.1 p.2))
    (hY : Measurable (fun p : Ω' × S => Y p.1 p.2))
    (hvariance : Measurable variance)
    (hweight : ∀ j, Measurable (weight j))
    (hweight_nonneg : ∀ j x, 0 ≤ weight j x)
    (hXlaw : ∀ x, HasLaw (X · x)
      (gaussianReal 0 (variance x)) P)
    (hYlaw : ∀ x, HasLaw (Y · x)
      (gaussianReal 0 (variance x)) P')
    (hintX : ∀ j, Integrable (weight j) (ν.normalize : Measure S))
    (hintY : ∀ j, Integrable (weight j) (ν.normalize : Measure S))
    (hFDD : ∀ (r : ℕ) (xs : Fin r → S),
      Measure.map (fun ω => (V ω, fun i => X ω (xs i))) P =
        Measure.map (fun ω => (V' ω, fun i => Y ω (xs i))) P')
    (φ : BoundedContinuousFunction ((Fin k → ℝ) × (Fin m → ℝ)) ℝ) :
    (∫ ω, φ (V ω, fun j => ∫ x, weight j x *
      Real.exp (γ * X ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν : Measure S)) ∂P) =
      ∫ ω, φ (V' ω, fun j => ∫ x, weight j x *
      Real.exp (γ * Y ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν : Measure S)) ∂P' := by
  let weight' : Fin m → S → ℝ := fun j x => (ν.mass : ℝ) * weight j x
  have hnormalized := chaosLawFDD_weightedWick (ν.normalize : Measure S) X Y V V'
    variance weight' γ hV hV' hX hY hvariance (by
      intro j
      exact measurable_const.mul (hweight j)) (by
      intro j x
      exact mul_nonneg (by positivity) (hweight_nonneg j x))
    hXlaw hYlaw (by
      intro j
      simpa [weight'] using (hintX j).const_mul ν.mass) (by
      intro j
      simpa [weight'] using (hintY j).const_mul ν.mass) hFDD φ
  have hmassIntegralX (ω : Ω) (j : Fin m) :
      (∫ x, weight j x * Real.exp
        (γ * X ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν : Measure S)) =
      ∫ x, weight' j x * Real.exp
        (γ * X ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν.normalize : Measure S) := by
    let f : S → ℝ := fun x => weight j x * Real.exp
      (γ * X ω x - γ ^ 2 / 2 * variance x)
    have hmeasure : (ν : Measure S) =
        (ν.mass : ℝ≥0) • (ν.normalize : Measure S) := congrArg _
      ν.self_eq_mass_smul_normalize
    trans (ν.mass : ℝ) * ∫ x, f x ∂(ν.normalize : Measure S)
    · rw [hmeasure, integral_smul_nnreal_measure]
      rfl
    trans ∫ x, (ν.mass : ℝ) * f x ∂(ν.normalize : Measure S)
    · rw [integral_const_mul]
    grind
  have hmassIntegralY (ω : Ω') (j : Fin m) :
      (∫ x, weight j x * Real.exp
        (γ * Y ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν : Measure S)) =
      ∫ x, weight' j x * Real.exp
        (γ * Y ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν.normalize : Measure S) := by
    let f : S → ℝ := fun x => weight j x * Real.exp
      (γ * Y ω x - γ ^ 2 / 2 * variance x)
    trans (ν.mass : ℝ) * ∫ x, f x ∂(ν.normalize : Measure S)
    · conv_lhs => arg 1; equals (ν.mass : ℝ≥0) • (ν.normalize : Measure S) =>
        exact congrArg _
          ν.self_eq_mass_smul_normalize
      rw [integral_smul_nnreal_measure]
      rfl
    trans ∫ x, (ν.mass : ℝ) * f x ∂(ν.normalize : Measure S)
    · rw [integral_const_mul]
    grind
  trans ∫ ω, φ (V ω, fun j => ∫ x, weight' j x * Real.exp
    (γ * X ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν.normalize : Measure S)) ∂P
  · apply integral_congr_ae
    filter_upwards [] with ω
    apply congrArg φ
    exact Prod.ext rfl (funext (hmassIntegralX ω))
  refine Eq.trans hnormalized ?_
  apply integral_congr_ae
  filter_upwards [] with ω'
  apply congrArg φ
  exact Prod.ext rfl (funext fun j => (hmassIntegralY ω' j).symm)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! A finite-dimensional-law transfer specialized to chaos integrals alone. -/

/-- If two jointly measurable Gaussian fields have the same finite-dimensional laws, then
finite lists of their weighted Wick integrals have the same law. This is the no-auxiliary-vector
form of `chaosLawFDD_of_integrable`, useful when the comparison field is a field plus an
independent scalar. -/
theorem chaosLawFDD_integral_map_eq
    {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (ν : Measure S) [IsProbabilityMeasure ν] {m : ℕ}
    (X : Ω → S → ℝ) (Y : Ω' → S → ℝ)
    (variance : S → ℝ≥0) (weight : Fin m → S → ℝ) (γ : ℝ)
    (hX : Measurable (fun p : Ω × S => X p.1 p.2))
    (hY : Measurable (fun p : Ω' × S => Y p.1 p.2))
    (hvariance : Measurable variance)
    (hweight : ∀ j, Measurable (weight j))
    (hintX : ∀ j, ∀ᵐ ω ∂P, Integrable (fun x => weight j x *
      Real.exp (γ * X ω x - γ ^ 2 / 2 * variance x)) ν)
    (hintY : ∀ j, ∀ᵐ ω ∂P', Integrable (fun x => weight j x *
      Real.exp (γ * Y ω x - γ ^ 2 / 2 * variance x)) ν)
    (hFDD : ∀ (r : ℕ) (xs : Fin r → S),
      Measure.map (fun ω => fun i => X ω (xs i)) P =
        Measure.map (fun ω => fun i => Y ω (xs i)) P') :
    Measure.map (fun ω => fun j => ∫ x, weight j x *
      Real.exp (γ * X ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂ν) P =
    Measure.map (fun ω => fun j => ∫ x, weight j x *
      Real.exp (γ * Y ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂ν) P' := by
  classical
  let v0 : Fin 0 → ℝ := Fin.elim0
  let V : Ω → Fin 0 → ℝ := fun _ => v0
  let V' : Ω' → Fin 0 → ℝ := fun _ => v0
  let z : Fin m → S → ℝ → ℝ := fun j x t =>
    weight j x * Real.exp (γ * t - γ ^ 2 / 2 * variance x)
  have hV : Measurable V := measurable_const
  have hV' : Measurable V' := measurable_const
  have hz : ∀ j, Measurable (fun p : S × ℝ => z j p.1 p.2) := by
    intro j
    fun_prop
  have hXtransform : ∀ j, Measurable (fun p : Ω × S => z j p.2 (X p.1 p.2)) := by
    intro j
    exact (hz j).comp (measurable_snd.prodMk hX)
  have hYtransform : ∀ j, Measurable (fun p : Ω' × S => z j p.2 (Y p.1 p.2)) := by
    intro j
    exact (hz j).comp (measurable_snd.prodMk hY)
  let LX : Ω → (Fin 0 → ℝ) × (Fin m → ℝ) := fun ω =>
    (V ω, fun j => ∫ x, z j x (X ω x) ∂ν)
  let LY : Ω' → (Fin 0 → ℝ) × (Fin m → ℝ) := fun ω =>
    (V' ω, fun j => ∫ x, z j x (Y ω x) ∂ν)
  have hLY : Measurable LY := by
    apply Measurable.prodMk hV'
    apply measurable_pi_iff.2
    intro j
    exact (hYtransform j).stronglyMeasurable.integral_prod_right'.measurable
  have hFDD' : ∀ (r : ℕ) (xs : Fin r → S),
      Measure.map (fun ω => (V ω, fun i => X ω (xs i))) P =
        Measure.map (fun ω => (V' ω, fun i => Y ω (xs i))) P' := by
    intro r xs
    let lift : (Fin r → ℝ) → (Fin 0 → ℝ) × (Fin r → ℝ) := fun u => (v0, u)
    have hlift : Measurable lift := by fun_prop
    have hleft : Measure.map (fun ω => (V ω, fun i => X ω (xs i))) P =
        (Measure.map (fun ω => fun i => X ω (xs i)) P).map lift := by
      erw [← Measure.map_map hlift (by
        apply measurable_pi_iff.2
        intro i
        exact hX.comp (measurable_id.prodMk measurable_const))]
    have hright : Measure.map (fun ω => (V' ω, fun i => Y ω (xs i))) P' =
        (Measure.map (fun ω => fun i => Y ω (xs i)) P').map lift := by
      erw [← Measure.map_map hlift (by
        apply measurable_pi_iff.2
        intro i
        exact hY.comp (measurable_id.prodMk measurable_const))]
    rw [hleft, hright, hFDD r xs]
  have hpair := (chaosLawFDD_of_integrable ν X Y V V' z hV hV' hX hY hz
    (by assumption) (by assumption) hFDD' (0 : BoundedContinuousFunction
      ((Fin 0 → ℝ) × (Fin m → ℝ)) ℝ)).1
  have hleft : Measure.map (fun ω => fun j => ∫ x, z j x (X ω x) ∂ν) P =
      (Measure.map LX P).map Prod.snd := by
    change Measure.map (Prod.snd ∘ LX) P = _
    rw [← Measure.map_map measurable_snd (by
      apply Measurable.prodMk hV
      apply measurable_pi_iff.2
      intro j
      exact (hXtransform j).stronglyMeasurable.integral_prod_right'.measurable)]
  have hright : Measure.map (fun ω => fun j => ∫ x, z j x (Y ω x) ∂ν) P' =
      (Measure.map LY P').map Prod.snd := by
    erw [← Measure.map_map measurable_snd hLY]
  refine Eq.trans ?_ hright.symm
  rwa [← hpair]

/-- A common independent Gaussian shift factors out of the Wick integrals in law. This no-auxiliary
vector version is the exact finite-cutoff scaling step: the fields need only agree in finite
dimensional law, while the normalizations differ by the scalar variance. -/
theorem chaosLawFDD_independent_scalar_shift
    {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (ν : Measure S) [IsProbabilityMeasure ν] {m : ℕ}
    (X : Ω → S → ℝ) (Y : Ω' → S → ℝ) (W : Ω' → ℝ)
    (varianceBase varianceTotal : S → ℝ≥0) (σ γ : ℝ)
    (weight : Fin m → S → ℝ)
    (hX : Measurable (fun p : Ω × S => X p.1 p.2))
    (hY : Measurable (fun p : Ω' × S => Y p.1 p.2))
    (hW : Measurable W)
    (hvarianceBase : Measurable varianceBase) (hvarianceTotal : Measurable varianceTotal)
    (hweight : ∀ j, Measurable (weight j))
    (hweight_nonneg : ∀ j x, 0 ≤ weight j x)
    (hweight_int : ∀ j, Integrable (weight j) ν)
    (hVariance : ∀ x, varianceBase x + σ = varianceTotal x)
    (hXlaw : ∀ x, HasLaw (X · x)
      (gaussianReal 0 (varianceTotal x)) P)
    (hYlaw : ∀ x, HasLaw (Y · x)
      (gaussianReal 0 (varianceBase x)) P')
    (hShiftLaw : ∀ x, HasLaw (fun ω => Y ω x + W ω)
      (gaussianReal 0 (varianceTotal x)) P')
    (hFDD : ∀ (r : ℕ) (xs : Fin r → S),
      Measure.map (fun ω i => X ω (xs i)) P =
        Measure.map (fun ω i => Y ω (xs i) + W ω) P') :
    Measure.map (fun ω => fun j => ∫ x, weight j x *
      Real.exp (γ * X ω x - γ ^ 2 / 2 * (varianceTotal x : ℝ)) ∂ν) P =
    Measure.map (fun ω => fun j => Real.exp (γ * W ω - γ ^ 2 / 2 * σ) *
      ∫ x, weight j x * Real.exp
        (γ * Y ω x - γ ^ 2 / 2 * varianceBase x) ∂ν) P' := by
  let Yshift : Ω' → S → ℝ := fun ω x => Y ω x + W ω
  let factor : Ω' → ℝ := fun ω => Real.exp (γ * W ω - γ ^ 2 / 2 * σ)
  have hYshift : Measurable (fun p : Ω' × S => Yshift p.1 p.2) := by
    fun_prop
  have hBaseInt : ∀ j, ∀ᵐ ω ∂P', Integrable (fun x => weight j x *
      Real.exp (γ * Y ω x - γ ^ 2 / 2 * varianceBase x)) ν := by
    intro j
    exact ae_integrable_weighted_wick_sections ν Y varianceBase _ γ hY
      hvarianceBase (hweight j) hYlaw (hweight_nonneg j) (hweight_int j)
  have hLaw := chaosLawFDD_integral_map_eq ν X Yshift varianceTotal weight γ hX hYshift
    hvarianceTotal hweight (by
      intro j
      exact ae_integrable_weighted_wick_sections ν X varianceTotal _ γ hX
        hvarianceTotal (hweight j) hXlaw (hweight_nonneg j) (hweight_int j)) (by
      intro j
      exact ae_integrable_weighted_wick_sections ν Yshift varianceTotal _ γ hYshift
        hvarianceTotal (hweight j) hShiftLaw (hweight_nonneg j) (hweight_int j)) (by assumption)
  refine Eq.trans hLaw ?_
  apply Measure.map_congr
  filter_upwards [ae_all_iff.2 hBaseInt] with ω hω
  funext j
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp [Yshift, factor]
    rw [show Real.exp (γ * (Y ω x + W ω) - γ ^ 2 / 2 *
      varianceTotal x) =
      Real.exp (γ * W ω - γ ^ 2 / 2 * σ) *
        Real.exp (γ * Y ω x - γ ^ 2 / 2 * varianceBase x) by
      rw [← Real.exp_add]
      congr 1
      rw [← hVariance x]
      ring]
    ring

/-! Passage from cutoff chaos laws to laws of arbitrary limits in measure. -/

/-- Equality in law of finite-cutoff approximants passes to limits in measure. Separate
subsequences on the two probability spaces are synchronized by taking a further subsequence of the
first one; bounded continuous tests then pass by dominated convergence. -/
theorem map_eq_of_seq_map_eq_of_tendstoInMeasure
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    [PseudoEMetricSpace E] [BorelSpace E]
    [SecondCountableTopology E] [HasOuterApproxClosed E]
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P']
    (f : ℕ → Ω → E) (g : ℕ → Ω' → E) (fLimit : Ω → E) (gLimit : Ω' → E)
    (hf : ∀ n, AEMeasurable (f n) P) (hg : ∀ n, AEMeasurable (g n) P')
    (hflimit : AEMeasurable fLimit P) (hglimit : AEMeasurable gLimit P')
    (hmap : ∀ n, Measure.map (f n) P = Measure.map (g n) P')
    (hfconv : TendstoInMeasure P f atTop fLimit)
    (hgconv : TendstoInMeasure P' g atTop gLimit) :
    Measure.map fLimit P = Measure.map gLimit P' := by
  have htest : ∀ φ : BoundedContinuousFunction E ℝ,
      (∫ ω, φ (fLimit ω) ∂P) = ∫ ω, φ (gLimit ω) ∂P' := by
    intro φ
    obtain ⟨ns, hns, hfae⟩ := hfconv.exists_seq_tendsto_ae
    obtain ⟨ms, hms, hgae⟩ := (hgconv.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    exact integral_bcf_eq_of_map_eq_of_ae_tendsto (fun n => f (ns (ms n))) (fun n => g (ns (ms n))) fLimit gLimit
      (fun n => hf _) (fun n => hg _) (by
        intro n
        exact hmap _) (by
        filter_upwards [hfae] with ω hω
        have hcomp := hω.comp hms.tendsto_atTop
        exact hcomp) (by
        filter_upwards [hgae] with ω hω
        exact hω) φ
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  exact integral_map hflimit φ.continuous.measurable.aestronglyMeasurable ▸ Eq.trans (htest φ) (integral_map hglimit φ.continuous.measurable.aestronglyMeasurable).symm

/-- Coordinatewise convergence in measure implies convergence in measure for a finite real vector.
The sup norm event is contained in the finite union of its coordinate events. -/
theorem tendstoInMeasure_pi_finite
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (f : ℕ → Ω → ι → ℝ) (g : Ω → ι → ℝ)
    (hcoord : ∀ i, TendstoInMeasure μ (fun n ω => f n ω i) atTop (g · i)) :
    TendstoInMeasure μ f atTop g := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hsubset (n : ℕ) : {ω | ε ≤ ‖f n ω - g ω‖} ⊆
      ⋃ i, {ω | ε ≤ ‖f n ω i - g ω i‖} := by
    intro ω hω
    change ε ≤ _ at hω
    by_contra hnot
    have hcoord : ∀ i, ‖(f n ω - g ω) i‖ < ε := by
      intro i
      apply lt_of_not_ge
      intro h
      exact hnot (Set.mem_iUnion.2 ⟨i, h⟩)
    exact (not_le_of_gt ((pi_norm_lt_iff hε).2 (by assumption))) hω
  have hle (n : ℕ) := (measure_mono (hsubset n)).trans (measure_iUnion_fintype_le μ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => zero_le) hle
  simpa using tendsto_finsetSum
    (f := fun i n => μ _) (x := atTop)
    (a := fun _ => 0) Finset.univ
    (by intro i hi; exact (tendstoInMeasure_iff_norm.mp (hcoord i)) ε hε)

/-- Finite-cutoff equality of all test-vector laws passes to arbitrary chaos limits specified by
test-integral convergence in measure. This is the limit transfer needed for `IsGMCOf`; it does not
construct a preferred GMC version. -/
theorem gmc_limit_test_vector_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P']
    {m : ℕ} (cutoffX : ℕ → Ω → Fin m → ℝ)
    (cutoffY : ℕ → Ω' → Fin m → ℝ) (limitX : Ω → Fin m → ℝ)
    (limitY : Ω' → Fin m → ℝ)
    (hcutoffX : ∀ n, AEMeasurable (cutoffX n) P)
    (hcutoffY : ∀ n, AEMeasurable (cutoffY n) P')
    (hlimitX : AEMeasurable limitX P) (hlimitY : AEMeasurable limitY P')
    (hcutoffLaw : ∀ n, Measure.map (cutoffX n) P = Measure.map (cutoffY n) P')
    (hconvX : ∀ j, TendstoInMeasure P (fun n ω => cutoffX n ω j) atTop
      (limitX · j))
    (hconvY : ∀ j, TendstoInMeasure P' (fun n ω => cutoffY n ω j) atTop
      (limitY · j)) :
    Measure.map limitX P = Measure.map limitY P' := map_eq_of_seq_map_eq_of_tendstoInMeasure cutoffX cutoffY limitX limitY
    hcutoffX hcutoffY hlimitX hlimitY hcutoffLaw
    (tendstoInMeasure_pi_finite P cutoffX limitX hconvX)
    (tendstoInMeasure_pi_finite P' cutoffY limitY hconvY)

/-! Equality of finite-dimensional laws for centered jointly Gaussian families. -/

/-- Adding one independent centered Gaussian coordinate to every entry of a centered jointly
Gaussian family preserves joint Gaussianity. The common-coordinate dependence is retained. -/
theorem isCenteredJointlyGaussian_add_independent_scalar
    {Ω Λ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [Fintype ι] {P : Measure Ω} {Q : Measure Λ} [IsProbabilityMeasure Q]
    (X : Ω → ι → ℝ) (W : Λ → ℝ)
    (hX : DOZZ.IsCenteredJointlyGaussian P X)
    {σ : ℝ≥0} (hW : HasLaw W (gaussianReal 0 σ) Q) :
    DOZZ.IsCenteredJointlyGaussian (P.prod Q)
      (fun p i => X p.1 i + W p.2) := by
  classical
  let : IsProbabilityMeasure P := hX.1
  refine ⟨inferInstance, ?_, ?_⟩
  · intro i
    refine AEMeasurable.add ?_ (by
      have hm : AEMeasurable W (Measure.map Prod.snd (P.prod Q)) := by
        simpa using hW.aemeasurable
      exact hm.comp_measurable measurable_snd)
    have hm : AEMeasurable (fun ω => X ω i) (Measure.map Prod.fst (P.prod Q)) := by
      simpa using hX.2.1 i
    exact hm.comp_measurable measurable_fst
  · intro a
    obtain ⟨hUm, ⟨vU, hUmap⟩⟩ := hX.2.2 a
    let U : Ω → ℝ := fun ω => ∑ i, a i * X ω i
    let S := ∑ i, a i
    let V := (S * W ·)
    let vV := NNReal.mk _ (sq_nonneg S) * σ
    have hUlaw : HasLaw U (gaussianReal 0 vU) P := ⟨hUm.aemeasurable, hUmap⟩
    have hVlaw : HasLaw V (gaussianReal 0 vV) Q := by
      simpa using gaussianReal_const_mul hW S
    have hUprod : HasLaw (fun p : Ω × Λ => U p.1) (gaussianReal 0 vU) (P.prod Q) :=
      hUlaw.comp measurePreserving_fst.hasLaw
    have hVprod : HasLaw (fun p : Ω × Λ => V p.2) (gaussianReal 0 vV) (P.prod Q) :=
      hVlaw.comp measurePreserving_snd.hasLaw
    have hSumLaw : HasLaw (fun p : Ω × Λ => U p.1 + V p.2)
        (gaussianReal 0 (vU + vV)) (P.prod Q) := by
      refine ⟨?_, ?_⟩
      · exact hUprod.aemeasurable.add hVprod.aemeasurable
      · convert gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod₀ hUm.aemeasurable hVlaw.aemeasurable) hUprod hVprod using 1; simp
    have hsum : (fun p : Ω × Λ => ∑ i, a i * (X p.1 i + W p.2)) =
        fun p => U p.1 + V p.2 := by
      funext p
      simp [U, V, S, Finset.sum_mul]
      refine Eq.trans ?_ Finset.sum_add_distrib
      apply Finset.sum_congr rfl
      intro i hi
      ring
    refine ⟨(hsum ▸ hSumLaw.memLp (ProbabilityTheory.memLp_id_gaussianReal 2)), ⟨vU + vV, ?_⟩⟩
    exact hsum ▸ hSumLaw.map_eq

/-- Centered jointly Gaussian finite families with the same covariance matrix have the same
law. The result is stated on the ordinary function space, which is the interface used by the
finite-dimensional chaos-law transfer lemma. -/
theorem map_eq_of_centeredJointlyGaussian_of_covariance_eq
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (P' : Measure Ω') (X : Ω → ι → ℝ) (Y : Ω' → ι → ℝ)
    (hX : DOZZ.IsCenteredJointlyGaussian P X)
    (hY : DOZZ.IsCenteredJointlyGaussian P' Y)
    (hcov : ∀ i j, DOZZ.gaussianCovariance P (fun ω => X ω i) (fun ω => X ω j) =
      DOZZ.gaussianCovariance P' (fun ω => Y ω i) (fun ω => Y ω j)) :
    Measure.map X P = Measure.map Y P' := by
  classical
  obtain ⟨SX, hSX, hXLaw, hXEntry⟩ := represent P X hX
  obtain ⟨SY, hSY, hYLaw, hYEntry⟩ := represent P' Y hY
  have hS : SX = SY := by
    ext i j
    rw [hXEntry, hYEntry, hcov]
  let Xe : Ω → EuclideanSpace ℝ ι := fun ω => WithLp.toLp 2 (X ω)
  let Ye : Ω' → EuclideanSpace ℝ ι := fun ω => WithLp.toLp 2 (Y ω)
  have hYeu : Measure.map Ye P' = multivariateGaussian 0 SY := by
    assumption
  have hXmeas : AEMeasurable Xe P := by
    exact (WithLp.measurable_toLp 2 _).aemeasurable.comp_aemeasurable
      (by apply AEMeasurable.of_eval; intro i; exact hX.2.1 i)
  have hYmeas : AEMeasurable Ye P' := by
    exact (WithLp.measurable_toLp 2 _).aemeasurable.comp_aemeasurable
      (by apply AEMeasurable.of_eval; intro i; exact hY.2.1 i)
  have hYraw : Measure.map Y P' = (Measure.map Ye P').map (fun z : EuclideanSpace ℝ ι => z.ofLp) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (WithLp.measurable_ofLp 2 (ι → ℝ)).aemeasurable hYmeas]
    congr 1
  trans (Measure.map Xe P).map (fun z : EuclideanSpace ℝ ι => z.ofLp)
  · rw [AEMeasurable.map_map_of_aemeasurable
      (WithLp.measurable_ofLp 2 (ι → ℝ)).aemeasurable hXmeas]
    congr 1
  rw [hYraw, hXLaw, hYeu, hS]

end DOZZ.Proofs
