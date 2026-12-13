/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import DOZZ.GMC.Moments.ExactScale

/-! Transfer of laws through empirical approximations. -/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Function
open scoped NNReal ENNReal

namespace DOZZ.Proofs

/-- An integrable nonnegative spatial weight times a Wick exponential has integrable spatial
sections almost surely. This is the Tonelli input for sampled-law transfer. -/
theorem ae_integrable_weighted_wick_sections
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure S) [IsProbabilityMeasure ν]
    (W : Ω → S → ℝ) (v : S → ℝ≥0) (w : S → ℝ) (γ : ℝ)
    (hW : Measurable (fun p : Ω × S => W p.1 p.2))
    (hv : Measurable v) (hw : Measurable w)
    (hLaw : ∀ x, HasLaw (fun ω => W ω x) (gaussianReal (0 : ℝ) (v x)) P)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_int : Integrable w ν) :
    ∀ᵐ ω ∂P, Integrable (fun x => w x *
      Real.exp (γ * W ω x - γ ^ 2 / 2 * (v x : ℝ))) ν := by
  let g : Ω × S → ℝ := fun p => w p.2 * Real.exp (γ * W p.1 p.2 - γ ^ 2 / 2 * (v p.2 : ℝ))
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hsec : ∀ x, Integrable (fun ω => g (ω, x)) P ∧ ∫ ω, ‖g (ω, x)‖ ∂P = w x := fun x => by
    have hExpMap : Integrable (fun t : ℝ => Real.exp (γ * t)) (P.map (fun ω => W ω x)) := by
      rw [(hLaw x).map_eq]; exact integrable_exp_mul_gaussianReal γ
    have hExp : Integrable (fun ω => Real.exp (γ * W ω x)) P :=
      (integrable_map_measure hExpMap.aestronglyMeasurable (hLaw x).aemeasurable).1 hExpMap
    have hEq : (fun ω => g (ω, x)) = fun ω => (w x * Real.exp (-(γ ^ 2 / 2 * (v x : ℝ)))) * Real.exp (γ * W ω x) := by
      funext ω; dsimp [g]; rw [mul_assoc, ← Real.exp_add]; ring_nf
    refine ⟨by rw [hEq]; exact hExp.const_mul _, ?_⟩
    rw [integral_congr_ae (ae_of_all _ fun ω => Real.norm_of_nonneg (mul_nonneg (hw_nonneg x) (Real.exp_pos _).le)),
      hEq, integral_const_mul, gaussian_exponential_moment_of_hasLaw (hLaw x) γ, mul_assoc, ← Real.exp_add]
    simp [show -(γ ^ 2 / 2 * (v x : ℝ)) + (v x : ℝ) * γ ^ 2 / 2 = 0 by ring]
  exact ((integrable_prod_iff' hg.aestronglyMeasurable).2
    ⟨ae_of_all _ fun x => (hsec x).1, hw_int.congr (ae_of_all _ fun x => (hsec x).2.symm)⟩).prod_right_ae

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
  have hP := tendsto_integral_of_dominated_convergence (fun _ : Ω => ‖φ‖)
    (fun n => φ.continuous.aestronglyMeasurable.comp_aemeasurable (hf n))
    (integrable_const _) (fun n => ae_of_all _ fun ω => φ.norm_coe_le_norm (f n ω))
    (hf_tendsto.mono fun ω hω => φ.continuous.continuousAt.tendsto.comp hω)
  have hP' := tendsto_integral_of_dominated_convergence (fun _ : Ω' => ‖φ‖)
    (fun n => φ.continuous.aestronglyMeasurable.comp_aemeasurable (hg n))
    (integrable_const _) (fun n => ae_of_all _ fun ω => φ.norm_coe_le_norm (g n ω))
    (hg_tendsto.mono fun ω hω => φ.continuous.continuousAt.tendsto.comp hω)
  refine tendsto_nhds_unique hP (hP'.congr' (Eventually.of_forall fun n => ?_))
  dsimp only [Function.comp_apply]
  rw [← integral_map (hg n) φ.continuous.measurable.aestronglyMeasurable, ← hmap n,
    integral_map (hf n) φ.continuous.measurable.aestronglyMeasurable]

private lemma emp_measurable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {k m r : ℕ} (X : Ω → S → ℝ) (V : Ω → Fin k → ℝ) (z : Fin m → S → ℝ → ℝ)
    (hV : Measurable V) (hX : Measurable (fun p : Ω × S => X p.1 p.2))
    (hz : ∀ j, Measurable (fun p : S × ℝ => z j p.1 p.2)) :
    Measurable (fun p : Ω × (ℕ → S) =>
      (V p.1, fun j => (r : ℝ)⁻¹ * ∑ i : Fin r, z j (p.2 i.val) (X p.1 (p.2 i.val)))) :=
  (hV.comp measurable_fst).prodMk <| measurable_pi_iff.2 fun j =>
    measurable_const.mul <| Finset.measurable_sum _ fun i _ =>
      show Measurable ((fun p : S × ℝ => z j p.1 p.2) ∘ fun p : Ω × (ℕ → S) => (p.2 i.val, X p.1 (p.2 i.val))) from
        (hz j).comp (((measurable_pi_apply i.val).comp measurable_snd).prodMk
          (show Measurable ((fun p : Ω × S => X p.1 p.2) ∘ fun p : Ω × (ℕ → S) => (p.1, p.2 i.val)) from
            hX.comp (measurable_fst.prodMk ((measurable_pi_apply i.val).comp measurable_snd))))

private lemma emp_tendsto {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ν] {k m : ℕ}
    (X : Ω → S → ℝ) (V : Ω → Fin k → ℝ) (z : Fin m → S → ℝ → ℝ)
    (hX : Measurable (fun p : Ω × S => X p.1 p.2))
    (hz : ∀ j, Measurable (fun p : S × ℝ => z j p.1 p.2))
    (hint : ∀ j, ∀ᵐ ω ∂P, Integrable (fun x => z j x (X ω x)) ν) :
    ∀ᵐ p ∂P.prod (Measure.infinitePi (fun _ : ℕ => ν)),
      Tendsto (fun r : ℕ => (V p.1, fun j => (r : ℝ)⁻¹ * ∑ i : Fin r, z j (p.2 i.val) (X p.1 (p.2 i.val))))
        atTop (𝓝 (V p.1, fun j => ∫ x, z j x (X p.1 x) ∂ν)) := by
  let Q : Measure (ℕ → S) := Measure.infinitePi (fun _ : ℕ => ν)
  have hEval : ∀ i, IdentDistrib (fun q : ℕ → S => q i) id Q ν := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, by simpa [Q] using Measure.infinitePi_map_eval (fun _ : ℕ => ν) i⟩
  have hindepCoord : iIndepFun (fun i (q : ℕ → S) => q i) Q := by
    simpa [Q] using iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ : ℕ => id) (by fun_prop)
  have hcoord : ∀ j, ∀ᵐ p ∂P.prod Q,
      Tendsto (fun r : ℕ => (r : ℝ)⁻¹ * ∑ i : Fin r, z j (p.2 i.val) (X p.1 (p.2 i.val)))
        atTop (𝓝 (∫ x, z j x (X p.1 x) ∂ν)) := fun j => by
    have htr : Measurable (fun p : Ω × S => z j p.2 (X p.1 p.2)) := (hz j).comp (measurable_snd.prodMk hX)
    have hset : MeasurableSet {p : Ω × (ℕ → S) |
        Tendsto (fun r : ℕ => (r : ℝ)⁻¹ * ∑ i : Fin r, z j (p.2 i.val) (X p.1 (p.2 i.val)))
          atTop (𝓝 (∫ x, z j x (X p.1 x) ∂ν))} :=
      measurableSet_tendsto_fun (fun r =>
        measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          show Measurable ((fun p : Ω × S => z j p.2 (X p.1 p.2)) ∘ fun p : Ω × (ℕ → S) => (p.1, p.2 i.val)) from
            htr.comp (measurable_fst.prodMk ((measurable_pi_apply i.val).comp measurable_snd))))
        (htr.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)
    refine (Measure.ae_prod_iff_ae_ae hset).2 ((hint j).mono fun ω hω => ?_)
    have hf : Measurable (fun x => z j x (X ω x)) := htr.comp (measurable_const.prodMk measurable_id)
    have h0 := (hEval 0).comp hf
    have hlln := ProbabilityTheory.strong_law_ae (μ := Q) (fun i (q : ℕ → S) => z j (q i) (X ω (q i)))
      (h0.integrable_iff.2 hω) (fun _ _ hij => (hindepCoord.comp (fun _ => fun x => z j x (X ω x)) (fun _ => hf)).indepFun hij)
      fun i => ((hEval i).trans (hEval 0).symm).comp hf
    exact hlln.mono fun q hq => by
      rw [show (∫ q, z j (q 0) (X ω (q 0)) ∂Q) = ∫ x, z j x (X ω x) ∂ν from h0.integral_eq] at hq
      simpa only [smul_eq_mul, ← Fin.sum_univ_eq_sum_range] using hq
  exact (ae_all_iff.2 hcoord).mono fun p hp =>
    (Prod.tendsto_iff _ _).2 ⟨tendsto_const_nhds, tendsto_pi_nhds.2 hp⟩

private lemma integral_fst_prod {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace E] [PseudoEMetricSpace E] [BorelSpace E]
    (P : Measure Ω) (Q : Measure S) [IsProbabilityMeasure Q]
    (L : Ω → E) (hL : Measurable L) (ψ : BoundedContinuousFunction E ℝ) :
    (∫ p : Ω × S, ψ (L p.1) ∂P.prod Q) = ∫ ω, ψ (L ω) ∂P := by
  have h := integral_map (μ := P.prod Q) measurable_fst.aemeasurable
    (show AEStronglyMeasurable (fun ω => ψ (L ω)) (Measure.map Prod.fst (P.prod Q)) by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
      exact (ψ.continuous.measurable.comp hL).aestronglyMeasurable)
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h.symm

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
    (V p.1, fun j => (r : ℝ)⁻¹ * ∑ i : Fin r, z j (p.2 i.val) (X p.1 (p.2 i.val)))
  let EY : ℕ → Ω' × (ℕ → S) → (Fin k → ℝ) × (Fin m → ℝ) := fun r p =>
    (V' p.1, fun j => (r : ℝ)⁻¹ * ∑ i : Fin r, z j (p.2 i.val) (Y p.1 (p.2 i.val)))
  let LX : Ω → (Fin k → ℝ) × (Fin m → ℝ) := fun ω => (V ω, fun j => ∫ x, z j x (X ω x) ∂ν)
  let LY : Ω' → (Fin k → ℝ) × (Fin m → ℝ) := fun ω => (V' ω, fun j => ∫ x, z j x (Y ω x) ∂ν)
  have hEXmeas : ∀ r, Measurable (EX r) := fun _ => emp_measurable X V z hV hX hz
  have hEYmeas : ∀ r, Measurable (EY r) := fun _ => emp_measurable Y V' z hV' hY hz
  have hLXmeas : Measurable LX := hV.prodMk <| measurable_pi_iff.2 fun j =>
    ((hz j).comp (measurable_snd.prodMk hX)).stronglyMeasurable.integral_prod_right'.measurable
  have hLYmeas : Measurable LY := hV'.prodMk <| measurable_pi_iff.2 fun j =>
    ((hz j).comp (measurable_snd.prodMk hY)).stronglyMeasurable.integral_prod_right'.measurable
  have hmap : ∀ r, Measure.map (EX r) (P.prod Q) = Measure.map (EY r) (P'.prod Q) := fun r => by
    refine Measure.ext fun t ht => ?_
    rw [Measure.map_apply (hEXmeas r) ht, Measure.map_apply (hEYmeas r) ht,
      Measure.prod_apply_symm (hEXmeas r ht), Measure.prod_apply_symm (hEYmeas r ht)]
    refine lintegral_congr fun u => ?_
    let T : ((Fin k → ℝ) × (Fin r → ℝ)) → (Fin k → ℝ) × (Fin m → ℝ) :=
      fun w => (w.1, fun j => (r : ℝ)⁻¹ * ∑ i : Fin r, z j (u i.val) (w.2 i))
    have hT : Measurable T := measurable_fst.prodMk <| measurable_pi_iff.2 fun j =>
      measurable_const.mul <| Finset.measurable_sum _ fun i _ =>
        (hz j).comp (measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have hbX : Measurable (fun ω => (V ω, fun i : Fin r => X ω (u i.val))) :=
      hV.prodMk <| measurable_pi_iff.2 fun _ => hX.comp (measurable_id.prodMk measurable_const)
    have hbY : Measurable (fun ω => (V' ω, fun i : Fin r => Y ω (u i.val))) :=
      hV'.prodMk <| measurable_pi_iff.2 fun _ => hY.comp (measurable_id.prodMk measurable_const)
    have hsec : Measure.map (fun ω => EX r (ω, u)) P = Measure.map (fun ω => EY r (ω, u)) P' := by
      change Measure.map (T ∘ fun ω => (V ω, fun i : Fin r => X ω (u i.val))) P =
        Measure.map (T ∘ fun ω => (V' ω, fun i : Fin r => Y ω (u i.val))) P'
      rw [← Measure.map_map hT hbX, ← Measure.map_map hT hbY, hFDD r (fun i => u i.val)]
    have hEXu : Measurable (fun ω => EX r (ω, u)) := (hEXmeas r).comp (measurable_id.prodMk measurable_const)
    have hEYu : Measurable (fun ω => EY r (ω, u)) := (hEYmeas r).comp (measurable_id.prodMk measurable_const)
    have h1 := congrArg (fun μ => μ t) hsec
    rwa [Measure.map_apply hEXu ht, Measure.map_apply hEYu ht] at h1
  have htestAll : ∀ ψ : BoundedContinuousFunction ((Fin k → ℝ) × (Fin m → ℝ)) ℝ,
      (∫ ω, ψ (LX ω) ∂P) = ∫ ω, ψ (LY ω) ∂P' := fun ψ => by
    rw [← integral_fst_prod P Q LX hLXmeas ψ, ← integral_fst_prod P' Q LY hLYmeas ψ]
    exact integral_bcf_eq_of_map_eq_of_ae_tendsto EX EY (fun p => LX p.1) (fun p => LY p.1)
      (fun r => (hEXmeas r).aemeasurable) (fun r => (hEYmeas r).aemeasurable) hmap
      (emp_tendsto P ν X V z hX hz hintX) (emp_tendsto P' ν Y V' z hY hz hintY) ψ
  refine ⟨ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ => ?_, htestAll φ⟩
  rw [integral_map hLXmeas.aemeasurable ψ.continuous.measurable.aestronglyMeasurable,
    integral_map hLYmeas.aemeasurable ψ.continuous.measurable.aestronglyMeasurable]
  exact htestAll ψ

/-- Bounded nonnegative weights on a finite reference space satisfy the integrability hypotheses
of `chaosLawFDD_finiteReference` automatically. -/
theorem chaosLawFDD_boundedWeights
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
    (hweight_bdd : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, weight j x ≤ C)
    (hXlaw : ∀ x, HasLaw (fun ω => X ω x) (gaussianReal 0 (variance x)) P)
    (hYlaw : ∀ x, HasLaw (fun ω => Y ω x) (gaussianReal 0 (variance x)) P')
    (hFDD : ∀ (r : ℕ) (xs : Fin r → S),
      Measure.map (fun ω => (V ω, fun i => X ω (xs i))) P =
        Measure.map (fun ω => (V' ω, fun i => Y ω (xs i))) P')
    (φ : BoundedContinuousFunction ((Fin k → ℝ) × (Fin m → ℝ)) ℝ) :
    (∫ ω, φ (V ω, fun j => ∫ x, weight j x *
      Real.exp (γ * X ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν : Measure S)) ∂P) =
      ∫ ω, φ (V' ω, fun j => ∫ x, weight j x *
      Real.exp (γ * Y ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν : Measure S)) ∂P' := by
  let w' : Fin m → S → ℝ := fun j x => (ν.mass : ℝ) * weight j x
  have hw'_int : ∀ j, Integrable (w' j) (ν.normalize : Measure S) := fun j => by
    obtain ⟨C, _, hC⟩ := hweight_bdd j
    exact ((integrable_const C).mono' (hweight j).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hweight_nonneg j x)] using hC x)).const_mul _
  let z : Fin m → S → ℝ → ℝ := fun j x t => w' j x * Real.exp (γ * t - γ ^ 2 / 2 * (variance x : ℝ))
  have hres := (chaosLawFDD_of_integrable (ν.normalize : Measure S) X Y V V' z hV hV' hX hY
    (fun j => by dsimp [z, w']; fun_prop)
    (fun j => ae_integrable_weighted_wick_sections _ (W := X) variance (w' j) γ hX hvariance
      (measurable_const.mul (hweight j)) hXlaw (fun x => mul_nonneg (by positivity) (hweight_nonneg j x)) (hw'_int j))
    (fun j => ae_integrable_weighted_wick_sections _ (W := Y) variance (w' j) γ hY hvariance
      (measurable_const.mul (hweight j)) hYlaw (fun x => mul_nonneg (by positivity) (hweight_nonneg j x)) (hw'_int j))
    hFDD φ).2
  have hscale : ∀ (f : S → ℝ) (j : Fin m),
      (∫ x, weight j x * f x ∂(ν : Measure S)) = ∫ x, w' j x * f x ∂(ν.normalize : Measure S) := fun f j => by
    have hm : (ν : Measure S) = (ν.mass : ℝ≥0) • (ν.normalize : Measure S) :=
      congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) ν.self_eq_mass_smul_normalize
    rw [hm, integral_smul_nnreal_measure]; change (ν.mass : ℝ) * _ = _
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x => by dsimp [w']; ring)
  simpa only [z, hscale] using hres

end DOZZ.Proofs
