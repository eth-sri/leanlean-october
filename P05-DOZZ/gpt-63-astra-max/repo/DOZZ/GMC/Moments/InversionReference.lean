/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.CircleAverage
public import DOZZ.GMC.Moments.ChaosLawFDD
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Local covariance scaling for equator circle averages. -/

/-- Dilating a circle by a positive factor is the pushforward of its normalized arclength
measure. Logarithmic radius is shifted by the inverse dilation. -/
theorem circleMeasure_scale {c : ℝ} (hc : 0 < c) (x : ℂ) (s : ℝ) :
    circleMeasure (c * x) (s - Real.log c) =
      Measure.map (fun z : ℂ => c * z) (circleMeasure x s) := by
  let scale : ℂ → ℂ := (c * ·)
  have hcircle :
      (circleMap (c * x) (Real.exp (-(s - Real.log c)))) =
        scale ∘ circleMap x (Real.exp (-s)) := by
    funext θ
    dsimp [scale]
    rw [circleMap, circleMap]
    conv_lhs => rhs; lhs; rhs; equals c * Real.exp (-s) =>
      trans Real.exp (Real.log c + -s)
      · ring
      rw [Real.exp_add, Real.exp_log hc]
    push_cast
    ring
  have hscale : Measurable scale := by fun_prop
  unfold circleMeasure
  rw [Measure.map_smul _ hscale.aemeasurable,
    Measure.map_map hscale (measurable_circleMap _ _), ← hcircle]

/-- The clipped logarithmic interaction of two circles gains `log c` under a common dilation.
The proof uses the pushforward formula for normalized arclength, so it also covers tangent and
intersecting circles without branch analysis of the closed potential series. -/
theorem circleLogPotential_scale {c : ℝ} (hc : 0 < c) (x y : ℂ) (r s : ℝ) :
    circleLogPotential ‖c * x - c * y‖₊
        ⟨Real.exp (-(r - Real.log c)), Real.exp_pos _⟩
        ⟨Real.exp (-(s - Real.log c)), Real.exp_pos _⟩ =
      Real.log c + circleLogPotential ‖x - y‖₊
        ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨Real.exp (-s), Real.exp_pos _⟩ := by
  let f : ℂ → ℝ := fun w => Real.log (max (Real.exp (-(s - Real.log c))) ‖w - c * y‖)
  let g : ℂ → ℝ := fun w => Real.log (max (Real.exp (-s)) ‖w - y‖)
  have hfcont : Continuous f := by
    dsimp [f]
    have hdist : Continuous (‖· - c * y‖) := by fun_prop
    exact (continuous_const.max hdist).log
      (fun _ => ne_of_gt ((Real.exp_pos _).trans_le (le_max_left _ _)))
  have hgcont : Continuous g := (continuous_const.max (by fun_prop)).log
      (fun _ => ne_of_gt ((Real.exp_pos _).trans_le (le_max_left _ _)))
  have hintegrand (z : ℂ) : f (c * z) = Real.log c + g z := by
    dsimp [f, g]
    conv_lhs => arg 1; arg 1; equals c * Real.exp (-s) =>
      trans Real.exp (Real.log c + -s)
      · ring
      rw [Real.exp_add, Real.exp_log hc]
    conv_lhs => rhs; rhs; rw [← mul_sub, norm_mul]; simp [abs_of_pos hc]
    rw [← mul_max_of_nonneg _ _ hc.le, Real.log_mul hc.ne' (ne_of_gt
      (lt_of_lt_of_le (Real.exp_pos (-s)) (le_max_left _ _)))]
  trans ∫ z, (Real.log c + g z) ∂circleMeasure x r
  · trans ∫ w, f w ∂circleMeasure (c * x) (r - Real.log c)
    · symm
      exact integral_logmax_circleMeasure_eq_closed _ _ _ _
    trans ∫ z, f (c * z) ∂circleMeasure x r
    · refine circleMeasure_scale hc x r ▸ integral_map (Measurable.aemeasurable ?_) hfcont.measurable.aestronglyMeasurable
      fun_prop
    apply integral_congr_ae
    exact Filter.Eventually.of_forall hintegrand
  trans Real.log c + ∫ z, g z ∂circleMeasure x r
  · let _ := circleMeasure_isProbability x r
    rw [integral_add (integrable_const _) (integrable_circleMeasure_of_circleIntegrable _ _ hgcont.measurable
      hgcont.continuousOn.circleIntegrable'), integral_const, probReal_univ, one_smul]
  rw [integral_logmax_circleMeasure_eq_closed]

/-- The regular pinning potential vanishes when the entire averaging circle is in the unit
logarithmic chart. -/
theorem circleLogPotential_pin_eq_zero_of_inside {x : ℂ} {r : ℝ}
    (hinside : ‖x‖ + Real.exp (-r) ≤ 1) :
    circleLogPotential ‖x‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨1, by norm_num⟩ = 0 := by
  rw [← integral_log_normPlus_circleMeasure_eq_closed]
  have hzero : (fun w => Real.log (normPlus w)) =ᵐ[circleMeasure x r] fun _ => 0 := by
    filter_upwards [ae_norm_sub_le_center_add_circleMeasure x 0 r] with w hw
    simp [normPlus, max_eq_left (by simpa using hw.trans (by simpa using hinside))]
  rw [integral_congr_ae hzero, integral_zero]

/-- Translation does not affect the local logarithmic covariance, so the common-scalar
covariance shift also holds for an affine map `x ↦ a + c*x`. -/
theorem circleAverage_covariance_affine_scale
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    {a : ℂ} {c : ℝ} (hscale : 0 < c) (x y : ℂ) (r s : ℝ)
    (hx : ‖x‖ + Real.exp (-r) ≤ 1) (hy : ‖y‖ + Real.exp (-s) ≤ 1)
    (hax : ‖a + c * x‖ + Real.exp (-(r - Real.log c)) ≤ 1)
    (hay : ‖a + c * y‖ + Real.exp (-(s - Real.log c)) ≤ 1) :
    covariance (Xc · (a + c * x) (r - Real.log c))
        (Xc · (a + c * y) (s - Real.log c)) P =
      covariance (Xc · x r) (Xc · y s) P - Real.log c := by
  rw [circleAverage_covariance P X Xc hX hc _ _
      _ _,
    circleAverage_covariance P X Xc hX hc x y r s]
  conv_lhs => lhs; lhs; rhs; arg 1; rhs; ring
  rw [circleLogPotential_scale hscale x y r s, circleLogPotential_pin_eq_zero_of_inside hax,
    circleLogPotential_pin_eq_zero_of_inside hay,
    circleLogPotential_pin_eq_zero_of_inside hx, circleLogPotential_pin_eq_zero_of_inside hy]
  ring

/-- Affine form of `circleAverage_scaled_fdd_law`, used for exact scaling of masses in disks
whose center is not the origin. -/
theorem circleAverage_affine_scaled_fdd_law
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    {a : ℂ} {c : ℝ} (hscale : 0 < c) (hc_le : c ≤ 1)
    (z : ι → ℂ) (r : ι → ℝ)
    (hbase : ∀ i, ‖z i‖ + Real.exp (-r i) ≤ 1)
    (hscaled : ∀ i, ‖a + c * z i‖ + Real.exp (-(r i - Real.log c)) ≤ 1) :
    Measure.map (fun ω i => Xc ω (a + c * z i) (r i - Real.log c)) P =
      Measure.map (fun p : Ω × ℝ => fun i => Xc p.1 (z i) (r i) + p.2)
        (P.prod (gaussianReal 0 ⟨-Real.log c,
          neg_nonneg.mpr (Real.log_nonpos (le_of_lt hscale) hc_le)⟩)) := by
  let : IsProbabilityMeasure P := hX.1
  let v : ℝ≥0 := ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos (le_of_lt hscale) hc_le)⟩
  let G := gaussianReal 0 v
  let A : ι → Ω → ℝ := fun i ω => Xc ω (z i) (r i)
  let T : Ω → ι → ℝ := fun ω i => Xc ω (a + c * z i) (r i - Real.log c)
  let B : Ω × ℝ → ι → ℝ := fun p i => A i p.1 + p.2
  have hT : IsCenteredJointlyGaussian P T := by
    simpa [T] using circleAverage_finite_family_jointly_gaussian P X hX Xc hc
      (fun i => (a + c * z i, r i - Real.log c))
  have hB : IsCenteredJointlyGaussian (P.prod G) B := by
    simpa [A, B, G] using
      isCenteredJointlyGaussian_add_independent_scalar _
        _ (by
          simpa [A] using circleAverage_finite_family_jointly_gaussian P X hX Xc hc
            (fun i => (z i, r i))) ⟨aemeasurable_id, Measure.map_id⟩
  have hcircleMean := (circleAverage_isGaussianProcess P X Xc hX hc).2
  have hTmean (i : ι) := hcircleMean (a + c * z i) (r i - Real.log c)
  have hBmean (i : ι) := coord_mean (P.prod G) B hB i
  have htargetCov (i j : ι) :
      gaussianCovariance P (fun ω => T ω i) (fun ω => T ω j) =
        covariance (fun ω => T ω i) (fun ω => T ω j) P := by
    trans ∫ ω, T ω i * T ω j ∂P
    · exact rfl
    symm
    simp only [ProbabilityTheory.covariance]
    rw [hTmean, hTmean j]
    simp
  have hshiftCov (i j : ι) :
      gaussianCovariance (P.prod G) (fun p => B p i) (fun p => B p j) =
        covariance (fun p => B p i) (fun p => B p j) (P.prod G) := by
    trans ∫ p, B p i * B p j ∂(P.prod G)
    · exact rfl
    symm
    simp only [ProbabilityTheory.covariance]
    rw [hBmean, hBmean j]
    simp
  have hproductCov (i j : ι) :
      covariance (fun p : Ω × ℝ => A i p.1 + p.2)
          (fun p => A j p.1 + p.2) (P.prod G) = covariance (A i) (A j) P + (v : ℝ) := by
    let Ai := A i
    let Aj := A j
    have hAi := hc.2.1 (z i) (r i)
    have hAj : MemLp Aj 2 P := hc.2.1 (z j) (r j)
    have hScalar : MemLp id 2 G := memLp_id_gaussianReal 2
    let AiProd : Ω × ℝ → ℝ := (Ai ·.1)
    let AjProd : Ω × ℝ → ℝ := (Aj ·.1)
    let WProd : Ω × ℝ → ℝ := Prod.snd
    have hAiProd := hAi.comp_fst G
    have hAjProd := hAj.comp_fst G
    have hWProd : MemLp WProd 2 (P.prod G) := hScalar.comp_snd P
    have hcross₁ : covariance AiProd WProd (P.prod G) = 0 :=
      covariance_fst_snd_prod hAi hScalar
    have hcross₂ : covariance WProd AjProd (P.prod G) = 0 := by
      rw [covariance_comm]
      exact covariance_fst_snd_prod hAj hScalar
    change covariance (AiProd + WProd) (AjProd + WProd) (P.prod G) = _
    rw [covariance_add_left hAiProd hWProd (hAjProd.add hWProd),
      covariance_add_right hAiProd hAjProd hWProd,
      covariance_add_right hWProd hAjProd hWProd]
    rw [hcross₁, hcross₂]
    conv_lhs => arg 2; arg 2; equals (v : ℝ) =>
      have hWMap : AEStronglyMeasurable (id : ℝ → ℝ) ((P.prod G).map Prod.snd) := by
        rw [measurePreserving_snd.map_eq]
        exact hScalar.aestronglyMeasurable
      have h := covariance_map_fun hWMap hWMap measurable_snd.aemeasurable
      rw [measurePreserving_snd.map_eq] at h
      refine Eq.trans h.symm ?_
      refine Eq.trans (covariance_self hScalar.aestronglyMeasurable.aemeasurable) ?_
      simp [G]
    conv_lhs => lhs; lhs; equals covariance Ai Aj P =>
      symm
      have hAiMap : AEStronglyMeasurable Ai ((P.prod G).map Prod.fst) := by
        simpa using hAi.aestronglyMeasurable
      have hAjMap : AEStronglyMeasurable Aj ((P.prod G).map Prod.fst) := by
        simpa using hAj.aestronglyMeasurable
      have h := covariance_map_fun hAiMap hAjMap measurable_fst.aemeasurable
      simpa [AiProd, AjProd] using h
    ring
  have hcov (i j : ι) :
      gaussianCovariance P (fun ω => T ω i) (fun ω => T ω j) =
        gaussianCovariance (P.prod G) (fun p => B p i) (fun p => B p j) := by
    rw [htargetCov i j, circleAverage_covariance_affine_scale P X Xc hX hc hscale
          (z i) (z j) (r i) (r j) (hbase i) (hbase j) (hscaled i) (hscaled j)]
    exact Eq.trans (hproductCov i j).symm (hshiftCov i j).symm
  exact map_eq_of_centeredJointlyGaussian_of_covariance_eq P _ T B hT hB hcov

/-! Exact affine scaling in law for finite-cutoff Wick integrals on a compact spatial chart. -/

/-- The variance of a circle average is a measurable function of its center. -/
theorem circleAverage_variance_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Xc : Ω → ℂ → ℝ → ℝ) (hmeas : ∀ r, Measurable (fun p : Ω × ℂ => Xc p.1 p.2 r))
    (r : ℝ) :
    Measurable (fun x => gaussianVariance P (fun ω => Xc ω x r)) := by
  have hsquare :=
    ((hmeas r).comp measurable_swap).pow_const 2
  have heq : (fun x : ℂ => gaussianVariance P (fun ω => Xc ω x r)) =
      fun x => ∫ ω, Xc ω x r ^ 2 ∂P := by
    funext x
    simp [gaussianVariance, gaussianCovariance, pow_two]
  exact heq ▸ hsquare.stronglyMeasurable.integral_prod_right.measurable

/-- A circle average has its centered Gaussian law with the variance computed by the second-moment
definition `DOZZ.gaussianVariance`. The accompanying nonnegativity is useful when converting that
variance to an `NNReal` normalization. -/
theorem circleAverage_gaussian_law_and_variance_nonneg
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (x : ℂ) (r : ℝ) :
    HasLaw (fun ω => Xc ω x r)
        (gaussianReal 0 (gaussianVariance P (fun ω => Xc ω x r)).toNNReal) P ∧
      0 ≤ gaussianVariance P (fun ω => Xc ω x r) := by
  let Z : Ω → Fin 1 → ℝ := fun ω _ => Xc ω x r
  obtain ⟨v, hmap, _, hvar⟩ := coordinate_mean_variance P Z (by
    simpa [Z] using circleAverage_finite_family_jointly_gaussian P X hX Xc hXc
      (fun _ => (x, r))) 0
  have hv : 0 ≤ gaussianVariance P (fun ω => Xc ω x r) := by
    conv_rhs => equals (v : ℝ) => assumption
    positivity
  refine ⟨⟨((hXc.1 r).comp (measurable_id.prodMk measurable_const) |>.aemeasurable), ?_⟩, hv⟩
  rw [hmap, show v = (gaussianVariance P (fun ω => Xc ω x r)).toNNReal by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ hv]
    simpa [Z] using hvar.symm]

/-- Finite-cutoff affine scaling for several weighted chaos integrals. The covariance identity for
circle averages supplies the common Gaussian scalar, and `ChaosLawFDD` transfers its finite
dimensional law to the integrals. -/
theorem circleAverage_affine_scaled_wick_integral_law
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {m : ℕ} (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc)
    (ν : Measure S) [IsProbabilityMeasure ν]
    {a : ℂ} {c r γ : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (z : S → ℂ) (hz : Measurable z) (hbase : ∀ x, ‖z x‖ + Real.exp (-r) ≤ 1)
    (hscaled : ∀ x, ‖a + c * z x‖ + Real.exp (-(r - Real.log c)) ≤ 1)
    (weight : Fin m → S → ℝ)
    (hweight : ∀ j, Measurable (weight j))
    (hweight_nonneg : ∀ j x, 0 ≤ weight j x)
    (hweight_int : ∀ j, Integrable (weight j) ν) :
    let σ : ℝ := -Real.log c
    let varianceBase : S → ℝ≥0 := fun x =>
      (gaussianVariance P (fun ω => Xc ω (z x) r)).toNNReal
    let varianceTotal : S → ℝ≥0 := fun x =>
      (gaussianVariance P (fun ω => Xc ω (a + c * z x) (r - Real.log c))).toNNReal
    let W : Ω × ℝ → ℝ := Prod.snd
    Measure.map (fun ω => fun j => ∫ x, weight j x * Real.exp
        (γ * Xc ω (a + c * z x) (r - Real.log c) - γ ^ 2 / 2 *
          varianceTotal x) ∂ν) P =
      Measure.map (fun p => fun j =>
        Real.exp (γ * W p - γ ^ 2 / 2 * σ) *
          ∫ x, weight j x * Real.exp
            (γ * Xc p.1 (z x) r - γ ^ 2 / 2 * varianceBase x) ∂ν)
        (P.prod (gaussianReal 0 ⟨-Real.log c,
          neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc₁)⟩)) := by
  classical
  let σ : ℝ := -Real.log c
  let varianceBase : S → ℝ≥0 := fun x =>
    (gaussianVariance P (fun ω => Xc ω (z x) r)).toNNReal
  let varianceTotal : S → ℝ≥0 := fun x =>
    (gaussianVariance P (fun ω => Xc ω (a + c * z x) (r - Real.log c))).toNNReal
  let W : Ω × ℝ → ℝ := Prod.snd
  let G := gaussianReal 0 ⟨-Real.log c,
    neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc₁)⟩
  let P' := P.prod G
  let X' : Ω → S → ℝ := fun ω x => Xc ω (a + c * z x) (r - Real.log c)
  let Y : Ω × ℝ → S → ℝ := fun p x => Xc p.1 (z x) r
  have hP := hX.1
  let : IsProbabilityMeasure P := hP
  have hG : IsProbabilityMeasure (gaussianReal 0 ⟨-Real.log c,
      neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc₁)⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  let : IsProbabilityMeasure G := by assumption
  let : IsProbabilityMeasure P' := by infer_instance
  have hY : Measurable (fun p : (Ω × ℝ) × S => Y p.1 p.2) := by
    exact (hXc.1 r).comp (by fun_prop :
      Measurable (fun p : (Ω × ℝ) × S => (p.1.1, z p.2)))
  have hW : Measurable W := measurable_snd
  have hXlaw (x : S) : HasLaw (X' · x)
      (gaussianReal 0 (varianceTotal x)) P := by
    simpa [X', varianceTotal] using
      (circleAverage_gaussian_law_and_variance_nonneg P X hX Xc hXc
        _ _).1
  have hYbaseLaw (x : S) : HasLaw (Xc · (z x) r)
      (gaussianReal 0 (varianceBase x)) P := by
    simpa [varianceBase] using
      (circleAverage_gaussian_law_and_variance_nonneg P X hX Xc hXc _ r).1
  have hYlaw (x : S) : HasLaw (Y · x)
      (gaussianReal 0 (varianceBase x)) P' := by
    have hmap : Measure.map (fun p : Ω × ℝ => Y p x) P' =
        Measure.map (fun ω => Xc ω (z x) r) P := by
      have hbaseMeas : Measurable (fun ω : Ω => Xc ω (z x) r) := by
        exact (hXc.1 r).comp (measurable_id.prodMk measurable_const)
      conv_lhs => arg 1; equals (Xc · (z x) r) ∘ Prod.fst => rfl
      rw [← Measure.map_map hbaseMeas measurable_fst, measurePreserving_fst.map_eq]
    exact ⟨((hXc.1 r).comp (measurable_fst.prodMk measurable_const)).aemeasurable, by
      rw [hmap, (hYbaseLaw x).map_eq]
    ⟩
  have hbaseVariance (x : S) :=
    (circleAverage_gaussian_law_and_variance_nonneg P X hX Xc hXc (z x) r).2
  have htotalVariance (x : S) :=
    (circleAverage_gaussian_law_and_variance_nonneg P X hX Xc hXc
      (a + c * z x) (r - Real.log c)).2
  have hVariance (x : S) : varianceBase x + σ = varianceTotal x := by
    have hmean := (circleAverage_isGaussianProcess P X Xc hX hXc).2
    rw [Real.coe_toNNReal _ (hbaseVariance x), Real.coe_toNNReal _ (htotalVariance x), show gaussianVariance P (fun ω => Xc ω (z x) r) =
      ProbabilityTheory.covariance (fun ω => Xc ω (z x) r)
        (fun ω => Xc ω (z x) r) P by
      simp [gaussianVariance, gaussianCovariance, ProbabilityTheory.covariance,
        hmean], show gaussianVariance P
        (fun ω => Xc ω (a + c * z x) (r - Real.log c)) =
        ProbabilityTheory.covariance (fun ω => Xc ω (a + c * z x) (r - Real.log c))
          (fun ω => Xc ω (a + c * z x) (r - Real.log c)) P by
      simp [gaussianVariance, gaussianCovariance, ProbabilityTheory.covariance,
        hmean], circleAverage_covariance_affine_scale P X Xc hX hXc hc
      (z x) (z x) r r (hbase x) (hbase x) (hscaled x) (hscaled x)]
    ring
  have hFDD : ∀ (n : ℕ) (xs : Fin n → S),
      Measure.map (fun ω i => X' ω (xs i)) P =
        Measure.map (fun p : Ω × ℝ => fun i => Y p (xs i) + W p) P' := by
    intro n xs
    simpa [X', Y, W, P', G] using
      (circleAverage_affine_scaled_fdd_law P X Xc hX hXc hc hc₁
        _ _ (fun i => hbase _)
        (fun i => hscaled _))
  have hShiftLaw (x : S) : HasLaw (fun p => Y p x + W p)
      (gaussianReal 0 (varianceTotal x)) P' := by
    have hvecMeas : Measurable (fun ω : Ω => fun _ : Fin 1 => X' ω x) := by
      apply measurable_pi_iff.2
      intro i
      exact (hXc.1 (r - Real.log c)).comp
        (measurable_id.prodMk measurable_const)
    have hproj : Measurable (fun v : Fin 1 → ℝ => v 0) := measurable_pi_apply 0
    have hmap : Measure.map (fun ω => X' ω x) P =
        Measure.map (fun p : Ω × ℝ => Y p x + W p) P' := by
      refine Eq.trans (by
        erw [← Measure.map_map hproj hvecMeas]) ?_
      refine Eq.trans (congrArg
        _ (hFDD 1 _)) (Eq.symm ?_)
      change Measure.map ((fun v : Fin 1 → ℝ => v 0) ∘
        (fun p : Ω × ℝ => fun _ : Fin 1 => Y p x + W p)) P' = _
      rw [← Measure.map_map hproj (by
        apply measurable_pi_iff.2
        intro i
        have hYx : Measurable (fun p : Ω × ℝ => Y p x) :=
          hY.comp (measurable_id.prodMk measurable_const)
        exact hYx.add hW)]
    exact ⟨((hY.comp (measurable_id.prodMk measurable_const)).add hW).aemeasurable,
      by exact Eq.trans hmap.symm (hXlaw x).map_eq⟩
  simpa [σ, varianceBase, varianceTotal, W, P', G, X', Y] using
    (chaosLawFDD_independent_scalar_shift ν X' Y W varianceBase varianceTotal σ γ
      weight (by
        exact (hXc.1 (r - Real.log c)).comp (by fun_prop :
          Measurable (fun p : Ω × S => (p.1, a + c * z p.2)))) hY hW ((measurable_real_toNNReal.comp
        (circleAverage_variance_measurable (P := P) Xc hXc.1 r)).comp
          hz) ((measurable_real_toNNReal.comp
        (circleAverage_variance_measurable (P := P) Xc hXc.1 (r - Real.log c))).comp
          (by fun_prop : Measurable (fun x : S => a + c * z x))) hweight hweight_nonneg hweight_int
      hVariance hXlaw hYlaw hShiftLaw hFDD)

/-! Lebesgue change of variables for local affine charts in the complex plane. -/

/-- Real dilation on the complex plane scales area by the inverse square. -/
theorem complexVolume_map_smul {c : ℝ} (hc : c ≠ 0) :
    Measure.map (c • ·) (volume : Measure ℂ) =
      ENNReal.ofReal |(c ^ 2)⁻¹| • volume := by
  simpa [Complex.finrank_real_complex] using
    (Measure.map_addHaar_smul (μ := (volume : Measure ℂ)) hc)

/-- A positive complex dilation maps a centered closed disk to the disk with its scaled radius. -/
theorem complex_affine_image_closedBall {a : ℂ} {c R : ℝ} (hc : 0 < c) :
    (a + c • ·) '' Metric.closedBall 0 R =
      Metric.closedBall a (c * R) := by
  have hdist (x : ℂ) : dist (a + c • x) a = c * dist x 0 := by
    trans ‖c • x‖
    · rw [dist_eq_norm _ _]
      congr 1; abel
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, dist_eq_norm, sub_zero]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, hdist]
    bound
  · intro hy
    let x : ℂ := (c⁻¹) • (y - a)
    have hx : x ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall]
      dsimp [x]
      calc
        dist ((c⁻¹) • (y - a)) 0 = ‖(c⁻¹) • (y - a)‖ := by
          simp
        _ = c⁻¹ * ‖y - a‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
        _ = c⁻¹ * dist y a := by rw [dist_eq_norm]
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hy (le_of_lt (inv_pos.mpr hc))) ?_
      field_simp
    refine ⟨x, hx, ?_⟩
    simp [x, hc.ne']

/-- Integral form of the affine change of variables on a restricted planar domain. The inverse
Jacobian appears because the affine map is pushed forward. -/
theorem complex_integral_affine_restrict
    {a : ℂ} {c : ℝ} (hc : c ≠ 0) (K : Set ℂ)
    (himage : MeasurableSet ((a + c • ·) '' K))
    (g : ℂ → ℝ) (hg : Measurable g) :
    (∫ y, g y ∂volume.restrict ((a + c • ·) '' K)) =
      |(c ^ 2)⁻¹|⁻¹ *
        ∫ x, g (a + c • x) ∂volume.restrict K := by
  let J : ℝ := (c ^ 2)⁻¹
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hJ : J ≠ 0 := by
    exact inv_ne_zero (pow_ne_zero 2 hc)
  have hf : Measurable (a + c • ·) := by fun_prop
  /- Restricting the change of variables to a measurable chart domain transports its volume to
the affine image domain with the same Jacobian factor. -/
  have hgm : AEStronglyMeasurable g (Measure.map (a + c • ·)
      (volume.restrict K)) := hg.aestronglyMeasurable
  have hint := integral_map hf.aemeasurable hgm
  conv at hint => lhs; lhs; equals ENNReal.ofReal |(c ^ 2)⁻¹| •
    volume.restrict ((a + c • ·) '' K) =>
    let f := (a + c • ·)
    calc
      Measure.map f (volume.restrict K) = (Measure.map f volume).restrict (f '' K) := by
        rw [Measure.restrict_map (by fun_prop) himage, Set.preimage_image_eq _ (by
          intro x y hxy
          exact (smul_right_injective ℂ hc) (add_left_cancel hxy))]
      _ = (ENNReal.ofReal |(c ^ 2)⁻¹| • volume).restrict (f '' K) := by
        rw [show Measure.map (a + c • ·) volume =
            ENNReal.ofReal |(c ^ 2)⁻¹| • volume by
            have hcomp : (a + c • ·) =
                (a + ·) ∘ (c • ·) := by
              funext z
              rfl
            rw [hcomp, ← Measure.map_map (measurable_const_add a) (measurable_const_smul c),
              complexVolume_map_smul hc, Measure.map_smul _ (measurable_const_add a).aemeasurable,
              Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := volume) a]]
      _ = ENNReal.ofReal |(c ^ 2)⁻¹| • volume.restrict (f '' K) := by
        simp
  rw [integral_smul_measure] at hint
  have hcoef : (ENNReal.ofReal |(c ^ 2)⁻¹|).toReal = J := by
    rw [ENNReal.toReal_ofReal (abs_nonneg _)]
    exact Eq.trans (abs_of_pos (inv_pos.mpr hc2)) rfl
  conv_rhs => lhs; rhs; equals J =>
    symm
    exact (abs_of_pos (inv_pos.mpr hc2)).symm
  conv_rhs => rhs; equals J * (∫ y, g y ∂volume.restrict ((a + c • ·) '' K)) =>
    symm
    rw [hcoef, smul_eq_mul] at hint
    exact hint
  field_simp

/-! Normalized Lebesgue measure on a disk, used for local finite-cutoff chaos integrals. -/

/-- Normalized volume on the subtype of the closed disk of radius `R`. -/
def localBallProbability (R : ℝ) :
    Measure {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R} := by
  let S := {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R}
  letI : MeasureSpace S := Measure.Subtype.measureSpace
  exact ((volume : Measure S) Set.univ)⁻¹ • (volume : Measure S)

theorem localBallProbability_isProbability {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (localBallProbability R) := by
  let S := {z : ℂ // z ∈ Metric.closedBall 0 R}
  let : MeasureSpace S := Measure.Subtype.measureSpace
  have htotal : (volume : Measure S) Set.univ = ENNReal.ofReal R ^ 2 * (NNReal.pi : ℝ≥0∞) := by
    rw [Measure.Subtype.volume_univ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
      Complex.volume_closedBall]
  refine ⟨?_⟩
  exact ENNReal.inv_mul_cancel (by
    rw [htotal]
    have hR' := ENNReal.ofReal_ne_zero_iff.mpr hR
    refine ne_of_gt (ENNReal.mul_pos (pow_ne_zero 2 hR') ?_)
    rw [ENNReal.coe_ne_zero]
    exact ne_of_gt NNReal.pi_pos) (by
    rw [htotal]
    exact ENNReal.mul_ne_top (by simp) (by simp))

/-! Convergence in measure is stable under an independent finite scalar multiplier. -/

/-- Multiplying a sequence converging in measure by a finite random scalar on an independent
product space preserves convergence in measure. The proof truncates the scalar and controls its
tail using continuity from above for a finite measure. -/
theorem tendstoInMeasure_mul_snd_of_tendstoInMeasure
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (W : Ω' → ℝ)
    (hW : Measurable W) (hfg : TendstoInMeasure P f atTop g) :
    TendstoInMeasure (P.prod Q) (fun n p => W p.2 * f n p.1)
      atTop (fun p => W p.2 * g p.1) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  let T : ℕ → Set Ω' := fun n => {w | n < |W w|}
  have hTmeas (n : ℕ) : MeasurableSet (T n) := by
    dsimp [T]
    measurability
  have hTanti : Antitone T := by
    intro n m hnm w hw
    change _ < _ at hw
    exact lt_of_le_of_lt (by exact_mod_cast hnm) hw
  have hTlimit : Tendsto (fun n => Q (T n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := Q) (s := T)
      (fun n => (hTmeas n).nullMeasurableSet) hTanti ⟨0, measure_ne_top Q _⟩
    unfold Function.comp at h
    rw [show (⋂ n, T n) = ∅ by
      ext w
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hw
      obtain ⟨n, hn⟩ := exists_nat_gt |W w|
      have hwn := hw n
      change _ < _ at hwn
      exact (not_lt_of_ge (le_of_lt hn)) hwn,
      measure_empty] at h
    exact h
  obtain ⟨N₁, hN₁⟩ := (ENNReal.tendsto_atTop_zero.mp hTlimit) (δ / 2)
    (ENNReal.div_pos_iff.mpr ⟨hδ.ne', by simp⟩)
  let K := (N₁ : ℝ) + 1
  have hK : 0 < K := by positivity
  obtain ⟨N₂, hN₂⟩ := (ENNReal.tendsto_atTop_zero.mp ((tendstoInMeasure_iff_norm.mp hfg) (ε / K) (div_pos hε hK))) (δ / 2)
    (ENNReal.div_pos_iff.mpr ⟨hδ.ne', by simp⟩)
  refine ⟨N₂, fun n hn => ?_⟩
  let B := {ω | ε / K ≤ ‖f n ω - g ω‖}
  let bad : Set (Ω × Ω') := {p | ε ≤ ‖W p.2 * f n p.1 - W p.2 * g p.1‖}
  have hsubset : bad ⊆ (Set.univ ×ˢ {w | K < |W w|}) ∪ (B ×ˢ Set.univ) := by
    intro p hp
    by_contra hnot
    have hmul : |W p.2| * ‖f n p.1 - g p.1‖ < ε := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_of_not_gt (by
        intro h
        exact hnot (Or.inl ⟨Set.mem_univ _, h⟩))) (norm_nonneg _)) ?_
      refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left (lt_of_not_ge (by
        intro h
        exact hnot (Or.inr ⟨h, Set.mem_univ _⟩))) hK) ?_
      field_simp
    change ε ≤ _ at hp
    conv at hp => rhs; rhs; equals W p.2 * (f n p.1 - g p.1) => ring
    rw [Real.norm_eq_abs, abs_mul] at hp
    exact (not_le_of_gt hmul) hp
  trans (P.prod Q) (Set.univ ×ˢ {w | K < |W w|}) +
    (P.prod Q) (B ×ˢ Set.univ)
  · exact le_trans (measure_mono hsubset) (measure_union_le _ _)
  simp
  refine le_of_le_of_eq (add_le_add ?_ (hN₂ n hn)) (ENNReal.add_halves δ)
  have h := hN₁ (N₁ + 1) (by omega)
  simpa [T, K, Nat.cast_add, Nat.cast_one] using h

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped BoundedContinuousFunction

/-! Compactly supported continuous approximations from below to planar open balls. -/

/-- A continuous radial cutoff increasing to the indicator of an open ball. -/
def openBallApproxFun (z : ℂ) (R : ℝ) (n : ℕ) (x : ℂ) : ℝ :=
  max 0 (min 1 ((n : ℝ) * (R - ‖x - z‖)))

theorem openBallApproxFun_continuous (z : ℂ) (R : ℝ) (n : ℕ) :
    Continuous (openBallApproxFun z R n) := by
  unfold openBallApproxFun
  fun_prop

theorem openBallApproxFun_bounds (z : ℂ) (R : ℝ) (n : ℕ) (x : ℂ) :
    0 ≤ openBallApproxFun z R n x ∧ openBallApproxFun z R n x ≤ 1 := by
  unfold openBallApproxFun
  simp

/-- The ball approximants as bounded continuous functions. -/
def openBallApprox (z : ℂ) (R : ℝ) (n : ℕ) :
    BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨openBallApproxFun z R n, openBallApproxFun_continuous z R n⟩ 1 (by
      intro x y
      have hx := openBallApproxFun_bounds z R n x
      have hy := openBallApproxFun_bounds z R n y
      change dist (openBallApproxFun z R n x) (openBallApproxFun z R n y) ≤ 1
      rw [Real.dist_eq]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩)

theorem openBallApproxFun_tendsto (z : ℂ) (R : ℝ) (x : ℂ) :
    Tendsto (openBallApproxFun z R · x) atTop
      (𝓝 ((Metric.ball z R).indicator (fun _ => 1) x)) := by
  by_cases hx : dist x z < R
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (R - ‖x - z‖))
    have hEventually : (fun _ => 1) =ᶠ[atTop]
        (openBallApproxFun z R · x) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : 1 / (R - ‖x - z‖) < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
      have hprod : 1 ≤ n * (R - ‖x - z‖) := by
        have := (div_lt_iff₀ (by
          rw [dist_eq_norm] at hx
          linarith)).mp hn'
        nlinarith
      simp [openBallApproxFun, min_eq_left hprod]
    convert Tendsto.congr' hEventually tendsto_const_nhds using 1
    simpa using hx
  · have hzero (n : ℕ) : openBallApproxFun z R n x = 0 := by
      simp [openBallApproxFun, max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
        (sub_nonpos.mpr (by simpa [dist_eq_norm] using le_of_not_gt hx))))]
    convert Tendsto.congr' (Filter.Eventually.of_forall fun n => (hzero n).symm)
      tendsto_const_nhds using 1
    simp [Metric.mem_ball, hx]

/-- The topological support of each cutoff stays inside the closed ball. -/
theorem openBallApprox_tsupport_subset (z : ℂ) (R : ℝ) (n : ℕ) :
    tsupport (openBallApprox z R n) ⊆ Metric.closedBall z R := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  by_contra hball
  have hx' : R < dist x z := lt_of_not_ge hball
  have harg :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
      (sub_nonpos.mpr (by simpa [dist_eq_norm] using hx'.le))
  have hzero : (openBallApprox z R n) x = 0 := by
    simp [openBallApprox, openBallApproxFun, max_eq_left ((min_le_right _ _).trans harg)]
  change _ ≠ 0 at hx
  exact hx hzero

/-- Integrals of the cutoffs converge to the mass of an open ball for every finite measure. -/
theorem openBallApprox_integral_tendsto (z : ℂ) (R : ℝ) (μ : Measure ℂ)
    [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ x, openBallApprox z R n x ∂μ) atTop
      (𝓝 (μ.real (Metric.ball z R))) := by
  have hbound : Integrable (fun _ => (1 : ℝ)) μ := integrable_const 1
  rw [← integral_indicator_one Metric.isOpen_ball.measurableSet]
  exact tendsto_integral_of_dominated_convergence
    _
    (fun n => (openBallApprox z R n).continuous.measurable.aestronglyMeasurable)
    hbound (by
      intro n
      filter_upwards [] with x
      have hx := openBallApproxFun_bounds z R n x
      simpa [openBallApprox, Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2) (ae_of_all _ (fun x => by
      exact openBallApproxFun_tendsto z R x))

/-- Pulling back the centered cutoff by an affine map gives a cutoff on the target disk. -/
def openBallAffineApprox (a : ℂ) (c R : ℝ) (n : ℕ) :
    BoundedContinuousFunction ℂ ℝ :=
  (openBallApprox 0 R n).compContinuous
    ⟨fun y => (c : ℂ)⁻¹ • (y - a), by fun_prop⟩

/-- The affine pullback cutoff has support inside the target closed ball. -/
theorem openBallAffineApprox_tsupport_subset {a : ℂ} {c R : ℝ} (hc : 0 < c)
    (n : ℕ) :
    tsupport (openBallAffineApprox a c R n) ⊆ Metric.closedBall a (c * R) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  by_contra hball
  have hy' : c * R < dist y a := lt_of_not_ge hball
  have hnorm : R < ‖y - a‖ / c := by
    rw [lt_div_iff₀ hc]
    simpa [dist_eq_norm, mul_comm] using hy'
  have hlarge : R < |c|⁻¹ * ‖y - a‖ := by
    grind
  have hlarge' : R < c⁻¹ * ‖y - a‖ := by simpa [abs_of_pos hc] using hlarge
  have harg' :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
      (sub_nonpos.mpr hlarge'.le)
  have hzero : (openBallAffineApprox a c R n) y = 0 := by
    change (openBallApprox 0 R n) ((c : ℂ)⁻¹ • (y - a)) = 0
    have hbase : openBallApproxFun 0 R n ((c : ℂ)⁻¹ • (y - a)) = 0 := by
      simp [openBallApproxFun, abs_of_pos hc, max_eq_left ((min_le_right _ _).trans harg')]
    simpa [openBallApprox] using hbase
  change _ ≠ 0 at hy
  exact hy hzero

/-- Applying the affine map to the pulled-back cutoff recovers the source cutoff. -/
theorem openBallAffineApprox_comp_affine (a : ℂ) (c R : ℝ) (hc : c ≠ 0)
    (n : ℕ) (x : ℂ) :
    openBallAffineApprox a c R n (a + c • x) = openBallApprox 0 R n x := by
  change (openBallApprox 0 R n) ((c : ℂ)⁻¹ • (a + c • x - a)) = _
  conv_lhs => arg 2; equals x =>
    abel
    have hsmul : c • x = c * x := by
      simp
    rw [hsmul]
    simp [show c ≠ 0 by exact_mod_cast hc]

/-- Integrals of affine pullback cutoffs converge to the mass of the target open ball. -/
theorem openBallAffineApprox_integral_tendsto {a : ℂ} {c R : ℝ} (hc : 0 < c)
    (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ y, openBallAffineApprox a c R n y ∂μ) atTop
      (𝓝 (μ.real (Metric.ball a (c * R)))) := by
  have hbound : Integrable (fun _ => (1 : ℝ)) μ := integrable_const 1
  have hdom : ∀ n, ∀ᵐ y ∂μ, ‖openBallAffineApprox a c R n y‖ ≤ 1 := by
    intro n
    have hEq : (openBallAffineApprox a c R n : ℂ → ℝ) =ᵐ[μ]
        fun y => openBallApprox 0 R n ((c : ℂ)⁻¹ • (y - a)) :=
      Filter.Eventually.of_forall fun _ => rfl
    filter_upwards [hEq] with y hy
    rw [hy, Real.norm_eq_abs]
    have hb := openBallApproxFun_bounds 0 R n ((c : ℂ)⁻¹ • (y - a))
    have hcoe : (openBallApprox 0 R n) ((c : ℂ)⁻¹ • (y - a)) =
        openBallApproxFun 0 R n ((c : ℂ)⁻¹ • (y - a)) := rfl
    rw [hcoe, abs_of_nonneg hb.1]
    exact hb.2
  have hlim : ∀ᵐ y ∂μ,
      Tendsto (fun n : ℕ => openBallAffineApprox a c R n y) atTop
        (𝓝 ((Metric.ball a (c * R)).indicator (fun _ => (1 : ℝ)) y)) := ae_of_all _ fun y => by
      have hbase := openBallApproxFun_tendsto 0 R ((c : ℂ)⁻¹ • (y - a))
      have hiff : dist y a < c * R ↔ |c|⁻¹ * ‖y - a‖ < R := by
        rw [dist_eq_norm]
        constructor
        · intro h
          have h' : ‖y - a‖ < c * R := by assumption
          have h'' : ‖y - a‖ / c < R := by
            apply (div_lt_iff₀ hc).2
            simpa [mul_comm] using h'
          grind
        · intro h
          have h'' : ‖y - a‖ < c * R := by
            simpa [mul_comm] using (div_lt_iff₀ hc).1 (by
              simpa [abs_of_pos hc, div_eq_mul_inv, mul_comm] using h)
          assumption
      conv => arg 1; equals (openBallApproxFun 0 R · ((c : ℂ)⁻¹ • (y - a))) =>
        funext n
        rfl
      convert hbase using 1
      simp [Set.indicator, hiff]
  rw [← integral_indicator_one Metric.isOpen_ball.measurableSet]
  exact tendsto_integral_of_dominated_convergence
    _
    (fun n => (openBallAffineApprox a c R n).continuous.measurable.aestronglyMeasurable)
    hbound hdom hlim

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory
open scoped _root_.ENNReal

/-! The unweighted annular exponent governing the positive-moment induction. -/

/-- The exact-scale moment exponent `ξγ(p)`. -/
def gmcScaleExponent (γ p : ℝ) : ℝ :=
  γ * Q γ * p - γ ^ 2 * p ^ 2 / 2

/-! Fatou passage for moments of finite-cutoff test integrals. -/

/-- A uniform extended-power bound for a sequence of real random variables passes to a limit
in measure. The use of `max · 0` lets the lemma apply to test integrals whose nonnegativity is
known only almost everywhere. -/
theorem lintegral_ennreal_rpow_le_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (p : ℝ) (C : ℝ≥0∞)
    (hfg : TendstoInMeasure P f atTop g)
    (hfmeas : ∀ n, AEMeasurable
      (fun ω => ENNReal.rpow (ENNReal.ofReal (max (f n ω) 0)) p) P)
    (hgbound : ∀ᵐ ω ∂P, 0 ≤ g ω)
    (hbound : ∀ n, ∫⁻ ω,
      ENNReal.rpow (ENNReal.ofReal (max (f n ω) 0)) p ∂P ≤ C) :
    ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (g ω)) p ∂P ≤ C := by
  obtain ⟨ns, hns, hsub⟩ := hfg.exists_seq_tendsto_ae
  let ψ : ℝ → ℝ≥0∞ := fun x => ENNReal.rpow (ENNReal.ofReal (max x 0)) p
  have hlim : ∀ᵐ ω ∂P,
      Filter.liminf (fun i => ψ (f (ns i) ω)) atTop = ψ (g ω) := by
    filter_upwards [hsub] with ω hω
    exact Filter.Tendsto.liminf_eq ((ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp
        (continuous_max.comp (continuous_id.prodMk continuous_const)))).continuousAt.tendsto.comp hω)
  have htarget : ∀ᵐ ω ∂P, ψ (g ω) = ENNReal.rpow (ENNReal.ofReal (g ω)) p := by
    filter_upwards [hgbound] with ω hω
    simp [ψ]
  rw [lintegral_congr_ae (by
    filter_upwards [hlim, htarget] with ω hlimω htargetω
    exact (hlimω.trans htargetω).symm)]
  refine le_trans (lintegral_liminf_le' (fun i => hfmeas _)) ?_
  exact le_trans Filter.liminf_le_limsup (Filter.limsup_le_of_le (by isBoundedDefault)
    (Filter.Eventually.of_forall fun i => hbound _))

/-! Strict power superadditivity used to rule out a finite critical GMC moment. -/

/-- For `p > 1`, the `p`th power is strictly superadditive on two positive masses. -/
theorem rpow_add_gt_add_rpow_of_pos {x y p : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hp : 1 < p) :
    x ^ p + y ^ p < (x + y) ^ p := by
  let s := x + y
  let u := x / s
  let v := y / s
  have hs : 0 < s := by positivity
  have hu : 0 < u ∧ u < 1 := by
    constructor
    · positivity
    · exact (div_lt_one hs).2 (by linarith)
  have hv : 0 < v ∧ v < 1 := by
    constructor
    · positivity
    · dsimp [v, s]
      grind
  have hsPow := Real.rpow_pos_of_pos hs p
  refine lt_of_lt_of_eq (add_lt_add (by
    rw [show x = u * s by
      dsimp [u]
      field_simp [ne_of_gt hs], Real.mul_rpow hu.1.le hs.le]
    exact mul_lt_mul_of_pos_right (Real.rpow_lt_self_of_lt_one hu.1 hu.2 hp) hsPow) (by
    rw [show y = v * s by
      dsimp [v]
      field_simp [ne_of_gt hs], Real.mul_rpow hv.1.le hs.le]
    exact mul_lt_mul_of_pos_right (Real.rpow_lt_self_of_lt_one hv.1 hv.2 hp) hsPow)) ?_
  grind

/-- A four-tile version of strict power superadditivity, for the critical square partition. -/
theorem rpow_four_sum_gt_sum_of_pos {a b c d p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hp : 1 < p) :
    a ^ p + b ^ p + c ^ p + d ^ p < (a + b + c + d) ^ p := by
  have hab :=
    rpow_add_gt_add_rpow_of_pos ha hb hp
  have hcd :=
    rpow_add_gt_add_rpow_of_pos hc hd hp
  have hsum : 0 < a + b ∧ 0 < c + d := by constructor <;> positivity
  have hpair :=
    rpow_add_gt_add_rpow_of_pos hsum.1 hsum.2 hp
  grind

/-! Deterministic inversion identities used by the infinity chart. -/

/-- `normPlus` has the expected inversion factor. -/
theorem normPlus_inv_identity {u : ℂ} (hu : u ≠ 0) :
    normPlus u⁻¹ = normPlus u / ‖u‖ := by
  have hρ := norm_pos_iff.mpr hu
  have hnorm := norm_inv u
  unfold normPlus
  by_cases h : ‖u‖ ≤ 1
  · simp [hnorm, max_eq_right ((one_le_inv₀ hρ).2 h), max_eq_left h]
  · have h' := le_of_not_ge h
    simp [hnorm, max_eq_left ((inv_le_one₀ hρ).2 h'), max_eq_right h', hρ.ne']

/-- The compactifying reference density transforms with the planar inversion Jacobian. -/
theorem normPlus_inv_mul_jacobian {u : ℂ} (hu : u ≠ 0) :
    normPlus u⁻¹ ^ (-4 : ℝ) * ‖u‖ ^ (-4 : ℝ) = normPlus u ^ (-4 : ℝ) := by
  have hρ := norm_pos_iff.mpr hu
  have hnpu : 0 < normPlus u := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  rw [normPlus_inv_identity hu, Real.div_rpow hnpu.le hρ.le (-4)]
  exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hρ _))

/-- A finite root distance in the original chart becomes the corresponding linear factor after
inversion. -/
theorem inversion_distance {u z : ℂ} (hu : u ≠ 0) :
    ‖u⁻¹ - z‖ = ‖1 - z * u‖ / ‖u‖ := by
  conv_lhs => rhs; equals (1 - z * u) / u => field_simp
  rw [norm_div]

/-- The logarithmic equator covariance kernel is invariant under inversion away from its poles. -/
theorem gffKernel_inv {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    gffKernel u⁻¹ v⁻¹ = gffKernel u v := by
  have hρu := norm_pos_iff.mpr hu
  have hρv := norm_pos_iff.mpr hv
  have hdiff : u⁻¹ - v⁻¹ = (v - u) / (u * v) := by
    field_simp
  rw [gffKernel, gffKernel, hdiff, norm_div, norm_mul, norm_sub_rev,
    normPlus_inv_identity hu, normPlus_inv_identity hv]
  conv_lhs => lhs; lhs; rhs; rw [Real.log_div (ne_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr huv))) (ne_of_gt (mul_pos hρu hρv)), Real.log_mul
    (ne_of_gt hρu) (ne_of_gt hρv)]; ring
  rw [Real.log_div (ne_of_gt (by unfold normPlus; positivity)) (ne_of_gt hρu),
    Real.log_div (ne_of_gt (by unfold normPlus; positivity)) (ne_of_gt hρv)]
  ring

end DOZZ.Proofs

namespace DOZZ.Proofs

open DOZZ DOZZ.Proofs EuclideanGeometry MeasureTheory
open scoped _root_.ENNReal RealInnerProductSpace Topology

/-! The compactifying reference measure is invariant under planar inversion. -/

def euclideanInv : ℂ → ℂ := EuclideanGeometry.inversion 0 1

theorem euclideanInv_eq_star_inv (z : ℂ) : euclideanInv z = star (z⁻¹) := by
  by_cases hz : z = 0
  · simp [euclideanInv, hz, EuclideanGeometry.inversion]
  simp only [euclideanInv, EuclideanGeometry.inversion, dist_eq_norm, sub_zero, vadd_eq_add,
    add_zero]
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq]
  simp
  ring

theorem euclideanInv_measurable : Measurable euclideanInv := by
  rw [show euclideanInv = fun z => star (z⁻¹) by
    funext z
    exact euclideanInv_eq_star_inv z]
  fun_prop

theorem euclideanInv_involutive : Function.Involutive euclideanInv := by
  intro z
  exact EuclideanGeometry.inversion_involutive 0 (by norm_num) z

theorem euclideanInv_abs_det (x : ℂ) (hx : x ≠ 0) :
    |(fderiv ℝ euclideanInv x).det| = ‖x‖ ^ (-4 : ℝ) := by
  let K := ℝ ∙ x
  let R : ℂ →L[ℝ] ℂ := Kᗮ.reflection
  have hsum := Submodule.finrank_add_finrank_orthogonal (K := Kᗮ)
  conv at hsum => lhs; lhs; equals 1 =>
    dsimp [K]
    let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by
      simp⟩
    exact Submodule.finrank_orthogonal_span_singleton hx
  rw [Complex.finrank_real_complex] at hsum
  have hdetR : R.det = -1 := by
    unfold ContinuousLinearMap.det
    rw [show R.toLinearMap = Kᗮ.reflection.toLinearEquiv.toLinearMap by rfl]
    rw [Submodule.det_reflection]
    conv_lhs => rhs; equals 1 => omega
    norm_num
  have hfd : fderiv ℝ euclideanInv x = (‖x‖⁻¹) ^ 2 • R := by
    erw [(EuclideanGeometry.hasFDerivAt_inversion (c := (0 : ℂ)) (R := (1 : ℝ))
      (x := x) hx).fderiv]
    simp [R, K, dist_eq_norm]
  rw [hfd]
  change |LinearMap.det ((‖x‖⁻¹) ^ 2 • R.toLinearMap)| = _
  rw [LinearMap.det_smul]
  have hdetR' : LinearMap.det R.toLinearMap = -1 := hdetR
  rw [hdetR', Complex.finrank_real_complex, abs_mul, abs_neg, abs_one, mul_one,
    abs_of_nonneg (by positivity)]
  trans (‖x‖ ^ 4)⁻¹
  · ring
  simp

def refWeight (x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (normPlus x ^ (-4 : ℝ))

theorem normPlus_euclideanInv (x : ℂ) : normPlus (euclideanInv x) = normPlus x⁻¹ := by
  have hnorm : ‖euclideanInv x‖ = ‖x‖⁻¹ := by
    simpa [euclideanInv, dist_eq_norm, norm_inv] using EuclideanGeometry.dist_inversion_center 0 x 1
  unfold normPlus
  congr 1
  simpa using hnorm

theorem refWeight_measurable : Measurable refWeight := by
  unfold refWeight
  fun_prop [normPlus]

theorem euclideanInv_preimage_image_away (A : Set ℂ) :
    euclideanInv '' (A ∩ {x | x ≠ 0}) =
      euclideanInv ⁻¹' A ∩ {x | x ≠ 0} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    constructor
    · simpa [euclideanInv_involutive x] using hx.1
    · intro hy0
      have hx0 : x = 0 := by
        have h := congrArg euclideanInv hy0
        rw [euclideanInv_involutive] at h
        simp [euclideanInv] at h
        exact h
      exact hx.2 hx0
  · intro hy
    refine ⟨euclideanInv y, ?_, euclideanInv_involutive y⟩
    constructor
    · exact hy.1
    · intro hx0
      have h := congrArg euclideanInv hx0
      exact hy.2 (by
        rw [euclideanInv_involutive] at h
        convert h using 1
        symm
        simp [euclideanInv])

theorem refWeight_integral_euclideanInv_preimage_punctured (A : Set ℂ)
    (hA : MeasurableSet A) :
    (∫⁻ x in euclideanInv ⁻¹' A ∩ {x | x ≠ 0}, refWeight x ∂volume) =
      (∫⁻ x in A ∩ {x | x ≠ 0}, refWeight x ∂volume) := by
  let S : Set ℂ := A ∩ {x | x ≠ 0}
  have hS : MeasurableSet S := hA.inter (measurableSet_singleton 0).compl
  have hInj : Set.InjOn euclideanInv S := euclideanInv_involutive.injective.injOn
  have hImage := euclideanInv_preimage_image_away A
  have hchange := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) hS (by
      intro x hx
      change HasFDerivWithinAt (EuclideanGeometry.inversion (0 : ℂ) 1)
        (fderiv ℝ (EuclideanGeometry.inversion 0 1) x) S x
      rw [(EuclideanGeometry.hasFDerivAt_inversion (c := (0 : ℂ)) (R := (1 : ℝ))
        (x := x) hx.2).fderiv]
      exact (EuclideanGeometry.hasFDerivAt_inversion
        hx.2).hasFDerivWithinAt) hInj refWeight
  rw [hImage] at hchange
  have hchange' :
      (∫⁻ x in euclideanInv ⁻¹' A ∩ {x | x ≠ 0}, refWeight x ∂volume) =
        ∫⁻ x in S, refWeight x ∂volume := by
    refine Eq.trans hchange ?_
    apply MeasureTheory.setLIntegral_congr_fun hS
    intro x hx
    change ENNReal.ofReal |(fderiv ℝ euclideanInv x).det| * _ =
      _
    rw [euclideanInv_abs_det x hx.2, refWeight, refWeight, normPlus_euclideanInv x,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖x‖ ^ (-4 : ℝ)), mul_comm,
      normPlus_inv_mul_jacobian hx.2]
  assumption

theorem gmcReferenceMeasure_euclideanInv_preimage (A : Set ℂ)
    (hA : MeasurableSet A) :
    gmcReferenceMeasure (euclideanInv ⁻¹' A) = gmcReferenceMeasure A := by
  have hzero : ∀ᵐ x ∂volume, x ≠ (0 : ℂ) := by
    simp [ae_iff]
  have hAae : A =ᵐ[volume] A ∩ {x | x ≠ 0} := by
    filter_upwards [hzero] with x hx
    simp [hx]
  have hpreae : euclideanInv ⁻¹' A =ᵐ[volume]
      euclideanInv ⁻¹' A ∩ {x | x ≠ 0} := by
    filter_upwards [hzero] with x hx
    simp [hx]
  calc
    gmcReferenceMeasure (euclideanInv ⁻¹' A) =
        ∫⁻ x in euclideanInv ⁻¹' A, refWeight x ∂volume := by
          rw [gmcReferenceMeasure, withDensity_apply _
            (hA.preimage euclideanInv_measurable)]
          rfl
    _ = ∫⁻ x in euclideanInv ⁻¹' A ∩ {x | x ≠ 0}, refWeight x ∂volume := by
          rw [Measure.restrict_congr_set hpreae]
    _ = ∫⁻ x in A ∩ {x | x ≠ 0}, refWeight x ∂volume := refWeight_integral_euclideanInv_preimage_punctured A hA
    _ = ∫⁻ x in A, refWeight x ∂volume := by
          rw [Measure.restrict_congr_set hAae]
    _ = gmcReferenceMeasure A := by
          rw [gmcReferenceMeasure, withDensity_apply _ hA]
          rfl

theorem gmcReferenceMeasure_map_euclideanInv :
    gmcReferenceMeasure.map euclideanInv = gmcReferenceMeasure := by
  apply Measure.ext
  intro A hA
  exact Measure.map_apply euclideanInv_measurable hA ▸ gmcReferenceMeasure_euclideanInv_preimage A hA

theorem gmcReferenceMeasure_map_conj :
    gmcReferenceMeasure.map star = gmcReferenceMeasure := by
  let hstar : MeasurePreserving star (volume : Measure ℂ) volume :=
    Complex.conjLIE.measurePreserving
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hstar.measurable hA]
  change (volume.withDensity refWeight) _ =
    (volume.withDensity refWeight) A
  rw [withDensity_apply _ (hA.preimage hstar.measurable), withDensity_apply _ hA]
  refine Eq.trans ?_ ((hstar.restrict_preimage hA).lintegral_comp refWeight_measurable)
  apply setLIntegral_congr_fun (hA.preimage hstar.measurable)
  intro x hx
  simp [refWeight, normPlus]

theorem gmcReferenceMeasure_map_complexInv :
    gmcReferenceMeasure.map (fun x => x⁻¹) = gmcReferenceMeasure := by
  have hcomp : star ∘ euclideanInv =
      (⇑Complex.conjLIE) ∘ euclideanInv := by
    funext x
    rfl
  conv_lhs => lhs; equals star ∘ euclideanInv =>
    funext x
    simp [Function.comp_apply, euclideanInv_eq_star_inv]
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
    (Complex.conjLIE.measurePreserving.measurable.aemeasurable)
    (euclideanInv_measurable.aemeasurable),
    gmcReferenceMeasure_map_euclideanInv]
  conv_lhs => lhs; equals star =>
    funext z
    rfl
  rw [gmcReferenceMeasure_map_conj]

end DOZZ.Proofs
