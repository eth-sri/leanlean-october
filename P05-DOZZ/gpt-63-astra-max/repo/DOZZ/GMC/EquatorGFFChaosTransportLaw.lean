/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.AdmissibleCircleFiniteMass
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.FieldChaosConvexPower
public import DOZZ.GMC.Moments.InversionReference
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Probability.Distributions.Gaussian.CharFun

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! The common Gaussian scalar constant trick for convex continuum moments. -/

/-- Continuum constant trick for convex powers, including negative powers. -/
theorem kahane_field_constant_trick
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [MeasurableSpace S]
    (PX : Measure ΩX) (PY : Measure ΩY) (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : IsCenteredGaussianField PX Φ) (hΨ : IsCenteredGaussianField PY Ψ)
    (ν : Measure S) [IsFiniteMeasure ν] (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ C p : ℝ) (hC : 0 ≤ C)
    (hp : p ≤ 0 ∨ 1 ≤ p)
    (hcov : ∀ᵐ q ∂ν.prod ν,
      |(∫ ω, Φ ω q.1 * Φ ω q.2 ∂PX) -
        (∫ ω, Ψ ω q.1 * Ψ ω q.2 ∂PY)| ≤ C)
    (hdiag : ∀ᵐ x ∂ν,
      |(∫ ω, Φ ω x ^ 2 ∂PX) - (∫ ω, Ψ ω x ^ 2 ∂PY)| ≤ C) :
    ENNReal.ofReal (Real.exp (-(γ ^ 2 * C / 2 * (p ^ 2 - p)))) *
        (∫⁻ ω, fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY) ≤
          ∫⁻ ω, fieldChaosMass PX Φ ν h γ ω ^ p ∂PX ∧
      (∫⁻ ω, fieldChaosMass PX Φ ν h γ ω ^ p ∂PX) ≤
        ENNReal.ofReal (Real.exp (γ ^ 2 * C / 2 * (p ^ 2 - p))) *
          (∫⁻ ω, fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY) := by
  classical
  let c := Real.sqrt C
  let A := γ ^ 2 * C / 2 * (p ^ 2 - p)
  let K := ENNReal.ofReal (Real.exp A)
  let L := ENNReal.ofReal (Real.exp (-A))
  let Φc : ΩX × ℝ → S → ℝ := fun ω x => Φ ω.1 x + c * ω.2
  let Ψc : ΩY × ℝ → S → ℝ := fun ω x => Ψ ω.1 x + c * ω.2
  have hc : c ^ 2 = C := Real.sq_sqrt hC
  have hΦc := independent_common_scalar_add_isCenteredGaussianField PX Φ hΦ c
  have hΨc := independent_common_scalar_add_isCenteredGaussianField PY Ψ hΨ c
  have hcovΦc (x y : S) :
      (∫ ω : ΩX × ℝ, Φc ω x * Φc ω y ∂PX.prod (gaussianReal 0 1)) =
        (∫ ω, Φ ω x * Φ ω y ∂PX) + C := by
    simpa [DOZZ.gaussianCovariance, Φc, hc] using
      gaussianCovariance_field_independent_common_scalar_add PX Φ hΦ c x y
  have hcovΨc (x y : S) :
      (∫ ω : ΩY × ℝ, Ψc ω x * Ψc ω y ∂PY.prod (gaussianReal 0 1)) =
        (∫ ω, Ψ ω x * Ψ ω y ∂PY) + C := by
    simpa [DOZZ.gaussianCovariance, Ψc, hc] using
      gaussianCovariance_field_independent_common_scalar_add PY Ψ hΨ c x y
  have hcovXYc : ∀ᵐ xy ∂ν.prod ν,
      (∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂PX) ≤
        ∫ ω, Ψc ω xy.1 * Ψc ω xy.2 ∂PY.prod (gaussianReal 0 1) := by
    filter_upwards [hcov] with xy hxy
    rw [hcovΨc]
    linarith [(abs_le.mp hxy).2]
  have hXY := kahane_field_power_convex PX (PY.prod (gaussianReal 0 1)) Φ Ψc hΦ hΨc
    ν h hh hhb γ p hp hcovXYc (by
      filter_upwards [hdiag] with x hx
      simp only [pow_two] at hx ⊢
      rw [hcovΨc]
      linarith [(abs_le.mp hx).2])
  have hYX := kahane_field_power_convex PY (PX.prod (gaussianReal 0 1)) Ψ Φc hΨ hΦc
    ν h hh hhb γ p hp (by
      filter_upwards [hcov] with xy hxy
      rw [hcovΦc]
      linarith [(abs_le.mp hxy).1]) (by
      filter_upwards [hdiag] with x hx
      simp only [pow_two] at hx ⊢
      rw [hcovΦc]
      linarith [(abs_le.mp hx).1])
  conv at hXY => rhs; equals K * ∫⁻ ω, fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY =>
    have h := fieldChaosMoment_independent_common_scalar_factor PY Ψ hΨ ν h hh hhb γ c p
    have hA : γ ^ 2 * c ^ 2 / 2 * (p ^ 2 - p) = A := by rw [hc]
    simpa only [hA] using h
  conv at hYX => rhs; equals K * ∫⁻ ω, fieldChaosMass PX Φ ν h γ ω ^ p ∂PX =>
    have h := fieldChaosMoment_independent_common_scalar_factor PX Φ hΦ ν h hh hhb γ c p
    have hA : γ ^ 2 * c ^ 2 / 2 * (p ^ 2 - p) = A := by rw [hc]
    simpa only [hA] using h
  have hKL : K * L = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    simp
  constructor
  · refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hYX (by positivity)) ?_
    trans (K * L) * ∫⁻ ω, fieldChaosMass PX Φ ν h γ ω ^ p ∂PX
    · ring
    simp [hKL]
  · exact hXY

/-! Finite joint laws of the field and arbitrary circle-average regularizations. -/

/-- Finite families of test evaluations and circle averages have the same joint law for any two
equator GFF models. The mixed covariances are fixed by the test and circle kernel identities. -/
theorem equatorGFF_test_circle_fdd_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (P' : Measure Ω') (X' : Ω' → Distr) (hX' : IsEquatorGFF P' X')
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Xc' : Ω' → ℂ → ℝ → ℝ) (hXc' : IsCircleAverage P' X' Xc')
    {k m : ℕ} (f : Fin k → TestFn) (z : Fin m → ℂ) (r : Fin m → ℝ) :
    Measure.map (fun ω => (fun i => X ω (f i), fun j => Xc ω (z j) (r j))) P =
      Measure.map (fun ω => (fun i => X' ω (f i), fun j => Xc' ω (z j) (r j))) P' := by
  classical
  let T := Fin k ⊕ Fin m
  let q : T → (ℂ × ℝ) ⊕ TestFn := fun i =>
    match i with
    | Sum.inl i => Sum.inr (f i)
    | Sum.inr j => Sum.inl (z j, r j)
  let U : Ω → T → ℝ := fun ω i =>
    match i with
    | Sum.inl i => X ω (f i)
    | Sum.inr j => Xc ω (z j) (r j)
  let U' : Ω' → T → ℝ := fun ω i =>
    match i with
    | Sum.inl i => X' ω (f i)
    | Sum.inr j => Xc' ω (z j) (r j)
  have hUXproc : IsGaussianProcess (fun i => (U · i)) P := by
    have hfun : (fun i => (U · i)) =
        (Sum.elim (fun p => fun ω => Xc ω p.1 p.2) (fun g => fun ω => X ω g)) ∘ q := by
      funext i ω
      cases i <;> rfl
    exact hfun ▸ (circleAverage_tests_isGaussianProcess X Xc hX hXc).comp_right q
  have hUYproc : IsGaussianProcess (fun i => (U' · i)) P' := by
    have hfun : (fun i => (U' · i)) =
        (Sum.elim (fun p => fun ω => Xc' ω p.1 p.2) (fun g => fun ω => X' ω g)) ∘ q := by
      funext i ω
      cases i <;> rfl
    exact hfun ▸ (circleAverage_tests_isGaussianProcess X' Xc' hX' hXc').comp_right q
  have hmeanX : ∀ i : T, (∫ ω, U ω i ∂P) = 0 := by
    intro i
    cases i with
    | inl i => exact equatorGFF_test_integral X hX _
    | inr j => exact (circleAverage_isGaussianProcess P X Xc hX hXc).2 (z j) (r j)
  have hmeanY : ∀ i : T, (∫ ω, U' ω i ∂P') = 0 := by
    intro i
    cases i with
    | inl i => exact equatorGFF_test_integral X' hX' _
    | inr j => exact (circleAverage_isGaussianProcess P' X' Xc' hX' hXc').2 (z j) (r j)
  have hUX : IsCenteredJointlyGaussian P U :=
    centeredJointlyGaussian_of_isGaussianProcess P (fun i ω => U ω i) hUXproc hmeanX
  have hUY : IsCenteredJointlyGaussian P' U' :=
    centeredJointlyGaussian_of_isGaussianProcess P' (fun i ω => U' ω i) hUYproc hmeanY
  have hUlaw : Measure.map U P = Measure.map U' P' := by
    apply map_eq_of_centeredJointlyGaussian_of_covariance_eq P P' U U' hUX hUY
    have hsymX (A B : Ω → ℝ) : gaussianCovariance P A B = gaussianCovariance P B A := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
    have hsymY (A B : Ω' → ℝ) : gaussianCovariance P' A B = gaussianCovariance P' B A := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [U, U']
        have hXcov (g h : TestFn) :
            gaussianCovariance P (fun ω => X ω g) (fun ω => X ω h) = gffCov g h := by
          unfold gaussianCovariance
          refine Eq.trans ?_ (equatorGFF_test_covariance X hX g h)
          simp [ProbabilityTheory.covariance, equatorGFF_test_integral X hX g,
            equatorGFF_test_integral X hX h]
        have hYcov (g h : TestFn) :
            gaussianCovariance P' (fun ω => X' ω g) (fun ω => X' ω h) = gffCov g h := by
          unfold gaussianCovariance
          refine Eq.trans ?_ (equatorGFF_test_covariance X' hX' g h)
          simp [ProbabilityTheory.covariance, equatorGFF_test_integral X' hX' g,
            equatorGFF_test_integral X' hX' h]
        rw [hXcov, hYcov]
      | inr j =>
        have hx := isCircleAverage_cross_covariance P X hX Xc hXc (z j) (r j) (f i)
        have hy := isCircleAverage_cross_covariance P' X' hX' Xc' hXc' (z j) (r j) (f i)
        grind
    | inr i =>
      cases j with
      | inl j =>
        have hx := isCircleAverage_cross_covariance P X hX Xc hXc (z i) (r i) (f j)
        have hy := isCircleAverage_cross_covariance P' X' hX' Xc' hXc' (z i) (r i) (f j)
        grind
      | inr j =>
        rw [isCircleAverage_covariance P X hX Xc hXc,
          isCircleAverage_covariance P' X' hX' Xc' hXc']
  let π : (T → ℝ) → (Fin k → ℝ) × (Fin m → ℝ) := fun w =>
    (fun i => w (Sum.inl i), fun j => w (Sum.inr j))
  have hπ : Measurable π := by
    apply Measurable.prodMk
    · fun_prop
    · fun_prop
  have hUmeas : AEMeasurable U P := by
    apply AEMeasurable.of_eval
    intro i
    exact hUX.2.1 i
  have hUYmeas : AEMeasurable U' P' := by
    apply AEMeasurable.of_eval
    intro i
    exact hUY.2.1 i
  trans (Measure.map U P).map π
  · exact (AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable hUmeas).symm
  conv_rhs => equals (Measure.map U' P').map π =>
    exact (AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable hUYmeas).symm
  rw [hUlaw]

/-- Cutoff test integrals are the Wick integrals against the finite GMC reference measure. -/
theorem regularizedGMC_test_integral_eq_reference_wick
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (f : BoundedContinuousFunction ℂ ℝ) (ω : Ω) :
    (∫ x, f x ∂regularizedGMC P Xc γ r ω) =
      ∫ x, f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 *
        gaussianVariance P (fun ω' => Xc ω' x r)) ∂gmcReferenceMeasure := by
  let V : ℂ → ℝ := fun x => ∫ ω', Xc ω' x r ^ 2 ∂P
  let D : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal
    (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) * normPlus x ^ (-4 : ℝ))
  let G : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ))
  have hVmeas : Measurable V := by
    have h := @circleAverage_variance_measurable Ω _ P hX.1 Xc hXc.1 r
    convert h using 1
    funext x
    simp [V, gaussianVariance, gaussianCovariance, pow_two]
  have hfield : Measurable (Xc ω · r) :=
    (hXc.1 r).comp (measurable_const.prodMk measurable_id)
  have hnorm : Measurable normPlus := by
    exact measurable_const.max measurable_norm
  have hD : Measurable D := by
    fun_prop
  have hG : Measurable G := by
    fun_prop
  have hDtop : ∀ᵐ x ∂volume, D x < ∞ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hGtop : ∀ᵐ x ∂volume, G x < ∞ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hnormpos (x : ℂ) : 0 < normPlus x :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hfactor (x : ℂ) :
      (D x).toReal * f x = (G x).toReal * (f x *
        Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * gaussianVariance P
          (fun ω' => Xc ω' x r))) := by
    simp only [D, G]
    rw [show V x = gaussianVariance P (fun ω' => Xc ω' x r) by
      simp [V, gaussianVariance, gaussianCovariance, pow_two]]
    have hnormpow : 0 ≤ normPlus x ^ (-4 : ℝ) :=
      le_of_lt (Real.rpow_pos_of_pos (hnormpos x) _)
    rw [ENNReal.toReal_ofReal (mul_nonneg (le_of_lt (Real.exp_pos _)) hnormpow), ENNReal.toReal_ofReal hnormpow]
    ring
  trans ∫ x, (D x).toReal * f x ∂volume
  · rw [regularizedGMC]
    conv_lhs => lhs; rhs; equals D => rfl
    rw [integral_withDensity_eq_integral_toReal_smul hD hDtop]
    rfl
  trans ∫ x, (G x).toReal * (f x *
    Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * gaussianVariance P
      (fun ω' => Xc ω' x r))) ∂volume
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall hfactor
  rw [gmcReferenceMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul hG hGtop]
  rfl

/-- Any finite vector of cutoff test masses has the same law jointly with finitely many field
tests for two equator GFF models. Signed tests are split into their positive and negative parts;
the Wick laws are transferred by `ChaosLawFDD`. -/
theorem equatorGFF_regularized_test_vector_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (P' : Measure Ω') (X' : Ω' → Distr) (hX' : IsEquatorGFF P' X')
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Xc' : Ω' → ℂ → ℝ → ℝ) (hXc' : IsCircleAverage P' X' Xc')
    {k m : ℕ} (tests : Fin k → TestFn) (f : Fin m → BoundedContinuousFunction ℂ ℝ)
    (γ r : ℝ) :
    Measure.map (fun ω => (fun i => X ω (tests i), fun j =>
      ∫ x, f j x ∂regularizedGMC P Xc γ r ω)) P =
    Measure.map (fun ω => (fun i => X' ω (tests i), fun j =>
      ∫ x, f j x ∂regularizedGMC P' Xc' γ r ω)) P' := by
  classical
  let : IsProbabilityMeasure P := hX.1
  let : IsProbabilityMeasure P' := hX'.1
  let ν : FiniteMeasure ℂ := ⟨gmcReferenceMeasure,
    ⟨lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top⟩⟩
  let N := m + m
  let V : Ω → Fin k → ℝ := fun ω i => X ω (tests i)
  let V' : Ω' → Fin k → ℝ := fun ω i => X' ω (tests i)
  let FX : Ω → ℂ → ℝ := fun ω x => Xc ω x r
  let FY : Ω' → ℂ → ℝ := fun ω x => Xc' ω x r
  let variance : ℂ → ℝ≥0 := fun x =>
    (gaussianVariance P (fun ω => Xc ω x r)).toNNReal
  let wPos : Fin m → BoundedContinuousFunction ℂ ℝ := fun j => max (f j) 0
  let wNeg : Fin m → BoundedContinuousFunction ℂ ℝ := fun j => max (-f j) 0
  let weightBCF : Fin N → BoundedContinuousFunction ℂ ℝ := Fin.addCases wPos wNeg
  let weight : Fin N → ℂ → ℝ := fun i x => weightBCF i x
  let WickX : Ω → Fin N → ℝ := fun ω i =>
    ∫ x, weight i x * Real.exp (γ * FX ω x - γ ^ 2 / 2 * variance x) ∂ν
  let WickY : Ω' → Fin N → ℝ := fun ω i =>
    ∫ x, weight i x * Real.exp (γ * FY ω x - γ ^ 2 / 2 * variance x) ∂ν
  let LX : Ω → (Fin k → ℝ) × (Fin N → ℝ) := fun ω => (V ω, WickX ω)
  let LY : Ω' → (Fin k → ℝ) × (Fin N → ℝ) := fun ω => (V' ω, WickY ω)
  let A : ((Fin k → ℝ) × (Fin N → ℝ)) → (Fin k → ℝ) × (Fin m → ℝ) := fun p =>
    (p.1, fun j => p.2 (Fin.castAdd m j) - p.2 (Fin.natAdd m j))
  let TargetX : Ω → (Fin k → ℝ) × (Fin m → ℝ) := fun ω =>
    (V ω, fun j => ∫ x, f j x ∂regularizedGMC P Xc γ r ω)
  let TargetY : Ω' → (Fin k → ℝ) × (Fin m → ℝ) := fun ω =>
    (V' ω, fun j => ∫ x, f j x ∂regularizedGMC P' Xc' γ r ω)
  have hV : Measurable V := by
    apply measurable_pi_iff.2
    intro i
    exact (hX.2 (tests i)).1
  have hV' : Measurable V' := by
    apply measurable_pi_iff.2
    intro i
    exact (hX'.2 (tests i)).1
  have hFX := hXc.1 r
  have hFY := hXc'.1 r
  have hvariance := measurable_real_toNNReal.comp
      (@circleAverage_variance_measurable Ω _ P hX.1 Xc hXc.1 r)
  have hvariance_nonneg (x : ℂ) :=
    (circleAverage_gaussian_law_and_variance_nonneg P X hX Xc hXc x r).2
  have hvariance_real (x : ℂ) : (variance x : ℝ) =
      gaussianVariance P (fun ω => Xc ω x r) := by
    exact Real.coe_toNNReal _ (hvariance_nonneg x)
  have hvariance_eq (x : ℂ) :
      gaussianVariance P (fun ω => Xc ω x r) =
        gaussianVariance P' (fun ω => Xc' ω x r) := by
    simpa [gaussianVariance] using (isCircleAverage_covariance P X hX Xc hXc x x r r).trans (isCircleAverage_covariance P' X' hX' Xc' hXc' x x r r).symm
  have hvarianceY_real (x : ℂ) : (variance x : ℝ) =
      gaussianVariance P' (fun ω => Xc' ω x r) := by
    exact hvariance_real x ▸ hvariance_eq x
  have hweightCast (j : Fin m) : weight (Fin.castAdd m j) = wPos j := by
    funext x
    simp [weight, weightBCF, Fin.addCases_left]
  have hweightNat (j : Fin m) : weight (Fin.natAdd m j) = wNeg j := by
    funext x
    simpa only [weight, weightBCF] using
      congrArg (fun g : BoundedContinuousFunction ℂ ℝ => g x)
        (Fin.addCases_right (m := m) (n := m)
          (motive := fun _ => BoundedContinuousFunction ℂ ℝ)
          (left := wPos) (right := wNeg) j)
  have hweight_meas : ∀ i, Measurable (weight i) := by
    intro i
    exact (weightBCF i).continuous.measurable
  have hweight_nonneg : ∀ i x, 0 ≤ weight i x := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j x
      rw [hweightCast]
      exact le_max_right _ _
    · intro j x
      rw [hweightNat]
      exact le_max_right _ _
  have hweight_bdd : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, weight i x ≤ C := by
    have hbound (g : BoundedContinuousFunction ℂ ℝ) (hg : ∀ x, 0 ≤ g x) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x, g x ≤ C := by
      obtain ⟨C, hC⟩ := g.map_bounded'
      have hC0 : 0 ≤ C := by simpa using hC 0 0
      refine ⟨|g 0| + C, by positivity, ?_⟩
      intro x
      have hd : |g x - g 0| ≤ C := by exact hC x 0
      have h := (abs_le.mp hd).2
      have hzero : g 0 ≤ |g 0| := le_abs_self _
      linarith
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [hweightCast]
      exact hbound _ (fun x => le_max_right _ _)
    · intro j
      rw [hweightNat]
      exact hbound _ (fun x => le_max_right _ _)
  have hweight_int : ∀ i, Integrable (weight i) ν.normalize := by
    intro i
    obtain ⟨C, hC0, hC⟩ := hweight_bdd i
    refine (integrable_const C).mono' (weightBCF i).continuous.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hweight_nonneg i x)]
    exact hC x
  have hXlaw : ∀ x, HasLaw (FX · x) (gaussianReal 0 (variance x)) P := by
    intro x
    simpa [FX, variance] using
      (circleAverage_gaussian_law_and_variance_nonneg P X hX Xc hXc x r).1
  have hYlaw : ∀ x, HasLaw (FY · x) (gaussianReal 0 (variance x)) P' := by
    intro x
    have hv : (gaussianVariance P' (fun ω => Xc' ω x r)).toNNReal = variance x := by
      rw [← hvariance_eq]
    simpa [FY, hv] using (circleAverage_gaussian_law_and_variance_nonneg P' X' hX' Xc' hXc' x r).1
  have hWickXmeas (i : Fin N) : Measurable
      (fun ω => ∫ x, weight i x * Real.exp
        (γ * FX ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂ν) := by
    have hG : Measurable (fun p : Ω × ℂ => weight i p.2 * Real.exp
        (γ * FX p.1 p.2 - γ ^ 2 / 2 * (variance p.2 : ℝ))) := by
      fun_prop
    exact hG.stronglyMeasurable.integral_prod_right'.measurable
  have hWickYmeas (i : Fin N) : Measurable
      (fun ω => ∫ x, weight i x * Real.exp
        (γ * FY ω x - γ ^ 2 / 2 * variance x) ∂ν) := by
    have hG : Measurable (fun p : Ω' × ℂ => weight i p.2 * Real.exp
        (γ * FY p.1 p.2 - γ ^ 2 / 2 * (variance p.2 : ℝ))) := by
      fun_prop
    exact hG.stronglyMeasurable.integral_prod_right'.measurable
  have hLXmeas : Measurable LX := by
    apply Measurable.prodMk hV
    exact measurable_pi_iff.2 hWickXmeas
  have hLYmeas : Measurable LY := by
    apply Measurable.prodMk hV'
    exact measurable_pi_iff.2 hWickYmeas
  have htest : ∀ φ : BoundedContinuousFunction
      ((Fin k → ℝ) × (Fin N → ℝ)) ℝ,
      (∫ ω, φ (LX ω) ∂P) = ∫ ω, φ (LY ω) ∂P' := by
    /- Bounded nonnegative weights on a finite reference space satisfy the integrability hypotheses
of `chaosLawFDD_finiteReference` automatically. -/
    have chaosLawFDD_boundedWeights
        (hFDD : ∀ (r : ℕ) (xs : Fin r → ℂ),
          Measure.map (fun ω => (V ω, fun i => FX ω (xs i))) P =
            Measure.map (fun ω => (V' ω, fun i => FY ω (xs i))) P')
        (φ : BoundedContinuousFunction ((Fin k → ℝ) × (Fin N → ℝ)) ℝ) :
        (∫ ω, φ (V ω, fun j => ∫ x, weight j x *
          Real.exp (γ * FX ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν : Measure ℂ)) ∂P) =
          ∫ ω, φ (V' ω, fun j => ∫ x, weight j x *
          Real.exp (γ * FY ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν : Measure ℂ)) ∂P' := by
      have hweight_int : ∀ j, Integrable (weight j) (ν.normalize : Measure ℂ) := by
        intro j
        obtain ⟨C, hC0, hC⟩ := hweight_bdd j
        refine (integrable_const C).mono' (hweight_meas j).aestronglyMeasurable ?_
        exact Filter.Eventually.of_forall fun x => by
          simpa [Real.norm_eq_abs, abs_of_nonneg (hweight_nonneg j x)] using hC x
      exact chaosLawFDD_finiteReference ν FX FY V V' variance weight γ hV hV' hFX hFY
        hvariance hweight_meas hweight_nonneg hXlaw hYlaw hweight_int hweight_int hFDD φ
    intro φ
    exact chaosLawFDD_boundedWeights (by
        intro s xs
        simpa [V, V', FX, FY] using
          (equatorGFF_test_circle_fdd_law P X hX P' X' hX' Xc hXc Xc' hXc'
            tests xs _)) φ
  have hLaw : Measure.map LX P = Measure.map LY P' := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    exact integral_map hLXmeas.aemeasurable φ.continuous.measurable.aestronglyMeasurable ▸ Eq.trans (htest φ) (integral_map hLYmeas.aemeasurable φ.continuous.measurable.aestronglyMeasurable).symm
  have hA : Measurable A := by
    apply Measurable.prodMk measurable_fst
    apply measurable_pi_iff.2
    intro j
    exact ((measurable_pi_apply (Fin.castAdd m j)).comp measurable_snd).sub
      ((measurable_pi_apply (Fin.natAdd m j)).comp measurable_snd)
  have hνeq := congrArg (fun μ : FiniteMeasure ℂ => (μ : Measure ℂ)) ν.self_eq_mass_smul_normalize
  have hWickIntXNorm : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x => weight i x *
      Real.exp (γ * FX ω x - γ ^ 2 / 2 * variance x)) ν.normalize := by
    intro i
    exact ae_integrable_weighted_wick_sections _ FX variance
      _ γ hFX hvariance (hweight_meas i) hXlaw (hweight_nonneg i) (hweight_int i)
  have hWickIntYNorm : ∀ i, ∀ᵐ ω ∂P', Integrable (fun x => weight i x *
      Real.exp (γ * FY ω x - γ ^ 2 / 2 * variance x)) ν.normalize := by
    intro i
    exact ae_integrable_weighted_wick_sections _ FY variance
      _ γ hFY hvariance (hweight_meas i) hYlaw (hweight_nonneg i) (hweight_int i)
  have hWickIntX : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x => weight i x *
      Real.exp (γ * FX ω x - γ ^ 2 / 2 * variance x)) ν := by
    intro i
    filter_upwards [hWickIntXNorm i] with ω hω
    exact hνeq ▸ hω.smul_measure_nnreal
  have hWickIntY : ∀ i, ∀ᵐ ω ∂P', Integrable (fun x => weight i x *
      Real.exp (γ * FY ω x - γ ^ 2 / 2 * variance x)) ν := by
    intro i
    filter_upwards [hWickIntYNorm i] with ω hω
    exact hνeq ▸ hω.smul_measure_nnreal
  have hsplit (j : Fin m) (x : ℂ) : f j x =
      weight (Fin.castAdd m j) x - weight (Fin.natAdd m j) x := by
    rw [hweightCast, hweightNat]
    change f j x = max (f j x) 0 - max (-f j x) 0
    by_cases hx : 0 ≤ f j x
    · simp
    · simp
  have hmassX (ω : Ω) (j : Fin m)
      (hω : ∀ i, Integrable (fun x => weight i x *
        Real.exp (γ * FX ω x - γ ^ 2 / 2 * variance x)) ν) :
      (∫ x, f j x ∂regularizedGMC P Xc γ r ω) =
        WickX ω (Fin.castAdd m j) - WickX ω (Fin.natAdd m j) := by
    have hpoint (x : ℂ) : f j x * Real.exp
        (γ * FX ω x - γ ^ 2 / 2 * gaussianVariance P (fun ω' => Xc ω' x r)) =
        (weight (Fin.castAdd m j) x * Real.exp
            (γ * FX ω x - γ ^ 2 / 2 * variance x)) -
          (weight (Fin.natAdd m j) x * Real.exp
            (γ * FX ω x - γ ^ 2 / 2 * variance x)) := by
      rw [← hvariance_real, hsplit, sub_mul]
    trans ∫ x, (weight (Fin.castAdd m j) x * Real.exp
      (γ * FX ω x - γ ^ 2 / 2 * variance x)) -
      (weight (Fin.natAdd m j) x * Real.exp
      (γ * FX ω x - γ ^ 2 / 2 * variance x)) ∂ν
    · refine Eq.trans (regularizedGMC_test_integral_eq_reference_wick P X hX Xc hXc γ r _ ω) ?_
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    rw [integral_sub (hω _) (hω _)]
  have hmassY (ω : Ω') (j : Fin m)
      (hω : ∀ i, Integrable (fun x => weight i x *
        Real.exp (γ * FY ω x - γ ^ 2 / 2 * variance x)) ν) :
      (∫ x, f j x ∂regularizedGMC P' Xc' γ r ω) =
        WickY ω (Fin.castAdd m j) - WickY ω (Fin.natAdd m j) := by
    have hpoint (x : ℂ) : f j x * Real.exp
        (γ * FY ω x - γ ^ 2 / 2 * gaussianVariance P' (fun ω' => Xc' ω' x r)) =
        (weight (Fin.castAdd m j) x * Real.exp
            (γ * FY ω x - γ ^ 2 / 2 * variance x)) -
          (weight (Fin.natAdd m j) x * Real.exp
            (γ * FY ω x - γ ^ 2 / 2 * variance x)) := by
      rw [← hvarianceY_real, hsplit, sub_mul]
    trans ∫ x, (weight (Fin.castAdd m j) x * Real.exp
      (γ * FY ω x - γ ^ 2 / 2 * variance x)) -
      (weight (Fin.natAdd m j) x * Real.exp
      (γ * FY ω x - γ ^ 2 / 2 * variance x)) ∂ν
    · refine Eq.trans (regularizedGMC_test_integral_eq_reference_wick P' X' hX' Xc' hXc' γ r _ ω) ?_
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    rw [integral_sub (hω _) (hω _)]
  calc
    Measure.map TargetX P = Measure.map (A ∘ LX) P := Measure.map_congr (by
      filter_upwards [ae_all_iff.2 hWickIntX] with ω hω
      dsimp [TargetX, A, LX]
      congr 1
      funext j
      exact hmassX ω j hω)
    _ = Measure.map (A ∘ LY) P' := by
      refine Eq.trans (Measure.map_map hA hLXmeas).symm ?_
      exact Eq.trans (congrArg _ hLaw) (Measure.map_map hA hLYmeas)
    _ = Measure.map TargetY P' := (Measure.map_congr (by
      filter_upwards [ae_all_iff.2 hWickIntY] with ω hω
      dsimp [TargetY, A, LY]
      congr 1
      funext j
      exact hmassY ω j hω)).symm

/-- Test integrals against a GMC version are almost surely measurable, by the cutoff
approximations in its definition. -/
theorem regularizedGMC_test_integral_aemeasurable_EquatorGFFChaosTransport
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (f : BoundedContinuousFunction ℂ ℝ) :
    AEMeasurable (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) P := by
  let μ : Ω → Measure ℂ := fun ω => regularizedGMC P Xc γ r ω
  have hμ := regularizedGMC_measurable P X hX Xc hXc γ r
  let pos : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, f.nnrealPart x ∂μ ω
  let neg : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, (-f).nnrealPart x ∂μ ω
  have hproxy : Measurable (fun ω => (pos ω).toReal - (neg ω).toReal) := by
    fun_prop
  have heq : (fun ω => ∫ x, f x ∂μ ω) =ᵐ[P]
      fun ω => (pos ω).toReal - (neg ω).toReal := by
    filter_upwards [(regularizedGMC_finite_ae P X hX Xc hXc γ r)] with ω hω
    rw [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub (μ := μ ω) f,
      ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral f.nnrealPart (μ ω),
      ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral (-f).nnrealPart (μ ω)]
  exact hproxy.aemeasurable.congr heq.symm

theorem gmc_test_integral_aemeasurable_of_IsGMCOf
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (f : BoundedContinuousFunction ℂ ℝ) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  rcases hM.2 with ⟨Xc, hXc, hconv⟩
  apply (hconv f).aemeasurable
  intro r
  exact regularizedGMC_test_integral_aemeasurable_EquatorGFFChaosTransport P X hX Xc hXc γ r f

/-- Finite test evaluations and finite families of bounded-continuous GMC integrals have the
same joint law for any two equator-GFF GMC versions. -/
theorem equatorGFF_GMC_test_integral_vector_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (P' : Measure Ω') (X' : Ω' → Distr) (hX' : IsEquatorGFF P' X')
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (M' : Ω' → Measure ℂ) (hM' : IsGMCOf P' X' γ M')
    {k m : ℕ} (tests : Fin k → TestFn) (f : Fin m → BoundedContinuousFunction ℂ ℝ) :
    Measure.map (fun ω => (fun i => X ω (tests i), fun j => ∫ x, f j x ∂M ω)) P =
      Measure.map (fun ω => (fun i => X' ω (tests i), fun j => ∫ x, f j x ∂M' ω)) P' := by
  classical
  let : IsProbabilityMeasure P := hX.1
  let : IsProbabilityMeasure P' := hX'.1
  rcases hM.2 with ⟨Xc, hXc, hconvX⟩
  rcases hM'.2 with ⟨Xc', hXc', hconvY⟩
  let I := Fin k ⊕ Fin m
  let pairX : Ω → (Fin k → ℝ) × (Fin m → ℝ) := fun ω =>
    (fun i => X ω (tests i), fun j => ∫ x, f j x ∂M ω)
  let pairY : Ω' → (Fin k → ℝ) × (Fin m → ℝ) := fun ω =>
    (fun i => X' ω (tests i), fun j => ∫ x, f j x ∂M' ω)
  let cutoffX : ℕ → Ω → (Fin k → ℝ) × (Fin m → ℝ) := fun n ω =>
    (fun i => X ω (tests i), fun j =>
      ∫ x, f j x ∂regularizedGMC P Xc γ (n : ℝ) ω)
  let cutoffY : ℕ → Ω' → (Fin k → ℝ) × (Fin m → ℝ) := fun n ω =>
    (fun i => X' ω (tests i), fun j =>
      ∫ x, f j x ∂regularizedGMC P' Xc' γ (n : ℝ) ω)
  let pack : ((Fin k → ℝ) × (Fin m → ℝ)) → I → ℝ := fun q => Sum.elim q.1 q.2
  let unpack : (I → ℝ) → (Fin k → ℝ) × (Fin m → ℝ) := fun q =>
    (fun i => q (Sum.inl i), fun j => q (Sum.inr j))
  let UcutX : ℕ → Ω → I → ℝ := fun n => pack ∘ cutoffX n
  let UcutY : ℕ → Ω' → I → ℝ := fun n => pack ∘ cutoffY n
  let UlimX : Ω → I → ℝ := fun ω => pack (pairX ω)
  let UlimY : Ω' → I → ℝ := fun ω => pack (pairY ω)
  have hV : Measurable (fun ω : Ω => fun i => X ω (tests i)) := by
    apply measurable_pi_iff.2
    intro i
    exact (hX.2 (tests i)).1
  have hV' : Measurable (fun ω : Ω' => fun i => X' ω (tests i)) := by
    apply measurable_pi_iff.2
    intro i
    exact (hX'.2 (tests i)).1
  have hpack : Measurable pack := by
    rw [measurable_pi_iff]
    intro i
    cases i with
    | inl i => measurability
    | inr j => measurability
  have hunpack : Measurable unpack := by
    apply Measurable.prodMk
    · fun_prop
    · fun_prop
  have hpairCutX : ∀ n, AEMeasurable (cutoffX n) P := by
    intro n
    refine hV.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    exact regularizedGMC_test_integral_aemeasurable_EquatorGFFChaosTransport P X hX Xc hXc γ n _
  have hpairCutY : ∀ n, AEMeasurable (cutoffY n) P' := by
    intro n
    refine hV'.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    exact regularizedGMC_test_integral_aemeasurable_EquatorGFFChaosTransport P' X' hX' Xc' hXc' γ n _
  have hpairLimX : AEMeasurable pairX P := by
    refine hV.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    exact gmc_test_integral_aemeasurable_of_IsGMCOf P X hX γ M ⟨hM.1, ⟨Xc, hXc, hconvX⟩⟩ _
  have hpairLimY : AEMeasurable pairY P' := by
    refine hV'.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    exact gmc_test_integral_aemeasurable_of_IsGMCOf P' X' hX' γ M'
      ⟨hM'.1, ⟨Xc', hXc', hconvY⟩⟩ _
  have hUlimX :=
    hpack.aemeasurable.comp_aemeasurable hpairLimX
  have hUlimY :=
    hpack.aemeasurable.comp_aemeasurable hpairLimY
  have hcutoffLaw (n : ℕ) : Measure.map (UcutX n) P = Measure.map (UcutY n) P' := by
    have hcompX : pack ∘ cutoffX n = UcutX n := rfl
    have hcompY : pack ∘ cutoffY n = UcutY n := rfl
    rw [← hcompX, ← hcompY]
    refine Eq.trans (AEMeasurable.map_map_of_aemeasurable hpack.aemeasurable (hpairCutX n)).symm ?_
    exact Eq.trans (congrArg _ (by
      exact equatorGFF_regularized_test_vector_law P X hX P' X' hX' Xc hXc Xc' hXc'
        tests f γ n)) (AEMeasurable.map_map_of_aemeasurable hpack.aemeasurable (hpairCutY n))
  have hr : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hconvXcoord (i : I) : TendstoInMeasure P (fun n ω => UcutX n ω i) atTop
      (UlimX · i) := by
    cases i with
    | inl i =>
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hset : ∀ n : ℕ, {ω | ε ≤ ‖UcutX n ω (Sum.inl i) - UlimX ω (Sum.inl i)‖} = ∅ := by
        intro n
        ext ω
        simp [UcutX, UlimX, pack, cutoffX, pairX, not_le_of_gt hε]
      simp_rw [hset, measure_empty]
      exact tendsto_const_nhds
    | inr j =>
      exact (hconvX (f j)).comp hr
  have hconvYcoord (i : I) : TendstoInMeasure P' (fun n ω => UcutY n ω i) atTop
      (UlimY · i) := by
    cases i with
    | inl i =>
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hset : ∀ n : ℕ, {ω | ε ≤ ‖UcutY n ω (Sum.inl i) - UlimY ω (Sum.inl i)‖} = ∅ := by
        intro n
        ext ω
        simp [UcutY, UlimY, pack, cutoffY, pairY, not_le_of_gt hε]
      simp_rw [hset, measure_empty]
      exact tendsto_const_nhds
    | inr j =>
      exact (hconvY (f j)).comp hr
  have hULaw :=
    map_eq_of_seq_map_eq_of_tendstoInMeasure UcutX UcutY UlimX UlimY
      (fun n =>
        hpack.aemeasurable.comp_aemeasurable (hpairCutX n)) (fun n =>
        hpack.aemeasurable.comp_aemeasurable (hpairCutY n)) hUlimX hUlimY hcutoffLaw (tendstoInMeasure_pi_finite P UcutX UlimX hconvXcoord) (tendstoInMeasure_pi_finite P' UcutY UlimY hconvYcoord)
  calc
    Measure.map pairX P = Measure.map (unpack ∘ UlimX) P := by rfl
    _ = (Measure.map UlimX P).map unpack :=
      (AEMeasurable.map_map_of_aemeasurable hunpack.aemeasurable hUlimX).symm
    _ = (Measure.map UlimY P').map unpack := congrArg _ hULaw
    _ = Measure.map pairY P' := AEMeasurable.map_map_of_aemeasurable hunpack.aemeasurable hUlimY

/-- Bounded continuous distance cutoffs increasing to the indicator of an open set. -/
def gmcOpenApprox (U : Set ℂ) (hU : IsOpen U) (n : ℕ) :
    BoundedContinuousFunction ℂ ℝ := by
  have _ := hU
  classical
  by_cases h : U = Set.univ
  · exact 1
  · exact BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => min 1 ((n : ℝ) * Metric.infDist x Uᶜ))
      (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _)))
      1 (by
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · exact min_le_left _ _
        · exact le_min (by norm_num) (mul_nonneg (by positivity) Metric.infDist_nonneg))

theorem gmcOpenApprox_bounds (U : Set ℂ) (hU : IsOpen U) (n : ℕ) (x : ℂ) :
    0 ≤ gmcOpenApprox U hU n x ∧ gmcOpenApprox U hU n x ≤ 1 := by
  classical
  by_cases h : U = Set.univ
  · simp [gmcOpenApprox, h]
  · constructor
    · simp only [gmcOpenApprox, h]
      exact le_min (by norm_num) (mul_nonneg (by positivity) Metric.infDist_nonneg)
    · simp only [gmcOpenApprox, h]
      exact min_le_left _ _

theorem gmcOpenApprox_tendsto (U : Set ℂ) (hU : IsOpen U) (x : ℂ) :
    Tendsto (gmcOpenApprox U hU · x) atTop (𝓝 (U.indicator 1 x)) := by
  classical
  by_cases h : U = Set.univ
  · simp [gmcOpenApprox, h]
  · by_cases hx : x ∈ U
    · let d : ℝ := Metric.infDist x (Uᶜ)
      have hd : 0 < d := by
        exact (hU.isClosed_compl.notMem_iff_infDist_pos (by
          by_contra hn
          have he : Uᶜ = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
          have heq : U = Set.univ := by
            ext y
            have hy : y ∉ Uᶜ := by simp [he]
            simpa using hy
          exact h heq)).1 (by simpa using hx)
      obtain ⟨N, hN⟩ := exists_nat_gt (d⁻¹)
      have hev : ∀ᶠ n : ℕ in atTop,
          gmcOpenApprox U hU n x = 1 := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have hn' : d⁻¹ < n := by
          exact lt_of_lt_of_le hN (by exact_mod_cast hn)
        have hmul : 1 ≤ n * d := by
          have hlt := mul_lt_mul_of_pos_right hn' hd
          have hinv : d⁻¹ * d = 1 := by field_simp
          linarith
        have hmul' : 1 ≤ n * Metric.infDist x Uᶜ := by assumption
        simp [gmcOpenApprox, h, min_eq_left hmul']
      have htarget : U.indicator (1 : ℂ → ℝ) x = 1 := by simp [hx]
      exact htarget ▸ tendsto_nhds_of_eventually_eq hev
    · have hd : Metric.infDist x (Uᶜ) = 0 := Metric.infDist_zero_of_mem hx
      simp [hx]
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [] with n
      simp [gmcOpenApprox, h, hd]

theorem gmcOpenApprox_integral_tendsto
    (μ : Measure ℂ) [IsFiniteMeasure μ] (U : Set ℂ) (hU : IsOpen U) :
    Tendsto (fun n => ∫ x, gmcOpenApprox U hU n x ∂μ) atTop
      (𝓝 (μ U).toReal) := by
  let F : ℂ → ℝ := U.indicator 1
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖gmcOpenApprox U hU n x‖ ≤ 1 := by
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (gmcOpenApprox_bounds U hU n x).1]
    exact (gmcOpenApprox_bounds U hU n x).2
  have hDCT := tendsto_integral_of_dominated_convergence
    (bound := fun _ : ℂ => (1 : ℝ))
    (fun n => (gmcOpenApprox U hU n).continuous.aestronglyMeasurable)
    (integrable_const 1) hbound (by
      filter_upwards [] with x
      exact gmcOpenApprox_tendsto U hU x)
  have hFint : (∫ x, F x ∂μ) = (μ U).toReal := by
    simp [F, integral_indicator_one hU.measurableSet, measureReal_def]
  simpa [F, hFint] using hDCT

/-! For each finite family of open sets, the joint law of their limiting masses and field
evaluations follows by the distance-cutoff approximation and `IsGMCOf` convergence. -/
theorem equatorGFF_GMC_open_mass_test_vector_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (P' : Measure Ω') (X' : Ω' → Distr) (hX' : IsEquatorGFF P' X')
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (M' : Ω' → Measure ℂ) (hM' : IsGMCOf P' X' γ M')
    {k m : ℕ} (tests : Fin k → TestFn) (U : Fin m → Set ℂ)
    (hU : ∀ j, IsOpen (U j)) :
    Measure.map (fun ω => (fun i => X ω (tests i), fun j => M ω (U j))) P =
      Measure.map (fun ω => (fun i => X' ω (tests i), fun j => M' ω (U j))) P' := by
  classical
  let : IsProbabilityMeasure P := hX.1
  let : IsProbabilityMeasure P' := hX'.1
  let I := Fin k ⊕ Fin m
  let cutoffX : ℕ → Ω → (Fin k → ℝ) × (Fin m → ℝ) := fun n ω =>
    (fun i => X ω (tests i), fun j =>
      ∫ x, gmcOpenApprox (U j) (hU j) n x ∂M ω)
  let cutoffY : ℕ → Ω' → (Fin k → ℝ) × (Fin m → ℝ) := fun n ω =>
    (fun i => X' ω (tests i), fun j =>
      ∫ x, gmcOpenApprox (U j) (hU j) n x ∂M' ω)
  let limitX : Ω → (Fin k → ℝ) × (Fin m → ℝ) := fun ω =>
    (fun i => X ω (tests i), fun j => (M ω (U j)).toReal)
  let limitY : Ω' → (Fin k → ℝ) × (Fin m → ℝ) := fun ω =>
    (fun i => X' ω (tests i), fun j => (M' ω (U j)).toReal)
  let pack : ((Fin k → ℝ) × (Fin m → ℝ)) → I → ℝ := fun q => Sum.elim q.1 q.2
  let unpack : (I → ℝ) → (Fin k → ℝ) × (Fin m → ℝ) := fun q =>
    (fun i => q (Sum.inl i), fun j => q (Sum.inr j))
  let FX : ℕ → Ω → I → ℝ := fun n => pack ∘ cutoffX n
  let FY : ℕ → Ω' → I → ℝ := fun n => pack ∘ cutoffY n
  let LX : Ω → I → ℝ := fun ω => pack (limitX ω)
  let LY : Ω' → I → ℝ := fun ω => pack (limitY ω)
  have hV : Measurable (fun ω : Ω => fun i => X ω (tests i)) := by
    apply measurable_pi_iff.2
    intro i
    exact (hX.2 (tests i)).1
  have hV' : Measurable (fun ω : Ω' => fun i => X' ω (tests i)) := by
    apply measurable_pi_iff.2
    intro i
    exact (hX'.2 (tests i)).1
  have hpack : Measurable pack := by
    rw [measurable_pi_iff]
    intro i
    cases i with
    | inl i => measurability
    | inr j => measurability
  have hunpack : Measurable unpack := by
    apply Measurable.prodMk
    · fun_prop
    · fun_prop
  have hcutAEX : ∀ n, AEMeasurable (cutoffX n) P := by
    intro n
    refine hV.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    exact gmc_test_integral_aemeasurable_of_IsGMCOf P X hX γ M hM
      _
  have hcutAEY : ∀ n, AEMeasurable (cutoffY n) P' := by
    intro n
    refine hV'.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    exact gmc_test_integral_aemeasurable_of_IsGMCOf P' X' hX' γ M' hM'
      _
  have hlimAEX : AEMeasurable limitX P := by
    refine hV.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    let f : ℕ → Ω → ℝ := fun n ω =>
      ∫ x, gmcOpenApprox (U j) (hU j) n x ∂M ω
    have hf : ∀ n, AEMeasurable (f n) P := fun n =>
      gmc_test_integral_aemeasurable_of_IsGMCOf P X hX γ M hM
        (gmcOpenApprox (U j) (hU j) n)
    simpa [f] using aemeasurable_of_tendsto_metrizable_ae atTop hf (by
      filter_upwards [] with ω
      let : IsFiniteMeasure (M ω) := hM.1 ω
      exact gmcOpenApprox_integral_tendsto _ _ (hU j))
  have hlimAEY : AEMeasurable limitY P' := by
    refine hV'.aemeasurable.prodMk ?_
    apply AEMeasurable.of_eval
    intro j
    let f : ℕ → Ω' → ℝ := fun n ω =>
      ∫ x, gmcOpenApprox (U j) (hU j) n x ∂M' ω
    simpa [f] using aemeasurable_of_tendsto_metrizable_ae atTop (fun n =>
      gmc_test_integral_aemeasurable_of_IsGMCOf P' X' hX' γ M' hM'
        (gmcOpenApprox (U j) (hU j) n)) (by
      filter_upwards [] with ω
      let : IsFiniteMeasure (M' ω) := hM'.1 ω
      exact gmcOpenApprox_integral_tendsto _ _ (hU j))
  have hLXae := hpack.aemeasurable.comp_aemeasurable hlimAEX
  have hLYae := hpack.aemeasurable.comp_aemeasurable hlimAEY
  have hcutLaw : ∀ n, Measure.map (FX n) P = Measure.map (FY n) P' := by
    intro n
    have hbase := equatorGFF_GMC_test_integral_vector_law P X hX P' X' hX' γ M hM M' hM'
      tests (fun j => gmcOpenApprox (U j) (hU j) n)
    have hcompX : pack ∘ cutoffX n = FX n := rfl
    have hcompY : pack ∘ cutoffY n = FY n := rfl
    rw [← hcompX, ← hcompY]
    refine Eq.trans (AEMeasurable.map_map_of_aemeasurable hpack.aemeasurable (hcutAEX n)).symm ?_
    exact Eq.trans (congrArg _ hbase) (AEMeasurable.map_map_of_aemeasurable hpack.aemeasurable (hcutAEY n))
  have hcoordX (i : I) : TendstoInMeasure P (fun n ω => FX n ω i) atTop
      (LX · i) := by
    cases i with
    | inl i =>
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have he : ∀ n : ℕ, {ω | ε ≤ ‖FX n ω (Sum.inl i) - LX ω (Sum.inl i)‖} = ∅ := by
        intro n
        ext ω
        simp [FX, LX, pack, cutoffX, limitX, not_le_of_gt hε]
      simp_rw [he, measure_empty]
      exact tendsto_const_nhds
    | inr j =>
      refine tendstoInMeasure_of_tendsto_ae
        (fun n => ((hcutAEX n).snd.eval j).aestronglyMeasurable) ?_
      filter_upwards [] with ω
      let : IsFiniteMeasure (M ω) := hM.1 ω
      exact gmcOpenApprox_integral_tendsto _ _ _
  have hcoordY (i : I) : TendstoInMeasure P' (fun n ω => FY n ω i) atTop
      (LY · i) := by
    cases i with
    | inl i =>
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have he : ∀ n : ℕ, {ω | ε ≤ ‖FY n ω (Sum.inl i) - LY ω (Sum.inl i)‖} = ∅ := by
        intro n
        ext ω
        simp [FY, LY, pack, cutoffY, limitY, not_le_of_gt hε]
      simp_rw [he, measure_empty]
      exact tendsto_const_nhds
    | inr j =>
      exact tendstoInMeasure_of_tendsto_ae
        (fun n => ((hcutAEY n).snd.eval j).aestronglyMeasurable) (by
          filter_upwards [] with ω
          let : IsFiniteMeasure (M' ω) := hM'.1 ω
          exact gmcOpenApprox_integral_tendsto _ _ _)
  have hrealLaw : Measure.map limitX P = Measure.map limitY P' := by
    rw [← show unpack ∘ LX = limitX by
      funext ω
      apply Prod.ext <;> funext i <;> simp [LX, pack, unpack], ← show unpack ∘ LY = limitY by
      funext ω
      apply Prod.ext <;> funext i <;> simp [LY, pack, unpack]]
    refine Eq.trans (AEMeasurable.map_map_of_aemeasurable hunpack.aemeasurable hLXae).symm ?_
    exact Eq.trans (congrArg _ (map_eq_of_seq_map_eq_of_tendstoInMeasure FX FY LX LY (fun n =>
      hpack.aemeasurable.comp_aemeasurable (hcutAEX n)) (fun n =>
      hpack.aemeasurable.comp_aemeasurable (hcutAEY n)) hLXae hLYae
      hcutLaw (tendstoInMeasure_pi_finite P FX LX hcoordX) (tendstoInMeasure_pi_finite P' FY LY hcoordY))) (AEMeasurable.map_map_of_aemeasurable hunpack.aemeasurable hLYae)
  let toMass : ((Fin k → ℝ) × (Fin m → ℝ)) →
      (Fin k → ℝ) × (Fin m → ℝ≥0∞) := fun q =>
        (q.1, fun j => ENNReal.ofReal (q.2 j))
  have htoMass : Measurable toMass := by fun_prop
  have hmassX : ∀ ω j, ENNReal.ofReal ((M ω (U j)).toReal) = M ω (U j) := by
    intro ω j
    let : IsFiniteMeasure (M ω) := hM.1 ω
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hmassY : ∀ ω j, ENNReal.ofReal ((M' ω (U j)).toReal) = M' ω (U j) := by
    intro ω j
    let : IsFiniteMeasure (M' ω) := hM'.1 ω
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  trans Measure.map (toMass ∘ limitX) P
  · congr 1
    funext ω
    apply Prod.ext
    · rfl
    · funext j
      exact (hmassX ω j).symm
  trans Measure.map (toMass ∘ limitY) P'
  · calc
      Measure.map (toMass ∘ limitX) P = (Measure.map limitX P).map toMass :=
        (AEMeasurable.map_map_of_aemeasurable htoMass.aemeasurable hlimAEX).symm
      _ = (Measure.map limitY P').map toMass := congrArg _ hrealLaw
      _ = Measure.map (toMass ∘ limitY) P' :=
        AEMeasurable.map_map_of_aemeasurable htoMass.aemeasurable hlimAEY
  congr 1
  funext ω
  apply Prod.ext
  · rfl
  · funext j
    exact hmassY ω j

/-! Measurable-law transport for the equator field and its GMC. -/

private abbrev GMCOpen := {U : Set ℂ // IsOpen U}
private abbrev FiniteComplexMeasure := {μ : Measure ℂ // IsFiniteMeasure μ}
private abbrev GMCTransportOutput := (TestFn → ℝ) × FiniteComplexMeasure

private def gmcOutputCode (q : GMCTransportOutput) :
    (TestFn → ℝ) × (GMCOpen → ℝ≥0∞) :=
  (q.1, fun U => q.2.1 U.1)

/-- Open-set masses of a finite chaos are measurable, by approximation with bounded continuous
distance cutoffs. -/
theorem gmc_open_mass_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (U : Set ℂ) (hU : IsOpen U) :
    AEMeasurable (M · U) P := by
  classical
  rcases hM with ⟨hfinite, Xc, hXc, hconv⟩
  have hreal := aemeasurable_of_tendsto_metrizable_ae atTop (by
      intro n
      exact gmc_test_integral_aemeasurable_of_IsGMCOf P X hX γ M ⟨hfinite, Xc, hXc, hconv⟩ (gmcOpenApprox U hU n)) (by
      filter_upwards [] with ω
      let : IsFiniteMeasure (M ω) := hfinite ω
      exact gmcOpenApprox_integral_tendsto _ U hU)
  conv_lhs => equals fun ω => ENNReal.ofReal (M ω U).toReal =>
    funext ω
    exact (ENNReal.ofReal_toReal ((fun ω => measure_ne_top _ U) ω)).symm
  fun_prop

/-- The open-mass finite-dimensional law extends from `Fin` to arbitrary finite index types. -/
theorem equatorGFF_GMC_open_mass_test_fintype_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (P' : Measure Ω') (X' : Ω' → Distr) (hX' : IsEquatorGFF P' X')
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (M' : Ω' → Measure ℂ) (hM' : IsGMCOf P' X' γ M')
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (tests : ι → TestFn) (U : κ → Set ℂ) (hU : ∀ j, IsOpen (U j)) :
    Measure.map (fun ω => (fun i => X ω (tests i), fun j => M ω (U j))) P =
      Measure.map (fun ω => (fun i => X' ω (tests i), fun j => M' ω (U j))) P' := by
  classical
  let eι := (Fintype.equivFin ι).symm
  let eκ := (Fintype.equivFin κ).symm
  let baseX : Ω → (Fin (Fintype.card ι) → ℝ) × (Fin (Fintype.card κ) → ℝ) := fun ω =>
    (fun i => X ω (tests (eι i)), fun j => (M ω (U (eκ j))).toReal)
  let baseY : Ω' → (Fin (Fintype.card ι) → ℝ) × (Fin (Fintype.card κ) → ℝ) := fun ω =>
    (fun i => X' ω (tests (eι i)), fun j => (M' ω (U (eκ j))).toReal)
  let reindex : ((Fin (Fintype.card ι) → ℝ) × (Fin (Fintype.card κ) → ℝ)) →
      (ι → ℝ) × (κ → ℝ≥0∞) := fun q =>
        (fun i => q.1 (eι.symm i), fun j => ENNReal.ofReal (q.2 (eκ.symm j)))
  have hbase : Measure.map baseX P = Measure.map baseY P' := by
    let toReal : ((Fin (Fintype.card ι) → ℝ) ×
        (Fin (Fintype.card κ) → ℝ≥0∞)) →
        (Fin (Fintype.card ι) → ℝ) × (Fin (Fintype.card κ) → ℝ) := fun q =>
          (q.1, fun j => (q.2 j).toReal)
    have htoReal : Measurable toReal := by fun_prop
    let rawX : Ω → (Fin (Fintype.card ι) → ℝ) ×
        (Fin (Fintype.card κ) → ℝ≥0∞) := fun ω =>
          (fun i => X ω (tests (eι i)), fun j => M ω (U (eκ j)))
    let rawY : Ω' → (Fin (Fintype.card ι) → ℝ) ×
        (Fin (Fintype.card κ) → ℝ≥0∞) := fun ω =>
          (fun i => X' ω (tests (eι i)), fun j => M' ω (U (eκ j)))
    trans (Measure.map rawX P).map toReal
    · change Measure.map (toReal ∘ rawX) P = _
      exact (AEMeasurable.map_map_of_aemeasurable htoReal.aemeasurable (by
        apply (measurable_pi_iff.mpr fun i => (hX.2 (tests (eι i))).1).aemeasurable.prodMk
        apply AEMeasurable.of_eval
        intro j
        exact gmc_open_mass_aemeasurable P X hX γ M hM _ (hU _))).symm
    rw [congrArg (Measure.map toReal) (equatorGFF_GMC_open_mass_test_vector_law P X hX P' X' hX' γ M hM M' hM'
      (fun i => tests (eι i)) (fun j => U (eκ j)) (fun j => hU (eκ j)))]
    exact AEMeasurable.map_map_of_aemeasurable htoReal.aemeasurable (by
      apply (measurable_pi_iff.mpr fun i => (hX'.2 (tests (eι i))).1).aemeasurable.prodMk
      apply AEMeasurable.of_eval
      intro j
      exact gmc_open_mass_aemeasurable P' X' hX' γ M' hM' _ (hU _))
  have hmassX : ∀ ω j, ENNReal.ofReal (M ω (U j)).toReal = M ω (U j) := by
    intro ω j
    let : IsFiniteMeasure (M ω) := hM.1 ω
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hmassY : ∀ ω j, ENNReal.ofReal (M' ω (U j)).toReal = M' ω (U j) := by
    intro ω j
    let : IsFiniteMeasure (M' ω) := hM'.1 ω
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hpost : Measurable reindex := by fun_prop
  have hmapY : Measure.map (fun ω => (fun i => X' ω (tests i), fun j => M' ω (U j))) P' =
      (Measure.map baseY P').map reindex := by
    have hEq : (fun ω => (fun i => X' ω (tests i), fun j => M' ω (U j))) = reindex ∘ baseY := by
      funext ω
      apply Prod.ext
      · simp [reindex, baseY]
      · grind
    refine hEq ▸ (AEMeasurable.map_map_of_aemeasurable hpost.aemeasurable ?_).symm
    apply (measurable_pi_iff.mpr fun i => (hX'.2 (tests (eι i))).1).aemeasurable.prodMk
    apply AEMeasurable.of_eval
    intro j
    exact ENNReal.measurable_toReal.comp_aemeasurable
      (gmc_open_mass_aemeasurable P' X' hX' γ M' hM' _ (hU _))
  trans (Measure.map baseX P).map reindex
  · conv_lhs => lhs; equals reindex ∘ baseX =>
      funext ω
      apply Prod.ext
      · simp [reindex, baseX]
      · grind
    refine (AEMeasurable.map_map_of_aemeasurable hpost.aemeasurable ?_).symm
    apply (measurable_pi_iff.mpr fun i => (hX.2 (tests (eι i))).1).aemeasurable.prodMk
    apply AEMeasurable.of_eval
    intro j
    exact ENNReal.measurable_toReal.comp_aemeasurable
      (gmc_open_mass_aemeasurable P X hX γ M hM _ (hU _))
  rw [hbase, hmapY]

/-- The joint law of the distribution-valued field and its finite GMC is determined by the
finite-dimensional laws of test evaluations and open-set masses. -/
theorem _root_.DOZZ.equatorGFF_GMC_law_transport
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (P' : Measure Ω') (X' : Ω' → Distr) (hX' : IsEquatorGFF P' X')
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (M' : Ω' → Measure ℂ) (hM' : IsGMCOf P' X' γ M')
    (H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H q.1 q.2)) :
    ∫⁻ ω, H (X ω) (M ω) ∂P =
      ∫⁻ ω', H (X' ω') (M' ω') ∂P' := by
  classical
  rcases equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM with
    ⟨N, hNmeas, hNfinite, hNM⟩
  rcases equatorGFF_GMC_measurable_version P' X' hX' γ hγ hγ2 M' hM' with
    ⟨N', hN'meas, hN'finite, hN'M'⟩
  have hN : IsGMCOf P X γ N := by
    rcases hM with ⟨_, Xc, hXc, hconv⟩
    refine ⟨hNfinite, Xc, hXc, fun f => ?_⟩
    have hNM' : ∀ᵐ ω ∂P, N ω = M ω := hNM.mono fun _ h => h.symm
    exact tendstoInMeasure_integral_after_ae_measure_change
      _ M N f hNM' (hconv f)
  have hN' : IsGMCOf P' X' γ N' := by
    rcases hM' with ⟨_, Xc, hXc, hconv⟩
    refine ⟨hN'finite, Xc, hXc, fun f => ?_⟩
    have hN'M'' : ∀ᵐ ω ∂P', N' ω = M' ω := hN'M'.mono fun _ h => h.symm
    exact tendstoInMeasure_integral_after_ae_measure_change
      _ M' N' f hN'M'' (hconv f)
  let Cfield : Set (Set (TestFn → ℝ)) :=
    measurableCylinders _
  let Cmass : Set (Set (GMCOpen → ℝ≥0∞)) :=
    measurableCylinders _
  let Crect : Set (Set ((TestFn → ℝ) × (GMCOpen → ℝ≥0∞))) :=
    Set.image2 (· ×ˢ ·) Cfield Cmass
  let mTarget : MeasurableSpace ((TestFn → ℝ) × (GMCOpen → ℝ≥0∞)) :=
    MeasurableSpace.pi.prod MeasurableSpace.pi
  let mOutput : MeasurableSpace GMCTransportOutput :=
    mTarget.comap gmcOutputCode
  let : MeasurableSpace GMCTransportOutput := mOutput
  let outX : Ω → GMCTransportOutput := fun ω =>
    ((X ω), ⟨N ω, hNfinite ω⟩)
  let outY : Ω' → GMCTransportOutput := fun ω =>
    ((X' ω), ⟨N' ω, hN'finite ω⟩)
  have hCfield : MeasurableSpace.generateFrom Cfield = MeasurableSpace.pi := by
    exact generateFrom_measurableCylinders
  have hCmass : MeasurableSpace.generateFrom Cmass = MeasurableSpace.pi := by
    exact generateFrom_measurableCylinders
  have hCfieldSpan : IsCountablySpanning Cfield := by
    refine ⟨fun _ => Set.univ, ?_, ?_⟩
    · intro n
      exact univ_mem_measurableCylinders _
    · ext x
      simp
  have hCmassSpan : IsCountablySpanning Cmass := by
    refine ⟨fun _ => Set.univ, ?_, ?_⟩
    · intro n
      exact univ_mem_measurableCylinders _
    · ext x
      simp
  have hCrectGen : MeasurableSpace.generateFrom Crect = mTarget := by
    exact generateFrom_eq_prod hCfield hCmass hCfieldSpan hCmassSpan
  have hCrectPi : IsPiSystem Crect := by
    exact isPiSystem_measurableCylinders.prod isPiSystem_measurableCylinders
  let Coutput : Set (Set GMCTransportOutput) :=
    Set.preimage gmcOutputCode '' Crect
  have hOutputGen : mOutput = MeasurableSpace.generateFrom Coutput := by
    simp [mOutput, Coutput, ← hCrectGen, MeasurableSpace.comap_generateFrom]
  have hOutputPi : IsPiSystem Coutput := by
    unfold Coutput
    intro A hA B hB hAB
    rcases hA with ⟨A', hA', rfl⟩
    rcases hB with ⟨B', hB', rfl⟩
    refine ⟨A' ∩ B', hCrectPi A' hA' B' hB' ?_, ?_⟩
    · rcases hAB with ⟨q, hq⟩
      exact ⟨gmcOutputCode q, by assumption⟩
    · simp
  have hcode : Measurable gmcOutputCode := Measurable.of_comap_le le_rfl
  have hcodeX : Measurable (gmcOutputCode ∘ outX) := by
    apply Measurable.prodMk
    · exact measurable_pi_iff.mpr fun f => (hX.2 f).1
    · apply measurable_pi_iff.mpr
      intro U
      exact (Measure.measurable_coe U.2.measurableSet).comp hNmeas
  have hcodeY : Measurable (gmcOutputCode ∘ outY) := by
    apply Measurable.prodMk
    · exact measurable_pi_iff.mpr fun f => (hX'.2 f).1
    · apply measurable_pi_iff.mpr
      intro U
      exact (Measure.measurable_coe U.2.measurableSet).comp hN'meas
  have houtX : Measurable outX := by
    rw [measurable_iff_comap_le]
    unfold this
    rw [MeasurableSpace.comap_comp]
    exact hcodeX.comap_le
  have houtY : Measurable outY := by
    rw [measurable_iff_comap_le]
    unfold this
    rw [MeasurableSpace.comap_comp]
    exact hcodeY.comap_le
  let forget : GMCTransportOutput → (TestFn → ℝ) × Measure ℂ :=
    fun q => (q.1, q.2.1)
  have hOpenGen : (inferInstance : MeasurableSpace ℂ) = MeasurableSpace.generateFrom
      {s : Set ℂ | IsOpen s} := by
    rfl
  have hforget : Measurable forget := by
    apply Measurable.prodMk
    · change Measurable (fun q => (gmcOutputCode q).1)
      exact measurable_fst.comp hcode
    · let : ∀ q : GMCTransportOutput, IsFiniteMeasure q.2.1 := (·.2.2)
      apply Measurable.measure_of_isPiSystem hOpenGen isPiSystem_isOpen
      · intro s hs
        have heval : Measurable (fun q : GMCTransportOutput =>
            (gmcOutputCode q).2 ⟨s, hs⟩) := by
          have h := (measurable_pi_iff.mp (measurable_snd.comp hcode)) ⟨s, hs⟩
          exact h
        assumption
      · have heval : Measurable (fun q : GMCTransportOutput =>
            (gmcOutputCode q).2 ⟨Set.univ, isOpen_univ⟩) := by
          have h := (measurable_pi_iff.mp (measurable_snd.comp hcode))
            ⟨Set.univ, isOpen_univ⟩
          exact h
        assumption
  have hHout : Measurable (fun q : GMCTransportOutput => H q.1 q.2.1) := by
    exact hH.comp hforget
  have hLaw : Measure.map outX P = Measure.map outY P' := by
    let : IsProbabilityMeasure P := hX.1
    let : IsProbabilityMeasure P' := hX'.1
    apply MeasureTheory.ext_of_generate_finite Coutput hOutputGen hOutputPi
    · intro S hS
      rcases hS with ⟨R, hR, rfl⟩
      rcases hR with ⟨A, hA, B, hB, rfl⟩
      rcases (mem_measurableCylinders A).1 hA with ⟨s, As, hAs, rfl⟩
      rcases (mem_measurableCylinders B).1 hB with ⟨t, Bs, hBs, rfl⟩
      let vX : Ω → (s → ℝ) × (t → ℝ≥0∞) := fun ω =>
        ((X ω ·.1), (N ω ·.1.1))
      let vY : Ω' → (s → ℝ) × (t → ℝ≥0∞) := fun ω =>
        ((X' ω ·.1), (N' ω ·.1.1))
      have hv : Measure.map vX P = Measure.map vY P' :=
        equatorGFF_GMC_open_mass_test_fintype_law P X hX P' X' hX' γ N hN N' hN'
          (fun i : s => i.1) (fun j : t => j.1.1) (fun j => j.1.2)
      have hvXmeas : AEMeasurable vX P := by
        apply (measurable_pi_iff.mpr fun i : s => (hX.2 i).1).aemeasurable.prodMk
        apply AEMeasurable.of_eval
        intro j
        exact gmc_open_mass_aemeasurable P X hX γ N hN _ j.1.2
      have hvYmeas : AEMeasurable vY P' := by
        apply (measurable_pi_iff.mpr fun i : s => (hX'.2 i).1).aemeasurable.prodMk
        apply AEMeasurable.of_eval
        intro j
        exact gmc_open_mass_aemeasurable P' X' hX' γ N' hN' _ j.1.2
      have hAB : MeasurableSet (As ×ˢ Bs) := hAs.prod hBs
      have hSmeas : @MeasurableSet GMCTransportOutput mOutput
          (gmcOutputCode ⁻¹' (cylinder s As ×ˢ cylinder t Bs)) := by
        have hCA : cylinder s As ∈ Cfield := by
          exact cylinder_mem_measurableCylinders
            (α := fun _ => ℝ) s As hAs
        have hCB : cylinder t Bs ∈ Cmass := by
          exact cylinder_mem_measurableCylinders
            (α := fun _ => ℝ≥0∞) t Bs hBs
        have hSmem : gmcOutputCode ⁻¹' (cylinder s As ×ˢ cylinder t Bs) ∈ Coutput :=
          ⟨cylinder s As ×ˢ cylinder t Bs,
            Set.mem_image2_of_mem hCA hCB, rfl⟩
        exact hOutputGen ▸ MeasurableSpace.measurableSet_generateFrom hSmem
      rw [Measure.map_apply houtX hSmeas]
      conv_lhs => rhs; equals vX ⁻¹' (As ×ˢ Bs) =>
        ext ω
        have hsrestrict : s.restrict (X ω) = (X ω ·.1) := by
          funext i
          rfl
        have htrestrict : t.restrict (N ω ·.1) =
            (N ω ·.1.1) := by
          funext j
          rfl
        simp [outX, gmcOutputCode, vX, cylinder, hsrestrict, htrestrict]
      rw [Measure.map_apply houtY hSmeas]
      conv_rhs => rhs; equals vY ⁻¹' (As ×ˢ Bs) =>
        ext ω
        have hsrestrict : s.restrict (X' ω) = (X' ω ·.1) := by
          funext i
          rfl
        have htrestrict : t.restrict (N' ω ·.1) =
            (N' ω ·.1.1) := by
          funext j
          rfl
        simp [outY, gmcOutputCode, vY, cylinder, hsrestrict, htrestrict]
      have h := congrArg (· (As ×ˢ Bs)) hv
      rw [Measure.map_apply_of_aemeasurable hvXmeas hAB,
        Measure.map_apply_of_aemeasurable hvYmeas hAB] at h
      exact h
    · simp
  calc
    ∫⁻ ω, H (X ω) (M ω) ∂P =
        ∫⁻ ω, H (X ω) (N ω) ∂P := by
          apply lintegral_congr_ae
          filter_upwards [hNM] with ω hω
          rw [hω]
    _ = ∫⁻ q, H q.1 q.2.1 ∂(Measure.map outX P) := by
      symm
      rw [lintegral_map hHout houtX]
    _ = ∫⁻ q, H q.1 q.2.1 ∂(Measure.map outY P') := by rw [hLaw]
    _ = ∫⁻ ω', H (X' ω') (N' ω') ∂P' := by
      rw [lintegral_map hHout houtY]
  apply lintegral_congr_ae
  filter_upwards [hN'M'] with ω hω
  rw [hω]

end DOZZ.Proofs
