/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.RootedContinuousCutoff
public import DOZZ.GMC.Construction.RootedCutoffTransport
public import Mathlib.MeasureTheory.Constructions.Projective

/-! A law bridge from test evaluations and a measurable continuous circle profile to their
joint product law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal

namespace DOZZ.Proofs

def continuousCircleProfileShift {Ω : Type*} (Z : Ω → C(ℂ, ℝ))
    (v : ℂ → ℝ) (hv : Continuous v) (t : ℝ) : Ω → C(ℂ, ℝ) := fun ω =>
  ⟨fun x => Z ω x + t * v x, (Z ω).continuous.add (continuous_const.mul hv)⟩

/-- The cutoff chaos associated with a continuous circle profile and a fixed variance function. -/
noncomputable def continuousCircleCutoffMeasure (V : ℂ → ℝ) (γ : ℝ)
    (F : C(ℂ, ℝ)) : Measure ℂ :=
  volume.withDensity (fun x => ENNReal.ofReal
    (Real.exp (γ * F x - γ ^ 2 / 2 * V x) * normPlus x ^ (-4 : ℝ)))

private lemma ae_ae_profile_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Xc : Ω → ℂ → ℝ → ℝ)
    (r : ℝ) (hXr : Measurable (fun p : Ω × ℂ => Xc p.1 p.2 r))
    (Z : Ω → C(ℂ, ℝ)) (hZ : Measurable Z)
    (hZae : ∀ x, (fun ω => Z ω x) =ᵐ[P] fun ω => Xc ω x r) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, Z ω x = Xc ω x r := by
  have hEqSet : MeasurableSet {p : Ω × ℂ | Z p.1 p.2 = Xc p.1 p.2 r} :=
    measurableSet_eq_fun (continuous_eval.measurable.comp ((hZ.comp measurable_fst).prodMk measurable_snd)) hXr
  exact (Measure.ae_ae_comm hEqSet).2 (ae_of_all volume hZae)

private lemma measurable_circleVariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (r : ℝ)
    (hXr : Measurable (fun p : Ω × ℂ => Xc p.1 p.2 r)) :
    Measurable (fun x : ℂ => ∫ ω', Xc ω' x r ^ 2 ∂P) :=
  (((hXr.comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right).measurable

/-- Fubini turns the coordinatewise-a.e. agreement of a continuous modification with the circle
witness into equality of their cutoff measures almost surely. -/
theorem continuousCircleCutoffMeasure_ae_eq_regularizedGMC
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (Z : Ω → C(ℂ, ℝ)) (hZ : Measurable Z)
    (hZae : ∀ x, (fun ω => Z ω x) =ᵐ[P] fun ω => Xc ω x r) :
    (fun ω => continuousCircleCutoffMeasure
      (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) γ (Z ω)) =ᵐ[P]
      fun ω => regularizedGMC P Xc γ r ω := by
  let _ : IsProbabilityMeasure P := hX.1
  filter_upwards [ae_ae_profile_eq P Xc r (hXc.1 r) Z hZ hZae] with ω hω
  exact withDensity_congr_ae <| hω.mono fun x hx => by simp [hx]

/-- A continuous profile shift multiplies its cutoff measure by the exponential of the shifted
profile. The equality is stated against the original circle witness and uses Fubini for the
coordinatewise-a.e. profile agreement. -/
theorem continuousCircleCutoffMeasure_shift_ae_eq_regularizedGMC_withDensity
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r t : ℝ) (Z : Ω → C(ℂ, ℝ)) (hZ : Measurable Z)
    (hZae : ∀ x, (fun ω => Z ω x) =ᵐ[P] fun ω => Xc ω x r)
    (v : ℂ → ℝ) (hv : Continuous v) :
    (fun ω => continuousCircleCutoffMeasure
      (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) γ
      (continuousCircleProfileShift Z v hv t ω)) =ᵐ[P]
      fun ω => (regularizedGMC P Xc γ r ω).withDensity
        (fun x => ENNReal.ofReal (Real.exp (γ * t * v x))) := by
  let _ : IsProbabilityMeasure P := hX.1
  have hV := measurable_circleVariance P Xc r (hXc.1 r)
  have hnorm : Measurable (fun x : ℂ => normPlus x) := by unfold normPlus; exact measurable_const.max measurable_norm
  filter_upwards [ae_ae_profile_eq P Xc r (hXc.1 r) Z hZ hZae] with ω hω
  have hraw : Measurable (fun x : ℂ => ENNReal.ofReal
      (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) * normPlus x ^ (-4 : ℝ))) := by
    have hXcω : Measurable (fun x : ℂ => Xc ω x r) := (hXc.1 r).comp (measurable_const.prodMk measurable_id)
    fun_prop
  have hww : (regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal (Real.exp (γ * t * v x))) =
      volume.withDensity (fun x => ENNReal.ofReal
        (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) * normPlus x ^ (-4 : ℝ)) *
        ENNReal.ofReal (Real.exp (γ * t * v x))) := by
    ext s hs
    rw [regularizedGMC, withDensity_apply _ hs, withDensity_apply _ hs,
      setLIntegral_withDensity_eq_setLIntegral_mul volume hraw (by fun_prop) hs]
  rw [continuousCircleCutoffMeasure, hww]
  refine withDensity_congr_ae <| hω.mono fun x hx => ?_
  have hw : 0 ≤ normPlus x ^ (-4 : ℝ) := Real.rpow_nonneg (by unfold normPlus; positivity) _
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) hw)]
  congr 1
  change Real.exp (γ * (Z ω x + t * v x) - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) * normPlus x ^ (-4 : ℝ) = _
  rw [hx, show γ * (Xc ω x r + t * v x) - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P =
    (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) + γ * t * v x by ring, Real.exp_add]
  ring

/-- Applying the continuous-profile law to the cutoff-measure map transports every measurable
nonnegative observable of the test field and cutoff chaos. The cutoff is represented using the
continuous modification; the preceding pair-law theorem allows its coordinates to agree only
almost surely, separately at each spatial point. -/
theorem equatorGFF_tilted_test_continuousCircle_cutoff_lintegral
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (r t γ : ℝ) (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L)
    (Z : Ω → C(ℂ, ℝ)) (hZ : Measurable Z)
    (hZae : ∀ x, (fun ω => Z ω x) =ᵐ[P] fun ω => Xc ω x r)
    (hcovCont : Continuous (fun x =>
      gaussianCovariance P (fun ω => Xc ω x r) L))
    (H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H q.1 q.2)) :
    (∫⁻ ω, H (fun f => X ω f)
      (continuousCircleCutoffMeasure (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) γ (Z ω))
      ∂P.withDensity (fun ω => ENNReal.ofReal (Real.exp
        (t * L ω - t ^ 2 / 2 * gaussianVariance P L)))) =
    ∫⁻ ω, H (fun f => X ω f + t * gaussianCovariance P (fun ω' => X ω' f) L)
      (continuousCircleCutoffMeasure (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) γ
        (continuousCircleProfileShift Z
          (fun x => gaussianCovariance P (fun ω' => Xc ω' x r) L) hcovCont t ω)) ∂P := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  let V : ℂ → ℝ := fun x => ∫ ω', Xc ω' x r ^ 2 ∂P
  let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (t * L ω - t ^ 2 / 2 * gaussianVariance P L))
  let pairL : Ω → (TestFn → ℝ) × C(ℂ, ℝ) := fun ω => (fun f => X ω f, Z ω)
  let pairR : Ω → (TestFn → ℝ) × C(ℂ, ℝ) := fun ω =>
    (fun f => X ω f + t * gaussianCovariance P (fun ω' => X ω' f) L,
     continuousCircleProfileShift Z (fun x => gaussianCovariance P (fun ω' => Xc ω' x r) L) hcovCont t ω)
  let toPath : (TestFn → ℝ) × C(ℂ, ℝ) → ℂ ⊕ TestFn → ℝ := fun q => Sum.elim (fun x => q.2 x) q.1
  have htoPathM : Measurable toPath := measurable_pi_iff.mpr fun i => by
    cases i with
    | inl x => exact (ContinuousMap.measurable_eval x).comp measurable_snd
    | inr f => exact (measurable_pi_apply f).comp measurable_fst
  have hpairL : Measurable pairL := (measurable_pi_iff.mpr fun f => (hX.2 f).1).prodMk hZ
  have hpairR : Measurable pairR := (measurable_pi_iff.mpr fun f => ((hX.2 f).1).add measurable_const).prodMk
    (ContinuousMap.measurable_iff_eval.mpr fun x => ((ContinuousMap.measurable_eval x).comp hZ).add measurable_const)
  have hEvalOrig : Measurable (fun ω c => testCircleCoordinate X Xc r c ω) := measurable_pi_iff.mpr fun c => by
    cases c with
    | inl x => exact (hXc.1 r).comp (measurable_id.prodMk measurable_const)
    | inr f => exact (hX.2 f).1
  have hEvalShift : Measurable (fun ω c => testCircleCoordinate X Xc r c ω +
      t * gaussianCovariance P (fun ω' => testCircleCoordinate X Xc r c ω') L) :=
    measurable_pi_iff.mpr fun c => (measurable_pi_iff.mp hEvalOrig c).add measurable_const
  have hLaw := equatorGFF_tilted_test_circle_law P X hX Xc hXc r t L hL
  let μ := Measure.map pairL (P.withDensity density)
  let ν := Measure.map pairR P
  have hμUniv : μ Set.univ = 1 := by
    have hMass := congrArg (fun m : Measure (ℂ ⊕ TestFn → ℝ) => m Set.univ) hLaw
    rw [Measure.map_apply hEvalOrig MeasurableSet.univ, Measure.map_apply hEvalShift MeasurableSet.univ] at hMass
    rw [Measure.map_apply hpairL MeasurableSet.univ, Set.preimage_univ, hMass, hX.1.measure_univ]
  have hpairEq : μ = ν := by
    refine @ext_of_generate_finite ((TestFn → ℝ) × C(ℂ, ℝ)) _ μ ν
      (Set.image (fun s : Set (ℂ ⊕ TestFn → ℝ) => toPath ⁻¹' s) (measurableCylinders (fun _ : ℂ ⊕ TestFn => ℝ)))
      ?_ ?_ ⟨by rw [hμUniv]; simp⟩ ?_ (by rw [hμUniv, Measure.map_apply hpairR MeasurableSet.univ, Set.preimage_univ, hX.1.measure_univ])
    · rw [← comap_generateFrom, generateFrom_measurableCylinders, comap_process_pi, iSup_sum]
      change MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd (borel C(ℂ, ℝ)) = _
      rw [← (inferInstance : BorelSpace C(ℂ, ℝ)).measurable_eq, MeasurableSpace.pi,
        ContinuousMap.measurableSpace_eq_iSup_comap_eval, sup_comm]
      simp only [toPath, Sum.elim_inl, Sum.elim_inr, comap_iSup, comap_comp, Function.comp_def]
    · rintro A ⟨A', hA', rfl⟩ B ⟨B', hB', rfl⟩ ⟨q, hq⟩
      exact ⟨A' ∩ B', isPiSystem_measurableCylinders A' hA' B' hB' ⟨toPath q, hq⟩, Set.preimage_inter.symm⟩
    · rintro _ ⟨B, hB, rfl⟩
      obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders B).mp hB
      have hA : MeasurableSet (toPath ⁻¹' cylinder s S) := hS.cylinder.preimage htoPathM
      have hVecL : ∀ᵐ ω ∂P, ∀ i : s, toPath (pairL ω) i = testCircleCoordinate X Xc r i ω :=
        ae_all_iff.mpr fun ⟨i, _⟩ => by cases i with | inl x => exact hZae x | inr _ => exact ae_of_all P fun _ => rfl
      have hVecR : ∀ᵐ ω ∂P, ∀ i : s, toPath (pairR ω) i = testCircleCoordinate X Xc r i ω +
          t * gaussianCovariance P (fun ω' => testCircleCoordinate X Xc r i ω') L :=
        ae_all_iff.mpr fun ⟨i, _⟩ => by
          cases i with
          | inl x => exact (hZae x).mono fun ω hω => by change Z ω x + _ = Xc ω x r + _; rw [hω]
          | inr f => exact ae_of_all P fun _ => rfl
      have hEvL : ((fun ω => toPath (pairL ω)) ⁻¹' cylinder s S) =ᵐ[P.withDensity density]
          ((fun ω c => testCircleCoordinate X Xc r c ω) ⁻¹' cylinder s S) :=
        (withDensity_absolutelyContinuous P density).ae_le <| hVecL.mono fun ω hω => by
          simp only [Set.mem_preimage, mem_cylinder]; rw [show s.restrict (toPath (pairL ω)) = s.restrict _ from funext hω]
      have hEvR : ((fun ω => toPath (pairR ω)) ⁻¹' cylinder s S) =ᵐ[P]
          ((fun ω c => testCircleCoordinate X Xc r c ω +
            t * gaussianCovariance P (fun ω' => testCircleCoordinate X Xc r c ω') L) ⁻¹' cylinder s S) :=
        hVecR.mono fun ω hω => by
          simp only [Set.mem_preimage, mem_cylinder]; rw [show s.restrict (toPath (pairR ω)) = s.restrict _ from funext hω]
      have hLcyl := congrArg (fun m : Measure (ℂ ⊕ TestFn → ℝ) => m (cylinder s S)) hLaw
      rw [Measure.map_apply hEvalOrig hS.cylinder, Measure.map_apply hEvalShift hS.cylinder] at hLcyl
      rw [Measure.map_apply hpairL hA, Measure.map_apply hpairR hA]
      exact (measure_congr hEvL).trans (hLcyl.trans (measure_congr hEvR).symm)
  have hObs : Measurable (fun q : (TestFn → ℝ) × C(ℂ, ℝ) => H q.1 (continuousCircleCutoffMeasure V γ q.2)) :=
    hH.comp (measurable_fst.prodMk ((continuousCircleCutoffMeasure_measurable V
      (measurable_circleVariance P Xc r (hXc.1 r)) γ).comp measurable_snd))
  have hInt := congrArg (fun m : Measure ((TestFn → ℝ) × C(ℂ, ℝ)) => ∫⁻ q, H q.1 (continuousCircleCutoffMeasure V γ q.2) ∂m) hpairEq
  rw [lintegral_map hObs hpairL, lintegral_map hObs hpairR] at hInt
  exact hInt

end DOZZ.Proofs
