/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.AdmissibleCircleFiniteMass
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Projective

@[expose] public noncomputable section

namespace DOZZ.Proofs

open MeasurableSpace MeasureTheory _root_.ProbabilityTheory
open scoped _root_.ENNReal

/-! A law bridge from test evaluations and a measurable continuous circle profile to their
joint product law. -/

abbrev RootedPair := (TestFn → ℝ) × C(ℂ, ℝ)

def rootedPairPath (q : RootedPair) : ℂ ⊕ TestFn → ℝ := fun i =>
  match i with
  | Sum.inl x => q.2 x
  | Sum.inr f => q.1 f

def continuousCircleProfileShift {Ω : Type*} (Z : Ω → C(ℂ, ℝ))
    (v : ℂ → ℝ) (hv : Continuous v) (t : ℝ) : Ω → C(ℂ, ℝ) := fun ω =>
  ⟨fun x => Z ω x + t * v x, (Z ω).continuous.add (continuous_const.mul hv)⟩

/-- The cutoff chaos associated with a continuous circle profile and a fixed variance function. -/
def continuousCircleCutoffMeasure (V : ℂ → ℝ) (γ : ℝ)
    (F : C(ℂ, ℝ)) : Measure ℂ :=
  volume.withDensity (fun x => ENNReal.ofReal
    (Real.exp (γ * F x - γ ^ 2 / 2 * V x) * normPlus x ^ (-4 : ℝ)))

/-- Fubini turns the coordinatewise-a.e. agreement of a continuous modification with the circle
witness into equality of their cutoff measures almost surely. -/
theorem continuousCircleCutoffMeasure_ae_eq_regularizedGMC
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (Z : Ω → C(ℂ, ℝ)) (hZ : Measurable Z)
    (hZae : ∀ x, (Z · x) =ᵐ[P] (Xc · x r)) :
    (fun ω => continuousCircleCutoffMeasure
      (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) γ (Z ω)) =ᵐ[P]
      fun ω => regularizedGMC P Xc γ r ω := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  let V : ℂ → ℝ := fun x => ∫ ω', Xc ω' x r ^ 2 ∂P
  let profileDensity : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Z p.1 p.2 - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))
  let rawDensity : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))
  have hProfileEval : Measurable (fun p : Ω × ℂ => Z p.1 p.2) := by
    exact (continuous_eval.measurable).comp (Measurable.prodMk (hZ.comp measurable_fst) measurable_snd)
  have hEqSet :=
    measurableSet_eq_fun hProfileEval (hXc.1 r)
  have hCurr :=
    (Measure.ae_ae_comm hEqSet).2 (ae_of_all volume hZae)
  have hDensityProd : profileDensity =ᵐ[P.prod volume] rawDensity := by
    filter_upwards [((Measure.ae_prod_iff_ae_ae hEqSet).2 hCurr)] with p hp
    simp [profileDensity, rawDensity, V, hp]
  filter_upwards [(Measure.ae_ae_of_ae_prod hDensityProd)] with ω hω
  have hMeasure := withDensity_congr_ae hω
  assumption

/-- A continuous profile shift multiplies its cutoff measure by the exponential of the shifted
profile. The equality is stated against the original circle witness and uses Fubini for the
coordinatewise-a.e. profile agreement. -/
theorem continuousCircleCutoffMeasure_shift_ae_eq_regularizedGMC_withDensity
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r t : ℝ) (Z : Ω → C(ℂ, ℝ)) (hZ : Measurable Z)
    (hZae : ∀ x, (Z · x) =ᵐ[P] (Xc · x r))
    (v : ℂ → ℝ) (hv : Continuous v) :
    (fun ω => continuousCircleCutoffMeasure
      (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) γ
      (continuousCircleProfileShift Z v hv t ω)) =ᵐ[P]
      fun ω => (regularizedGMC P Xc γ r ω).withDensity
        (fun x => ENNReal.ofReal (Real.exp (γ * t * v x))) := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  let V : ℂ → ℝ := fun x => ∫ ω', Xc ω' x r ^ 2 ∂P
  let Zshift : Ω → C(ℂ, ℝ) := continuousCircleProfileShift Z v hv t
  let shiftDensity : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Zshift p.1 p.2 - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))
  let rawDensity : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))
  let insertWeight : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (γ * t * v x))
  have hEqSet :=
    measurableSet_eq_fun ((continuous_eval.measurable).comp
      (Measurable.prodMk (hZ.comp measurable_fst) measurable_snd)) (hXc.1 r)
  have hCurr : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, Z ω x = Xc ω x r :=
    (Measure.ae_ae_comm hEqSet).2 (ae_of_all volume hZae)
  have hEqProd : ∀ᵐ p ∂P.prod volume, Z p.1 p.2 = Xc p.1 p.2 r :=
    (Measure.ae_prod_iff_ae_ae hEqSet).2 hCurr
  have hDensityProd : shiftDensity =ᵐ[P.prod volume]
      fun p => rawDensity p * insertWeight p.2 := by
    filter_upwards [hEqProd] with p hp
    have hExp : Real.exp (γ * Zshift p.1 p.2 - γ ^ 2 / 2 * V p.2) =
        Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) *
          Real.exp (γ * t * v p.2) := by
      conv_lhs => arg 1; equals (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) + γ * t * v p.2 =>
        conv_lhs => lhs; rhs; equals Z p.1 _ + t * v p.2 => rfl
        rw [hp]
        ring
      rw [Real.exp_add]
    have hw : 0 ≤ normPlus p.2 ^ (-4 : ℝ) :=
      Real.rpow_nonneg (le_of_lt (by unfold normPlus; positivity)) _
    have hbase : 0 ≤ Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) *
        normPlus p.2 ^ (-4 : ℝ) := mul_nonneg (Real.exp_nonneg _) hw
    simp only [shiftDensity, rawDensity, insertWeight, hExp]
    refine Eq.trans ?_ (ENNReal.ofReal_mul hbase)
    ring
  have hDensityAE := Measure.ae_ae_of_ae_prod hDensityProd
  have hV : Measurable V := by
    let q : ℂ → Ω → ℝ := fun x ω' => Xc ω' x r ^ 2
    have hq : Measurable (Function.uncurry q) := by
      have hbase :=
        (hXc.1 r).comp measurable_swap
      have hEq : (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2) =
          fun p => Xc p.2 p.1 r * Xc p.2 p.1 r := by
        funext p
        ring
      change Measurable (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2)
      exact hEq ▸ hbase.mul hbase
    exact hq.stronglyMeasurable.integral_prod_right.measurable
  have hrawMeas (ω : Ω) : Measurable (fun x => rawDensity (ω, x)) := by
    have hfield : Measurable (Xc ω · r) :=
      (hXc.1 r).comp (Measurable.prodMk measurable_const measurable_id)
    have hvariance : Measurable V := hV
    have hnorm : Measurable normPlus := by
      exact measurable_const.max measurable_norm
    dsimp [rawDensity]
    fun_prop
  have hweightMeas : Measurable insertWeight := by
    fun_prop
  filter_upwards [hDensityAE] with ω hω
  rw [continuousCircleCutoffMeasure]
  conv_rhs => lhs; equals volume.withDensity (fun x => rawDensity (ω, x)) => rfl
  conv_rhs => equals volume.withDensity ((fun x => rawDensity (ω, x)) * insertWeight) =>
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      setLIntegral_withDensity_eq_setLIntegral_mul volume (hrawMeas ω) hweightMeas hs]
  exact withDensity_congr_ae hω

theorem rootedPairPath_measurableSpace_comap :
    MeasurableSpace.comap rootedPairPath MeasurableSpace.pi =
      MeasurableSpace.prod inferInstance
        (borel C(ℂ, ℝ)) := by
  rw [MeasurableSpace.comap_process_pi, iSup_sum]
  change _ = MeasurableSpace.comap Prod.fst
      inferInstance ⊔
    MeasurableSpace.comap Prod.snd (borel _)
  simp [rootedPairPath, ← (inferInstance : BorelSpace C(ℂ, ℝ)).measurable_eq]
  simp [MeasurableSpace.pi, ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def, sup_comm]

theorem measurable_rootedPairPath : Measurable rootedPairPath := by
  rw [measurable_pi_iff]
  intro i
  cases i with
  | inl x => exact (ContinuousMap.measurable_eval x).comp measurable_snd
  | inr f => exact (measurable_pi_apply f).comp measurable_fst

private theorem rootedPair_cylinder_generates :
    MeasurableSpace.generateFrom (Set.image (fun s => rootedPairPath ⁻¹' s)
      (MeasureTheory.measurableCylinders (fun _ => ℝ))) =
    (inferInstance : MeasurableSpace RootedPair) := by
  rw [← MeasurableSpace.comap_generateFrom,
    MeasureTheory.generateFrom_measurableCylinders,
    rootedPairPath_measurableSpace_comap]
  rfl

private theorem rootedPair_cylinders_piSystem :
    IsPiSystem (Set.image (fun s => rootedPairPath ⁻¹' s)
      (MeasureTheory.measurableCylinders (fun _ => ℝ))) := by
  rintro A ⟨A', hA', rfl⟩ B ⟨B', hB', rfl⟩ hne
  refine ⟨A' ∩ B',
    (MeasureTheory.isPiSystem_measurableCylinders
     ) A' hA' B' hB' (by
        obtain ⟨q, hq⟩ := hne
        exact ⟨rootedPairPath q, hq⟩), ?_⟩
  simp

/-- The test field and a continuous circle profile have the joint law induced by the full
test/circle process law, provided the profile agrees coordinatewise almost surely with the
circle-average witness. The proof uses finite cylinders, so no common null set over all roots is
needed. -/
theorem equatorGFF_tilted_test_continuousCircle_pair_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (r t : ℝ) (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L)
    (Z : Ω → C(ℂ, ℝ)) (hZ : Measurable Z)
    (hZae : ∀ x, (Z · x) =ᵐ[P] (Xc · x r))
    (hcovCont : Continuous (fun x =>
      gaussianCovariance P (fun ω => Xc ω x r) L)) :
    Measure.map (fun ω => ((fun f => X ω f), Z ω))
        (P.withDensity (fun ω => ENNReal.ofReal (Real.exp
          (t * L ω - t ^ 2 / 2 * gaussianVariance P L))) : Measure Ω) =
      Measure.map (fun ω =>
        ((fun f => X ω f + t * gaussianCovariance P (fun ω' => X ω' f) L),
          continuousCircleProfileShift Z (fun x => gaussianCovariance P
            (fun ω' => Xc ω' x r) L) hcovCont t ω)) P := by
  classical
  let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp
    (t * L ω - t ^ 2 / 2 * gaussianVariance P L))
  let field : Ω → TestFn → ℝ := fun ω f => X ω f
  let covCircle : ℂ → ℝ := fun x =>
    gaussianCovariance P (fun ω => Xc ω x r) L
  let Zshift :=
    continuousCircleProfileShift Z covCircle hcovCont t
  let fieldShift : Ω → TestFn → ℝ := fun ω f => X ω f + t * (fun f =>
    gaussianCovariance P (fun ω => X ω f) L) f
  let pairLeft : Ω → RootedPair := fun ω => (field ω, Z ω)
  let pairRight : Ω → RootedPair := fun ω => (fieldShift ω, Zshift ω)
  let evalOrig : Ω → ℂ ⊕ TestFn → ℝ := fun ω c =>
    testCircleCoordinate X Xc r c ω
  let evalShift : Ω → ℂ ⊕ TestFn → ℝ := fun ω c => evalOrig ω c +
    t * gaussianCovariance P (fun ω' => evalOrig ω' c) L
  let evalProfile : Ω → ℂ ⊕ TestFn → ℝ := fun ω => rootedPairPath (pairLeft ω)
  let evalProfileShift : Ω → ℂ ⊕ TestFn → ℝ := fun ω => rootedPairPath (pairRight ω)
  have hfield : Measurable field := by
    rw [measurable_pi_iff]
    exact fun f => (hX.2 f).1
  have hfieldShift : Measurable fieldShift := by
    rw [measurable_pi_iff]
    intro f
    exact ((hX.2 f).1).add measurable_const
  have hZshift : Measurable Zshift := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact ((ContinuousMap.measurable_eval x).comp hZ).add measurable_const
  have hpairLeft := Measurable.prodMk hfield hZ
  have hpairRight := Measurable.prodMk hfieldShift hZshift
  have hEvalOrig : Measurable evalOrig := by
    rw [measurable_pi_iff]
    intro c
    cases c with
    | inl x => exact (hXc.1 r).comp (measurable_id.prodMk measurable_const)
    | inr f => exact (hX.2 f).1
  have hEvalShift : Measurable evalShift := by
    rw [measurable_pi_iff]
    intro c
    exact (measurable_pi_iff.mp hEvalOrig c).add measurable_const
  have hLaw := id (equatorGFF_tilted_test_circle_law P X hX Xc hXc r t L hL)
  let μ := Measure.map pairLeft (P.withDensity density)
  let ν := Measure.map pairRight P
  have hCylinder (s : Finset (ℂ ⊕ TestFn)) (S : Set (∀ i : s, ℝ))
      (hS : MeasurableSet S) :
      μ (rootedPairPath ⁻¹' MeasureTheory.cylinder s S) =
        ν (rootedPairPath ⁻¹' MeasureTheory.cylinder s S) := by
    have hA :=
      (hS.cylinder).preimage measurable_rootedPairPath
    have hVectorLeft :
        (fun ω => fun (i : s) => evalProfile ω i) =ᵐ[P]
          fun ω => fun i => evalOrig ω i := by
      unfold Filter.EventuallyEq
      simp only [funext_iff]
      rw [ae_all_iff]
      intro i
      cases i with
      | mk i hi =>
          cases i with
          | inl x =>
              exact hZae x
          | inr f => exact ae_of_all P (fun _ => rfl)
    have hEventLeft :
        (evalProfile ⁻¹' MeasureTheory.cylinder s S) =ᵐ[P]
          (evalOrig ⁻¹' MeasureTheory.cylinder s S) := by
      filter_upwards [hVectorLeft] with ω hω
      have hrestrict : s.restrict (evalProfile ω) = s.restrict (evalOrig ω) := by
        funext i
        exact congrFun hω i
      simp [Set.mem_preimage, MeasureTheory.mem_cylinder, hrestrict]
    have hVectorRight :
        (fun ω => fun (i : s) => evalProfileShift ω i) =ᵐ[P]
          fun ω => fun i => evalShift ω i := by
      unfold Filter.EventuallyEq
      simp only [funext_iff]
      rw [ae_all_iff]
      intro i
      cases i with
      | mk i hi =>
          cases i with
          | inl x =>
              filter_upwards [hZae x] with ω hω
              change Z ω x + t * covCircle x = Xc ω x r + t * covCircle x
              rw [hω]
          | inr f =>
              exact ae_of_all P (fun ω => by
                rfl)
    calc
      μ (rootedPairPath ⁻¹' MeasureTheory.cylinder s S) =
          (P.withDensity density) (evalProfile ⁻¹' MeasureTheory.cylinder s S) := by
            rw [Measure.map_apply hpairLeft hA]
            rfl
      _ = (P.withDensity density) (evalOrig ⁻¹' MeasureTheory.cylinder s S) :=
            measure_congr ((withDensity_absolutelyContinuous P density).ae_le hEventLeft)
      _ = P (evalShift ⁻¹' MeasureTheory.cylinder s S) := by
            have h := congrArg (· (MeasureTheory.cylinder s S)) hLaw
            rw [Measure.map_apply hEvalOrig hS.cylinder,
              Measure.map_apply hEvalShift hS.cylinder] at h
            exact h
      _ = P (evalProfileShift ⁻¹' MeasureTheory.cylinder s S) :=
            (measure_congr (by
              filter_upwards [hVectorRight] with ω hω
              simp only [Set.mem_preimage, MeasureTheory.mem_cylinder]
              conv_lhs => arg 2; equals s.restrict (evalShift ω) =>
                funext i
                exact congrFun hω i)).symm
    rw [Measure.map_apply hpairRight hA]
    rfl
  have hμUniv : μ Set.univ = 1 := by
    trans (P.withDensity density) Set.univ
    · rw [← congrArg (fun A : Set Ω => (P.withDensity density) A) Set.preimage_univ]
      exact Measure.map_apply hpairLeft MeasurableSet.univ
    refine Eq.trans ?_ hX.1.measure_univ
    have h := congrArg (· Set.univ) hLaw
    rw [Measure.map_apply hEvalOrig MeasurableSet.univ,
      Measure.map_apply hEvalShift MeasurableSet.univ] at h
    exact h
  exact @ext_of_generate_finite RootedPair _ μ ν (Set.image
    (fun A => rootedPairPath ⁻¹' A)
    (MeasureTheory.measurableCylinders _))
    rootedPair_cylinder_generates.symm
    rootedPair_cylinders_piSystem ⟨by simp [hμUniv]⟩ (by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := hA
      obtain ⟨s, S, hS, rfl⟩ :=
        (MeasureTheory.mem_measurableCylinders B).mp hB
      exact hCylinder s S hS) (by rw [hμUniv, show ν Set.univ = 1 by
                                    dsimp [ν]
                                    exact Measure.map_apply hpairRight MeasurableSet.univ ▸ hX.1.measure_univ])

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
    (hZae : ∀ x, (Z · x) =ᵐ[P] (Xc · x r))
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
  have hV : Measurable V := by
    let q : ℂ → Ω → ℝ := fun x ω' => Xc ω' x r ^ 2
    have hq : Measurable (Function.uncurry q) := by
      have hbase :=
        (hXc.1 r).comp measurable_swap
      have hEq : (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2) =
          fun p => Xc p.2 p.1 r * Xc p.2 p.1 r := by
        funext p
        ring
      change Measurable (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2)
      exact hEq ▸ hbase.mul hbase
    exact hq.stronglyMeasurable.integral_prod_right.measurable
  let cutoff : C(ℂ, ℝ) → Measure ℂ := continuousCircleCutoffMeasure V γ
  have hcutoff : Measurable cutoff :=
    continuousCircleCutoffMeasure_measurable V hV γ
  let cutoffPair : RootedPair → (TestFn → ℝ) × Measure ℂ := fun q => (q.1, cutoff q.2)
  have hcutoffPair : Measurable cutoffPair :=
    Measurable.prodMk measurable_fst (hcutoff.comp measurable_snd)
  have hObs : Measurable (fun q : RootedPair => H q.1 (cutoff q.2)) :=
    hH.comp hcutoffPair
  let field : Ω → TestFn → ℝ := fun ω f => X ω f
  let covField : TestFn → ℝ := fun f =>
    gaussianCovariance P (fun ω => X ω f) L
  let covCircle : ℂ → ℝ := fun x =>
    gaussianCovariance P (fun ω => Xc ω x r) L
  let Zshift : Ω → C(ℂ, ℝ) := continuousCircleProfileShift Z covCircle hcovCont t
  let fieldShift : Ω → TestFn → ℝ := fun ω f => X ω f + t * covField f
  let pairLeft : Ω → RootedPair := fun ω => (field ω, Z ω)
  let pairRight : Ω → RootedPair := fun ω => (fieldShift ω, Zshift ω)
  have hpairLeft : Measurable pairLeft := by
    exact Measurable.prodMk (by
      rw [measurable_pi_iff]
      exact fun f => (hX.2 f).1) hZ
  have hpairRight : Measurable pairRight := by
    have hfield : Measurable fieldShift := by
      rw [measurable_pi_iff]
      intro f
      exact ((hX.2 f).1).add measurable_const
    have hZshift : Measurable Zshift := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro x
      exact ((ContinuousMap.measurable_eval x).comp hZ).add measurable_const
    exact Measurable.prodMk hfield hZshift
  have hpair := equatorGFF_tilted_test_continuousCircle_pair_law
    P X hX Xc hXc r t L hL Z hZ hZae hcovCont
  have hIntegral := congrArg (fun μ =>
    ∫⁻ q, H q.1 (cutoff q.2) ∂μ) hpair
  rw [lintegral_map hObs hpairLeft, lintegral_map hObs hpairRight] at hIntegral
  assumption

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Joint finite-cutoff transport under a single regularized vertex insertion. -/

/-- Tilting by a circle insertion transports jointly the test field and the finite-cutoff chaos.
The proof passes through a measurable continuous circle profile, then uses Fubini to identify
both the original and shifted cutoff measures with those defined from the supplied witness. -/
theorem regularizedGMC_joint_circle_tilt
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (u : ℂ)
    (H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H q.1 q.2)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * Xc ω u r - γ ^ 2 / 2 *
        ∫ ω', Xc ω' u r ^ 2 ∂P)) *
        H (fun f => X ω f) (regularizedGMC P Xc γ r ω) ∂P) =
      ∫⁻ ω, H (fun f => X ω f + γ * circleCross u r f)
        ((regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal
          (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r)
            (fun ω' => γ * Xc ω' u r))))) ∂P := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  let L := (γ * Xc · u r)
  let V : ℂ → ℝ := fun x => ∫ ω', Xc ω' x r ^ 2 ∂P
  let wick : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (γ * Xc ω u r - γ ^ 2 / 2 * V u))
  let field : Ω → TestFn → ℝ := fun ω f => X ω f
  let fieldShift : Ω → TestFn → ℝ := fun ω f => X ω f + γ * circleCross u r f
  let covCircle : ℂ → ℝ := fun x =>
    gaussianCovariance P (fun ω' => Xc ω' x r) L
  have hL : IsGaussianL2Limit P X L := by
    simpa [L] using
      (circleAverage_sum_isGaussianL2Limit P X hX Xc hXc
        (fun _ : Fin 1 => γ) (fun _ => u) r)
  have hcovCont : Continuous covCircle := by
    exact continuous_gaussianCovariance_circle_of_IsGaussianL2Limit
      P X hX Xc hXc L hL r
  have hVariance : gaussianVariance P L = γ ^ 2 * V u := by
    rw [gaussianVariance, gaussianCovariance]
    calc
      (∫ ω, (γ * Xc ω u r) * (γ * Xc ω u r) ∂P) =
          ∫ ω, γ ^ 2 * Xc ω u r ^ 2 ∂P := by
            ring
      _ = γ ^ 2 * ∫ ω, Xc ω u r ^ 2 ∂P := integral_const_mul _ _
      _ = γ ^ 2 * V u := rfl
  have hfieldCov (f : TestFn) :
      gaussianCovariance P (fun ω' => X ω' f) L = γ * circleCross u r f := by
    calc
      gaussianCovariance P (fun ω' => X ω' f) L =
          γ * gaussianCovariance P (fun ω' => X ω' f) (fun ω' => Xc ω' u r) := by
            rw [gaussianCovariance, gaussianCovariance, ← integral_const_mul _ _]
            grind
      _ = γ * circleCross u r f := by
            rw [isCircleAverage_cross_covariance P X hX Xc hXc]
  obtain ⟨Z, hZcoord, hZae, hZmeas⟩ :=
    exists_measurable_continuousCircleProfile P X hX Xc hXc r
  let Hroot : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := H
  have hHroot : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => Hroot q.1 q.2) := hH
  have hTransport := equatorGFF_tilted_test_continuousCircle_cutoff_lintegral
    P X hX Xc hXc r 1 γ L hL Z hZmeas hZae hcovCont Hroot hHroot
  have hProfileAE := continuousCircleCutoffMeasure_ae_eq_regularizedGMC
    P X hX Xc hXc γ r Z hZmeas hZae
  have hProfileShiftAE := continuousCircleCutoffMeasure_shift_ae_eq_regularizedGMC_withDensity
    P X hX Xc hXc γ r 1 Z hZmeas hZae covCircle hcovCont
  have hProfileUnderWick :=
    (withDensity_absolutelyContinuous P wick).ae_le hProfileAE
  have hleftProfile :
      (∫⁻ ω, H (fun f => X ω f)
        (continuousCircleCutoffMeasure V γ (Z ω)) ∂P.withDensity wick) =
      ∫⁻ ω, H (fun f => X ω f) (regularizedGMC P Xc γ r ω) ∂P.withDensity wick := by
    apply lintegral_congr_ae
    filter_upwards [hProfileUnderWick] with ω hω
    rw [hω]
  have hfieldMeas : Measurable field := by
    rw [measurable_pi_iff]
    exact fun f => (hX.2 f).1
  have hregMeas :=
    regularizedGMC_measurable P X hX Xc hXc γ r
  have hHrawMeas : Measurable (fun ω => H (field ω) (regularizedGMC P Xc γ r ω)) :=
    hH.comp (Measurable.prodMk hfieldMeas hregMeas)
  calc
    _ = ∫⁻ ω, H (fun f => X ω f) (regularizedGMC P Xc γ r ω) ∂P.withDensity wick := by
          symm
          rw [lintegral_withDensity_eq_lintegral_mul P (by
            dsimp [wick]
            have hxcu : Measurable (fun ω : Ω => Xc ω u r) :=
              (hXc.1 r).comp (Measurable.prodMk measurable_id measurable_const)
            fun_prop) hHrawMeas]
          rfl
    _ = ∫⁻ ω, H (X ω)
          (continuousCircleCutoffMeasure V γ (Z ω)) ∂P.withDensity wick := hleftProfile.symm
    _ = ∫⁻ ω, H (fun f => X ω f)
          (continuousCircleCutoffMeasure V γ (Z ω)) ∂P.withDensity
            (fun ω => ENNReal.ofReal (Real.exp
              (1 * L ω - 1 ^ 2 / 2 * gaussianVariance P L))) := by
          conv_rhs => arg 1; equals P.withDensity wick =>
            apply withDensity_congr_ae
            apply ae_of_all P
            intro ω
            simp [hVariance, wick, L]
            ring_nf
    _ = ∫⁻ ω, Hroot
          (fun f => X ω f + 1 * gaussianCovariance P (fun ω' => X ω' f) L)
          (continuousCircleCutoffMeasure V γ
            (continuousCircleProfileShift Z covCircle hcovCont 1 ω)) ∂P := by assumption
  apply lintegral_congr_ae
  filter_upwards [hProfileShiftAE] with ω hω
  rw [hω]
  simp only [mul_one]
  congr 1
  funext f
  simp [hfieldCov f, fieldShift]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped BoundedContinuousFunction Distributions _root_.ENNReal _root_.NNReal

/-! Measurable factorization inputs for the general GMC Cameron--Martin identity. -/

/-- A bounded-continuous test integral of an `IsGMCOf` limit has a raw-measurable version when its
cutoff random measures are raw-measurable. The version is the limit of measurable proxies for a
subsequence of cutoff integrals. -/
theorem equatorGFF_GMC_testIntegral_raw_measurable_version
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (M : Ω → Measure ℂ)
    (hconv : ∀ f : BoundedContinuousFunction ℂ ℝ,
      TendstoInMeasure P
        (fun r ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) atTop
        (fun ω => ∫ x, f x ∂M ω))
    (hCut : ∀ r,
      Measurable[equatorGFFRawDistributionSigma X]
        (fun ω => regularizedGMC P Xc γ r ω))
    (f : BoundedContinuousFunction ℂ ℝ) :
    ∃ g : Ω → ℝ,
      Measurable[equatorGFFRawDistributionSigma X] g ∧
      (fun ω => ∫ x, f x ∂M ω) =ᵐ[P] g := by
  obtain ⟨ns, hns, hnsAE⟩ := ((hconv f).comp tendsto_natCast_atTop_atTop).exists_seq_tendsto_ae
  have hseq : ∀ n, ∃ g : Ω → ℝ,
      Measurable[equatorGFFRawDistributionSigma X] g ∧
      (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ (ns n : ℝ) ω) =ᵐ[P] g := by
    have regularized_testIntegral_raw_measurable_proxy (γ r : ℝ)
        (f : BoundedContinuousFunction ℂ ℝ)
        (hμ : Measurable[equatorGFFRawDistributionSigma X]
          (fun ω => regularizedGMC P Xc γ r ω)) :
        ∃ g : Ω → ℝ,
          Measurable[equatorGFFRawDistributionSigma X] g ∧
          (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) =ᵐ[P] g := by
      let μ : Ω → Measure ℂ := fun ω => regularizedGMC P Xc γ r ω
      let pos : Ω → ℝ≥0∞ := fun ω =>
        ∫⁻ x, f.nnrealPart x ∂μ ω
      let neg : Ω → ℝ≥0∞ := fun ω =>
        ∫⁻ x, (-f).nnrealPart x ∂μ ω
      have hpos := (Measure.measurable_lintegral
        (BoundedContinuousFunction.measurable_coe_ennreal_comp f.nnrealPart)).comp hμ
      have hneg := (Measure.measurable_lintegral
        (BoundedContinuousFunction.measurable_coe_ennreal_comp (-f).nnrealPart)).comp hμ
      have hproxy : Measurable[equatorGFFRawDistributionSigma X]
          (fun ω => (pos ω).toReal - (neg ω).toReal) := by
        fun_prop
      have heq :
          (fun ω => ∫ x, f x ∂μ ω) =ᵐ[P]
            fun ω => (pos ω).toReal - (neg ω).toReal := by
        filter_upwards [(regularizedGMC_finite_ae P X hX Xc hXc γ r)] with ω hω
        rw [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub (μ := μ ω) f,
          ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral f.nnrealPart (μ ω),
          ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral (-f).nnrealPart (μ ω)]
      grind
    intro n
    exact regularized_testIntegral_raw_measurable_proxy γ _ f
      (hCut _)
  choose g hgmeas hgae using hseq
  let gLim : Ω → ℝ := fun ω => limUnder atTop (g · ω)
  have hgLim : Measurable[equatorGFFRawDistributionSigma X] gLim := by
    let : MeasurableSpace Ω := equatorGFFRawDistributionSigma X
    exact (StronglyMeasurable.limUnder
      (fun n => (hgmeas n).stronglyMeasurable)).measurable
  have hEq : (fun ω => ∫ x, f x ∂M ω) =ᵐ[P] gLim := by
    filter_upwards [hnsAE, (ae_all_iff.mpr hgae)] with ω hω hωeq
    exact (hω.congr' (Filter.Eventually.of_forall hωeq)).limUnder_eq.symm
  grind

/-! Raw-field measurable circle cutoffs and scalar versions of their GMC limits. -/

/-- A canonical circle witness with raw-joint measurability at each fixed radius. -/
theorem exists_raw_equatorGFF_circle_average_witness
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (X : Ω → Distr) (hX : IsEquatorGFF P X) :
    ∃ Xc : Ω → ℂ → ℝ → ℝ, IsCircleAverage P X Xc ∧
      ∀ r, Measurable[(equatorGFFRawDistributionSigma X).prod (borel ℂ)]
        (fun p : Ω × ℂ => Xc p.1 p.2 r) := by
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨f, W, Y, hgap, hcross, hW, hY, hproc, hmean, hcov⟩ :=
    exists_equatorGFF_circle_L2_geometry X hX
  have hmeas (p : ℂ × ℝ) := (hY p).2.1
  have hmem (p : ℂ × ℝ) := (hY p).2.2.1
  have hmod (r : ℝ) := exists_continuous_circleL2_modification_at_radius
    Y hmeas hmem hproc hmean hcov r
  choose Z hZmeas hZcont hZeq using hmod
  have hjoint (r : ℝ) := exists_raw_joint_continuous_modification P
    (equatorGFFRawDistributionSigma X)
    (fun ω x => Z r x ω) (ae_of_all P (hZcont r))
    (fun x => ⟨Y (x, r), (hY (x, r)).1, (hZeq r x).symm⟩)
  choose G hGjoint hGae using hjoint
  let Xc : Ω → ℂ → ℝ → ℝ := fun ω x r => G r ω x
  have hm0 := (measurable_pi_iff.mpr (fun g => (hX.2 g).1)).comap_le
  have hmeasXc (r : ℝ) :=
    (hGjoint r).mono (sup_le_sup (MeasurableSpace.comap_mono hm0) le_rfl) le_rfl
  have hXcY (x : ℂ) (r : ℝ) : (Xc · x r) =ᵐ[P] Y (x, r) := by
    filter_upwards [hGae r, hZeq r x] with ω hG hZ
    exact (hG x).trans hZ
  refine ⟨Xc, ?_, hGjoint⟩
  refine ⟨hmeasXc, fun x r => ?_, ?_⟩
  · exact MemLp.ae_eq (hXcY x r).symm (hmem _)
  · intro x r g hg
    let p := (x, r)
    exact tendsto_eLpNorm_sub_of_L2_versions P (fun n =>
      (equatorGFF_test_memLp X hX (g n)).toLp (fun ω => X ω (g n))) (W p)
      (fun n ω => X ω (g n)) (Xc · x r)
      (fun n => (equatorGFF_test_memLp X hX (g n)).coeFn_toLp.symm)
      ((hXcY x r).trans (hY p).2.2.2.1) (equatorGFF_testL2_tendsto_to_circle_limit X hX x r
        (f p) (hgap p) (W p) (hW p) g hg)

/-- Raw-joint measurability of a circle field makes each cutoff measure raw measurable. -/
theorem regularizedGMC_raw_measurable_of_joint
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (hRaw : Measurable[(equatorGFFRawDistributionSigma X).prod (borel ℂ)]
      (fun p : Ω × ℂ => Xc p.1 p.2 r)) :
    Measurable[equatorGFFRawDistributionSigma X]
      (fun ω => regularizedGMC P Xc γ r ω) := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  have hVmeas : Measurable (fun x => ∫ ω, Xc ω x r ^ 2 ∂P) := by
    let q : ℂ → Ω → ℝ := fun x ω => Xc ω x r ^ 2
    have hq : Measurable (Function.uncurry q) := by
      have hbase : Measurable (fun p : ℂ × Ω => Xc p.2 p.1 r) :=
        (hXc.1 r).comp measurable_swap
      have hEq : (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2) =
          fun p => Xc p.2 p.1 r * Xc p.2 p.1 r := by
        funext p
        ring
      change Measurable (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2)
      exact hEq ▸ hbase.mul hbase
    exact hq.stronglyMeasurable.integral_prod_right.measurable
  let V : ℂ → ℝ := fun x => ∫ ω, Xc ω x r ^ 2 ∂P
  have hVmeas' : Measurable V := by assumption
  have hnormPlus : Measurable normPlus := by
    exact measurable_const.max measurable_norm
  let density : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))
  have hdensity : Measurable[(equatorGFFRawDistributionSigma X).prod (borel ℂ)] density := by
    have hfield : Measurable[(equatorGFFRawDistributionSigma X).prod (borel ℂ)]
        (fun p : Ω × ℂ => Xc p.1 p.2 r) := hRaw
    have hnorm : Measurable[(equatorGFFRawDistributionSigma X).prod (borel ℂ)]
        (fun p : Ω × ℂ => normPlus p.2) := hnormPlus.comp measurable_snd
    have hvariance : Measurable[(equatorGFFRawDistributionSigma X).prod (borel ℂ)]
        (fun p : Ω × ℂ => V p.2) := hVmeas'.comp measurable_snd
    dsimp [density]
    have hExponent : Measurable[(equatorGFFRawDistributionSigma X).prod (borel ℂ)]
        (fun p : Ω × ℂ => γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) := by
      conv => rhs; change ((fun p : Ω × ℂ => γ * Xc p.1 p.2 r) - fun p => γ ^ 2 / 2 * V p.2)
      simpa [mul_comm] using (hfield.const_mul γ).sub (hvariance.const_mul _)
    have hWeight : Measurable[(equatorGFFRawDistributionSigma X).prod (borel ℂ)]
        (fun p : Ω × ℂ => normPlus p.2 ^ (-4 : ℝ)) := by fun_prop
    exact ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp hExponent).mul hWeight)
  refine @Measure.measurable_of_measurable_coe ℂ Ω _
    (equatorGFFRawDistributionSigma X) (regularizedGMC P Xc γ r) ?_
  intro A hA
  let G : Ω × ℂ → ℝ≥0∞ := fun p => if p.2 ∈ A then density p else 0
  have hG : Measurable[(equatorGFFRawDistributionSigma X).prod (borel ℂ)] G :=
    Measurable.ite (hA.preimage measurable_snd) hdensity measurable_const
  have hsection (ω : Ω) :
      (∫⁻ x in A, density (ω, x) ∂volume) = ∫⁻ x, G (ω, x) ∂volume := by
    rw [← lintegral_indicator hA]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ A <;> simp [G, hx]
  conv => rhs; equals fun ω => ∫⁻ x, G (ω, x) ∂volume =>
    funext ω
    change (volume.withDensity (fun x => ENNReal.ofReal
      (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) * normPlus x ^ (-4 : ℝ))) A) = _
    rw [withDensity_apply _ hA]
    exact hsection ω
  fun_prop

/-- Every bounded-continuous test integral of an `IsGMCOf` limit has a raw-measurable proxy. -/
theorem equatorGFF_GMC_testIntegral_raw_measurable_version_of_IsGMCOf
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (f : BoundedContinuousFunction ℂ ℝ) :
    ∃ g : Ω → ℝ,
      Measurable[equatorGFFRawDistributionSigma X] g ∧
      (fun ω => ∫ x, f x ∂M ω) =ᵐ[P] g := by
  rcases hM with ⟨_, XcOld, hXcOld, hconvOld⟩
  obtain ⟨Xc, hXc, hRaw⟩ := exists_raw_equatorGFF_circle_average_witness X hX
  have hCut (r : ℝ) :=
    regularizedGMC_raw_measurable_of_joint P X hX Xc hXc γ r (hRaw r)
  refine equatorGFF_GMC_testIntegral_raw_measurable_version
    P X hX γ Xc hXc M ?_ hCut f
  intro f
  have hEq (r : ℝ) :
      (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) =ᵐ[P]
        fun ω => ∫ x, f x ∂regularizedGMC P XcOld γ r ω := by
    filter_upwards [regularizedGMC_ae_eq_of_circleAverage P X hX
      Xc XcOld hXc hXcOld γ r] with ω hω
    rw [hω]
  exact TendstoInMeasure.congr (fun r => (hEq r).symm)
    (Filter.Eventually.of_forall fun _ => rfl) (hconvOld f)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasurableSpace MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped BoundedContinuousFunction Distributions _root_.ENNReal _root_.NNReal

/-! Raw-measurable proxies for a countable determining family of GMC masses. -/

noncomputable section

/-- The rational lower rectangle used to determine finite measures on the plane. -/
def gmcLowerBox (i : ℚ × ℚ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Set.Iic (i.1 : ℝ) ×ˢ Set.Iic (i.2 : ℝ))

/-- Rational lower boxes are measurable in the standard Borel structure on the plane. -/
theorem gmcLowerBox_measurableSet (i : ℚ × ℚ) : MeasurableSet (gmcLowerBox i) := by
  unfold gmcLowerBox
  measurability

/-- One-dimensional continuous ramps for rational lower intervals. -/
def gmcLowerApprox (q : ℚ) (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (1 - (n : ℝ) * (x - q)))

/-- The rational lower-interval ramps are continuous. -/
theorem gmcLowerApprox_continuous (q : ℚ) (n : ℕ) :
    Continuous (gmcLowerApprox q n) := by
  unfold gmcLowerApprox
  fun_prop

/-- The rational lower-interval ramps take values in `[0,1]`. -/
theorem gmcLowerApprox_bounds (q : ℚ) (n : ℕ) (x : ℝ) :
    0 ≤ gmcLowerApprox q n x ∧ gmcLowerApprox q n x ≤ 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le_iff.mpr ⟨by norm_num, min_le_left _ _⟩

/-- Pointwise convergence of the rational lower-interval ramps. -/
theorem gmcLowerApprox_tendsto (q : ℚ) (x : ℝ) :
    Tendsto (gmcLowerApprox q · x) atTop
      (𝓝 (if x ≤ q then 1 else 0)) := by
  by_cases hx : x ≤ q
  · have heq : ∀ n, gmcLowerApprox q n x = 1 := by
      intro n
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hxq := sub_nonpos.mpr hx
      have harg : 1 ≤ 1 - n * (x - q) := by nlinarith
      simp [gmcLowerApprox, min_eq_left harg]
    simp [hx, heq]
  · have hqx := lt_of_not_ge hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - q))
    have heventually : (fun _ => 0) =ᶠ[atTop] (gmcLowerApprox q · x) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hNn : 1 / (x - q) < n := by exact lt_of_lt_of_le hN (by exact_mod_cast hn)
      have hprod : 1 ≤ n * (x - q) := by
        have := (div_lt_iff₀ (sub_pos.mpr (lt_of_not_ge hx))).mp hNn
        nlinarith
      have harg : 1 - n * (x - q) ≤ 0 := by linarith
      simp [gmcLowerApprox, max_eq_left (le_trans (min_le_right _ _) harg)]
    convert Tendsto.congr' heventually tendsto_const_nhds using 1
    simp [not_le_of_gt hqx]

/-- The pointwise product form of the lower-box approximant. -/
def gmcLowerBoxApproxFun (i : ℚ × ℚ) (n : ℕ) (z : ℂ) : ℝ :=
  gmcLowerApprox i.1 n z.re * gmcLowerApprox i.2 n z.im

/-- Continuity of the pointwise lower-box approximant. -/
theorem gmcLowerBoxApproxFun_continuous (i : ℚ × ℚ) (n : ℕ) :
    Continuous (gmcLowerBoxApproxFun i n) := ((gmcLowerApprox_continuous _ n).comp Complex.continuous_re).mul
    ((gmcLowerApprox_continuous _ n).comp Complex.continuous_im)

/-- Bounds for the continuous lower-box approximants. -/
theorem gmcLowerBoxApprox_bounds (i : ℚ × ℚ) (n : ℕ) (z : ℂ) :
    0 ≤ gmcLowerBoxApproxFun i n z ∧ gmcLowerBoxApproxFun i n z ≤ 1 := by
  have h₁ := gmcLowerApprox_bounds i.1 n z.re
  have h₂ := gmcLowerApprox_bounds i.2 n z.im
  constructor
  · exact mul_nonneg h₁.1 h₂.1
  · refine le_trans (mul_le_mul_of_nonneg_right h₁.2 h₂.1) ?_
    simpa using h₂.2

/-- Continuous bounded approximants to a rational lower box. They converge pointwise to its
indicator and stay between zero and one. -/
def gmcLowerBoxApprox (i : ℚ × ℚ) (n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨gmcLowerBoxApproxFun i n, gmcLowerBoxApproxFun_continuous i n⟩
    1 (by
      intro z w
      have hz := gmcLowerBoxApprox_bounds i n z
      have hw := gmcLowerBoxApprox_bounds i n w
      change dist (gmcLowerBoxApproxFun i n z) (gmcLowerBoxApproxFun i n w) ≤ 1
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith)

/-- Pointwise convergence of the continuous lower-box approximants. -/
theorem gmcLowerBoxApprox_tendsto (i : ℚ × ℚ) (z : ℂ) :
    Tendsto (fun n : ℕ => gmcLowerBoxApprox i n z) atTop
      (𝓝 ((gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z)) := by
  convert (gmcLowerApprox_tendsto i.1 z.re).mul (gmcLowerApprox_tendsto i.2 z.im) using 1
  · rfl
  · by_cases hr : z.re ≤ (i.1 : ℝ) <;> by_cases hi : z.im ≤ (i.2 : ℝ) <;>
      simp [gmcLowerBox, Complex.measurableEquivRealProd_apply, Set.indicator, hr, hi]

/-- Under any finite measure, the integrals of the lower-box approximants converge to its box
mass. -/
theorem gmcLowerBoxApprox_integral_tendsto (i : ℚ × ℚ)
    (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ z, gmcLowerBoxApprox i n z ∂μ) atTop
      (𝓝 (μ.real (gmcLowerBox i))) := by
  have hbound : Integrable (fun _ => (1 : ℝ)) μ := integrable_const 1
  have hdomconv := tendsto_integral_of_dominated_convergence
    _
    (fun n => (gmcLowerBoxApprox i n).continuous.measurable.aestronglyMeasurable)
    hbound (by
      intro n
      filter_upwards [] with z
      have hz := gmcLowerBoxApprox_bounds i n z
      change |gmcLowerBoxApproxFun i n z| ≤ 1
      rw [abs_le]
      exact ⟨by linarith, hz.2⟩) (ae_of_all _ (gmcLowerBoxApprox_tendsto i))
  rw [← integral_indicator_one (by
    exact Complex.measurableEquivRealProd.measurable
      (MeasurableSet.prod measurableSet_Iic measurableSet_Iic))]
  exact hdomconv

/-- The mass on a rational lower rectangle has a raw-measurable real proxy. -/
theorem equatorGFF_GMC_lowerBox_realMass_raw_version
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (i : ℚ × ℚ) :
    ∃ g : Ω → ℝ,
      Measurable[equatorGFFRawDistributionSigma X] g ∧
      (fun ω => (M ω (gmcLowerBox i)).toReal) =ᵐ[P] g := by
  have hseq : ∀ n, ∃ g : Ω → ℝ,
      Measurable[equatorGFFRawDistributionSigma X] g ∧
      (fun ω => ∫ z, gmcLowerBoxApprox i n z ∂M ω) =ᵐ[P] g := by
    intro n
    exact equatorGFF_GMC_testIntegral_raw_measurable_version_of_IsGMCOf
      P X hX γ M hM _
  choose g hgmeas hgae using hseq
  let gLim : Ω → ℝ := fun ω => limUnder atTop (g · ω)
  have hgLim : Measurable[equatorGFFRawDistributionSigma X] gLim := by
    let : MeasurableSpace Ω := equatorGFFRawDistributionSigma X
    exact (StronglyMeasurable.limUnder
      (fun n => (hgmeas n).stronglyMeasurable)).measurable
  have hEq : (fun ω => (M ω (gmcLowerBox i)).toReal) =ᵐ[P] gLim := by
    filter_upwards [(ae_all_iff.mpr hgae)] with ω hω
    have hT : Tendsto (g · ω) atTop
        (𝓝 (M ω (gmcLowerBox i)).toReal) := by
      have hfinite := hM.1 ω
      exact Filter.Tendsto.congr' (Filter.Eventually.of_forall hω)
        (gmcLowerBoxApprox_integral_tendsto i _)
    exact hT.limUnder_eq.symm
  grind

/-- Coordinates that determine a finite measure on the plane. `none` records its total mass. -/
def gmcFiniteMeasureEval (μ : FiniteMeasure ℂ) : Option (ℚ × ℚ) → ℝ≥0∞ :=
  fun i => (μ : Measure ℂ) (match i with | none => Set.univ | some j => gmcLowerBox j)

private def gmcRatLowerIntervals : Set (Set ℝ) :=
  ⋃ q : ℚ, {Set.Iic (q : ℝ)}

private theorem gmcRatLowerIntervals_spanning : IsCountablySpanning gmcRatLowerIntervals := by
  refine ⟨fun n => Set.Iic n, ?_, ?_⟩
  · intro n
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_singleton _⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt x
    grind

private def gmcRatLowerRectangles : Set (Set (ℝ × ℝ)) :=
  Set.image2 (fun s t : Set ℝ => s ×ˢ t) gmcRatLowerIntervals gmcRatLowerIntervals

private theorem gmcRatLowerRectangles_generate :
    generateFrom gmcRatLowerRectangles = borel (ℝ × ℝ) := by
  have hreal : generateFrom gmcRatLowerIntervals = borel ℝ :=
    Real.borel_eq_generateFrom_Iic_rat.symm
  have hprod := generateFrom_eq_prod hreal hreal
    gmcRatLowerIntervals_spanning gmcRatLowerIntervals_spanning
  simpa [gmcRatLowerRectangles, BorelSpace.measurable_eq] using hprod

private theorem gmcRatLowerRectangles_pi : IsPiSystem gmcRatLowerRectangles :=
  (Real.isPiSystem_Iic_rat).prod Real.isPiSystem_Iic_rat

private def gmcLowerBoxFamily : Set (Set ℂ) :=
  {s | ∃ t ∈ gmcRatLowerRectangles, Complex.measurableEquivRealProd ⁻¹' t = s}

private theorem gmcLowerBoxFamily_representation {s : Set ℂ} (hs : s ∈ gmcLowerBoxFamily) :
    ∃ i : ℚ × ℚ, gmcLowerBox i = s := by
  rcases hs with ⟨t, ht, rfl⟩
  change t ∈ Set.image2 _ gmcRatLowerIntervals gmcRatLowerIntervals at ht
  rcases Set.mem_image2.mp ht with ⟨a, ha, b, hb, rfl⟩
  rcases Set.mem_iUnion.mp ha with ⟨p, hp⟩
  rcases Set.mem_iUnion.mp hb with ⟨q, hq⟩
  simp only [Set.mem_singleton_iff] at hp hq
  subst a
  subst b
  exact ⟨(p, q), rfl⟩

private theorem gmcLowerBoxFamily_generate : generateFrom gmcLowerBoxFamily = borel ℂ := by
  trans MeasurableSpace.comap Complex.measurableEquivRealProd
    (generateFrom gmcRatLowerRectangles)
  · rw [MeasurableSpace.comap_generateFrom]
    rfl
  rw [gmcRatLowerRectangles_generate]
  simpa only [BorelSpace.measurable_eq] using
    Complex.measurableEquivRealProd.measurableEmbedding.comap_eq

private theorem gmcLowerBoxFamily_pi : IsPiSystem gmcLowerBoxFamily :=
  gmcRatLowerRectangles_pi.comap Complex.measurableEquivRealProd

private def gmcBasisSet : Option (ℚ × ℚ) → Set ℂ
  | none => Set.univ
  | some i => gmcLowerBox i

private def gmcBasisFamily : Set (Set ℂ) := Set.range gmcBasisSet

private theorem gmcBasisFamily_eq :
    gmcBasisFamily = insert Set.univ gmcLowerBoxFamily := by
  ext s
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | none => simp [gmcBasisSet]
    | some i =>
      right
      exact ⟨Set.Iic (i.1 : ℝ) ×ˢ Set.Iic (i.2 : ℝ), Set.mem_image2_of_mem
          (Set.mem_iUnion.mpr ⟨i.1, Set.mem_singleton _⟩)
          (Set.mem_iUnion.mpr ⟨i.2, Set.mem_singleton _⟩), rfl⟩
  · intro hs
    rcases hs with hs | hs
    · subst s
      exact ⟨none, rfl⟩
    · obtain ⟨i, hi⟩ := gmcLowerBoxFamily_representation hs
      exact ⟨some i, hi⟩

private theorem gmcBasisFamily_pi : IsPiSystem gmcBasisFamily := by
  exact gmcBasisFamily_eq ▸ IsPiSystem.insert_univ gmcLowerBoxFamily_pi

private theorem gmcBasisFamily_generate : generateFrom gmcBasisFamily = borel ℂ := by
  rw [gmcBasisFamily_eq]
  apply le_antisymm
  · apply generateFrom_le
    intro s hs
    rcases hs with hs | hs
    · subst s
      exact MeasurableSet.univ
    · exact gmcLowerBoxFamily_generate ▸ GenerateMeasurable.basic s hs
  · exact gmcLowerBoxFamily_generate.symm ▸ generateFrom_mono (Set.subset_insert _ _)

/-- The finite-measure Giry sigma algebra is generated by total mass and lower-box masses. -/
theorem gmcFiniteMeasure_sigma_eq :
    (inferInstance : MeasurableSpace (FiniteMeasure ℂ)) =
      MeasurableSpace.comap gmcFiniteMeasureEval MeasurableSpace.pi := by
  classical
  let mFin : MeasurableSpace (FiniteMeasure ℂ) := inferInstance
  let mCoord : MeasurableSpace (Option (ℚ × ℚ) → ℝ≥0∞) := MeasurableSpace.pi
  let mBasis : MeasurableSpace (FiniteMeasure ℂ) :=
    MeasurableSpace.comap gmcFiniteMeasureEval mCoord
  have hcoe : @Measurable (FiniteMeasure ℂ) (Measure ℂ) mBasis _
      (fun μ => (μ : Measure ℂ)) := by
    apply Measurable.measure_of_isPiSystem (μ := fun μ : FiniteMeasure ℂ => (μ : Measure ℂ))
      (hgen := by simpa only [BorelSpace.measurable_eq] using gmcBasisFamily_generate.symm)
      (hpi := gmcBasisFamily_pi)
    · intro s hs
      rcases hs with ⟨i, rfl⟩
      have hE : @Measurable (FiniteMeasure ℂ) (Option (ℚ × ℚ) → ℝ≥0∞) mBasis mCoord
          gmcFiniteMeasureEval := Measurable.of_comap_le le_rfl
      have hEval : @Measurable (FiniteMeasure ℂ) ℝ≥0∞ mBasis _
          (fun μ => gmcFiniteMeasureEval μ i) :=
        (measurable_pi_apply i).comp hE
      simpa [gmcFiniteMeasureEval, gmcBasisSet] using hEval
    · have hE : @Measurable (FiniteMeasure ℂ) (Option (ℚ × ℚ) → ℝ≥0∞) mBasis mCoord
        gmcFiniteMeasureEval := Measurable.of_comap_le le_rfl
      have hEval : @Measurable (FiniteMeasure ℂ) ℝ≥0∞ mBasis _
          (fun μ => gmcFiniteMeasureEval μ none) :=
        (measurable_pi_apply none).comp hE
      simpa [gmcFiniteMeasureEval, gmcBasisSet] using hEval
  have hsub : mFin =
      MeasurableSpace.comap (fun μ : FiniteMeasure ℂ => (μ : Measure ℂ))
        (inferInstance : MeasurableSpace (Measure ℂ)) := rfl
  have hle₁ : mFin ≤ mBasis := by
    rw [hsub]
    exact hcoe.comap_le
  have hcoord : @Measurable (FiniteMeasure ℂ) (Option (ℚ × ℚ) → ℝ≥0∞) mFin mCoord
      gmcFiniteMeasureEval := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap gmcFiniteMeasureEval MeasurableSpace.pi ≤ mFin
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro i
    have hEval : @Measurable (FiniteMeasure ℂ) ℝ≥0∞ mFin _
        (fun μ => gmcFiniteMeasureEval μ i) := by
      have hA : MeasurableSet
          (match i with | none => Set.univ | some j => gmcLowerBox j) := by
        cases i with
        | none => exact MeasurableSet.univ
        | some j =>
          change MeasurableSet
            (Complex.measurableEquivRealProd ⁻¹'
              (Set.Iic (j.1 : ℝ) ×ˢ Set.Iic (j.2 : ℝ)))
          exact Complex.measurableEquivRealProd.measurable
            (MeasurableSet.prod measurableSet_Iic measurableSet_Iic)
      exact (MeasureTheory.Measure.measurable_coe hA).comp
        (show @Measurable (FiniteMeasure ℂ) (Measure ℂ) mFin _
          (fun μ => (μ : Measure ℂ)) from measurable_subtype_coe)
    rw [MeasurableSpace.comap_comp]
    exact hEval.comap_le
  have hle₂ : mBasis ≤ mFin := by
    change MeasurableSpace.comap gmcFiniteMeasureEval mCoord ≤ mFin
    exact hcoord.comap_le
  exact le_antisymm hle₁ hle₂

/-- The joint coordinate map remembers both a test-field configuration and a finite measure. -/
def gmcJointFiniteEval :
    ((TestFn → ℝ) × FiniteMeasure ℂ) →
      (TestFn → ℝ) × (Option (ℚ × ℚ) → ℝ≥0∞) :=
  fun p => (p.1, gmcFiniteMeasureEval p.2)

/-- A measurable functional of a field and a finite measure depends measurably on the field and
the countable determining coordinates of that measure. -/
theorem gmc_measurable_function_factors_through_finite_eval
    (H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun p : (TestFn → ℝ) × Measure ℂ => H p.1 p.2)) :
    ∃ G : (TestFn → ℝ) × (Option (ℚ × ℚ) → ℝ≥0∞) → ℝ≥0∞,
      Measurable G ∧
      (fun p => H p.1 p.2) =
        fun p => G (gmcJointFiniteEval p) := by
  let mQ : MeasurableSpace (TestFn → ℝ) := MeasurableSpace.pi
  let mFM : MeasurableSpace (FiniteMeasure ℂ) := inferInstance
  let mCoord : MeasurableSpace (Option (ℚ × ℚ) → ℝ≥0∞) := MeasurableSpace.pi
  let mTarget : MeasurableSpace
      ((TestFn → ℝ) × (Option (ℚ × ℚ) → ℝ≥0∞)) := mQ.prod mCoord
  have hSigma :
      MeasurableSpace.comap gmcJointFiniteEval mTarget = mQ.prod mFM := by
    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.prod,
      show mFM = MeasurableSpace.comap gmcFiniteMeasureEval mCoord from gmcFiniteMeasure_sigma_eq,
      MeasurableSpace.comap_comp]
    rfl
  have hInput : Measurable
      (fun p : (TestFn → ℝ) × FiniteMeasure ℂ => (p.1, (p.2 : Measure ℂ))) := by
    exact Measurable.prodMk measurable_fst
      (measurable_subtype_coe.comp measurable_snd)
  have hPull' : @Measurable ((TestFn → ℝ) × FiniteMeasure ℂ) ℝ≥0∞
      (MeasurableSpace.comap gmcJointFiniteEval mTarget) _
      (fun p => H p.1 p.2) := by
    exact hSigma ▸ hH.comp hInput
  obtain ⟨G, hG, hGfactor⟩ := hPull'.exists_eq_measurable_comp
  refine ⟨G, hG, ?_⟩
  funext p
  exact congrFun hGfactor p

/-- Every coordinate of an `IsGMCOf` finite measure has a measurable field-space proxy. -/
theorem equatorGFF_GMC_finiteEval_field_proxy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    ∃ E : (TestFn → ℝ) → (Option (ℚ × ℚ) → ℝ≥0∞),
      Measurable E ∧
      (fun ω => gmcFiniteMeasureEval ⟨M ω, hM.1 ω⟩) =ᵐ[P]
        fun ω => E (X ω) := by
  have hfinite : ∀ ω, IsFiniteMeasure (M ω) := by
    unfold DOZZ.IsGMCOf at hM
    exact hM.1
  let eval : Ω → TestFn → ℝ := fun ω f => X ω f
  have hcoord : ∀ i : Option (ℚ × ℚ),
      ∃ g : (TestFn → ℝ) → ℝ≥0∞, Measurable g ∧
        (fun ω => gmcFiniteMeasureEval ⟨M ω, hfinite ω⟩ i) =ᵐ[P]
          fun ω => g (eval ω) := by
    intro i
    cases i with
    | some j =>
      /- A rational lower-box mass of an `IsGMCOf` limit factors measurably through the field. -/
      have equatorGFF_GMC_lowerBox_realMass_field_factor :
          ∃ g : (TestFn → ℝ) → ℝ, Measurable g ∧
            (fun ω => (M ω (gmcLowerBox j)).toReal) =ᵐ[P]
              (fun ω => g (X ω)) := by
        obtain ⟨gΩ, hgΩ, hEq⟩ := equatorGFF_GMC_lowerBox_realMass_raw_version P X hX γ M hM j
        let eval : Ω → TestFn → ℝ := fun ω f => X ω f
        have hgComap : Measurable[(MeasurableSpace.pi).comap eval] gΩ := by
          change Measurable[equatorGFFRawDistributionSigma X] gΩ at hgΩ
          simpa [equatorGFFRawDistributionSigma, eval] using hgΩ
        obtain ⟨g, hg, hFactor⟩ := hgComap.exists_eq_measurable_comp
        refine ⟨g, hg, ?_⟩
        filter_upwards [hEq] with ω hω
        rw [hFactor] at hω
        exact hω
      obtain ⟨g, hg, hEq⟩ :=
        equatorGFF_GMC_lowerBox_realMass_field_factor
      let gE : (TestFn → ℝ) → ℝ≥0∞ := fun q => ENNReal.ofReal (max 0 (g q))
      refine ⟨gE, (ENNReal.measurable_ofReal.comp (measurable_const.max hg)), ?_⟩
      filter_upwards [hEq] with ω hω
      have hω' := hω
      unfold gE gmcFiniteMeasureEval
      refine Eq.trans (ENNReal.ofReal_toReal (@MeasureTheory.measure_ne_top ℂ _ (M ω) (hfinite ω) (gmcLowerBox j))).symm ?_
      rw [max_eq_right (hω'.symm ▸ ENNReal.toReal_nonneg), hω']
    | none =>
      obtain ⟨gΩ, hgΩ, hInt⟩ :=
        equatorGFF_GMC_testIntegral_raw_measurable_version_of_IsGMCOf
          P X hX γ M hM 1
      have hgComap : Measurable[(MeasurableSpace.pi).comap eval] gΩ := by
        change Measurable[equatorGFFRawDistributionSigma X] gΩ at hgΩ
        simpa [equatorGFFRawDistributionSigma, eval] using hgΩ
      obtain ⟨g, hg, hFactor⟩ := hgComap.exists_eq_measurable_comp
      have hMassEq : (fun ω => (M ω Set.univ).toReal) =ᵐ[P]
          fun ω => g (eval ω) := by
        filter_upwards [hInt] with ω hω
        have hconst : (∫ z, (1 : BoundedContinuousFunction ℂ ℝ) z ∂M ω) =
            (M ω Set.univ).toReal := by
          simp [← MeasureTheory.Measure.real_def, integral_const]
        change _ = _
        rw [hconst, hFactor] at hω
        simpa only [Function.comp_apply] using hω
      refine ⟨(fun q => ENNReal.ofReal (max 0 (g q))), (ENNReal.measurable_ofReal.comp (measurable_const.max hg)), ?_⟩
      filter_upwards [hMassEq] with ω hω
      dsimp [gmcFiniteMeasureEval]
      rw [(ENNReal.ofReal_toReal (@MeasureTheory.measure_ne_top ℂ _ (M ω) (hfinite ω) Set.univ)).symm]
      rw [max_eq_right (hω.symm ▸ ENNReal.toReal_nonneg), hω]

  choose g hg hEq using hcoord
  let E : (TestFn → ℝ) → (Option (ℚ × ℚ) → ℝ≥0∞) := fun q i => g i q
  have hE : Measurable E := by
    apply measurable_pi_iff.mpr
    intro i
    exact hg i
  have hAE : (fun ω => gmcFiniteMeasureEval ⟨M ω, hfinite ω⟩) =ᵐ[P]
      fun ω => E (eval ω) := by
    filter_upwards [ae_all_iff.mpr hEq] with ω hω
    funext i
    exact hω i
  grind

/-- Pulling a measurable field/finite-measure functional back along an `IsGMCOf` limit gives a
measurable function of the field, up to almost-sure equality. -/
theorem equatorGFF_GMC_function_field_proxy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun p : (TestFn → ℝ) × Measure ℂ => H p.1 p.2)) :
    ∃ h : (TestFn → ℝ) → ℝ≥0∞, Measurable h ∧
      (fun ω => H (X ω) (M ω)) =ᵐ[P]
        fun ω => h (X ω) := by
  obtain ⟨G, hG, hGfactor⟩ := gmc_measurable_function_factors_through_finite_eval H hH
  obtain ⟨E, hE, hEae⟩ := equatorGFF_GMC_finiteEval_field_proxy P X hX γ M hM
  let eval : Ω → TestFn → ℝ := fun ω f => X ω f
  let h : (TestFn → ℝ) → ℝ≥0∞ := fun q => G (q, E q)
  have hh := hG.comp (Measurable.prodMk measurable_id hE)
  have hMfinite : ∀ ω, IsFiniteMeasure (M ω) := by
    change _ ∧ _ at hM
    exact hM.1
  have hEq : (fun ω => H (eval ω) (M ω)) =ᵐ[P]
      fun ω => h (eval ω) := by
    filter_upwards [hEae] with ω hω
    have hfact := congrFun hGfactor (eval ω, ⟨M ω, hMfinite ω⟩)
    dsimp [h]
    trans G (eval ω, gmcFiniteMeasureEval ⟨M ω, hMfinite ω⟩)
    · assumption
    rw [hω]
  grind

end

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Joint finite-cutoff Cameron--Martin transport for arbitrary Gaussian L² limits. -/

/-- At a fixed circle radius, a general Gaussian L² tilt transports the test field and the
regularized chaos cutoff jointly. -/
theorem equatorGFF_tilted_test_regularizedGMC_cutoff_lintegral
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L)
    (H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H q.1 q.2)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) *
        H (fun f => X ω f) (regularizedGMC P Xc γ r ω) ∂P) =
      ∫⁻ ω, H (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
        ((regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal
          (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r) L)))) ∂P := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  let V : ℂ → ℝ := fun x => ∫ ω', Xc ω' x r ^ 2 ∂P
  let field : Ω → TestFn → ℝ := fun ω f => X ω f
  let fieldShift : Ω → TestFn → ℝ := fun ω f => X ω f +
    gaussianCovariance P (fun ω' => X ω' f) L
  let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (L ω - gaussianVariance P L / 2))
  let covCircle : ℂ → ℝ := fun x =>
    gaussianCovariance P (fun ω' => Xc ω' x r) L
  have hcovCont : Continuous covCircle := by
    exact continuous_gaussianCovariance_circle_of_IsGaussianL2Limit
      P X hX Xc hXc L hL r
  obtain ⟨Z, hZeach, hZae, hZmeas⟩ :=
    exists_measurable_continuousCircleProfile P X hX Xc hXc r
  have hTransport := equatorGFF_tilted_test_continuousCircle_cutoff_lintegral
    P X hX Xc hXc r 1 γ L hL Z hZmeas hZae hcovCont H hH
  have hProfileAE := continuousCircleCutoffMeasure_ae_eq_regularizedGMC
    P X hX Xc hXc γ r Z hZmeas hZae
  have hProfileShiftAE := continuousCircleCutoffMeasure_shift_ae_eq_regularizedGMC_withDensity
    P X hX Xc hXc γ r 1 Z hZmeas hZae covCircle hcovCont
  have hDensity : AEMeasurable density P := by
    have hlog : AEMeasurable (fun ω => L ω - gaussianVariance P L / 2) P := by
      exact hL.1.aemeasurable.sub measurable_const.aemeasurable
    exact (Real.measurable_exp.comp_aemeasurable hlog).ennreal_ofReal
  have hfieldMeas : Measurable field := by
    rw [measurable_pi_iff]
    exact fun f => (hX.2 f).1
  have hregMeas : Measurable (fun ω => regularizedGMC P Xc γ r ω) :=
    regularizedGMC_measurable P X hX Xc hXc γ r
  have hHrawMeas : Measurable (fun ω => H (field ω)
      (regularizedGMC P Xc γ r ω)) :=
    hH.comp (Measurable.prodMk hfieldMeas hregMeas)
  have hProfileUnderTilt := (withDensity_absolutelyContinuous P density).ae_le hProfileAE
  have hleftProfile :
      (∫⁻ ω, H (field ω) (continuousCircleCutoffMeasure V γ (Z ω))
        ∂P.withDensity density) =
      ∫⁻ ω, H (field ω) (regularizedGMC P Xc γ r ω) ∂P.withDensity density := by
    apply lintegral_congr_ae
    filter_upwards [hProfileUnderTilt] with ω hω
    rw [hω]
  have hTiltDensityEq : (fun ω => ENNReal.ofReal (Real.exp
      (1 * L ω - 1 ^ 2 / 2 * gaussianVariance P L))) =ᵐ[P] density := by
    filter_upwards [] with ω
    dsimp [density]
    congr 1
    ring_nf
  calc
    _ = ∫⁻ ω, H (field ω) (regularizedGMC P Xc γ r ω) ∂P.withDensity density := by
          symm
          rw [lintegral_withDensity_eq_lintegral_mul₀ hDensity hHrawMeas.aemeasurable]
          rfl
    _ = ∫⁻ ω, H (field ω) (continuousCircleCutoffMeasure V γ (Z ω))
          ∂P.withDensity density := hleftProfile.symm
    _ = ∫⁻ ω, H (fun f => X ω f +
          gaussianCovariance P (fun ω' => X ω' f) L)
          (continuousCircleCutoffMeasure V γ
            (continuousCircleProfileShift Z covCircle hcovCont 1 ω)) ∂P := by
              rw [← withDensity_congr_ae hTiltDensityEq]
              simpa [V, field, covCircle] using hTransport
    _ = ∫⁻ ω, H (fieldShift ω)
          ((regularizedGMC P Xc γ r ω).withDensity
            (fun x => ENNReal.ofReal (Real.exp (γ * covCircle x)))) ∂P := by
              apply lintegral_congr_ae
              filter_upwards [hProfileShiftAE] with ω hω
              rw [hω]
              simp [fieldShift]

end DOZZ.Proofs
