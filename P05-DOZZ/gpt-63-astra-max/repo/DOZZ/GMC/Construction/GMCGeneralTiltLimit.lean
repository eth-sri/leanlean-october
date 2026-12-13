/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.RootedCircleMassLimit
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Topology.EMetricSpace.Pi

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped BoundedContinuousFunction Distributions _root_.ENNReal _root_.NNReal

/-! Finite-coordinate convergence for the two sides of the general GMC tilt. -/

private theorem tendstoInMeasure_pi_of_coord
    {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ℝ → α → (∀ _i : {i // i ∈ s}, ℝ))
    (g : α → (∀ _i : {i // i ∈ s}, ℝ))
    (hcoord : ∀ i : {i // i ∈ s},
      TendstoInMeasure μ (fun r ω => f r ω i) atTop (g · i)) :
    TendstoInMeasure μ f atTop g := by
  intro ε hε
  let A : ℝ → {i // i ∈ s} → Set α := fun r i =>
    {ω | ε ≤ edist (f r ω i) (g ω i)}
  have hsub (r : ℝ) : {ω | ε ≤ edist (f r ω) (g ω)} ⊆ ⋃ i, A r i := by
    intro ω hω
    by_contra hnot
    have hlt (i : {i // i ∈ s}) : edist (f r ω i) (g ω i) < ε := lt_of_not_ge (fun hi => hnot (Set.mem_iUnion.2 ⟨i, hi⟩))
    change ε ≤ _ at hω
    rw [edist_pi_def] at hω
    exact (not_lt_of_ge hω) ((Finset.sup_lt_iff hε).2 (fun i _ => hlt i))
  have hbound (r : ℝ) : μ {ω | ε ≤ edist (f r ω) (g ω)} ≤
      ∑ i : {i // i ∈ s}, μ (A r i) := by
    refine le_trans (measure_mono (hsub r)) ?_
    simpa [A] using measure_biUnion_finset_le
      Finset.univ (A r)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
    simpa [A] using tendsto_finsetSum (s := Finset.univ)
      (fun i hi => hcoord i ε hε))
    (fun _ => zero_le) hbound

private theorem tendstoInMeasure_add_of_sub
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f g : ℝ → Ω → ℝ) (y : Ω → ℝ)
    (hfg : TendstoInMeasure P (fun r ω => f r ω - g r ω) atTop (fun _ => 0))
    (hgy : TendstoInMeasure P g atTop y) : TendstoInMeasure P f atTop y := by
  rw [tendstoInMeasure_iff_norm] at hfg hgy ⊢
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hgy' := hgy δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using Tendsto.add (by simpa using hfg δ hδ) hgy')
  · exact Filter.Eventually.of_forall (fun _ => bot_le)
  · filter_upwards [] with r
    refine le_trans ?_ (MeasureTheory.measure_union_le _ _)
    apply measure_mono
    intro ω hω
    by_contra hnot
    rcases not_or.mp (by assumption) with ⟨h1, h2⟩
    exact (not_le_of_gt (by
      calc
        ‖f r ω - y ω‖ = ‖(f r ω - g r ω) + (g r ω - y ω)‖ := by ring
        _ ≤ ‖f r ω - g r ω‖ + ‖g r ω - y ω‖ := norm_add_le _ _
        _ < δ + δ := add_lt_add (lt_of_not_ge h1) (lt_of_not_ge h2)
        _ = ε := by ring)) hω

private def gmcCoordinateB (i : Option (ℚ × ℚ)) : Set ℂ :=
  match i with
  | none => Set.univ
  | some j => gmcLowerBox j

private theorem exists_measurable_unweighted_finitePath_proxy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (s : Finset gmcTiltCoordinateIndex) :
    ∃ G : Ω → (∀ _i : {i // i ∈ s}, ℝ),
      Measurable G ∧
      (fun ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f) (M ω)) =ᵐ[P] G := by
  obtain ⟨E, hE, hEae⟩ := equatorGFF_GMC_finiteEval_field_proxy P X hX γ M hM
  let eval : Ω → TestFn → ℝ := fun ω f => X ω f
  have heval : Measurable eval := by
    rw [measurable_pi_iff]
    exact fun f => (hX.2 f).1
  let G : Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun ω i =>
    match i.1 with
    | .inl f => eval ω f
    | .inr j => (E (eval ω) j).toReal
  have hG : Measurable G := by
    rw [measurable_pi_iff]
    intro i
    cases hi : i.1 with
    | inl f =>
      simpa [G, hi, eval, Function.comp_def] using (hX.2 f).1
    | inr j =>
      measurability
  have hEq : (fun ω => gmcTiltFiniteCoordinatePath s (eval ω) (M ω)) =ᵐ[P] G := by
    filter_upwards [hEae] with ω hω
    funext i
    cases hi : i.1 with
    | inl f =>
      simp [gmcTiltFiniteCoordinatePath, gmcTiltCoordinatePath, G, eval, hi]
    | inr j =>
      simp only [gmcTiltFiniteCoordinatePath, gmcTiltCoordinatePath, G, hi, eval]
      convert congrArg ENNReal.toReal (congrFun hω j) using 1
      rfl
  grind

private theorem measurable_regularizedGMC_withDensity
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (W : ℂ → ℝ≥0∞) (hW : Measurable W) :
    Measurable (fun ω => (regularizedGMC P Xc γ r ω).withDensity W) := by
  have hμ :=
    regularizedGMC_measurable P X hX Xc hXc γ r
  apply Measure.measurable_of_measurable_coe
  intro A hA
  conv => rhs; ext ω; rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  fun_prop

/-- Under a uniformly convergent family of nonnegative covariance weights, the shifted field and
weighted cutoff chaos converge in measure on every finite coordinate set. -/
theorem regularizedGMC_varyingWeighted_finiteCoordinatePath_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (shift : TestFn → ℝ)
    (u : ℝ → BoundedContinuousFunction ℂ ℝ) (hu : ∀ r z, 0 ≤ u r z)
    (v : BoundedContinuousFunction ℂ ℝ) (hv : ∀ z, 0 ≤ v z)
    (hconv : TendstoUniformly (fun r z => u r z) v atTop)
    (s : Finset gmcTiltCoordinateIndex) :
    TendstoInMeasure P
      (fun r ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f + shift f)
        ((regularizedGMC P Xc γ r ω).withDensity
          (fun z => ENNReal.ofReal (u r z)))) atTop
      (fun ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f + shift f)
        ((M ω).withDensity (fun z => ENNReal.ofReal (v z)))) := by
  apply tendstoInMeasure_pi_of_coord P s
  intro i
  change TendstoInMeasure P
    (fun r ω => gmcTiltCoordinatePath (fun f => X ω f + shift f)
      ((regularizedGMC P Xc γ r ω).withDensity
        (fun z => ENNReal.ofReal (u r z))) i.1) atTop
    (fun ω => gmcTiltCoordinatePath (fun f => X ω f + shift f)
      ((M ω).withDensity (fun z => ENNReal.ofReal (v z))) i.1)
  rcases i.1 with f | j
  · intro ε hε
    simp [gmcTiltCoordinatePath, hε.ne']
  · cases j with
    | none =>
      simpa [gmcTiltCoordinatePath, gmcTiltCoordinateSet, gmcCoordinateB] using
        regularizedGMC_varyingWithDensity_univ_mass_tendstoInMeasure
          P X hX Xc hXc γ M hM u hu v hv hconv
    | some j =>
      let leftVarying : ℝ → Ω → ℝ := fun r ω =>
        (((regularizedGMC P Xc γ r ω).withDensity
          (fun z => ENNReal.ofReal (u r z))) (gmcLowerBox j)).toReal
      let rightVarying : ℝ → Ω → ℝ := fun r ω =>
        (((regularizedGMC P Xc γ r ω).withDensity
          (fun z => ENNReal.ofReal (v z))) (gmcLowerBox j)).toReal
      let limitMass : Ω → ℝ := fun ω =>
        (((M ω).withDensity (fun z => ENNReal.ofReal (v z)))
          (gmcLowerBox j)).toReal
      simpa [gmcTiltCoordinatePath, gmcTiltCoordinateSet, gmcCoordinateB,
        leftVarying, limitMass] using
        tendstoInMeasure_add_of_sub P leftVarying rightVarying limitMass (by
          simpa [leftVarying, rightVarying] using
            regularizedGMC_varyingWithDensity_box_mass_diff_tendstoInMeasure
              P X hX Xc hXc γ u hu v hv hconv j) (by
          simpa [rightVarying, limitMass] using
            regularizedGMC_withDensity_box_mass_tendstoInMeasure
              P X hX Xc hXc γ M hM v hv j)

/-- A fixed Cameron--Martin density has total mass one. -/
theorem equatorGFF_gaussianL2_tilt_density_integral_eq_one
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) ∂P = 1 := by
  have htilt := equatorGFF_finite_test_circle_tilt
    (P := P) (X := X) (hX := hX) (Xc := Xc) (hXc := hXc) (r := 0)
    (L := L) (hL := hL) (coord := fun i : Empty => i.elim)
    (t := 1) (F := fun _ => (1 : ℝ≥0∞)) (hF := measurable_const)
  trans P Set.univ
  · simpa [div_eq_mul_inv, mul_comm] using htilt
  exact measure_univ

/-- The unweighted finite coordinate vector converges in measure under a fixed Gaussian tilt. -/
theorem equatorGFF_unweightedFiniteCoordinate_tendstoInMeasure_under_tilt
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L)
    (s : Finset gmcTiltCoordinateIndex) :
    TendstoInMeasure
      (P.withDensity (fun ω => ENNReal.ofReal
        (Real.exp (L ω - gaussianVariance P L / 2))))
      (fun r ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f)
        (regularizedGMC P Xc γ r ω)) atTop
      (fun ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f) (M ω)) := by
  /- The unweighted joint field/chaos finite coordinates converge in measure to any `IsGMCOf`
limit. -/
  have regularizedGMC_finiteCoordinatePath_tendstoInMeasure :
      TendstoInMeasure P
        (fun r ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f)
          (regularizedGMC P Xc γ r ω)) atTop
        (fun ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f) (M ω)) := by
    apply tendstoInMeasure_pi_of_coord P s
    intro i
    change TendstoInMeasure P
      (fun r ω => gmcTiltCoordinatePath (fun f => X ω f)
        (regularizedGMC P Xc γ r ω) i.1) atTop
      (fun ω => gmcTiltCoordinatePath (fun f => X ω f) (M ω) i.1)
    rcases i.1 with f | j
    · intro ε hε
      simp [gmcTiltCoordinatePath, hε.ne']
    · cases j with
      | none =>
        simpa [gmcTiltFiniteCoordinatePath, gmcTiltCoordinatePath,
          gmcTiltCoordinateSet, gmcCoordinateB] using regularizedGMC_withDensity_univ_mass_tendstoInMeasure
            P X hX Xc hXc γ M hM 1
            (by simp)
      | some j =>
        simpa [gmcTiltFiniteCoordinatePath, gmcTiltCoordinatePath,
          gmcTiltCoordinateSet, gmcCoordinateB] using
          regularizedGMC_box_mass_tendstoInMeasure P X hX Xc hXc γ M hM j
  let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (L ω - gaussianVariance P L / 2))
  let Q := P.withDensity density
  have hdenAEMeas : AEMeasurable density P := by
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.measurable_exp.comp_aemeasurable (hL.1.aestronglyMeasurable.aemeasurable.sub_const _))
  obtain ⟨proxy, hproxyMeas, hproxyAE⟩ :=
    exists_measurable_unweighted_finitePath_proxy P X hX γ M hM s
  have hfieldMeas : Measurable (fun ω f => X ω f) := by
    rw [measurable_pi_iff]
    exact fun f => (hX.2 f).1
  have htiltedProxy :=
    tendstoInMeasure_withDensity_of_lintegral_lt_top density
      (by rw [show ∫⁻ ω, density ω ∂P = 1 by
            simpa [density] using
              @equatorGFF_gaussianL2_tilt_density_integral_eq_one Ω _ P hX.1 X hX Xc hXc L hL]; norm_num) (by
        intro r
        exact (measurable_gmcTiltFiniteCoordinatePath s).comp
          (Measurable.prodMk hfieldMeas
            (regularizedGMC_measurable P X hX Xc hXc γ r))) hproxyMeas ((regularizedGMC_finiteCoordinatePath_tendstoInMeasure).congr_right (by assumption))
  refine htiltedProxy.congr_right ((withDensity_ae_eq hdenAEMeas ?_).2 (by assumption)).symm
  filter_upwards [] with ω
  apply (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

/-- The radius-dependent exact covariance weights have the same finite-coordinate limit as
their uniformly convergent bounded-continuous representatives. -/
theorem equatorGFF_expCovariance_finiteCoordinate_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L)
    (c : BoundedContinuousFunction ℂ ℝ)
    (hc : TendstoUniformly
      (fun r z => gaussianCovariance P (fun ω => Xc ω z r) L) c atTop)
    (s : Finset gmcTiltCoordinateIndex) :
    ∃ u : ℝ → BoundedContinuousFunction ℂ ℝ,
    ∃ w : BoundedContinuousFunction ℂ ℝ,
      (∀ r z, 0 ≤ u r z) ∧ (∀ z, 0 ≤ w z) ∧
      TendstoUniformly (fun r z => u r z) w atTop ∧
      (∀ᶠ r : ℝ in atTop, ∀ z : ℂ,
        u r z = Real.exp (γ * gaussianCovariance P (fun ω => Xc ω z r) L)) ∧
      TendstoInMeasure P
        (fun r ω => gmcTiltFiniteCoordinatePath s
          (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
          ((regularizedGMC P Xc γ r ω).withDensity
            (fun z => ENNReal.ofReal (Real.exp
              (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L))))) atTop
        (fun ω => gmcTiltFiniteCoordinatePath s
          (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
          ((M ω).withDensity (fun z => ENNReal.ofReal (w z)))) := by
  obtain ⟨u, w, hu, hw, hconv, heventual⟩ :=
    equatorGFF_circleCovariance_exp_weight_family P X hX Xc hXc L hL γ c hc
  let cutoffBCF : ℝ → Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun r ω =>
    gmcTiltFiniteCoordinatePath s
      (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
      ((regularizedGMC P Xc γ r ω).withDensity
        (fun z => ENNReal.ofReal (u r z)))
  let cutoffExact : ℝ → Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun r ω =>
    gmcTiltFiniteCoordinatePath s
      (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
      ((regularizedGMC P Xc γ r ω).withDensity
        (fun z => ENNReal.ofReal (Real.exp
          (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L))))
  let limit : Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun ω =>
    gmcTiltFiniteCoordinatePath s
      (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
      ((M ω).withDensity (fun z => ENNReal.ofReal (w z)))
  have hcutoffEq : ∀ᶠ r : ℝ in atTop, cutoffBCF r =ᵐ[P] cutoffExact r := by
    filter_upwards [heventual] with r hr
    have hmeasure (ω : Ω) :
        (regularizedGMC P Xc γ r ω).withDensity (fun z => ENNReal.ofReal (u r z)) =
        (regularizedGMC P Xc γ r ω).withDensity (fun z => ENNReal.ofReal (Real.exp
          (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L))) := by
      conv_lhs => arg 2; equals fun z => ENNReal.ofReal (Real.exp
        (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L)) =>
        funext z
        rw [hr z]
    filter_upwards [] with ω
    simp [cutoffBCF, cutoffExact, hmeasure]
  refine ⟨u, w, hu, hw, hconv, heventual, ?_⟩
  exact (regularizedGMC_varyingWeighted_finiteCoordinatePath_tendstoInMeasure
    P X hX Xc hXc γ M hM
    _
    u hu w hw hconv s).congr' hcutoffEq EventuallyEq.rfl

/-- The uniform limit of the bounded-continuous covariance exponential weights is the stated
exponential of the limiting covariance profile. -/
theorem equatorGFF_expCovariance_weight_limit_value
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (L : Ω → ℝ) (γ : ℝ)
    (c : BoundedContinuousFunction ℂ ℝ)
    (hc : TendstoUniformly
      (fun r z => gaussianCovariance P (fun ω => Xc ω z r) L) c atTop)
    (u : ℝ → BoundedContinuousFunction ℂ ℝ)
    (w : BoundedContinuousFunction ℂ ℝ)
    (hconv : TendstoUniformly (fun r z => u r z) w atTop)
    (heventual : ∀ᶠ r : ℝ in atTop, ∀ z : ℂ,
      u r z = Real.exp (γ * gaussianCovariance P (fun ω => Xc ω z r) L))
    (z : ℂ) : w z = Real.exp (γ * c z) := by
  have hcovPoint := hc.tendsto_at z
  have hEqEvent : (fun r : ℝ => u r z) =ᶠ[atTop]
      fun r => Real.exp (γ * gaussianCovariance P (fun ω => Xc ω z r) L) := by
    filter_upwards [heventual] with r hr
    exact hr z
  exact tendsto_nhds_unique (hconv.tendsto_at z) (((Real.continuous_exp.tendsto (γ * c z)).comp (tendsto_const_nhds.mul hcovPoint)).congr' hEqEvent.symm)

/-- Equality of the finite-dimensional weak limits passes the exact finite-radius
Cameron--Martin identity to the limiting chaos coordinates. -/
theorem equatorGFF_finiteGmcCoordinate_limit_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L)
    (c : BoundedContinuousFunction ℂ ℝ)
    (hc : TendstoUniformly
      (fun r z => gaussianCovariance P (fun ω => Xc ω z r) L) c atTop)
    (s : Finset gmcTiltCoordinateIndex) :
    Measure.map
      (fun ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f) (M ω))
      (P.withDensity (fun ω => ENNReal.ofReal
        (Real.exp (L ω - gaussianVariance P L / 2)))) =
    Measure.map
      (fun ω => gmcTiltFiniteCoordinatePath s
        (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
        ((M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * c z))))) P := by
  classical
  let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (L ω - gaussianVariance P L / 2))
  let Q := P.withDensity density
  let field : Ω → TestFn → ℝ := fun ω f => X ω f
  let shift : TestFn → ℝ := fun f => gaussianCovariance P (fun ω => X ω f) L
  let leftCutoff : ℝ → Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun r ω =>
    gmcTiltFiniteCoordinatePath s (field ω) (regularizedGMC P Xc γ r ω)
  let leftLimit : Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun ω =>
    gmcTiltFiniteCoordinatePath s (field ω) (M ω)
  obtain ⟨u, w, hu, hw, hconv, heventual, hrightMeasure⟩ :=
    equatorGFF_expCovariance_finiteCoordinate_tendstoInMeasure
      P X hX Xc hXc γ M hM L hL c hc s
  let rightCutoff : ℝ → Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun r ω =>
    gmcTiltFiniteCoordinatePath s (fun f => field ω f + shift f)
      ((regularizedGMC P Xc γ r ω).withDensity
        (fun z => ENNReal.ofReal (Real.exp
          (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L))))
  let rightLimit : Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun ω =>
    gmcTiltFiniteCoordinatePath s (fun f => field ω f + shift f)
      ((M ω).withDensity (fun z => ENNReal.ofReal (w z)))
  have hwEq : ∀ z : ℂ, w z = Real.exp (γ * c z) := by
    intro z
    exact equatorGFF_expCovariance_weight_limit_value
      P Xc L γ c hc u w hconv heventual z
  have hleftMeas : ∀ r, Measurable (leftCutoff r) := by
    intro r
    exact (measurable_gmcTiltFiniteCoordinatePath s).comp
      (Measurable.prodMk (by
        rw [measurable_pi_iff]
        exact fun f => (hX.2 f).1) (regularizedGMC_measurable P X hX Xc hXc γ r))
  have hrightMeas : ∀ r, Measurable (rightCutoff r) := by
    intro r
    exact (measurable_gmcTiltFiniteCoordinatePath s).comp
      (Measurable.prodMk (by
        rw [measurable_pi_iff]
        intro f
        exact (hX.2 f).1.add measurable_const)
        (measurable_regularizedGMC_withDensity P X hX Xc hXc γ r _ (ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_const.mul (continuous_gaussianCovariance_circle_of_IsGaussianL2Limit P X hX Xc hXc L hL r).measurable)))))
  have hQprob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    dsimp [Q]
    simp
    simpa [density] using
      @equatorGFF_gaussianL2_tilt_density_integral_eq_one Ω _ P hX.1 X hX Xc hXc L hL
  have hleftDistAux [IsProbabilityMeasure Q] :=
    (equatorGFF_unweightedFiniteCoordinate_tendstoInMeasure_under_tilt
      P X hX Xc hXc γ M hM L hL s).tendstoInDistribution (fun r => (hleftMeas r).aemeasurable)
  have hrightDistAux [IsProbabilityMeasure P] := hrightMeasure.tendstoInDistribution (fun r => (hrightMeas r).aemeasurable)
  have hseqAux [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
      (fun r : ℝ => (⟨Q.map (leftCutoff r), inferInstance⟩ :
        ProbabilityMeasure (∀ _i : {i // i ∈ s}, ℝ))) = fun r =>
      (⟨P.map (rightCutoff r), inferInstance⟩ :
        ProbabilityMeasure (∀ _i : {i // i ∈ s}, ℝ)) := by
    funext r
    apply Subtype.ext
    exact equatorGFF_tilted_finiteGmcCoordinate_law_at_cutoff
      P X hX Xc hXc γ L hL s r
  have hleftTendsto := @TendstoInDistribution.tendsto
    (ι := ℝ) (E := ∀ _i : {i // i ∈ s}, ℝ) (Ω' := Ω)
    (Ω := fun _ => Ω) (m := fun _ => inferInstance)
    (m' := inferInstance) (mE := inferInstance) inferInstance inferInstance
    (X := leftCutoff) (l := atTop) (Z := leftLimit)
    (μ := fun _ => Q) (fun _ => hQprob)
    (μ' := Q) hQprob (@hleftDistAux hQprob)
  have hrightTendsto := @TendstoInDistribution.tendsto
    (ι := ℝ) (E := ∀ _i : {i // i ∈ s}, ℝ) (Ω' := Ω)
    (Ω := fun _ => Ω) (m := fun _ => inferInstance)
    (m' := inferInstance) (mE := inferInstance) inferInstance inferInstance
    (X := rightCutoff) (l := atTop) (Z := rightLimit)
    (μ := fun _ => P) (fun _ => hX.1)
    (μ' := P) hX.1 (@hrightDistAux hX.1)
  rw [← @hseqAux hQprob hX.1] at hrightTendsto
  have hlimit := tendsto_nhds_unique hleftTendsto hrightTendsto
  have hmapLimit := congrArg Subtype.val hlimit
  have hweight : (fun z => ENNReal.ofReal (Real.exp (γ * c z))) =
      fun z => ENNReal.ofReal (w z) := by
    funext z
    rw [← hwEq z]
  change Measure.map _ (P.withDensity density) =
    _
  conv_lhs => lhs; equals leftLimit =>
    funext ω
    rfl
  conv_rhs => arg 1; equals rightLimit =>
    funext ω
    simp only [rightLimit, field, shift]
    simp_rw [hweight]
  assumption

/-! The countable field-and-measure coordinate law obtained from the finite-coordinate limits. -/

private theorem exists_measurable_weighted_fullPath_proxy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (shift : TestFn → ℝ) (w : BoundedContinuousFunction ℂ ℝ) :
    ∃ G : Ω → gmcTiltCoordinateIndex → ℝ,
      Measurable G ∧
      (fun ω => gmcTiltCoordinatePath (fun f => X ω f + shift f)
        ((M ω).withDensity (fun z => ENNReal.ofReal (w z)))) =ᵐ[P] G := by
  classical
  have heval := fun f => (hX.2 f).1
  rw [← measurable_pi_iff] at heval
  have hW :=
    ENNReal.measurable_ofReal.comp w.continuous.measurable
  have hcoord : ∀ j : Option (ℚ × ℚ),
      ∃ g : (TestFn → ℝ) → ℝ, Measurable g ∧
        (fun ω => ((M ω).withDensity (fun z => ENNReal.ofReal (w z))
          (gmcTiltCoordinateSet j)).toReal) =ᵐ[P]
          fun ω => g (X ω) := by
    intro j
    let B := gmcTiltCoordinateSet j
    have hB : MeasurableSet B := by
      cases j with
      | none => exact MeasurableSet.univ
      | some i => exact gmcLowerBox_measurableSet i
    let H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun _ μ =>
      (μ.withDensity (fun z => ENNReal.ofReal (w z))) B
    obtain ⟨gE, hgE, hEq⟩ :=
      equatorGFF_GMC_function_field_proxy P X hX γ M hM H (by
        have hEval : (fun μ : Measure ℂ =>
            (μ.withDensity (fun z => ENNReal.ofReal (w z))) B) =
            fun μ => ∫⁻ z, B.indicator (fun z => ENNReal.ofReal (w z)) z ∂μ := by
          funext μ
          rw [withDensity_apply _ hB, ← lintegral_indicator hB]
        convert (Measure.measurable_lintegral (hW.indicator hB)).comp measurable_snd using 1
        funext p
        exact congrFun hEval _)
    let g : (TestFn → ℝ) → ℝ := fun q => (gE q).toReal
    have hg := ENNReal.measurable_toReal.comp hgE
    refine ⟨g, hg, ?_⟩
    filter_upwards [hEq] with ω hω
    exact congrArg ENNReal.toReal hω
  choose g hg hEq using hcoord
  let eval : Ω → TestFn → ℝ := fun ω f => X ω f
  let G : Ω → gmcTiltCoordinateIndex → ℝ := fun ω i =>
    match i with
    | .inl f => eval ω f + shift f
    | .inr j => g j (eval ω)
  have hG : Measurable G := by
    rw [measurable_pi_iff]
    intro i
    cases i with
    | inl f => exact (hX.2 f).1.add measurable_const
    | inr j => fun_prop
  have hEqAll : (fun ω => gmcTiltCoordinatePath
      (fun f => X ω f + shift f)
      ((M ω).withDensity (fun z => ENNReal.ofReal (w z)))) =ᵐ[P] G := by
    filter_upwards [(ae_all_iff.mpr hEq)] with ω hω
    funext i
    cases i with
    | inl f => rfl
    | inr j => exact hω j
  grind

/-- The complete product path of field evaluations and determining GMC masses has the tilted
law asserted by Cameron--Martin. -/
theorem equatorGFF_GMC_fullCoordinate_limit_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L)
    (c : BoundedContinuousFunction ℂ ℝ)
    (hc : TendstoUniformly
      (fun (r : ℝ) (z : ℂ) => gaussianCovariance P (fun ω => Xc ω z r) L) c atTop) :
    Measure.map (fun ω => gmcTiltCoordinatePath (fun f => X ω f) (M ω))
      (P.withDensity (fun ω => ENNReal.ofReal
        (Real.exp (L ω - gaussianVariance P L / 2)))) =
    Measure.map (fun ω => gmcTiltCoordinatePath
      (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
      ((M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * c z))))) P := by
  classical
  have exists_measurable_unweighted_fullPath_proxy :
      ∃ G : Ω → gmcTiltCoordinateIndex → ℝ,
        Measurable G ∧
        (fun ω => gmcTiltCoordinatePath (fun f => X ω f) (M ω)) =ᵐ[P] G := by
    obtain ⟨E, hE, hEae⟩ := equatorGFF_GMC_finiteEval_field_proxy P X hX γ M hM
    let eval : Ω → TestFn → ℝ := fun ω f => X ω f
    have heval : Measurable eval := by
      rw [measurable_pi_iff]
      exact fun f => (hX.2 f).1
    let G : Ω → gmcTiltCoordinateIndex → ℝ := fun ω i =>
      match i with
      | .inl f => eval ω f
      | .inr j => (E (eval ω) j).toReal
    have hG : Measurable G := by
      rw [measurable_pi_iff]
      intro i
      cases i with
      | inl f => fun_prop
      | inr j =>
        fun_prop
    have hEq : (fun ω => gmcTiltCoordinatePath (eval ω) (M ω)) =ᵐ[P] G := by
      filter_upwards [hEae] with ω hω
      funext i
      cases i with
      | inl f => rfl
      | inr j =>
        have hcoord := congrFun hω j
        exact congrArg ENNReal.toReal hcoord
    grind
  let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (L ω - gaussianVariance P L / 2))
  let Q : Measure Ω := P.withDensity density
  let leftPath : Ω → gmcTiltCoordinateIndex → ℝ := fun ω =>
    gmcTiltCoordinatePath (fun f => X ω f) (M ω)
  let shift : TestFn → ℝ := fun f => gaussianCovariance P (fun ω => X ω f) L
  let rightPath : Ω → gmcTiltCoordinateIndex → ℝ := fun ω =>
    gmcTiltCoordinatePath (fun f => X ω f + shift f)
      ((M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * c z))))
  have hQprob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    dsimp [Q]
    simp
    simpa [density] using
      @equatorGFF_gaussianL2_tilt_density_integral_eq_one Ω _ P hX.1 X hX Xc hXc L hL
  obtain ⟨leftProxy, hleftProxyMeas, hleftProxyAE⟩ :=
    exists_measurable_unweighted_fullPath_proxy
  have hdenAEMeas : AEMeasurable density P := by
    have hLmeas : AEMeasurable L P := hL.1.aestronglyMeasurable.aemeasurable
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.measurable_exp.comp_aemeasurable (hLmeas.sub_const _))
  have hleftProxyQ : leftPath =ᵐ[Q] leftProxy := by
    exact (withDensity_ae_eq hdenAEMeas (by
      filter_upwards [] with ω
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')).2 (by assumption)
  have hleftAEMeas : AEMeasurable leftPath Q :=
    hleftProxyMeas.aemeasurable.congr hleftProxyQ.symm
  obtain ⟨u, w, -, hw, hconv, heventual, -⟩ :=
    equatorGFF_expCovariance_finiteCoordinate_tendstoInMeasure
      P X hX Xc hXc γ M hM L hL c hc (∅ : Finset gmcTiltCoordinateIndex)
  have hwEq : ∀ z : ℂ, w z = Real.exp (γ * c z) := by
    intro z
    exact equatorGFF_expCovariance_weight_limit_value
      P Xc L γ c hc u w hconv heventual z
  obtain ⟨rightProxy, hrightProxyMeas, hrightProxyAE⟩ :=
    exists_measurable_weighted_fullPath_proxy P X hX γ M hM shift w
  have hrightWeightEq (ω : Ω) :
      (M ω).withDensity (fun z => ENNReal.ofReal (w z)) =
      (M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * c z))) := by
    congr 1
    funext z
    rw [hwEq z]
  have hrightProxyEq : rightPath =ᵐ[P] rightProxy := by
    have hEq : (fun ω => gmcTiltCoordinatePath (fun f => X ω f + shift f)
        ((M ω).withDensity (fun z => ENNReal.ofReal (w z)))) = rightPath := by
      funext ω
      rw [hrightWeightEq ω]
    exact hEq.symm ▸ hrightProxyAE
  have hrightAEMeas : AEMeasurable rightPath P :=
    hrightProxyMeas.aemeasurable.congr hrightProxyEq.symm
  let leftMeasure : Measure (gmcTiltCoordinateIndex → ℝ) := Measure.map leftPath Q
  let rightMeasure := Measure.map rightPath P
  let C :=
    MeasureTheory.measurableCylinders (fun _ : gmcTiltCoordinateIndex => ℝ)
  have hCylinder : ∀ A ∈ C, leftMeasure A = rightMeasure A := by
    intro A hA
    obtain ⟨s, S, hS, rfl⟩ :=
      (MeasureTheory.mem_measurableCylinders
        A).mp hA
    let leftFinite : Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun ω =>
      gmcTiltFiniteCoordinatePath s (X ω) (M ω)
    let rightFinite : Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun ω =>
      gmcTiltFiniteCoordinatePath s
        (fun f => X ω f + shift f)
        ((M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * c z))))
    have hRestr : Measurable
        (fun φ : gmcTiltCoordinateIndex → ℝ => fun i : {i // i ∈ s} => φ i.1) := by
      rw [measurable_pi_iff]
      intro i
      exact measurable_pi_apply _
    have hleftFiniteComp : leftFinite =
        (fun φ => (φ ·.1)) ∘ leftPath := by
      funext ω
      rfl
    have hrightFiniteComp : rightFinite =
        (fun φ => (φ ·.1)) ∘ rightPath := by
      funext ω
      rfl
    have hleftFiniteAEMeas : AEMeasurable leftFinite Q := by
      exact hRestr.comp_aemeasurable hleftAEMeas
    have hrightFiniteAEMeas : AEMeasurable rightFinite P := by
      exact hRestr.comp_aemeasurable hrightAEMeas
    have hmap := congrArg (fun μ : Measure (∀ _i : {i // i ∈ s}, ℝ) => μ S) (by
      simpa [leftFinite, rightFinite, Q, density, shift] using
        equatorGFF_finiteGmcCoordinate_limit_law P X hX Xc hXc γ M hM L hL c hc s)
    rw [Measure.map_apply_of_aemeasurable hleftFiniteAEMeas hS,
      Measure.map_apply_of_aemeasurable hrightFiniteAEMeas hS] at hmap
    have hpreLeft : leftPath ⁻¹' MeasureTheory.cylinder s S = leftFinite ⁻¹' S := by
      ext ω
      simp only [Set.mem_preimage, MeasureTheory.mem_cylinder]
      rfl
    have hpreRight : rightPath ⁻¹' MeasureTheory.cylinder s S = rightFinite ⁻¹' S := by
      ext ω
      simp only [Set.mem_preimage, MeasureTheory.mem_cylinder]
      rfl
    calc
      leftMeasure (MeasureTheory.cylinder s S) = Q (leftPath ⁻¹' MeasureTheory.cylinder s S) := by
        rw [Measure.map_apply_of_aemeasurable hleftAEMeas hS.cylinder]
      _ = Q (leftFinite ⁻¹' S) := by rfl
      _ = P (rightFinite ⁻¹' S) := hmap
      _ = P (rightPath ⁻¹' MeasureTheory.cylinder s S) := by rfl
    rw [Measure.map_apply_of_aemeasurable hrightAEMeas hS.cylinder]
  have hUnivC : Set.univ ∈ C :=
    MeasureTheory.univ_mem_measurableCylinders _
  have hRightUniv : rightMeasure Set.univ = 1 := by
    dsimp [rightMeasure]
    exact Measure.map_apply_of_aemeasurable hrightAEMeas MeasurableSet.univ ▸ hX.1.measure_univ
  have hFiniteLeft : IsFiniteMeasure leftMeasure := ⟨by simp⟩
  have hUnivEq : leftMeasure Set.univ = rightMeasure Set.univ := by
    conv_lhs => dsimp [leftMeasure]; simp
    rw [hRightUniv]
  exact @ext_of_generate_finite (gmcTiltCoordinateIndex → ℝ) _ leftMeasure rightMeasure C
    (by simpa [C] using
      (MeasureTheory.generateFrom_measurableCylinders
       ).symm)
    MeasureTheory.isPiSystem_measurableCylinders hFiniteLeft hCylinder hUnivEq

/-! The general GMC tilt identity after passing the finite-coordinate laws to their limit. -/

private theorem exists_measurable_weighted_path_proxy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (shift : TestFn → ℝ) (w : BoundedContinuousFunction ℂ ℝ) :
    ∃ G : Ω → gmcTiltCoordinateIndex → ℝ,
      Measurable G ∧
      (fun ω => gmcTiltCoordinatePath (fun f => X ω f + shift f)
        ((M ω).withDensity (fun z => ENNReal.ofReal (w z)))) =ᵐ[P] G := by
  classical
  have heval := fun f => (hX.2 f).1
  rw [← measurable_pi_iff] at heval
  have hW :=
    ENNReal.measurable_ofReal.comp w.continuous.measurable
  have hcoord : ∀ j : Option (ℚ × ℚ),
      ∃ g : (TestFn → ℝ) → ℝ, Measurable g ∧
        (fun ω => ((M ω).withDensity (fun z => ENNReal.ofReal (w z))
          (gmcTiltCoordinateSet j)).toReal) =ᵐ[P]
          fun ω => g (X ω) := by
    intro j
    let B := gmcTiltCoordinateSet j
    have hB : MeasurableSet B := by
      cases j with
      | none => exact MeasurableSet.univ
      | some i => exact gmcLowerBox_measurableSet i
    let H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun _ μ =>
      (μ.withDensity (fun z => ENNReal.ofReal (w z))) B
    obtain ⟨gE, hgE, hEq⟩ :=
      equatorGFF_GMC_function_field_proxy P X hX γ M hM H (by
        have hEval : (fun μ : Measure ℂ =>
            (μ.withDensity (fun z => ENNReal.ofReal (w z))) B) =
            fun μ => ∫⁻ z, B.indicator (fun z => ENNReal.ofReal (w z)) z ∂μ := by
          funext μ
          rw [withDensity_apply _ hB, ← lintegral_indicator hB]
        convert (Measure.measurable_lintegral (hW.indicator hB)).comp measurable_snd using 1
        funext p
        exact congrFun hEval _)
    let g : (TestFn → ℝ) → ℝ := fun q => (gE q).toReal
    have hg := ENNReal.measurable_toReal.comp hgE
    refine ⟨g, hg, ?_⟩
    filter_upwards [hEq] with ω hω
    exact congrArg ENNReal.toReal hω
  choose g hg hEq using hcoord
  let eval : Ω → TestFn → ℝ := fun ω f => X ω f
  let G : Ω → gmcTiltCoordinateIndex → ℝ := fun ω i =>
    match i with
    | .inl f => eval ω f + shift f
    | .inr j => g j (eval ω)
  have hG : Measurable G := by
    rw [measurable_pi_iff]
    intro i
    cases i with
    | inl f => exact (hX.2 f).1.add measurable_const
    | inr j => fun_prop
  have hEqAll : (fun ω => gmcTiltCoordinatePath
      (fun f => X ω f + shift f)
      ((M ω).withDensity (fun z => ENNReal.ofReal (w z)))) =ᵐ[P] G := by
    filter_upwards [(ae_all_iff.mpr hEq)] with ω hω
    funext i
    cases i with
    | inl f => rfl
    | inr j => exact hω j
  grind

private theorem weightedMeasure_isFinite
    (μ : Measure ℂ) [IsFiniteMeasure μ]
    (w : BoundedContinuousFunction ℂ ℝ) :
    IsFiniteMeasure (μ.withDensity (fun z => ENNReal.ofReal (w z))) := by
  apply MeasureTheory.isFiniteMeasure_withDensity
  have hpoint : ∀ z, ENNReal.ofReal (w z) ≤ ENNReal.ofReal ‖w‖ := by
    intro z
    apply ENNReal.ofReal_le_ofReal
    exact le_trans (le_abs_self _) (w.norm_coe_le_norm z)
  have hbound : (∫⁻ z, ENNReal.ofReal (w z) ∂μ) ≤ ENNReal.ofReal ‖w‖ * μ Set.univ := by
    exact le_of_le_of_eq (lintegral_mono hpoint) (lintegral_const _)
  have hprod : ENNReal.ofReal ‖w‖ * μ Set.univ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt (measure_lt_top μ Set.univ))
  grind

private theorem gmcTilt_density_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr)
    (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L) :
    let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
      (Real.exp (L ω - gaussianVariance P L / 2))
    AEMeasurable density P ∧ ∀ᵐ ω ∂P, density ω ≠ 0 := by
  dsimp
  constructor
  · have hLmeas := hL.1.aestronglyMeasurable.aemeasurable
    fun_prop
  · filter_upwards [] with ω
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

/-- General GMC Cameron--Martin identity for every measurable nonnegative functional of the
test field and the limiting chaos measure. -/
theorem _root_.DOZZ.equatorGFF_GMC_tilt
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L) (c : BoundedContinuousFunction ℂ ℝ)
    (hc : TendstoUniformly
      (fun (r : ℝ) (x : ℂ) => gaussianCovariance P (fun ω => Xc ω x r) L) c atTop)
    (H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H q.1 q.2)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) *
        H (fun f => X ω f) (M ω) ∂P) =
      ∫⁻ ω, H (fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L)
        ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp (γ * c x)))) ∂P := by
  have _ := hγ
  have _ := hγ2
  classical
  have exists_measurable_unweighted_path_proxy :
      ∃ G : Ω → gmcTiltCoordinateIndex → ℝ,
        Measurable G ∧
        (fun ω => gmcTiltCoordinatePath (fun f => X ω f) (M ω)) =ᵐ[P] G := by
    obtain ⟨E, hE, hEae⟩ := equatorGFF_GMC_finiteEval_field_proxy P X hX γ M hM
    let eval : Ω → TestFn → ℝ := fun ω f => X ω f
    have heval : Measurable eval := by
      rw [measurable_pi_iff]
      exact fun f => (hX.2 f).1
    let G : Ω → gmcTiltCoordinateIndex → ℝ := fun ω i =>
      match i with
      | .inl f => eval ω f
      | .inr j => (E (eval ω) j).toReal
    have hG : Measurable G := by
      rw [measurable_pi_iff]
      intro i
      cases i with
      | inl f => fun_prop
      | inr j =>
        fun_prop
    have hEq : (fun ω => gmcTiltCoordinatePath (eval ω) (M ω)) =ᵐ[P] G := by
      filter_upwards [hEae] with ω hω
      funext i
      cases i with
      | inl f => rfl
      | inr j =>
        have hcoord := congrFun hω j
        exact congrArg ENNReal.toReal hcoord
    grind
  let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (L ω - gaussianVariance P L / 2))
  let eval : Ω → TestFn → ℝ := fun ω f => X ω f
  let shift : TestFn → ℝ := fun f => gaussianCovariance P (fun ω => X ω f) L
  let leftPath : Ω → gmcTiltCoordinateIndex → ℝ := fun ω =>
    gmcTiltCoordinatePath (eval ω) (M ω)
  let rightPath : Ω → gmcTiltCoordinateIndex → ℝ := fun ω =>
    gmcTiltCoordinatePath (fun f => eval ω f + shift f)
      ((M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * c z))))
  let decode : (gmcTiltCoordinateIndex → ℝ) →
      (TestFn → ℝ) × (Option (ℚ × ℚ) → ℝ≥0∞) := fun v =>
    (fun f => v (.inl f), fun j => ENNReal.ofReal (v (.inr j)))
  obtain ⟨G, hG, hGfactor⟩ := gmc_measurable_function_factors_through_finite_eval H hH
  have hdecode : Measurable decode := by
    apply Measurable.prodMk
    · fun_prop
    · fun_prop
  let K : (gmcTiltCoordinateIndex → ℝ) → ℝ≥0∞ := fun v => G (decode v)
  have hK := hG.comp hdecode
  obtain ⟨u, w, -, hw, hconv, heventual, -⟩ :=
    equatorGFF_expCovariance_finiteCoordinate_tendstoInMeasure
      P X hX Xc hXc γ M hM L hL c hc (∅ : Finset gmcTiltCoordinateIndex)
  have hwEq : ∀ z : ℂ, w z = Real.exp (γ * c z) := by
    intro z
    exact equatorGFF_expCovariance_weight_limit_value
      P Xc L γ c hc u w hconv heventual z
  obtain ⟨leftProxy, hleftProxyMeas, hleftProxyAE⟩ :=
    exists_measurable_unweighted_path_proxy
  have hleftAE_P := hleftProxyAE
  have hleftAEMeasP :=
    hleftProxyMeas.aemeasurable.congr hleftAE_P.symm
  have hdenData := gmcTilt_density_aemeasurable P X L hL
  have hdenAEMeas : AEMeasurable density P := by
    measurability
  have hleftAEMeasQ :=
    hleftProxyMeas.aemeasurable.congr ((withDensity_ae_eq hdenAEMeas hdenData.2).2 hleftAE_P).symm
  obtain ⟨rightProxy, hrightProxyMeas, hrightProxyAE⟩ :=
    exists_measurable_weighted_path_proxy P X hX γ M hM shift w
  have hweightEq (ω : Ω) :
      (M ω).withDensity (fun z => ENNReal.ofReal (w z)) =
      (M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * c z))) := by
    congr 1
    funext z
    rw [hwEq z]
  have hrightAE_P : rightPath =ᵐ[P] rightProxy := by
    have hEq : (fun ω => gmcTiltCoordinatePath (fun f => eval ω f + shift f)
        ((M ω).withDensity (fun z => ENNReal.ofReal (w z)))) = rightPath := by
      funext ω
      rw [hweightEq ω]
    exact hEq.symm ▸ hrightProxyAE
  have hFiniteLeft (ω : Ω) := hM.1 ω
  have hDecodeLeft (ω : Ω) : decode (leftPath ω) =
      (eval ω, gmcFiniteMeasureEval ⟨M ω, hFiniteLeft ω⟩) := by
    apply Prod.ext
    · funext f
      rfl
    · funext j
      simp only [decode, leftPath, gmcTiltCoordinatePath,
        gmcFiniteMeasureEval, gmcTiltCoordinateSet]
      rw [ENNReal.ofReal_toReal
        (@MeasureTheory.measure_ne_top ℂ _ (M ω) (hFiniteLeft ω) _)]
      rfl
  have hLeftFactor (ω : Ω) : H (eval ω) (M ω) = K (leftPath ω) := by
    have hfactor := congrFun hGfactor (eval ω, ⟨M ω, hFiniteLeft ω⟩)
    have hfactor' := hfactor
    calc
      _ =
          G (eval ω, gmcFiniteMeasureEval ⟨M ω, hFiniteLeft ω⟩) := hfactor'
      _ = G (decode (leftPath ω)) := by rw [hDecodeLeft]
      _ = K (leftPath ω) := rfl
  have hFiniteRight (ω : Ω) : IsFiniteMeasure
      ((M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * c z)))) := by
    rw [← hweightEq ω]
    exact weightedMeasure_isFinite _ w
  have hDecodeRight (ω : Ω) : decode (rightPath ω) =
      ((fun f => eval ω f + shift f),
        gmcFiniteMeasureEval ⟨(M ω).withDensity
          (fun z => ENNReal.ofReal (Real.exp (γ * c z))), hFiniteRight ω⟩) := by
    apply Prod.ext
    · funext f
      rfl
    · funext j
      simp only [decode, rightPath, gmcTiltCoordinatePath,
        gmcFiniteMeasureEval, gmcTiltCoordinateSet]
      rw [ENNReal.ofReal_toReal
        (@MeasureTheory.measure_ne_top ℂ _
          ((M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * c z))))
          (hFiniteRight ω) _)]
      rfl
  have hRightFactor (ω : Ω) :
      H (fun f => eval ω f + shift f)
        ((M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * c z)))) =
      K (rightPath ω) := by
    let μω := (M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * c z)))
    have hfactor := congrFun hGfactor
      ((fun f => eval ω f + shift f), ⟨μω, hFiniteRight ω⟩)
    calc
      _ =
          G ((fun f => eval ω f + shift f), gmcFiniteMeasureEval ⟨μω, hFiniteRight ω⟩) := hfactor
      _ = G (decode (rightPath ω)) := by rw [hDecodeRight]
      _ = K (rightPath ω) := rfl
  trans ∫⁻ ω, density ω * K (leftPath ω) ∂P
  · apply lintegral_congr_ae
    filter_upwards [] with ω
    rw [hLeftFactor ω]
  trans ∫⁻ y, K y ∂Measure.map leftPath (P.withDensity density)
  · refine Eq.trans ?_ (lintegral_map' hK.aemeasurable hleftAEMeasQ).symm
    symm
    exact lintegral_withDensity_eq_lintegral_mul₀ hdenAEMeas (hK.aemeasurable.comp_aemeasurable hleftAEMeasP)
  rw [equatorGFF_GMC_fullCoordinate_limit_law
  P X hX γ M hM Xc hXc L hL c hc]
  refine Eq.trans (lintegral_map' hK.aemeasurable (hrightProxyMeas.aemeasurable.congr hrightAE_P.symm)) ?_
  apply lintegral_congr_ae
  filter_upwards [] with ω
  rw [hRightFactor ω]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Proof of `DOZZ.equatorGFF_GMC_vertex_tilt` (exact vertex-insertion tilt) from the general GMC
tilt theorem. -/

/-- The finite-circle vertex tilt is the specialization of the general chaos tilt to a finite
linear combination of circle averages. -/
theorem equatorGFF_GMC_vertex_tilt
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    {N : ℕ} (α : Fin N → ℝ) (z : Fin N → ℂ) (r : ℝ)
    (H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H q.1 q.2)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ k, α k * Xc ω (z k) r) -
        gaussianVariance P (fun ω' => ∑ k, α k * Xc ω' (z k) r) / 2)) *
        H (fun f => X ω f) (M ω) ∂P) =
      ∫⁻ ω, H (fun f => X ω f + ∑ k, α k * circleCross (z k) r f)
        ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp
          (γ * ∑ k, α k * ∫ v, gffKernel x v ∂circleMeasure (z k) r)))) ∂P := by
  /- If the general chaos-tilt identity is available for every Gaussian `L²` limit and every
uniform covariance limit, then its specialization to a finite weighted collection of insertion
circles is the vertex-tilt identity. The single premise is the general tilt identity; the
specialization inputs are proved in `GMCVertexTiltInputs`. -/
  have equatorGFF_GMC_vertex_tilt_of_general_tilt
      (hTilt : (_hγ : 0 < γ) → (_hγ2 : γ < 2) →
        (_hM : IsGMCOf P X γ M) →
        (_hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H q.1 q.2)) →
        ∀ (L : Ω → ℝ) (_hL : IsGaussianL2Limit P X L)
        (c : BoundedContinuousFunction ℂ ℝ)
        (_hc : TendstoUniformly
          (fun (s : ℝ) (x : ℂ) => gaussianCovariance P (fun ω => Xc ω x s) L) c atTop),
        (∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) *
            H (fun f => X ω f) (M ω) ∂P) =
          ∫⁻ ω, H (fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L)
            ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp (γ * c x)))) ∂P) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ k, α k * Xc ω (z k) r) -
          gaussianVariance P (fun ω' => ∑ k, α k * Xc ω' (z k) r) / 2)) *
          H (fun f => X ω f) (M ω) ∂P) =
        ∫⁻ ω, H (fun f => X ω f + ∑ k, α k * circleCross (z k) r f)
          ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp
            (γ * ∑ k, α k * ∫ v, gffKernel x v ∂circleMeasure (z k) r)))) ∂P := by
    classical
    let L : Ω → ℝ := fun ω => ∑ k, α k * Xc ω (z k) r
    obtain ⟨c, hpotential, hcov⟩ :=
      circleAverage_sum_covariance_uniform P X hX Xc hXc α z r
    have hfield (ω : Ω) :
        (fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L) =
          (fun f => X ω f + ∑ k, α k * circleCross (z k) r f) := by
      funext f
      exact congrArg _ (by
        simpa only [L] using
          circleAverage_sum_test_covariance P X hX Xc hXc α z r f)
    have hdensity :
        (fun x => ENNReal.ofReal (Real.exp (γ * c x))) =
          (fun x => ENNReal.ofReal (Real.exp
            (γ * ∑ k, α k * ∫ v, gffKernel x v ∂circleMeasure (z k) r))) := by
      funext x
      rw [hpotential x]
    have hmeasure (ω : Ω) :=
      congrArg (M ω).withDensity hdensity
    rw [hTilt hγ hγ2 hM hH L (by
      simpa only [L] using
        circleAverage_sum_isGaussianL2Limit P X hX Xc hXc α z r) c hcov]
    apply lintegral_congr_ae
    exact ae_of_all _ (fun ω => by
      change H (fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L)
          ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp (γ * c x)))) =
        H _
          _
      rw [hfield, hmeasure ω])
  apply equatorGFF_GMC_vertex_tilt_of_general_tilt
  intro hγ' hγ2' hM' hH' L hL c hc
  exact equatorGFF_GMC_tilt P X hX γ hγ' hγ2' M hM' Xc hXc L hL c hc H hH'

/-! A finite-circle root tilt with the limiting GMC as the chaos mark. -/

/-! Spatial integration of a circle root tilt with a fixed limiting chaos mark. -/

/-- Spatial integration of the Wick root density is integration against the cutoff chaos. -/
theorem regularizedGMC_root_sample_lintegral
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (Ψ : ℂ × Ω → ℝ≥0∞) (hΨ : Measurable Ψ) :
    (∫⁻ ω, ∫⁻ u, Ψ (u, ω) ∂regularizedGMC P Xc γ r ω ∂P) =
      ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * Xc ω u r - γ ^ 2 / 2 *
        ∫ ω', Xc ω' u r ^ 2 ∂P)) * Ψ (u, ω) ∂P ∂gmcReferenceMeasure := by
  let _ := hX.1
  let V : ℂ → ℝ := fun u => ∫ ω, Xc ω u r ^ 2 ∂P
  let b : ℂ → ℝ≥0∞ := fun u => ENNReal.ofReal (normPlus u ^ (-4 : ℝ))
  let w : ℂ × Ω → ℝ≥0∞ := fun q => ENNReal.ofReal
    (Real.exp (γ * Xc q.2 q.1 r - γ ^ 2 / 2 * V q.1))
  have hV : Measurable V := by
    have hg : Measurable (fun q : ℂ × Ω => Xc q.2 q.1 r ^ 2) :=
      ((hXc.1 r).comp measurable_swap).pow_const 2
    exact hg.stronglyMeasurable.integral_prod_right.measurable
  have hn : Measurable normPlus :=
    measurable_const.max measurable_norm
  have hb : Measurable b := by
    apply ENNReal.measurable_ofReal.comp
    have heq : (normPlus · ^ (-4 : ℝ)) =
        fun u => Real.exp ((-4) * Real.log (normPlus u)) := by
      funext u
      rw [Real.rpow_def_of_pos (by unfold normPlus; positivity), mul_comm]
    exact heq ▸ Real.measurable_exp.comp
      (measurable_const.mul (Real.measurable_log.comp hn))
  have hw : Measurable w := by
    have hx : Measurable (fun q : ℂ × Ω => Xc q.2 q.1 r) :=
      (hXc.1 r).comp measurable_swap
    have hv : Measurable (fun q : ℂ × Ω => V q.1) := hV.comp measurable_fst
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul hx).sub (measurable_const.mul hv)))
  have hprod : Measurable (fun q : Ω × ℂ => b q.2 * w (q.2, q.1) * Ψ (q.2, q.1)) :=
    ((hb.comp measurable_snd).mul (hw.comp measurable_swap)).mul
      (hΨ.comp measurable_swap)
  trans ∫⁻ u, b u * ∫⁻ ω, w (u, ω) * Ψ (u, ω) ∂P ∂volume
  · trans ∫⁻ ω, ∫⁻ u, b u * w (u, ω) * Ψ (u, ω) ∂volume ∂P
    · apply lintegral_congr
      intro ω
      have hs : Measurable (fun u => Ψ (u, ω)) :=
        hΨ.comp (measurable_id.prodMk measurable_const)
      rw [regularizedGMC]
      change (∫⁻ u, Ψ (u, ω) ∂volume.withDensity (fun u => ENNReal.ofReal
        (Real.exp (γ * Xc ω u r - γ ^ 2 / 2 * V u) * normPlus u ^ (-4 : ℝ)))) = _
      rw [lintegral_withDensity_eq_lintegral_mul volume (by
        have hx : Measurable (Xc ω · r) :=
          (hXc.1 r).comp (measurable_const.prodMk measurable_id)
        fun_prop) hs]
      apply lintegral_congr
      intro u
      dsimp [b, w, V]
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      ac_rfl
    rw [← lintegral_prod _ hprod.aemeasurable, lintegral_prod_symm _ hprod.aemeasurable]
    apply lintegral_congr
    intro u
    simp only [mul_assoc]
    exact lintegral_const_mul _
      ((hw.mul hΨ).comp (measurable_const.prodMk measurable_id))
  refine Eq.trans ?_ rfl
  exact (lintegral_withDensity_eq_lintegral_mul volume hb (hw.mul hΨ).lintegral_prod_right').symm

/-- The integrated finite-circle root identity with the limiting chaos as its mark. -/
theorem regularizedGMC_integrated_rooted_limiting_mark_identity
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMmeas : Measurable M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ)
    (H : ℂ → (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun q : ℂ × ((TestFn → ℝ) × Measure ℂ) =>
      H q.1 q.2.1 q.2.2)) :
    (∫⁻ ω, ∫⁻ u, H u (fun f => X ω f) (M ω) ∂regularizedGMC P Xc γ r ω ∂P) =
      ∫⁻ u, ∫⁻ ω, H u (fun f => X ω f + γ * circleCross u r f)
        ((M ω).withDensity (fun x => ENNReal.ofReal
          (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u r)))) ∂P
        ∂gmcReferenceMeasure := by
  have hfield := fun f => (hX.2 f).1
  rw [← measurable_pi_iff] at hfield
  have hobs : Measurable (fun q : ℂ × Ω => H q.1 (fun f => X q.2 f) (M q.2)) :=
    hH.comp (measurable_fst.prodMk
      ((hfield.comp measurable_snd).prodMk (hMmeas.comp measurable_snd)))
  rw [regularizedGMC_root_sample_lintegral P X hX Xc hXc γ r _ hobs]
  apply lintegral_congr
  intro u
  /- The exact single-circle tilt retains an arbitrary limiting chaos version as its mark. -/
  have ht := equatorGFF_GMC_vertex_tilt P X hX γ hγ hγ2 M hM Xc hXc
    (fun _ : Fin 1 => γ) (fun _ => u) r (H u) (hH.comp (measurable_const.prodMk measurable_id))
  simp only [Fin.sum_univ_one] at ht
  rw [show gaussianVariance P (fun ω => γ * Xc ω u r) =
      γ ^ 2 * ∫ ω, Xc ω u r ^ 2 ∂P by
    rw [gaussianVariance, gaussianCovariance, ← integral_const_mul _ _]
    ring] at ht
  have hleft (ω : Ω) : γ * Xc ω u r -
      (γ ^ 2 * ∫ ω', Xc ω' u r ^ 2 ∂P) / 2 =
      γ * Xc ω u r - γ ^ 2 / 2 * ∫ ω', Xc ω' u r ^ 2 ∂P := by ring
  have hright (x : ℂ) : γ * (γ * ∫ v, gffKernel x v ∂circleMeasure u r) =
      γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u r := by ring
  simpa [hleft, hright] using ht

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasurableSpace MeasureTheory
open scoped Distributions _root_.ENNReal

/-! Factoring root-dependent observables through determining real coordinates. -/

/-- A measurable root/field/finite-measure observable has a measurable representative on the
root and real determining-coordinate path. -/
theorem rooted_observable_factors_through_coordinates
    (H : ℂ → (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun q : ℂ × ((TestFn → ℝ) × Measure ℂ) => H q.1 q.2.1 q.2.2)) :
    ∃ K : ℂ × (gmcTiltCoordinateIndex → ℝ) → ℝ≥0∞, Measurable K ∧
      ∀ (u : ℂ) (q : TestFn → ℝ) (μ : Measure ℂ), IsFiniteMeasure μ →
        H u q μ = K (u, gmcTiltCoordinatePath q μ) := by
  let Q := TestFn → ℝ
  let E := Option (ℚ × ℚ) → ℝ≥0∞
  let lift : ℂ × (Q × FiniteMeasure ℂ) → ℂ × (Q × E) :=
    Prod.map id gmcJointFiniteEval
  have hJoint : MeasurableSpace.comap gmcJointFiniteEval
      (inferInstance : MeasurableSpace (Q × E)) =
      (inferInstance : MeasurableSpace (Q × FiniteMeasure ℂ)) := by
    change MeasurableSpace.comap (fun p : Q × FiniteMeasure ℂ =>
      (p.1, gmcFiniteMeasureEval p.2))
      ((inferInstance : MeasurableSpace Q).prod (inferInstance : MeasurableSpace E)) =
      (inferInstance : MeasurableSpace Q).prod (inferInstance : MeasurableSpace (FiniteMeasure ℂ))
    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.prod, show (inferInstance : MeasurableSpace (FiniteMeasure ℂ)) =
          MeasurableSpace.comap gmcFiniteMeasureEval (inferInstance : MeasurableSpace E) from
            gmcFiniteMeasure_sigma_eq,
      MeasurableSpace.comap_comp]
    rfl
  have hPull' : @Measurable (ℂ × (Q × FiniteMeasure ℂ)) ℝ≥0∞
      (MeasurableSpace.comap lift inferInstance) inferInstance
      (fun p => H p.1 p.2.1 p.2.2) := by
    convert! hH.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd |>.prodMk
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))) using 1
    change MeasurableSpace.comap (Prod.map id gmcJointFiniteEval)
      ((inferInstance : MeasurableSpace ℂ).prod inferInstance) = _
    rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id, hJoint]
    rfl
  obtain ⟨G, hG, hGfactor⟩ := hPull'.exists_eq_measurable_comp
  let decode : (gmcTiltCoordinateIndex → ℝ) → Q × E := fun v =>
    (fun f => v (.inl f), fun j => ENNReal.ofReal (v (.inr j)))
  have hd : Measurable decode := by
    apply Measurable.prodMk
    · fun_prop
    · fun_prop
  refine ⟨fun p => G (p.1, decode p.2),
    hG.comp (measurable_fst.prodMk (hd.comp measurable_snd)), ?_⟩
  intro u q μ hμ
  have hf := congrFun hGfactor (u, (q, ⟨μ, hμ⟩))
  change H u q μ = G (u, gmcJointFiniteEval (q, ⟨μ, hμ⟩)) at hf
  change _ = G (u, decode (gmcTiltCoordinatePath q μ))
  conv_rhs => arg 1; arg 2; equals gmcJointFiniteEval (q, ⟨μ, hμ⟩) =>
    apply Prod.ext
    · rfl
    · funext j
      change ENNReal.ofReal (μ (gmcTiltCoordinateSet j)).toReal =
        gmcFiniteMeasureEval ⟨μ, hμ⟩ j
      rw [ENNReal.ofReal_toReal (@measure_ne_top ℂ _ μ hμ _)]
      rfl
  exact hf

end DOZZ.Proofs
