/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.Construction.GMCBoxMassLimit
public import DOZZ.GMC.Construction.GMCWeightedBoxMass
public import DOZZ.GMC.Construction.GMCWeightedBoxMassVarying
public import DOZZ.GMC.Construction.GMCVaryingWeightedTotalMassLimit
public import DOZZ.GMC.Construction.GMCExpCovarianceWeight
public import DOZZ.GMC.Construction.GMCGeneralTiltBasisProxy
public import DOZZ.GMC.Construction.RootedSizeBiasedLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.EMetricSpace.Pi

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

private theorem tendstoInMeasure_pi_of_coord
    {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ℝ → α → (∀ _i : {i // i ∈ s}, ℝ))
    (g : α → (∀ _i : {i // i ∈ s}, ℝ))
    (hcoord : ∀ i : {i // i ∈ s},
      TendstoInMeasure μ (fun r ω => f r ω i) atTop (fun ω => g ω i)) :
    TendstoInMeasure μ f atTop g := by
  intro ε hε
  let A : ℝ → {i // i ∈ s} → Set α := fun r i => {ω | ε ≤ edist (f r ω i) (g ω i)}
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [A] using tendsto_finsetSum (s := Finset.univ) fun i _ => hcoord i ε hε)
    (fun _ => zero_le) fun r => (measure_mono fun ω hω => by
      by_contra hnot
      have hsup : Finset.univ.sup (fun i : {i // i ∈ s} => edist (f r ω i) (g ω i)) < ε :=
        (Finset.sup_lt_iff hε).2 fun i _ => lt_of_not_ge fun hi => hnot (Set.mem_iUnion.2 ⟨i, hi⟩)
      change ε ≤ edist (f r ω) (g ω) at hω
      rw [edist_pi_def] at hω; exact not_lt_of_ge hω hsup).trans
      (by simpa [A] using measure_biUnion_finset_le (μ := μ) Finset.univ (A r))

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
  simpa [div_eq_mul_inv, mul_comm, measure_univ] using htilt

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
  refine ⟨u, w, hu, hw, hconv, heventual, ?_⟩
  have hBCF : TendstoInMeasure P
      (fun r ω => gmcTiltFiniteCoordinatePath s
        (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
        ((regularizedGMC P Xc γ r ω).withDensity (fun z => ENNReal.ofReal (u r z)))) atTop
      (fun ω => gmcTiltFiniteCoordinatePath s
        (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
        ((M ω).withDensity (fun z => ENNReal.ofReal (w z)))) := by
    refine tendstoInMeasure_pi_of_coord P s _ _ fun i => ?_
    change TendstoInMeasure P
      (fun r ω => gmcTiltCoordinatePath (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
        ((regularizedGMC P Xc γ r ω).withDensity (fun z => ENNReal.ofReal (u r z))) i.1) atTop
      (fun ω => gmcTiltCoordinatePath (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
        ((M ω).withDensity (fun z => ENNReal.ofReal (w z))) i.1)
    rcases i.1 with f | j
    · exact fun ε hε => by simp [gmcTiltCoordinatePath, hε.ne']
    · cases j with
      | none =>
        simpa [gmcTiltCoordinatePath, gmcTiltCoordinateSet] using
          regularizedGMC_varyingWithDensity_univ_mass_tendstoInMeasure P X hX Xc hXc γ M hM u hu w hw hconv
      | some j =>
        let fL : ℝ → Ω → ℝ := fun r ω =>
          (((regularizedGMC P Xc γ r ω).withDensity (fun z => ENNReal.ofReal (u r z))) (gmcLowerBox j)).toReal
        let fR : ℝ → Ω → ℝ := fun r ω =>
          (((regularizedGMC P Xc γ r ω).withDensity (fun z => ENNReal.ofReal (w z))) (gmcLowerBox j)).toReal
        let y : Ω → ℝ := fun ω => (((M ω).withDensity (fun z => ENNReal.ofReal (w z))) (gmcLowerBox j)).toReal
        have hfg := (tendstoInMeasure_iff_norm.mp
          (regularizedGMC_varyingWithDensity_box_mass_diff_tendstoInMeasure P X hX Xc hXc γ u hu w hw hconv j))
        have hgy := (tendstoInMeasure_iff_norm.mp
          (regularizedGMC_withDensity_box_mass_tendstoInMeasure P X hX Xc hXc γ M hM w hw j))
        suffices TendstoInMeasure P fL atTop y by simpa [gmcTiltCoordinatePath, gmcTiltCoordinateSet, fL, y] using this
        rw [tendstoInMeasure_iff_norm]; intro ε hε
        have hδ : 0 < ε / 2 := half_pos hε
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) atTop (𝓝 0))
          (by simpa [sub_zero] using (hfg (ε / 2) hδ).add (hgy (ε / 2) hδ))
          (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun r => (measure_mono fun ω hω => by
            by_contra hnot
            rcases not_or.mp (by simpa only [Set.mem_union] using hnot) with ⟨h1, h2⟩
            exact not_le_of_gt (by
              have hle : ‖fL r ω - y ω‖ ≤ ‖fL r ω - fR r ω‖ + ‖fR r ω - y ω‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le (fL r ω - fR r ω) (fR r ω - y ω)
              linarith [lt_of_not_ge h1, lt_of_not_ge h2]) hω).trans (measure_union_le _ _))
  exact hBCF.congr' (heventual.mono fun r hr => Eventually.of_forall fun ω => by
    simp only [show (fun z : ℂ => ENNReal.ofReal (u r z)) =
      fun z => ENNReal.ofReal (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L)) from
      funext fun z => by rw [hr z]]) EventuallyEq.rfl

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
    (z : ℂ) : w z = Real.exp (γ * c z) :=
  tendsto_nhds_unique (hconv.tendsto_at z)
    (((Real.continuous_exp.tendsto (γ * c z)).comp (tendsto_const_nhds.mul (hc.tendsto_at z))).congr'
      (heventual.mono fun r hr => (hr z).symm))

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
  let : IsProbabilityMeasure P := hX.1
  let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2))
  let Q : Measure Ω := P.withDensity density
  let field : Ω → TestFn → ℝ := fun ω f => X ω f
  let shift : TestFn → ℝ := fun f => gaussianCovariance P (fun ω => X ω f) L
  let leftCutoff : ℝ → Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun r ω =>
    gmcTiltFiniteCoordinatePath s (field ω) (regularizedGMC P Xc γ r ω)
  let leftLimit : Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun ω => gmcTiltFiniteCoordinatePath s (field ω) (M ω)
  obtain ⟨u, w, _, _, hconv, heventual, hrightMeasure⟩ :=
    equatorGFF_expCovariance_finiteCoordinate_tendstoInMeasure P X hX Xc hXc γ M hM L hL c hc s
  let rightCutoff : ℝ → Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun r ω =>
    gmcTiltFiniteCoordinatePath s (fun f => field ω f + shift f)
      ((regularizedGMC P Xc γ r ω).withDensity (fun z => ENNReal.ofReal (Real.exp
        (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L))))
  let rightLimit : Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun ω =>
    gmcTiltFiniteCoordinatePath s (fun f => field ω f + shift f)
      ((M ω).withDensity (fun z => ENNReal.ofReal (w z)))
  have hfield : Measurable field := measurable_pi_iff.2 fun f => (hX.2 f).1
  have hleftMeas : ∀ r, Measurable (leftCutoff r) := fun r =>
    (measurable_gmcTiltFiniteCoordinatePath s).comp (hfield.prodMk (regularizedGMC_measurable P X hX Xc hXc γ r))
  have hmass : ∫⁻ ω, density ω ∂P = 1 :=
    equatorGFF_gaussianL2_tilt_density_integral_eq_one P X hX Xc hXc L hL
  have hQprob : IsProbabilityMeasure Q := ⟨by dsimp [Q]; rw [withDensity_apply density MeasurableSet.univ]; simpa using hmass⟩
  let : IsProbabilityMeasure Q := hQprob
  have hleftMeasure : TendstoInMeasure Q leftCutoff atTop leftLimit := by
    obtain ⟨E, hE, hEae⟩ := equatorGFF_GMC_finiteEval_field_proxy P X hX γ M hM
    let proxy : Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun ω i => match i.1 with | .inl f => field ω f | .inr j => (E (field ω) j).toReal
    have hproxyMeas : Measurable proxy := measurable_pi_iff.2 fun i => by
      cases hi : i.1 with
      | inl f => simpa [proxy, hi, field, Function.comp_def] using (hX.2 f).1
      | inr j => simpa [proxy, hi, field, Function.comp_def] using ENNReal.measurable_toReal.comp ((measurable_pi_apply j).comp (hE.comp hfield))
    have hproxyAE : leftLimit =ᵐ[P] proxy := hEae.mono fun ω hω => funext fun i => by
      cases hi : i.1 with
      | inl f => simp [leftLimit, gmcTiltFiniteCoordinatePath, gmcTiltCoordinatePath, proxy, field, hi]
      | inr j =>
        simp only [leftLimit, gmcTiltFiniteCoordinatePath, gmcTiltCoordinatePath, proxy, hi, field]
        convert congrArg ENNReal.toReal (congrFun hω j) using 1 <;> (cases j <;> rfl)
    have hbase : TendstoInMeasure P leftCutoff atTop leftLimit := tendstoInMeasure_pi_of_coord P s _ _ fun i => by
      change TendstoInMeasure P (fun r ω => gmcTiltCoordinatePath (field ω) (regularizedGMC P Xc γ r ω) i.1) atTop
        (fun ω => gmcTiltCoordinatePath (field ω) (M ω) i.1)
      rcases i.1 with f | j
      · exact fun ε hε => by simp [gmcTiltCoordinatePath, hε.ne']
      · cases j with
        | none => simpa [gmcTiltCoordinatePath, gmcTiltCoordinateSet] using
            regularizedGMC_withDensity_univ_mass_tendstoInMeasure P X hX Xc hXc γ M hM 1 fun _ => by norm_num
        | some j => simpa [gmcTiltCoordinatePath, gmcTiltCoordinateSet] using
            regularizedGMC_box_mass_tendstoInMeasure P X hX Xc hXc γ M hM j
    have hdenAEMeas : AEMeasurable density P :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.measurable_exp.comp_aemeasurable
        (hL.1.aestronglyMeasurable.aemeasurable.sub_const _))
    exact (tendstoInMeasure_withDensity_of_lintegral_lt_top density (by rw [hmass]; norm_num)
      hleftMeas hproxyMeas (hbase.congr_right hproxyAE)).congr_right
      ((withDensity_ae_eq hdenAEMeas (Eventually.of_forall fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')).2 hproxyAE).symm
  have hrightMeas : ∀ r, Measurable (rightCutoff r) := fun r => by
    have hW : Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp
        (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
        (continuous_gaussianCovariance_circle_of_IsGaussianL2Limit P X hX Xc hXc L hL r).measurable))
    have hμW : Measurable (fun ω => (regularizedGMC P Xc γ r ω).withDensity _) :=
      Measure.measurable_of_measurable_coe _ fun A hA => by
        rw [show (fun ω => (regularizedGMC P Xc γ r ω).withDensity _ A) =
          fun ω => ∫⁻ z, A.indicator _ z ∂regularizedGMC P Xc γ r ω from
          funext fun ω => by rw [withDensity_apply _ hA, ← lintegral_indicator hA]]
        exact (Measure.measurable_lintegral (hW.indicator hA)).comp (regularizedGMC_measurable P X hX Xc hXc γ r)
    exact (measurable_gmcTiltFiniteCoordinatePath s).comp
      ((measurable_pi_iff.2 fun f => (hX.2 f).1.add measurable_const).prodMk hμW)
  have hleftDist : TendstoInDistribution leftCutoff atTop leftLimit (fun _ : ℝ => Q) Q :=
    hleftMeasure.tendstoInDistribution fun r => (hleftMeas r).aemeasurable
  have hrightDist : TendstoInDistribution rightCutoff atTop rightLimit (fun _ : ℝ => P) P :=
    hrightMeasure.tendstoInDistribution fun r => (hrightMeas r).aemeasurable
  have hseq : (fun r : ℝ => (⟨Q.map (leftCutoff r), inferInstance⟩ : ProbabilityMeasure (∀ _i : {i // i ∈ s}, ℝ))) =
      fun r => ⟨P.map (rightCutoff r), inferInstance⟩ :=
    funext fun r => Subtype.ext (equatorGFF_tilted_finiteGmcCoordinate_law_at_cutoff P X hX Xc hXc γ L hL s r)
  have hrightTendsto := hrightDist.tendsto
  rw [← hseq] at hrightTendsto
  have hmapLimit := congrArg Subtype.val (tendsto_nhds_unique hleftDist.tendsto hrightTendsto)
  have hweight : (fun z : ℂ => ENNReal.ofReal (Real.exp (γ * c z))) = fun z => ENNReal.ofReal (w z) :=
    funext fun z => by rw [equatorGFF_expCovariance_weight_limit_value P Xc L γ c hc u w hconv heventual z]
  simpa only [leftLimit, rightLimit, field, shift, Q, density, hweight] using hmapLimit

end DOZZ.Proofs
