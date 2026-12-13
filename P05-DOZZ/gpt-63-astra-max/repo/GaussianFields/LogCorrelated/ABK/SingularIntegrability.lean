/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GaussianFields.LogCorrelated.ABK.Covariance
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public noncomputable section

namespace GaussianFields

open Filter MeasureTheory
open scoped ENNReal Topology

/-!
# GaussianFields.LogCorrelated/ABK/SingularIntegrability

Port of the corresponding GaussianFields source module.
-/

/-- The one-dimensional singular exponent used for a concrete integrable majorant. -/
def abkSingularMajorantExponent : ℝ := -(3 / 4 : ℝ)

/-- Elementary bound used to control difference quotients of powers. -/
theorem real_exp_sub_one_le_mul_exp_of_nonneg {t : ℝ} (_ht : 0 ≤ t) :
    Real.exp t - 1 ≤ t * Real.exp t := by
  have hneg := Real.add_one_le_exp (-t)
  have hunit : 1 - Real.exp (-t) ≤ t := by linarith
  have hmul := mul_le_mul_of_nonneg_right hunit (le_of_lt (Real.exp_pos t))
  calc
    Real.exp t - 1 = Real.exp t * (1 - Real.exp (-t)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ Real.exp t * t := by
      grind
  apply le_of_eq
  ring_nf

/-- On a bounded interval away from infinity, the centered Riesz slope is dominated by the
integrable singular power `ρ^{-3/4}`. -/
theorem abs_rpow_neg_sub_one_div_le_abkSingularMajorant {α ρ R : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2)
    (hρ_pos : 0 < ρ) (hρR : ρ ≤ R) (hR : 1 ≤ R) :
    |(ρ ^ (-α) - 1) / α| ≤
      (4 + Real.log R) * (1 + ρ ^ abkSingularMajorantExponent) := by
  have hlogR_nonneg : 0 ≤ Real.log R :=
    Real.log_nonneg hR
  have hcoef_nonneg : 0 ≤ 4 + Real.log R := by linarith
  have hsing_nonneg : 0 ≤ ρ ^ abkSingularMajorantExponent :=
    Real.rpow_nonneg hρ_pos.le _
  by_cases hρ_le_one : ρ ≤ 1
  · let u : ℝ := ρ⁻¹
    have hu_pos : 0 < u := inv_pos.mpr hρ_pos
    have hu_one := (one_le_inv₀ hρ_pos).mpr hρ_le_one
    have hu_pow_ge : 1 ≤ u ^ α :=
      Real.one_le_rpow hu_one hα_pos.le
    have hslope_nonneg : 0 ≤ (ρ ^ (-α) - 1) / α := by
      rw [Real.rpow_neg_eq_inv_rpow]
      exact div_nonneg (sub_nonneg.mpr hu_pow_ge) hα_pos.le
    have hslope_eq :
        |(ρ ^ (-α) - 1) / α| = (u ^ α - 1) / α := by
      rw [abs_of_nonneg hslope_nonneg, Real.rpow_neg_eq_inv_rpow]
    have hlogu_nonneg : 0 ≤ Real.log u :=
      Real.log_nonneg hu_one
    have hv_nonneg : 0 ≤ α * Real.log u :=
      mul_nonneg hα_pos.le hlogu_nonneg
    have hpow_sub :
        u ^ α - 1 ≤ (α * Real.log u) * u ^ α := by
      rw [Real.rpow_def_of_pos hu_pos]
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        real_exp_sub_one_le_mul_exp_of_nonneg hv_nonneg
    have hdiv :
        (u ^ α - 1) / α ≤ Real.log u * u ^ α := by
      rw [div_le_iff₀ hα_pos]
      refine le_of_le_of_eq hpow_sub ?_
      trans α * (Real.log u * u ^ α)
      · ring_nf
      ring_nf
    have hlog_bound : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div hu_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
      refine le_of_le_of_eq h ?_
      ring_nf
    have hpow_le : u ^ α ≤ u ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu_one hα_le
    have hmain :
        |(ρ ^ (-α) - 1) / α| ≤ 4 * ρ ^ abkSingularMajorantExponent := by
      rw [hslope_eq]
      calc
        (u ^ α - 1) / α ≤ Real.log u * u ^ α := hdiv
        _ ≤ (4 * u ^ (1 / 4 : ℝ)) * u ^ (1 / 2 : ℝ) := by
          gcongr
        _ = 4 * u ^ (3 / 4 : ℝ) := by
          trans 4 * u ^ ((1 / 4 : ℝ) + (1 / 2))
          · rw [Real.rpow_add hu_pos]
            ring_nf
          ring_nf
        _ = 4 * ρ ^ abkSingularMajorantExponent := by
          conv_lhs => arg 2; equals ρ ^ abkSingularMajorantExponent =>
            dsimp [u, abkSingularMajorantExponent]
            rw [← Real.rpow_neg_eq_inv_rpow]
    nlinarith
  · have hρ_ge_one : 1 ≤ ρ := le_of_not_ge hρ_le_one
    have hpow_le_one :=
      Real.rpow_le_one_of_one_le_of_nonpos hρ_ge_one (neg_nonpos.mpr hα_pos.le)
    have hslope_eq :
        |(ρ ^ (-α) - 1) / α| = (1 - ρ ^ (-α)) / α := by
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpow_le_one) hα_pos.le)]
      ring_nf
    have hlogρ_nonneg : 0 ≤ Real.log ρ :=
      Real.log_nonneg hρ_ge_one
    have hsub_le :
        1 - ρ ^ (-α) ≤ α * Real.log ρ := by
      have h :=
        Real.add_one_le_exp (-(α * Real.log ρ))
      have hpow_exp : ρ ^ (-α) = Real.exp (-(α * Real.log ρ)) := by
        rw [Real.rpow_def_of_pos hρ_pos]
        congr 1
        ring_nf
      linarith
    have hdiv :
        (1 - ρ ^ (-α)) / α ≤ Real.log ρ := by
      rw [div_le_iff₀ hα_pos]
      refine le_of_le_of_eq hsub_le ?_
      ring_nf
    have hlog_le : Real.log ρ ≤ Real.log R :=
      Real.log_le_log hρ_pos hρR
    nlinarith

/-- The one-dimensional function `|x|^{-3/4}`, restricted to a symmetric interval. -/
def abkOneDimensionalSingularMajorant (R : ℝ) (x : ℝ) : ℝ :=
  (Set.Icc (-R) R).indicator (fun t : ℝ => |t| ^ abkSingularMajorantExponent) x

/-- A coordinate-box majorant with one singular coordinate and bounded indicators in all other
coordinates. -/
def abkCoordinateBoxSingularMajorant {d : Nat} (i : Fin d) (R : ℝ)
    (x : Vec d) : ℝ :=
  ∏ j : Fin d,
    if j = i then
      abkOneDimensionalSingularMajorant R (x j)
    else
      (Set.Icc (-R) R).indicator (fun _ : ℝ => (1 : ℝ)) (x j)

/-- Indicator of the coordinate box `[-R,R]^d`, written as a product of one-dimensional
indicators. -/
def abkBoxIndicatorVec {d : Nat} (R : ℝ) (x : Vec d) : ℝ :=
  ∏ j : Fin d, (Set.Icc (-R) R).indicator (fun _ : ℝ => (1 : ℝ)) (x j)

/-- Pair-space singular majorant after the additive shear `(x,y) ↦ (x-y,y)`. -/
def abkPairDifferenceBoxSingularMajorant {d : Nat} (i : Fin d) (R : ℝ)
    (p : Vec d × Vec d) : ℝ :=
  abkCoordinateBoxSingularMajorant i (2 * R) (p.1 - p.2) *
    abkBoxIndicatorVec R p.2

/-- Pair-space bounded box majorant after the additive shear `(x,y) ↦ (x-y,y)`. -/
def abkPairDifferenceBoxMajorant {d : Nat} (R : ℝ)
    (p : Vec d × Vec d) : ℝ :=
  abkBoxIndicatorVec (2 * R) (p.1 - p.2) *
    abkBoxIndicatorVec R p.2

/-- The coordinate-box indicator is one on the coordinate box. -/
theorem abkBoxIndicatorVec_eq_one_of_forall_abs_apply_le {d : Nat}
    {R : ℝ} {x : Vec d} (hx : ∀ j : Fin d, |x j| ≤ R) :
    abkBoxIndicatorVec R x = 1 := by
  refine Finset.prod_eq_one ?_
  intro j _hj
  rw [Set.indicator_of_mem (by grind)]

/-- The coordinate-box singular majorant reduces to the singular coordinate inside the box. -/
theorem abkCoordinateBoxSingularMajorant_eq_abs_apply_rpow_of_forall_abs_apply_le
    {d : Nat} (i : Fin d) {R : ℝ} {x : Vec d}
    (hx : ∀ j : Fin d, |x j| ≤ R) :
    abkCoordinateBoxSingularMajorant i R x =
      |x i| ^ abkSingularMajorantExponent := by
  unfold abkCoordinateBoxSingularMajorant
  rw [Fintype.prod_eq_single i]
  · simpa using (by
      unfold abkOneDimensionalSingularMajorant
      have hxmem : (x i) ∈ Set.Icc (-R) R := abs_le.mp (hx i)
      rw [Set.indicator_of_mem hxmem])
  · intro j hji
    rw [ite_eq_right hji]
    have hj : x j ∈ Set.Icc (-R) R := abs_le.mp (hx j)
    rw [Set.indicator_of_mem hj]

/-- The one-dimensional singular majorant is nonnegative. -/
theorem abkOneDimensionalSingularMajorant_nonneg (R x : ℝ) :
    0 ≤ abkOneDimensionalSingularMajorant R x := by
  unfold abkOneDimensionalSingularMajorant
  by_cases hx : x ∈ Set.Icc (-R) R
  · rw [Set.indicator_of_mem hx]
    positivity
  · rw [Set.indicator_of_notMem hx]

/-- The coordinate-box indicator is nonnegative. -/
theorem abkBoxIndicatorVec_nonneg {d : Nat} (R : ℝ) (x : Vec d) :
    0 ≤ abkBoxIndicatorVec R x := by
  refine Finset.prod_nonneg ?_
  intro j _hj
  by_cases hx : x j ∈ Set.Icc (-R) R
  · rw [Set.indicator_of_mem hx]
    norm_num
  · rw [Set.indicator_of_notMem hx]

/-- The coordinate-box singular majorant is nonnegative. -/
theorem abkCoordinateBoxSingularMajorant_nonneg {d : Nat} (i : Fin d)
    (R : ℝ) (x : Vec d) :
    0 ≤ abkCoordinateBoxSingularMajorant i R x := by
  refine Finset.prod_nonneg ?_
  intro j _hj
  by_cases hji : j = i
  · exact ite_eq_left hji ▸ abkOneDimensionalSingularMajorant_nonneg R _
  · rw [ite_eq_right hji]
    by_cases hx : x j ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hx]
      norm_num
    · rw [Set.indicator_of_notMem hx]

/-- The one-dimensional singular majorant is integrable on every bounded symmetric interval. -/
theorem integrableOn_abs_rpow_abkSingularMajorantExponent_Icc (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn
      (|·| ^ abkSingularMajorantExponent)
      (Set.Icc (-R) R) volume := by
  have hexp : (-1) < abkSingularMajorantExponent := by
    norm_num [abkSingularMajorantExponent]
  have hpos_interval :
      IntervalIntegrable
        (· ^ abkSingularMajorantExponent)
        volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' hexp
  have hneg :
      IntegrableOn
        (|·| ^ abkSingularMajorantExponent)
        (Set.Icc (-R) 0) volume := by
    refine ((intervalIntegrable_iff_integrableOn_Icc_of_le (neg_nonpos.mpr hR)).mp ((show -0 = (0 : ℝ) by norm_num) ▸
       (IntervalIntegrable.iff_comp_neg
      
      ).mp hpos_interval).symm).congr_fun ?_ measurableSet_Icc
    intro x hx
    simp [abs_of_nonpos hx.2]
  have hcover : Set.Icc (-R) R = Set.Icc (-R) 0 ∪ Set.Icc 0 R := by
    ext x
    constructor
    · grind
    · grind
  exact hcover ▸ hneg.union (by
    refine ((intervalIntegrable_iff_integrableOn_Icc_of_le hR).mp hpos_interval).congr_fun ?_ measurableSet_Icc
    intro x hx
    simp [abs_of_nonneg hx.1])

/-- The bounded one-dimensional box indicator is integrable. -/
theorem integrable_indicator_Icc_one (R : ℝ) (_hR : 0 ≤ R) :
    Integrable
      ((Set.Icc (-R) R).indicator (fun _ => (1 : ℝ)))
      volume := by
  exact continuousOn_const.integrableOn_Icc.integrable_indicator measurableSet_Icc

/-- The coordinate-box singular majorant is integrable on `Vec d`. -/
theorem integrable_abkCoordinateBoxSingularMajorant {d : Nat} (i : Fin d)
    (R : ℝ) (hR : 0 ≤ R) :
    Integrable (abkCoordinateBoxSingularMajorant i R)
      volume := by
  let f : Fin d → ℝ → ℝ := fun j x =>
    if j = i then
      abkOneDimensionalSingularMajorant R x
    else
      (Set.Icc (-R) R).indicator (fun _ => 1) x
  have hf : ∀ j : Fin d, Integrable (f j) volume := fun j => by
    by_cases hji : j = i
    · subst hji
      simpa [f] using (by
          exact (integrableOn_abs_rpow_abkSingularMajorantExponent_Icc R hR).integrable_indicator
            measurableSet_Icc)
    · simpa [f, hji] using integrable_indicator_Icc_one R hR
  have hprod :=
    Integrable.fintype_prod hf
  assumption

/-- The coordinate-box indicator is integrable on `Vec d`. -/
theorem integrable_abkBoxIndicatorVec {d : Nat} (R : ℝ) (hR : 0 ≤ R) :
    Integrable (abkBoxIndicatorVec (d := d) R) volume := by
  let f : Fin d → ℝ → ℝ := fun _ x =>
    (Set.Icc (-R) R).indicator (fun _ => 1) x
  have hf : ∀ j : Fin d, Integrable (f j) volume := fun _ =>
    integrable_indicator_Icc_one R hR
  have hprod :=
    Integrable.fintype_prod hf
  assumption

/-- The pair-space difference singular majorant is integrable. -/
theorem integrable_abkPairDifferenceBoxSingularMajorant {d : Nat} (i : Fin d)
    (R : ℝ) (hR : 0 ≤ R) :
    Integrable (abkPairDifferenceBoxSingularMajorant i R)
      (volume.prod volume) := by
  let μ : Measure (Vec d × Vec d) :=
    volume.prod volume
  let T : Vec d × Vec d → Vec d × Vec d := fun p => (p.1 - p.2, p.2)
  have h2R : 0 ≤ 2 * R := mul_nonneg (by norm_num) hR
  have hT : MeasurePreserving T μ μ := by
    simpa [T, μ] using
      (measurePreserving_sub_prod
        volume volume)
  unfold abkPairDifferenceBoxSingularMajorant
  exact hT.integrable_comp_of_integrable (by
    simpa [μ] using
      (integrable_abkCoordinateBoxSingularMajorant i _ h2R).mul_prod
        (integrable_abkBoxIndicatorVec R hR))

/-- The pair-space bounded box majorant is integrable. -/
theorem integrable_abkPairDifferenceBoxMajorant {d : Nat}
    (R : ℝ) (hR : 0 ≤ R) :
    Integrable (abkPairDifferenceBoxMajorant (d := d) R)
      (volume.prod volume) := by
  let μ : Measure (Vec d × Vec d) :=
    volume.prod volume
  let T : Vec d × Vec d → Vec d × Vec d := fun p => (p.1 - p.2, p.2)
  have h2R : 0 ≤ 2 * R := mul_nonneg (by norm_num) hR
  have hT : MeasurePreserving T μ μ := by
    simpa [T, μ] using
      (measurePreserving_sub_prod
        volume volume)
  unfold abkPairDifferenceBoxMajorant
  exact hT.integrable_comp_of_integrable (by
    simpa [μ] using
      (integrable_abkBoxIndicatorVec _ h2R).mul_prod
        (integrable_abkBoxIndicatorVec R hR))

/-- After the additive shear, any fixed coordinate of the difference is nonzero a.e. -/
theorem ae_sub_apply_ne_zero_volume_prod {d : Nat} (i : Fin d) :
    ∀ᵐ p : Vec d × Vec d
      ∂volume.prod volume,
      (p.1 - p.2) i ≠ 0 := by
  let μ :=
    (volume : Measure (Vec d)).prod (volume : Measure (Vec d))
  let T : Vec d × Vec d → Vec d × Vec d := fun p => (p.1 - p.2, p.2)
  exact (measurePreserving_sub_prod
    volume volume).quasiMeasurePreserving.ae (by
    have hmeas : MeasurableSet {q : Vec d × Vec d | q.1 i ≠ 0} := by
      measurability
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    filter_upwards [(Measure.ae_eval_ne _ i 0)] with v hv
    exact Filter.Eventually.of_forall fun _ => hv)

/-- The centered Riesz slope integrand is a.e. strongly measurable for nonzero `α`. -/
theorem aestronglyMeasurable_abkCenteredRieszSlopeKernel_integrand_of_ne
    {d : Nat} (hd : 0 < d) (ψ φ : MeanZeroTestFunction d) {α : ℝ}
    (hα : α ≠ 0) :
    AEStronglyMeasurable
      (fun p =>
        ψ p.1 * φ p.2 * abkCenteredRieszSlopeKernel α p.1 p.2)
      ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))) := by
  let μ : Measure (Vec d × Vec d) :=
    volume.prod volume
  let s : Set (Vec d × Vec d) := {p | p.1 ≠ p.2}
  have hs : MeasurableSet s := by
    measurability
  have hfull : ∀ᵐ p : Vec d × Vec d ∂μ, p ∈ s := by
    exact ae_fst_ne_snd_volume_prod hd
  have hslope :
      ContinuousOn
        (fun p =>
          abkCenteredRieszSlopeKernel α p.1 p.2) s := by
    refine (ContinuousOn.sub ?_ continuousOn_const).div continuousOn_const
      (fun _ _ => hα)
    refine ((continuous_euclideanNorm).comp
      (continuous_fst.sub continuous_snd)).continuousOn.rpow_const ?_
    intro p hp
    left
    exact ne_of_gt (abkEuclideanNorm_pos_of_ne_zero (by
      intro hzero
      exact hp (sub_eq_zero.mp hzero)))
  have hcont := by
    exact (((ψ.continuous.comp continuous_fst).continuousOn).mul
      ((φ.continuous.comp continuous_snd).continuousOn)).mul hslope
  have hsm := hcont.aestronglyMeasurable (μ := μ) hs
  rw [Measure.restrict_eq_self_of_ae_mem hfull] at hsm
  assumption

/-- Near `α = 0+`, the centered Riesz slope integrands are a.e. strongly measurable. -/
theorem eventually_aestronglyMeasurable_abkCenteredRieszSlopeKernel_integrand
    {d : Nat} (hd : 0 < d) (ψ φ : MeanZeroTestFunction d) :
    ∀ᶠ α : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable
        (fun p =>
          ψ p.1 * φ p.2 * abkCenteredRieszSlopeKernel α p.1 p.2)
        (volume.prod volume) := by
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact aestronglyMeasurable_abkCenteredRieszSlopeKernel_integrand_of_ne
    hd ψ φ hα.ne'

/-- Pointwise domination of the centered Riesz slope integrand by the concrete pair-box
majorant, assuming explicit support and uniform bounds for the two test functions. -/
theorem norm_abkCenteredRieszSlopeKernel_integrand_le_pair_majorant
    {d : Nat} (i : Fin d) (ψ φ : MeanZeroTestFunction d)
    {R Mψ Mφ α : ℝ}
    (hR : 1 ≤ R)
    (hMψ_nonneg : 0 ≤ Mψ) (hMφ_nonneg : 0 ≤ Mφ)
    (hψ_bound : ∀ x : Vec d, |ψ x| ≤ Mψ)
    (hφ_bound : ∀ x : Vec d, |φ x| ≤ Mφ)
    (hψ_support : Function.support ψ ⊆ {x : Vec d | euclideanNorm x ≤ R})
    (hφ_support : Function.support φ ⊆ {x : Vec d | euclideanNorm x ≤ R})
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2)
    {p : Vec d × Vec d} (hp_coord : (p.1 - p.2) i ≠ 0) :
    ‖ψ p.1 * φ p.2 * abkCenteredRieszSlopeKernel α p.1 p.2‖ ≤
      (Mψ * Mφ * (4 + Real.log (2 * R))) *
        (abkPairDifferenceBoxMajorant R p +
          abkPairDifferenceBoxSingularMajorant i R p) := by
  let C : ℝ := Mψ * Mφ * (4 + Real.log (2 * R))
  have h2R : 1 ≤ 2 * R := by nlinarith
  have hcoef_nonneg : 0 ≤ 4 + Real.log (2 * R) := by
    have hlog := Real.log_nonneg h2R
    linarith
  have hC_nonneg := mul_nonneg (mul_nonneg hMψ_nonneg hMφ_nonneg) hcoef_nonneg
  have hsum_nonneg :
      0 ≤ abkPairDifferenceBoxMajorant R p +
        abkPairDifferenceBoxSingularMajorant i R p :=
    add_nonneg (by
        exact mul_nonneg (abkBoxIndicatorVec_nonneg _ _)
          (abkBoxIndicatorVec_nonneg R _))
      (by
          exact mul_nonneg
            (abkCoordinateBoxSingularMajorant_nonneg i _ _)
            (abkBoxIndicatorVec_nonneg R _))
  by_cases hψ_zero : ψ p.1 = 0
  · simp [hψ_zero]
    exact mul_nonneg hC_nonneg hsum_nonneg
  by_cases hφ_zero : φ p.2 = 0
  · simp [hφ_zero]
    exact mul_nonneg hC_nonneg hsum_nonneg
  have hx_norm := hψ_support hψ_zero
  have hy_norm := hφ_support hφ_zero
  have hy_box : ∀ j : Fin d, |p.2 j| ≤ R := by
    intro j
    exact (abs_apply_le_euclideanNorm _ j).trans hy_norm
  have hρ_le : euclideanNorm (p.1 - p.2) ≤ 2 * R := by
    have hsub : p.1 - p.2 = p.1 + (-p.2) := by
      ext j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      ring_nf
    refine le_trans (euclideanNorm_add_le _ (-p.2)) ?_
    rw [euclideanNorm_neg]
    refine le_of_le_of_eq (add_le_add hx_norm hy_norm) ?_
    ring_nf
  have hdiff_box : ∀ j : Fin d, |(p.1 - p.2) j| ≤ 2 * R := by
    intro j
    exact (abs_apply_le_euclideanNorm _ j).trans hρ_le
  /- The pair-space bounded box majorant is one inside the corresponding pair box. -/
  /- The pair-space singular box majorant is the singular coordinate inside the pair box. -/
  have hdiff_ne : p.1 - p.2 ≠ 0 := by
    intro hzero
    exact hp_coord (by rw [hzero]; rfl)
  have hρ_pos :=
    abkEuclideanNorm_pos_of_ne_zero hdiff_ne
  have hexp_nonpos : abkSingularMajorantExponent ≤ 0 := by
    norm_num [abkSingularMajorantExponent]
  have hρ_sing_le :=
    Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hp_coord) (abs_apply_le_euclideanNorm _ i) hexp_nonpos
  have hψ_norm : ‖ψ p.1‖ ≤ Mψ := by
    bound
  have hφ_norm : ‖φ p.2‖ ≤ Mφ := by
    bound
  have hslope_norm :
      ‖abkCenteredRieszSlopeKernel α p.1 p.2‖ ≤
        (4 + Real.log (2 * R)) *
          (1 + euclideanNorm (p.1 - p.2) ^ abkSingularMajorantExponent) := abs_rpow_neg_sub_one_div_le_abkSingularMajorant
    
    hα_pos hα_le hρ_pos hρ_le h2R
  have hψφ_norm : ‖ψ p.1‖ * ‖φ p.2‖ ≤ Mψ * Mφ := by
    gcongr
  have htarget_nonneg :
      0 ≤ (4 + Real.log (2 * R)) *
          (1 + euclideanNorm (p.1 - p.2) ^ abkSingularMajorantExponent) := by
    positivity
  refine le_trans norm_mul₃_le ?_
  trans (Mψ * Mφ) *
    ((4 + Real.log (2 * R)) *
      (1 + euclideanNorm (p.1 - p.2) ^ abkSingularMajorantExponent))
  · gcongr
  refine le_of_eq_of_le (b := C * (1 + euclideanNorm (p.1 - p.2) ^ abkSingularMajorantExponent)) ?_ ?_
  · ring
  conv_rhs => rhs; lhs; unfold abkPairDifferenceBoxMajorant; rw [abkBoxIndicatorVec_eq_one_of_forall_abs_apply_le hdiff_box,
    abkBoxIndicatorVec_eq_one_of_forall_abs_apply_le hy_box, mul_one]
  conv_rhs => rhs; rhs; unfold abkPairDifferenceBoxSingularMajorant; rw [abkCoordinateBoxSingularMajorant_eq_abs_apply_rpow_of_forall_abs_apply_le i hdiff_box,
    abkBoxIndicatorVec_eq_one_of_forall_abs_apply_le hy_box, mul_one]
  gcongr

/-- Concrete integrable dominated-convergence majorant for the centered Riesz slope
integrands associated to two ABK test functions. -/
theorem exists_integrable_bound_abkCenteredRieszSlopeKernel_integrand
    {d : Nat} (hd : 0 < d) (ψ φ : MeanZeroTestFunction d) :
    ∃ bound : Vec d × Vec d → ℝ,
      Integrable bound
        (volume.prod volume) ∧
      ∀ᶠ α : ℝ in 𝓝[>] 0,
        ∀ᵐ p : Vec d × Vec d
          ∂volume.prod volume,
          ‖ψ p.1 * φ p.2 * abkCenteredRieszSlopeKernel α p.1 p.2‖ ≤ bound p := by
  let i : Fin d := ⟨0, hd⟩
  rcases exists_support_subset_euclideanClosedBall_meanZeroTestFunction ψ with
    ⟨Rψ, _hRψ_nonneg, hψ_support₀⟩
  rcases exists_support_subset_euclideanClosedBall_meanZeroTestFunction φ with
    ⟨Rφ, _hRφ_nonneg, hφ_support₀⟩
  rcases exists_abs_meanZeroTestFunction_le ψ with
    ⟨Mψ, hMψ_nonneg, hψ_bound⟩
  rcases exists_abs_meanZeroTestFunction_le φ with
    ⟨Mφ, hMφ_nonneg, hφ_bound⟩
  let R := max 1 (max Rψ Rφ)
  have hR : 1 ≤ R := le_max_left _ _
  have hR_nonneg := zero_le_one.trans hR
  have hRψ_le : Rψ ≤ R := by
    bound
  have hRφ_le : Rφ ≤ R := by
    bound
  have hφ_support : Function.support φ ⊆ {x : Vec d | euclideanNorm x ≤ R} := by
    intro x hx
    exact (hφ_support₀ hx).trans hRφ_le
  let C := Mψ * Mφ * (4 + Real.log (2 * R))
  let bound : Vec d × Vec d → ℝ := fun p =>
    C * (abkPairDifferenceBoxMajorant R p +
      abkPairDifferenceBoxSingularMajorant i R p)
  refine ⟨bound, ?_, ?_⟩
  · have hsum :
        Integrable
          (fun p =>
            abkPairDifferenceBoxMajorant R p +
              abkPairDifferenceBoxSingularMajorant i R p)
          (volume.prod volume) :=
      (integrable_abkPairDifferenceBoxMajorant R hR_nonneg).add
        (integrable_abkPairDifferenceBoxSingularMajorant i R hR_nonneg)
    fun_prop
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
    filter_upwards [ae_sub_apply_ne_zero_volume_prod i] with p hp_coord
    simpa [bound, C] using
      norm_abkCenteredRieszSlopeKernel_integrand_le_pair_majorant
        i ψ φ hR hMψ_nonneg hMφ_nonneg hψ_bound hφ_bound
        (by
          intro x hx
          exact (hψ_support₀ hx).trans hRψ_le) hφ_support hα.1 hα.2 hp_coord

/-- For each fixed small positive `α`, the centered Riesz slope integrand is integrable. -/
theorem integrable_abkCenteredRieszSlopeKernel_integrand_of_pos_le_half
    {d : Nat} (hd : 0 < d) (ψ φ : MeanZeroTestFunction d) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2) :
    Integrable
      (fun p =>
        ψ p.1 * φ p.2 * abkCenteredRieszSlopeKernel α p.1 p.2)
      (volume.prod volume) := by
  let i : Fin d := ⟨0, hd⟩
  rcases exists_support_subset_euclideanClosedBall_meanZeroTestFunction ψ with
    ⟨Rψ, _hRψ_nonneg, hψ_support₀⟩
  rcases exists_support_subset_euclideanClosedBall_meanZeroTestFunction φ with
    ⟨Rφ, _hRφ_nonneg, hφ_support₀⟩
  rcases exists_abs_meanZeroTestFunction_le ψ with
    ⟨Mψ, hMψ_nonneg, hψ_bound⟩
  rcases exists_abs_meanZeroTestFunction_le φ with
    ⟨Mφ, hMφ_nonneg, hφ_bound⟩
  let R := max 1 (max Rψ Rφ)
  have hR : 1 ≤ R := le_max_left _ _
  have hR_nonneg := zero_le_one.trans hR
  have hRψ_le : Rψ ≤ R := by
    bound
  have hRφ_le : Rφ ≤ R := by
    bound
  let C := Mψ * Mφ * (4 + Real.log (2 * R))
  let bound : Vec d × Vec d → ℝ := fun p =>
    C * (abkPairDifferenceBoxMajorant R p +
      abkPairDifferenceBoxSingularMajorant i R p)
  refine (((integrable_abkPairDifferenceBoxMajorant R hR_nonneg).add
    (integrable_abkPairDifferenceBoxSingularMajorant i R hR_nonneg)).const_mul C).mono' (aestronglyMeasurable_abkCenteredRieszSlopeKernel_integrand_of_ne
    hd ψ φ hα_pos.ne') ?_
  filter_upwards [ae_sub_apply_ne_zero_volume_prod i] with p hp_coord
  simpa [bound, C] using
    norm_abkCenteredRieszSlopeKernel_integrand_le_pair_majorant
      i ψ φ hR hMψ_nonneg hMφ_nonneg hψ_bound hφ_bound
      (by
        intro x hx
        exact (hψ_support₀ hx).trans hRψ_le) (by
        intro x hx
        exact (hφ_support₀ hx).trans hRφ_le) hα_pos hα_le hp_coord

/-- For each fixed small positive `α`, the Riesz kernel integrand is integrable. -/
theorem integrable_abkRieszKernel_integrand_of_pos_le_half
    {d : Nat} (hd : 0 < d) (ψ φ : MeanZeroTestFunction d) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2) :
    Integrable
      (fun p => ψ p.1 * φ p.2 * abkRieszKernel α p.1 p.2)
      (volume.prod volume) := by
  refine (((integrable_abkCenteredRieszSlopeKernel_integrand_of_pos_le_half
    hd ψ φ hα_pos hα_le).const_mul α).add (integrable_abkKernelPairing_const_one ψ φ)).congr ?_
  filter_upwards with p
  simp [abkCenteredRieszSlopeKernel, abkRieszKernel]
  field_simp; ring

/-!
# GaussianFields.LogCorrelated/ABK/Witness

Port of the corresponding GaussianFields source module.
-/

/-! ## The scalar profile -/

/-- The piecewise-linear radial profile: `1` on `[0, 1/2]`, linearly decreasing
on `[1/2, 1]`, `0` on `[1, ∞)`. -/
def abkStandardProfile (r : ℝ) : ℝ :=
  min (max (2 * (1 - r)) 0) 1

theorem abkStandardProfile_of_le_half {r : ℝ} (hr : r ≤ 1 / 2) :
    abkStandardProfile r = 1 := by
  refine min_eq_right (le_trans ?_ (le_max_left _ _))
  linarith

theorem abkStandardProfile_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    abkStandardProfile r = 0 := by
  have h1 : 2 * (1 - r) ≤ 0 := by linarith
  simp [abkStandardProfile, max_eq_right h1]

theorem abkStandardProfile_nonneg (r : ℝ) : 0 ≤ abkStandardProfile r :=
  le_min (le_max_right _ _) zero_le_one

theorem abkStandardProfile_le_one (r : ℝ) : abkStandardProfile r ≤ 1 :=
  min_le_right _ _

theorem lipschitzWith_abkStandardProfile : LipschitzWith 2 abkStandardProfile := by
  refine (LipschitzWith.max_const ?_ 0).min_const 1
  refine LipschitzWith.of_dist_le_mul fun r s => ?_
  rw [Real.dist_eq, Real.dist_eq]
  have : 2 * (1 - r) - 2 * (1 - s) = -(2 * (r - s)) := by ring
  simp [this, abs_neg, abs_mul]

/-! ## Euclidean-norm helpers -/

/-- Reverse triangle inequality for the project Euclidean norm. -/
theorem abs_euclideanNorm_sub_euclideanNorm_le {d : Nat} (x y : Vec d) :
    |euclideanNorm x - euclideanNorm y| ≤ euclideanNorm (x - y) := by
  have h2 : euclideanNorm y - euclideanNorm x ≤ euclideanNorm (x - y) := by
    have := euclideanNorm_add_le x (y - x)
    conv at this => lhs; rhs; equals y =>
      ext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [euclideanNorm_sub_comm] at this
    linarith
  refine abs_le.mpr ⟨by linarith, ?_⟩
  have := euclideanNorm_add_le y (x - y)
  conv at this => lhs; rhs; equals x =>
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  linarith

/-! ## The standard cutoff -/

/-- The standard piecewise-linear radial ABK cutoff witness. -/
def abkStandardCutoffFun (d : Nat) : Vec d → ℝ :=
  fun x => abkStandardProfile (euclideanNorm x)

theorem continuous_abkStandardCutoffFun (d : Nat) :
    Continuous (abkStandardCutoffFun d) :=
  lipschitzWith_abkStandardProfile.continuous.comp continuous_euclideanNorm

theorem abkStandardCutoffFun_support_subset (d : Nat) :
    Function.support (abkStandardCutoffFun d) ⊆ {x | euclideanNorm x ≤ 1} := by
  intro x hx
  by_contra h
  exact hx (abkStandardProfile_of_one_le (le_of_lt (by simpa using h)))

theorem hasCompactSupport_abkStandardCutoffFun (d : Nat) :
    HasCompactSupport (abkStandardCutoffFun d) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_euclideanClosedBall 1)
    (abkStandardCutoffFun_support_subset d)

/-- The standard witness for `ABKCutoff d`: the structure is inhabited. -/
def abkStandardCutoff (d : Nat) : ABKCutoff d where
  toFun := abkStandardCutoffFun d
  continuous := continuous_abkStandardCutoffFun d
  hasCompactSupport := hasCompactSupport_abkStandardCutoffFun d
  memLp_two :=
    (continuous_abkStandardCutoffFun d).memLp_of_hasCompactSupport
      (hasCompactSupport_abkStandardCutoffFun d)
  support_subset_unitBall := abkStandardCutoffFun_support_subset d
  eq_one_of_norm_le_half := fun _ hx => abkStandardProfile_of_le_half hx
  nonneg := fun x => abkStandardProfile_nonneg _
  le_one := fun x => abkStandardProfile_le_one _
  radial := fun x y h => by simp only [abkStandardCutoffFun, h]
  lipschitz := by
    refine ⟨2, by norm_num, fun x y => ?_⟩
    have h1 : |abkStandardProfile (euclideanNorm x) -
        abkStandardProfile (euclideanNorm y)| ≤
        2 * |euclideanNorm x - euclideanNorm y| := by
      have := lipschitzWith_abkStandardProfile.dist_le_mul
        (euclideanNorm x) (euclideanNorm y)
      simpa [Real.dist_eq] using this
    have h2 := abs_euclideanNorm_sub_euclideanNorm_le x y
    calc |abkStandardCutoffFun d x - abkStandardCutoffFun d y|
        ≤ 2 * |euclideanNorm x - euclideanNorm y| := h1
      _ ≤ 2 * euclideanNorm (x - y) := by linarith

/-! ## The standard mean-zero test function -/

end GaussianFields
