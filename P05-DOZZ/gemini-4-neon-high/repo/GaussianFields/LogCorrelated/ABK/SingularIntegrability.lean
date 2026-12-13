/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import GaussianFields.LogCorrelated.ABK.KernelPairing

/-!
# GaussianFields.LogCorrelated/ABK/SingularIntegrability

Port of the corresponding GaussianFields source module.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace GaussianFields

private lemma abs_rpow_neg_sub_one_div_le {α ρ R : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2) (hρ_pos : 0 < ρ) (hρR : ρ ≤ R) (hR : 1 ≤ R) :
    |(ρ ^ (-α) - 1) / α| ≤ (4 + Real.log R) * (1 + ρ ^ (-(3 / 4 : ℝ))) := by
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hsing : 0 ≤ ρ ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hρ_pos.le _
  by_cases hρ1 : ρ ≤ 1
  · let u : ℝ := ρ⁻¹
    have hu_pos : 0 < u := inv_pos.2 hρ_pos
    have hu1 : 1 ≤ u := (one_le_inv₀ hρ_pos).2 hρ1
    have hpow_ge : 1 ≤ u ^ α := Real.one_le_rpow hu1 hα_pos.le
    have hsub : u ^ α - 1 ≤ α * Real.log u * u ^ α := by
      rw [Real.rpow_def_of_pos hu_pos]
      have h1 : 1 - Real.exp (-(Real.log u * α)) ≤ Real.log u * α := by
        linarith [Real.add_one_le_exp (-(Real.log u * α))]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (Real.log u * α)).le
      have h3 : (1 - Real.exp (-(Real.log u * α))) * Real.exp (Real.log u * α) =
          Real.exp (Real.log u * α) - 1 := by
        rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
    have hdiv : (u ^ α - 1) / α ≤ Real.log u * u ^ α := (div_le_iff₀ hα_pos).2 (by linarith)
    have hlog : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
      linarith [Real.log_le_rpow_div hu_pos.le (by norm_num : (0 : ℝ) < 1 / 4)]
    have hmain : |(ρ ^ (-α) - 1) / α| ≤ 4 * ρ ^ (-(3 / 4 : ℝ)) := by
      rw [Real.rpow_neg_eq_inv_rpow, abs_of_nonneg (div_nonneg (sub_nonneg.2 hpow_ge) hα_pos.le)]
      calc (u ^ α - 1) / α ≤ Real.log u * u ^ α := hdiv
        _ ≤ (4 * u ^ (1 / 4 : ℝ)) * u ^ (1 / 2 : ℝ) :=
          mul_le_mul hlog (Real.rpow_le_rpow_of_exponent_le hu1 hα_le)
            (Real.rpow_nonneg hu_pos.le _) (by positivity)
        _ = 4 * u ^ (3 / 4 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hu_pos]; norm_num
        _ = 4 * ρ ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_neg_eq_inv_rpow]
    nlinarith
  · have hρ1' : 1 ≤ ρ := le_of_not_ge hρ1
    have hpow_le : ρ ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hρ1' (neg_nonpos.2 hα_pos.le)
    have hsub : 1 - ρ ^ (-α) ≤ α * Real.log ρ := by
      have h := Real.add_one_le_exp (-(α * Real.log ρ))
      rw [Real.rpow_def_of_pos hρ_pos, show Real.log ρ * -α = -(α * Real.log ρ) by ring]
      linarith
    have hdiv : |(ρ ^ (-α) - 1) / α| ≤ Real.log ρ := by
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hpow_le) hα_pos.le),
        show -((ρ ^ (-α) - 1) / α) = (1 - ρ ^ (-α)) / α by ring, div_le_iff₀ hα_pos]
      linarith
    have hlog_le : Real.log ρ ≤ Real.log R := Real.log_le_log hρ_pos hρR
    nlinarith

private lemma integrable_abs_rpow_neg_three_quarters_Icc (R : ℝ) (hR : 0 ≤ R) :
    Integrable ((Set.Icc (-R) R).indicator (fun t : ℝ => 1 + |t| ^ (-(3 / 4 : ℝ))))
      (volume : Measure ℝ) := by
  have hpos_i : IntervalIntegrable (fun x : ℝ => x ^ (-(3 / 4 : ℝ))) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hpos : IntegrableOn (fun x : ℝ => |x| ^ (-(3 / 4 : ℝ))) (Set.Icc 0 R) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hR).1 hpos_i).congr_fun
      (fun x hx => by simp [abs_of_nonneg hx.1]) measurableSet_Icc
  have hneg_i : IntervalIntegrable (fun x : ℝ => (-x) ^ (-(3 / 4 : ℝ))) volume (-R) 0 :=
    ((show -0 = (0 : ℝ) by norm_num) ▸
      (IntervalIntegrable.iff_comp_neg (f := fun x : ℝ => x ^ (-(3 / 4 : ℝ))) (a := 0) (b := R)).1 hpos_i).symm
  have hneg : IntegrableOn (fun x : ℝ => |x| ^ (-(3 / 4 : ℝ))) (Set.Icc (-R) 0) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (neg_nonpos.2 hR)).1 hneg_i).congr_fun
      (fun x hx => by simp [abs_of_nonpos hx.2]) measurableSet_Icc
  have habs : IntegrableOn (fun x : ℝ => |x| ^ (-(3 / 4 : ℝ))) (Set.Icc (-R) R) volume := by
    rw [show Set.Icc (-R) R = Set.Icc (-R) 0 ∪ Set.Icc 0 R by
      ext x; constructor
      · intro hx; rcases le_total x 0 with h | h <;> [exact Or.inl ⟨hx.1, h⟩; exact Or.inr ⟨h, hx.2⟩]
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩]
    exact hneg.union hpos
  exact (continuousOn_const.integrableOn_Icc.add habs).integrable_indicator measurableSet_Icc

private lemma aestronglyMeasurable_slope {d : Nat} (hd : 0 < d) (ψ φ : MeanZeroTestFunction d)
    {α : ℝ} (hα : α ≠ 0) :
    AEStronglyMeasurable
      (fun p : Vec d × Vec d => ψ p.1 * φ p.2 * abkCenteredRieszSlopeKernel α p.1 p.2)
      ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))) := by
  let μ : Measure (Vec d × Vec d) := (volume : Measure (Vec d)).prod (volume : Measure (Vec d))
  let s : Set (Vec d × Vec d) := {p | p.1 ≠ p.2}
  have hs : MeasurableSet s := (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
  have hpow : ContinuousOn (fun p : Vec d × Vec d => (euclideanNorm (p.1 - p.2)) ^ (-α)) s :=
    (((continuous_euclideanNorm (d := d)).comp (continuous_fst.sub continuous_snd)).continuousOn).rpow_const
      fun p hp => Or.inl (abkEuclideanNorm_pos_of_ne_zero (sub_ne_zero.2 hp)).ne'
  have hcont : ContinuousOn
      (fun p : Vec d × Vec d => ψ p.1 * φ p.2 * abkCenteredRieszSlopeKernel α p.1 p.2) s :=
    (((ψ.continuous.comp continuous_fst).continuousOn).mul
      ((φ.continuous.comp continuous_snd).continuousOn)).mul
      ((hpow.sub continuousOn_const).div continuousOn_const fun _ _ => hα)
  have hsm := hcont.aestronglyMeasurable (μ := μ) hs
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ p ∂μ, p ∈ s from ae_fst_ne_snd_volume_prod hd)] at hsm
  exact hsm

private lemma exists_majorant_abkCenteredRieszSlopeKernel
    {d : Nat} (hd : 0 < d) (ψ φ : MeanZeroTestFunction d) :
    ∃ bound : Vec d × Vec d → ℝ,
      Integrable bound ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))) ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
        ∀ᵐ p : Vec d × Vec d ∂((volume : Measure (Vec d)).prod (volume : Measure (Vec d))),
          ‖ψ p.1 * φ p.2 * abkCenteredRieszSlopeKernel α p.1 p.2‖ ≤ bound p := by
  let i : Fin d := ⟨0, hd⟩
  let μ : Measure (Vec d × Vec d) := (volume : Measure (Vec d)).prod (volume : Measure (Vec d))
  rcases exists_support_subset_euclideanClosedBall_meanZeroTestFunction ψ with ⟨Rψ, _, hψ_supp₀⟩
  rcases exists_support_subset_euclideanClosedBall_meanZeroTestFunction φ with ⟨Rφ, _, hφ_supp₀⟩
  rcases exists_abs_meanZeroTestFunction_le ψ with ⟨Mψ, hMψ, hψ_bd⟩
  rcases exists_abs_meanZeroTestFunction_le φ with ⟨Mφ, hMφ, hφ_bd⟩
  let R : ℝ := max 1 (max Rψ Rφ)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have h2R1 : 1 ≤ 2 * R := by linarith
  have hC0 : 0 ≤ Mψ * Mφ * (4 + Real.log (2 * R)) :=
    mul_nonneg (mul_nonneg hMψ hMφ) (by linarith [Real.log_nonneg h2R1])
  let C : ℝ := Mψ * Mφ * (4 + Real.log (2 * R))
  let f1 : Fin d → ℝ → ℝ := fun j t =>
    if j = i then (Set.Icc (-(2 * R)) (2 * R)).indicator (fun s : ℝ => 1 + |s| ^ (-(3 / 4 : ℝ))) t
    else (Set.Icc (-(2 * R)) (2 * R)).indicator (fun _ : ℝ => (1 : ℝ)) t
  let f2 : Fin d → ℝ → ℝ := fun _ t => (Set.Icc (-R) R).indicator (fun _ : ℝ => (1 : ℝ)) t
  let bound : Vec d × Vec d → ℝ := fun p => C * ((∏ j, f1 j ((p.1 - p.2) j)) * (∏ j, f2 j (p.2 j)))
  have hT : MeasurePreserving (fun p : Vec d × Vec d => (p.1 - p.2, p.2)) μ μ :=
    measurePreserving_sub_prod (volume : Measure (Vec d)) (volume : Measure (Vec d))
  have hf1_int : Integrable (fun x : Vec d => ∏ j, f1 j (x j)) (volume : Measure (Vec d)) := by
    rw [MeasureTheory.volume_pi]
    refine Integrable.fintype_prod fun j => ?_
    by_cases hj : j = i
    · simpa [f1, hj] using integrable_abs_rpow_neg_three_quarters_Icc (2 * R) (by linarith)
    · simpa [f1, hj] using (continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hf2_int : Integrable (fun x : Vec d => ∏ j, f2 j (x j)) (volume : Measure (Vec d)) := by
    rw [MeasureTheory.volume_pi]
    exact Integrable.fintype_prod fun _ =>
      (continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hae : ∀ᵐ p : Vec d × Vec d ∂μ, (p.1 - p.2) i ≠ 0 := by
    have hcoord : ∀ᵐ v : Vec d ∂(volume : Measure (Vec d)), v i ≠ 0 := by
      simpa [MeasureTheory.volume_pi] using Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℝ)) i (0 : ℝ)
    have hprod : ∀ᵐ q : Vec d × Vec d ∂μ, q.1 i ≠ 0 := by
      rw [Measure.ae_prod_iff_ae_ae (show MeasurableSet {q : Vec d × Vec d | q.1 i ≠ 0} from
        (isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const).measurableSet.compl)]
      exact hcoord.mono fun _ hv => Eventually.of_forall fun _ => hv
    exact hT.quasiMeasurePreserving.ae hprod
  refine ⟨bound, (hT.integrable_comp_of_integrable (hf1_int.mul_prod hf2_int)).const_mul C,
    fun α hα_pos hα_le => hae.mono fun p hp_coord => ?_⟩
  have hbound_nonneg : 0 ≤ bound p := mul_nonneg hC0 <| mul_nonneg
    (Finset.prod_nonneg fun j _ => by
      dsimp [f1]; split_ifs
      · exact Set.indicator_nonneg (fun s _ => add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg s) _)) _
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (Finset.prod_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  by_cases hψ0 : ψ p.1 = 0
  · simpa [hψ0] using hbound_nonneg
  by_cases hφ0 : φ p.2 = 0
  · simpa [hφ0] using hbound_nonneg
  have hxR : euclideanNorm p.1 ≤ R := (hψ_supp₀ hψ0).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hyR : euclideanNorm p.2 ≤ R := (hφ_supp₀ hφ0).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hρ_le : euclideanNorm (p.1 - p.2) ≤ 2 * R := by
    have hsub : p.1 - p.2 = p.1 + (-p.2) := by ext j; simp [sub_eq_add_neg]
    calc euclideanNorm (p.1 - p.2) = euclideanNorm (p.1 + (-p.2)) := by rw [hsub]
      _ ≤ euclideanNorm p.1 + euclideanNorm (-p.2) := euclideanNorm_add_le _ _
      _ = euclideanNorm p.1 + euclideanNorm p.2 := by rw [euclideanNorm_neg]
      _ ≤ 2 * R := by linarith
  have hprod2 : (∏ j, f2 j (p.2 j)) = 1 := Finset.prod_eq_one fun j _ =>
    Set.indicator_of_mem (show p.2 j ∈ Set.Icc (-R) R from abs_le.1 ((abs_apply_le_euclideanNorm p.2 j).trans hyR)) _
  have hprod1 : (∏ j, f1 j ((p.1 - p.2) j)) = 1 + |(p.1 - p.2) i| ^ (-(3 / 4 : ℝ)) := by
    rw [Fintype.prod_eq_single i]
    · simp only [f1, ite_eq_left rfl]
      exact Set.indicator_of_mem (show (p.1 - p.2) i ∈ Set.Icc (-(2 * R)) (2 * R) from
        abs_le.1 ((abs_apply_le_euclideanNorm (p.1 - p.2) i).trans hρ_le)) _
    · intro j hj; simp only [f1, ite_eq_right hj]
      exact Set.indicator_of_mem (show (p.1 - p.2) j ∈ Set.Icc (-(2 * R)) (2 * R) from
        abs_le.1 ((abs_apply_le_euclideanNorm (p.1 - p.2) j).trans hρ_le)) _
  have hρ_pos : 0 < euclideanNorm (p.1 - p.2) :=
    abkEuclideanNorm_pos_of_ne_zero fun h0 => hp_coord (by rw [h0]; rfl)
  have hslope : ‖abkCenteredRieszSlopeKernel α p.1 p.2‖ ≤
      (4 + Real.log (2 * R)) * (1 + |(p.1 - p.2) i| ^ (-(3 / 4 : ℝ))) := by
    rw [abkCenteredRieszSlopeKernel, Real.norm_eq_abs]
    refine (abs_rpow_neg_sub_one_div_le hα_pos hα_le hρ_pos hρ_le h2R1).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos
        (abs_pos.2 hp_coord) (abs_apply_le_euclideanNorm (p.1 - p.2) i) (by norm_num)))
        (by linarith [Real.log_nonneg h2R1]))
  calc ‖ψ p.1 * φ p.2 * abkCenteredRieszSlopeKernel α p.1 p.2‖
      ≤ ‖ψ p.1‖ * ‖φ p.2‖ * ‖abkCenteredRieszSlopeKernel α p.1 p.2‖ := norm_mul₃_le
    _ ≤ (Mψ * Mφ) * ((4 + Real.log (2 * R)) * (1 + |(p.1 - p.2) i| ^ (-(3 / 4 : ℝ)))) :=
      mul_le_mul (mul_le_mul (by simpa using hψ_bd p.1) (by simpa using hφ_bd p.2) (norm_nonneg _) hMψ)
        hslope (norm_nonneg _) (mul_nonneg hMψ hMφ)
    _ = bound p := by dsimp only [bound, C]; rw [hprod1, hprod2]; ring

/-- Concrete integrable dominated-convergence majorant for the centered Riesz slope
integrands associated to two ABK test functions. -/
theorem exists_integrable_bound_abkCenteredRieszSlopeKernel_integrand
    {d : Nat} (hd : 0 < d) (ψ φ : MeanZeroTestFunction d) :
    ∃ bound : Vec d × Vec d → ℝ,
      Integrable bound
        ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))) ∧
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
        ∀ᵐ p : Vec d × Vec d
          ∂((volume : Measure (Vec d)).prod (volume : Measure (Vec d))),
          ‖ψ p.1 * φ p.2 * abkCenteredRieszSlopeKernel α p.1 p.2‖ ≤ bound p := by
  rcases exists_majorant_abkCenteredRieszSlopeKernel hd ψ φ with ⟨bound, hint, hbd⟩
  exact ⟨bound, hint, Filter.Eventually.mono (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
    fun α hα => hbd α hα.1 hα.2⟩

/-- For each fixed small positive `α`, the centered Riesz slope integrand is integrable. -/
theorem integrable_abkCenteredRieszSlopeKernel_integrand_of_pos_le_half
    {d : Nat} (hd : 0 < d) (ψ φ : MeanZeroTestFunction d) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2) :
    Integrable
      (fun p : Vec d × Vec d =>
        ψ p.1 * φ p.2 * abkCenteredRieszSlopeKernel α p.1 p.2)
      ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))) := by
  rcases exists_majorant_abkCenteredRieszSlopeKernel hd ψ φ with ⟨_, hint, hbd⟩
  exact hint.mono' (aestronglyMeasurable_slope hd ψ φ hα_pos.ne') (hbd α hα_pos hα_le)

/-- For each fixed small positive `α`, the Riesz kernel integrand is integrable. -/
theorem integrable_abkRieszKernel_integrand_of_pos_le_half
    {d : Nat} (hd : 0 < d) (ψ φ : MeanZeroTestFunction d) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2) :
    Integrable
      (fun p : Vec d × Vec d => ψ p.1 * φ p.2 * abkRieszKernel α p.1 p.2)
      ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))) :=
  (((integrable_abkCenteredRieszSlopeKernel_integrand_of_pos_le_half hd ψ φ hα_pos hα_le).const_mul α).add
    (integrable_abkKernelPairing_const_one ψ φ)).congr <| Eventually.of_forall fun p => by
      simp only [abkCenteredRieszSlopeKernel, abkRieszKernel, Pi.add_apply]
      field_simp [hα_pos.ne']; ring

/-- The ABK reciprocal normalization times the centered Riesz difference pairing converges to
the logarithmic covariance pairing with the `M₀` prefactor. -/
theorem tendsto_abkMAlphaInv_mul_centeredRieszDifferencePairing
    {d : Nat} (hd : 0 < d) (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) :
    Tendsto
      (fun α : ℝ =>
        abkMAlphaInv ζ α * abkCenteredRieszDifferencePairing ψ φ α)
      (𝓝[>] (0 : ℝ))
      (𝓝 (abkM0 ζ * abkLogCovariancePairing ψ φ)) := by
  rcases exists_integrable_bound_abkCenteredRieszSlopeKernel_integrand hd ψ φ with
    ⟨bound, hbound_int, hbound⟩
  exact tendsto_abkMAlphaInv_mul_centeredRieszDifferencePairing_of_dominated
    hd ζ ψ φ bound
    (eventually_mem_nhdsWithin.mono fun _ hα => aestronglyMeasurable_slope hd ψ φ hα.ne')
    hbound hbound_int

end GaussianFields

end
