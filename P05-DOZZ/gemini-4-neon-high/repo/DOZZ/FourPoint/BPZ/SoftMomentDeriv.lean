/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.SoftMassDeriv

@[expose] public section

open MeasureTheory Filter Topology

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

theorem bpzRpow_pred_mul {J : ℝ} (hJ : 0 < J) (r : ℝ) : J ^ (r - 1) * J = J ^ r := by
  rw [Real.rpow_sub_one hJ.ne', div_mul_cancel₀ _ hJ.ne']

theorem bpzRpow_neg_le {s J Y : ℝ} (hs : 0 ≤ s) (hY : 0 < Y) (hYJ : Y ≤ J) :
    J ^ (-s) ≤ Y ^ (-s) :=
  Real.rpow_le_rpow_of_nonpos hY hYJ (by linarith)

theorem norm_bpzMomentField_le {s J Y A : ℝ} {D : ℂ →L[ℝ] ℝ} (hs : 0 ≤ s) (hY : 0 < Y)
    (hYJ : Y ≤ J) (hA : 0 ≤ A) (hD : ‖D‖ ≤ A * J) :
    ‖(-s * J ^ (-s - 1)) • D‖ ≤ s * A * Y ^ (-s) := by
  have hJ : 0 < J := hY.trans_le hYJ
  have h1 : 0 ≤ J ^ (-s - 1) := Real.rpow_nonneg hJ.le _
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hs, abs_of_nonneg h1]
  calc s * J ^ (-s - 1) * ‖D‖ ≤ s * J ^ (-s - 1) * (A * J) := mul_le_mul_of_nonneg_left hD (mul_nonneg hs h1)
    _ = s * A * J ^ (-s) := by rw [← bpzRpow_pred_mul hJ (-s)]; ring
    _ ≤ s * A * Y ^ (-s) := mul_le_mul_of_nonneg_left (bpzRpow_neg_le hs hY hYJ) (mul_nonneg hs hA)

theorem norm_bpzMomentField2_le {s J Y A B : ℝ} {D : ℂ →L[ℝ] ℝ} {DD : ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (hs : 0 ≤ s) (hY : 0 < Y) (hYJ : Y ≤ J) (hA : 0 ≤ A)
    (hD : ‖D‖ ≤ A * J) (hDD : ‖DD‖ ≤ B * J) :
    ‖(s * (s + 1) * J ^ (-s - 2)) • D.smulRight D + (-s * J ^ (-s - 1)) • DD‖ ≤
      (s * (s + 1) * A ^ 2 + s * B) * Y ^ (-s) := by
  have hJ : 0 < J := hY.trans_le hYJ
  have h1 : 0 ≤ J ^ (-s - 1) := Real.rpow_nonneg hJ.le _
  have hk : 0 ≤ s * (s + 1) * J ^ (-s - 2) := mul_nonneg (mul_nonneg hs (by linarith)) (Real.rpow_nonneg hJ.le _)
  have h2 : J ^ (-s - 2) * (J * J) = J ^ (-s) := by
    have h := bpzRpow_pred_mul hJ (-s - 1); rw [show -s - 1 - 1 = -s - 2 by ring] at h
    rw [← mul_assoc, h, bpzRpow_pred_mul hJ (-s)]
  have hT1 : ‖(s * (s + 1) * J ^ (-s - 2)) • D.smulRight D‖ ≤ s * (s + 1) * A ^ 2 * J ^ (-s) := by
    rw [norm_smul, Real.norm_of_nonneg hk, ContinuousLinearMap.norm_smulRight_apply]
    calc s * (s + 1) * J ^ (-s - 2) * (‖D‖ * ‖D‖)
        ≤ s * (s + 1) * J ^ (-s - 2) * ((A * J) * (A * J)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hD hD (norm_nonneg _) (mul_nonneg hA hJ.le)) hk
      _ = s * (s + 1) * A ^ 2 * J ^ (-s) := by rw [← h2]; ring
  have hT2 : ‖(-s * J ^ (-s - 1)) • DD‖ ≤ s * B * J ^ (-s) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hs, abs_of_nonneg h1]
    calc s * J ^ (-s - 1) * ‖DD‖ ≤ s * J ^ (-s - 1) * (B * J) := mul_le_mul_of_nonneg_left hDD (mul_nonneg hs h1)
      _ = s * B * J ^ (-s) := by rw [← bpzRpow_pred_mul hJ (-s)]; ring
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg DD).trans hDD) hJ
  refine (norm_add_le _ _).trans <| (add_le_add hT1 hT2).trans <|
    (by ring : _ = (s * (s + 1) * A ^ 2 + s * B) * J ^ (-s)).trans_le <|
      mul_le_mul_of_nonneg_left (bpzRpow_neg_le hs hY hYJ) (by positivity)

theorem hasFDerivAt_bpzSoftMoment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : Ω → Measure ℂ) {a ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {z₀ : ℂ}
    (hmeasI : ∀ z, AEStronglyMeasurable (fun ω => bpzSoftMassReal a ε w (m ω) z) P)
    (hmeasD : AEStronglyMeasurable (fun ω => bpzSoftMassDeriv a ε w (m ω) z₀) P)
    (hint : ∀ᵐ ω ∂P, Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) (m ω))
    {Y : Ω → ℝ} (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hlow : ∀ᵐ ω ∂P, ∀ z ∈ Metric.ball z₀ 1, Y ω ≤ bpzSoftMassReal a ε w (m ω) z)
    (hYint : Integrable (fun ω => Y ω ^ (-s)) P) :
    HasFDerivAt (fun z => ∫ ω, bpzSoftMassReal a ε w (m ω) z ^ (-s) ∂P)
      (∫ ω, (-s * bpzSoftMassReal a ε w (m ω) z₀ ^ (-s - 1)) •
        bpzSoftMassDeriv a ε w (m ω) z₀ ∂P) z₀ :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := P)
    (F := fun z ω => bpzSoftMassReal a ε w (m ω) z ^ (-s))
    (F' := fun z ω => (-s * bpzSoftMassReal a ε w (m ω) z ^ (-s - 1)) • bpzSoftMassDeriv a ε w (m ω) z)
    (bound := fun ω => s * (2 * |a| / ε) * Y ω ^ (-s))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => ((hmeasI z).aemeasurable.pow_const (-s)).aestronglyMeasurable)
    (hYint.mono' ((hmeasI z₀).aemeasurable.pow_const (-s)).aestronglyMeasurable <| by
      filter_upwards [hYpos, hlow] with ω hY hl
      have h1 := hl z₀ (Metric.mem_ball_self one_pos)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hY.trans_le h1).le _)]
      exact bpzRpow_neg_le hs.le hY h1)
    ((((hmeasI z₀).aemeasurable.pow_const (-s - 1)).const_mul (-s)).aestronglyMeasurable.smul hmeasD)
    (by filter_upwards [hint, hYpos, hlow] with ω hω hY hl z hz
        exact norm_bpzMomentField_le hs.le hY (hl z hz) (by positivity)
          (norm_bpzSoftMassDeriv_le hε hw hw0 (integrable_bpzSoftMass_of hε hw hw0 hω z)))
    (hYint.const_mul _)
    (by filter_upwards [hint, hYpos, hlow] with ω hω hY hl z hz
        exact (hasFDerivAt_bpzSoftMassReal hε hw hw0 (integrable_bpzSoftMass_of hε hw hw0 hω z)).rpow_const
          (Or.inl (hY.trans_le (hl z hz)).ne'))

theorem hasFDerivAt_bpzSoftMomentDeriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : Ω → Measure ℂ) {a ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {z₀ : ℂ}
    (hmeasI : ∀ z, AEStronglyMeasurable (fun ω => bpzSoftMassReal a ε w (m ω) z) P)
    (hmeasD : ∀ z ∈ Metric.ball z₀ 1, AEStronglyMeasurable (fun ω => bpzSoftMassDeriv a ε w (m ω) z) P)
    (hmeasD2 : AEStronglyMeasurable (fun ω => bpzSoftMassDeriv2 a ε w (m ω) z₀) P)
    (hint : ∀ᵐ ω ∂P, Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) (m ω))
    {Y : Ω → ℝ} (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hlow : ∀ᵐ ω ∂P, ∀ z ∈ Metric.ball z₀ 1, Y ω ≤ bpzSoftMassReal a ε w (m ω) z)
    (hYint : Integrable (fun ω => Y ω ^ (-s)) P) :
    HasFDerivAt
      (fun z => ∫ ω, (-s * bpzSoftMassReal a ε w (m ω) z ^ (-s - 1)) • bpzSoftMassDeriv a ε w (m ω) z ∂P)
      (∫ ω, ((s * (s + 1) * bpzSoftMassReal a ε w (m ω) z₀ ^ (-s - 2)) •
          (bpzSoftMassDeriv a ε w (m ω) z₀).smulRight (bpzSoftMassDeriv a ε w (m ω) z₀) +
        (-s * bpzSoftMassReal a ε w (m ω) z₀ ^ (-s - 1)) • bpzSoftMassDeriv2 a ε w (m ω) z₀) ∂P) z₀ := by
  have hz₀ : z₀ ∈ Metric.ball z₀ 1 := Metric.mem_ball_self one_pos
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := P)
    (F := fun z ω => (-s * bpzSoftMassReal a ε w (m ω) z ^ (-s - 1)) • bpzSoftMassDeriv a ε w (m ω) z)
    (F' := fun z ω => (s * (s + 1) * bpzSoftMassReal a ε w (m ω) z ^ (-s - 2)) •
          (bpzSoftMassDeriv a ε w (m ω) z).smulRight (bpzSoftMassDeriv a ε w (m ω) z) +
        (-s * bpzSoftMassReal a ε w (m ω) z ^ (-s - 1)) • bpzSoftMassDeriv2 a ε w (m ω) z)
    (bound := fun ω => (s * (s + 1) * (2 * |a| / ε) ^ 2 + s * ((4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2)) * Y ω ^ (-s))
    (Metric.ball_mem_nhds z₀ one_pos)
    (eventually_of_mem (Metric.ball_mem_nhds z₀ one_pos) fun z hz =>
      (((hmeasI z).aemeasurable.pow_const (-s - 1)).const_mul (-s)).aestronglyMeasurable.smul (hmeasD z hz))
    ((hYint.const_mul (s * (2 * |a| / ε))).mono'
      ((((hmeasI z₀).aemeasurable.pow_const (-s - 1)).const_mul (-s)).aestronglyMeasurable.smul (hmeasD z₀ hz₀))
      (by filter_upwards [hint, hYpos, hlow] with ω hω hY hl
          exact norm_bpzMomentField_le hs.le hY (hl z₀ hz₀) (by positivity) (norm_bpzSoftMassDeriv_le hε hw hw0 hω)))
    (((((hmeasI z₀).aemeasurable.pow_const (-s - 2)).const_mul (s * (s + 1))).aestronglyMeasurable.smul
        ((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ (hmeasD z₀ hz₀) (hmeasD z₀ hz₀))).add
      ((((hmeasI z₀).aemeasurable.pow_const (-s - 1)).const_mul (-s)).aestronglyMeasurable.smul hmeasD2))
    (by filter_upwards [hint, hYpos, hlow] with ω hω hY hl z hz
        have hI := integrable_bpzSoftMass_of hε hw hw0 hω z
        exact norm_bpzMomentField2_le hs.le hY (hl z hz) (by positivity)
          (norm_bpzSoftMassDeriv_le hε hw hw0 hI) (norm_bpzSoftMassDeriv2_le hε hw hw0 hI))
    (hYint.const_mul _) ?_
  filter_upwards [hint, hYpos, hlow] with ω hω hY hl z hz
  have hI := integrable_bpzSoftMass_of hε hw hw0 hω z
  have h1 : HasFDerivAt (fun y => bpzSoftMassReal a ε w (m ω) y ^ (-s - 1))
      (((-s - 1) * bpzSoftMassReal a ε w (m ω) z ^ (-s - 2)) • bpzSoftMassDeriv a ε w (m ω) z) z := by
    have h := (hasFDerivAt_bpzSoftMassReal hε hw hw0 hI).rpow_const (p := -s - 1) (Or.inl (hY.trans_le (hl z hz)).ne')
    rwa [show -s - 1 - 1 = -s - 2 by ring] at h
  have h3 := (h1.const_mul (-s)).fun_smul (hasFDerivAt_bpzSoftMassDeriv hε hw hw0 hI)
  have he : ((-s) • (((-s - 1) * bpzSoftMassReal a ε w (m ω) z ^ (-s - 2)) • bpzSoftMassDeriv a ε w (m ω) z)).smulRight
      (bpzSoftMassDeriv a ε w (m ω) z) =
      (s * (s + 1) * bpzSoftMassReal a ε w (m ω) z ^ (-s - 2)) •
        (bpzSoftMassDeriv a ε w (m ω) z).smulRight (bpzSoftMassDeriv a ε w (m ω) z) := by
    ext h; simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, smul_smul]; congr 1; ring
  rwa [he, add_comm] at h3

end DOZZ.Proofs
