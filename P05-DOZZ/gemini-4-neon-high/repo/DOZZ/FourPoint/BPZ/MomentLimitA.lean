/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.MomentMeas
public import DOZZ.FourPoint.BPZ.SoftFarCont

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin
private noncomputable local instance : AddMonoid (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance
private noncomputable local instance : AddCommMonoid (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance
private noncomputable local instance : AddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance
private noncomputable local instance : Module ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance
private noncomputable local instance : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := inferInstance
private noncomputable local instance : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := inferInstance

/-- The near weight `1_{|x − z₀| < r} w`. -/
theorem bpz_measurable_nearPart {w : ℂ → ℝ} (hw : Measurable w) (z₀ : ℂ) (r : ℝ) :
    Measurable (fun x : ℂ => if ‖x - z₀‖ < r then w x else 0) :=
  Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const).norm measurable_const) hw measurable_const

/-- The far weight `1_{|x − z₀| ≥ r} w`. -/
theorem bpz_measurable_farPart {w : ℂ → ℝ} (hw : Measurable w) (z₀ : ℂ) (r : ℝ) :
    Measurable (fun x : ℂ => if r ≤ ‖x - z₀‖ then w x else 0) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_id.sub measurable_const).norm) hw measurable_const

theorem bpz_nearPart_nonneg {w : ℂ → ℝ} (hw0 : ∀ x, 0 ≤ w x) (z₀ : ℂ) (r : ℝ) (x : ℂ) :
    0 ≤ (if ‖x - z₀‖ < r then w x else 0) := by
  split_ifs <;> [exact hw0 x; exact le_rfl]

/-- The first derivative mass is the sum of its near and far parts. -/
theorem bpzSoftMassDeriv_eq_near_add_far {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ‖z - z₀‖ ≤ r / 2) (hzm : m {z} = 0)
    (hintz : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m)
    (hn : Integrable (fun x => (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1)) m) :
    bpzSoftMassDeriv a ε w m z =
      bpzSoftMassDeriv a ε (fun x => if ‖x - z₀‖ < r then w x else 0) m z +
        bpzSoftMassDeriv a ε (fun x => if r ≤ ‖x - z₀‖ then w x else 0) m z := by
  have h1 : Integrable (fun x => (if ‖x - z₀‖ < r then w x else 0) • bpzSoftDeriv a ε x z) m := by
    refine (hn.const_mul (2 * a)).mono'
      (bpz_stronglyMeasurable_softDeriv a ε z (bpz_measurable_nearPart hw z₀ r)).aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr (by simpa using hzm)] with x hx
    rw [norm_smul, Real.norm_of_nonneg (bpz_nearPart_nonneg hw0 z₀ r x)]
    exact (mul_le_mul_of_nonneg_left (norm_bpzSoftDeriv_le_uniform ha ha1 hx) (bpz_nearPart_nonneg hw0 z₀ r x)).trans_eq (by ring)
  have h2 : Integrable (fun x => (if r ≤ ‖x - z₀‖ then w x else 0) • bpzSoftDeriv a ε x z) m :=
    (hintz.const_mul (4 * a / r)).mono'
      (bpz_stronglyMeasurable_softDeriv a ε z (bpz_measurable_farPart hw z₀ r)).aestronglyMeasurable
      (Eventually.of_forall fun x => bpz_norm_ite_smul_le (E := ℂ →L[ℝ] ℝ) hw0 (by positivity)
        (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg _ _) a) fun hx => by
          have h := norm_bpzSoftDeriv_le_far (ε := ε) ha (half_pos hr) (bpzSoft_half_le_norm_sub hx hz)
          rwa [show 2 * a / (r / 2) = 4 * a / r by field_simp; ring] at h)
  unfold bpzSoftMassDeriv
  rw [← integral_add h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    rw [← add_smul]; congr 1; by_cases hx : ‖x - z₀‖ < r <;> simp [hx, not_le_of_gt, le_of_not_gt])

/-- The second derivative mass is the sum of its near and far parts. -/
theorem bpzSoftMassDeriv2_eq_near_add_far {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ‖z - z₀‖ ≤ r / 2) (hzm : m {z} = 0)
    (hintz : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m)
    (hn : Integrable (fun x => (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 2)) m) :
    bpzSoftMassDeriv2 a ε w m z =
      bpzSoftMassDeriv2 a ε (fun x => if ‖x - z₀‖ < r then w x else 0) m z +
        bpzSoftMassDeriv2 a ε (fun x => if r ≤ ‖x - z₀‖ then w x else 0) m z := by
  have h1 : Integrable (fun x => (if ‖x - z₀‖ < r then w x else 0) • bpzSoftDeriv2 a ε x z) m := by
    refine (hn.const_mul (4 * a * (1 - a) + 2 * a)).mono'
      (bpz_stronglyMeasurable_softDeriv2 a ε z (bpz_measurable_nearPart hw z₀ r)).aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr (by simpa using hzm)] with x hx
    rw [norm_smul, Real.norm_of_nonneg (bpz_nearPart_nonneg hw0 z₀ r x)]
    exact (mul_le_mul_of_nonneg_left (norm_bpzSoftDeriv2_le_uniform ha ha1 hx) (bpz_nearPart_nonneg hw0 z₀ r x)).trans_eq (by ring)
  have h2 : Integrable (fun x => (if r ≤ ‖x - z₀‖ then w x else 0) • bpzSoftDeriv2 a ε x z) m :=
    (hintz.const_mul (4 * (4 * a * (1 - a) + 2 * a) / r ^ 2)).mono'
      (bpz_stronglyMeasurable_softDeriv2 a ε z (bpz_measurable_farPart hw z₀ r)).aestronglyMeasurable
      (Eventually.of_forall fun x => bpz_norm_ite_smul_le (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) hw0
        (by have : 0 ≤ 1 - a := sub_nonneg.mpr ha1; positivity)
        (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg _ _) a) fun hx => by
          have h := norm_bpzSoftDeriv2_le_far (ε := ε) ha ha1 (half_pos hr) (bpzSoft_half_le_norm_sub hx hz)
          rwa [show (4 * a * (1 - a) + 2 * a) / (r / 2) ^ 2 = 4 * (4 * a * (1 - a) + 2 * a) / r ^ 2 by field_simp; ring] at h)
  unfold bpzSoftMassDeriv2
  rw [← integral_add h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    rw [← add_smul]; congr 1; by_cases hx : ‖x - z₀‖ < r <;> simp [hx, not_le_of_gt, le_of_not_gt])

/-- The near integral of `|x − z|^{2a}` is at most the softened mass. -/
theorem bpz_integral_near_le_softMass {a ε : ℝ} (ha : 0 ≤ a) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z z₀ : ℂ} {r : ℝ}
    (hintz : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m) :
    Integrable (fun x => (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a)) m ∧
      ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a) ∂m ≤
        bpzSoftMassReal a ε w m z := by
  have hpt (x : ℂ) : (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a) ≤
      (Complex.normSq (x - z) + ε ^ 2) ^ a * w x := by
    have h1 : ‖x - z‖ ^ (2 * a) ≤ (Complex.normSq (x - z) + ε ^ 2) ^ a := by
      rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two]
      exact Real.rpow_le_rpow (sq_nonneg _) (bpzSoft_norm_sq_le_base ε x z) ha
    have h2 : (if ‖x - z₀‖ < r then w x else 0) ≤ w x := by split_ifs <;> [exact le_rfl; exact hw0 x]
    exact (mul_le_mul h2 h1 (Real.rpow_nonneg (norm_nonneg _) _) (hw0 x)).trans_eq (mul_comm _ _)
  have hint : Integrable (fun x => (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a)) m :=
    hintz.mono' ((bpz_measurable_nearPart hw z₀ r).mul ((measurable_id.sub measurable_const).norm.pow_const _)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (bpz_nearPart_nonneg hw0 z₀ r x) (Real.rpow_nonneg (norm_nonneg _) _))]
        exact hpt x)
  exact ⟨hint, integral_mono hint hintz hpt⟩

/-- The first moment field differs from its far part by the near part. -/
theorem bpz_mom1_sub_le {s J u : ℝ} (hs : 0 ≤ s) (hJ : 0 < J) {L Ln Lf : ℂ →L[ℝ] ℝ}
    (hL : L = Ln + Lf) (hu : ‖Ln‖ ≤ u) :
    ‖(-s * J ^ (-s - 1)) • L - (-s * J ^ (-s - 1)) • Lf‖ ≤ s * (J ^ (-s - 1) * u) := by
  have hJs : 0 ≤ J ^ (-s - 1) := Real.rpow_nonneg hJ.le _
  rw [hL, smul_add, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg hs, abs_of_nonneg hJs]
  exact (mul_le_mul_of_nonneg_left hu (mul_nonneg hs hJs)).trans_eq (by ring)

/-- The second moment field differs from its far part by terms controlled by the near part. -/
theorem bpz_mom2_sub_le {s J u t v A : ℝ} (hs : 0 ≤ s) (hJ : 0 < J)
    {L Ln Lf : ℂ →L[ℝ] ℝ} {B Bn Bf : ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (hL : L = Ln + Lf) (hB : B = Bn + Bf) (hu : ‖Ln‖ ≤ u) (hLf : ‖Lf‖ ≤ A * J)
    (hut : u ^ 2 ≤ J * t) (hv : ‖Bn‖ ≤ v) :
    ‖((s * (s + 1) * J ^ (-s - 2)) • L.smulRight L + (-s * J ^ (-s - 1)) • B) -
      ((s * (s + 1) * J ^ (-s - 2)) • Lf.smulRight Lf + (-s * J ^ (-s - 1)) • Bf)‖ ≤
      s * (s + 1) * (J ^ (-s - 1) * t) + 2 * s * (s + 1) * A * (J ^ (-s - 1) * u) +
        s * (J ^ (-s - 1) * v) := by
  have hu0 : 0 ≤ u := (norm_nonneg _).trans hu
  have hJ2 : 0 ≤ J ^ (-s - 2) := Real.rpow_nonneg hJ.le _
  have hJ1 : 0 ≤ J ^ (-s - 1) := Real.rpow_nonneg hJ.le _
  have hc2 : 0 ≤ s * (s + 1) * J ^ (-s - 2) := by have : 0 ≤ s + 1 := by linarith; positivity
  have hJJ : J ^ (-s - 2) * J = J ^ (-s - 1) := by rw [show -s - 2 = (-s - 1) - 1 by ring]; exact bpzRpow_pred_mul hJ _
  have hLL : ‖L.smulRight L - Lf.smulRight Lf‖ ≤ u * (u + 2 * (A * J)) := by
    have he : L.smulRight L - Lf.smulRight Lf = Ln.smulRight L + Lf.smulRight Ln := by
      ext h k; simp only [hL, sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, add_apply]; ring
    have hLn : ‖L‖ ≤ u + A * J := hL ▸ (norm_add_le _ _).trans (add_le_add hu hLf)
    rw [he]
    calc ‖Ln.smulRight L + Lf.smulRight Ln‖
        ≤ ‖Ln‖ * ‖L‖ + ‖Lf‖ * ‖Ln‖ := by simpa [ContinuousLinearMap.norm_smulRight_apply] using norm_add_le _ _
      _ = ‖Ln‖ * (‖L‖ + ‖Lf‖) := by ring
      _ ≤ u * (u + 2 * (A * J)) := (mul_le_mul hu (add_le_add hLn hLf) (by positivity) hu0).trans_eq (by ring)
  rw [show ((s * (s + 1) * J ^ (-s - 2)) • L.smulRight L + (-s * J ^ (-s - 1)) • B) -
      ((s * (s + 1) * J ^ (-s - 2)) • Lf.smulRight Lf + (-s * J ^ (-s - 1)) • Bf) =
      (s * (s + 1) * J ^ (-s - 2)) • (L.smulRight L - Lf.smulRight Lf) + (-s * J ^ (-s - 1)) • Bn by rw [hB, smul_sub, smul_add]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hc2, Real.norm_eq_abs (-s * _), abs_mul, abs_neg,
    abs_of_nonneg hs, abs_of_nonneg hJ1]
  have h1 : s * (s + 1) * J ^ (-s - 2) * ‖L.smulRight L - Lf.smulRight Lf‖ ≤
      s * (s + 1) * (J ^ (-s - 1) * t) + 2 * s * (s + 1) * A * (J ^ (-s - 1) * u) := by
    calc _ ≤ s * (s + 1) * J ^ (-s - 2) * (u * (u + 2 * (A * J))) := mul_le_mul_of_nonneg_left hLL hc2
      _ = s * (s + 1) * J ^ (-s - 2) * u ^ 2 + 2 * s * (s + 1) * A * (J ^ (-s - 2) * J * u) := by ring
      _ ≤ s * (s + 1) * J ^ (-s - 2) * (J * t) + 2 * s * (s + 1) * A * (J ^ (-s - 2) * J * u) := by gcongr
      _ = s * (s + 1) * (J ^ (-s - 2) * J * t) + 2 * s * (s + 1) * A * (J ^ (-s - 2) * J * u) := by ring
      _ = _ := by rw [hJJ]
  have h2 := mul_le_mul_of_nonneg_left hv (mul_nonneg hs hJ1)
  linarith

end DOZZ.Proofs
