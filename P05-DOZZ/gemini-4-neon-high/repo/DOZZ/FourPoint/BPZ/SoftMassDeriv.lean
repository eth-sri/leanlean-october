/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.SoftCalculus
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open MeasureTheory Filter Topology

namespace DOZZ.Proofs

noncomputable def bpzSoftMassReal (a ε : ℝ) (w : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ x, (Complex.normSq (x - z) + ε ^ 2) ^ a * w x ∂m

noncomputable def bpzSoftMassDeriv (a ε : ℝ) (w : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  ∫ x, w x • bpzSoftDeriv a ε x z ∂m

noncomputable def bpzSoftMassDeriv2 (a ε : ℝ) (w : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ∫ x, w x • bpzSoftDeriv2 a ε x z ∂m

noncomputable local instance (priority := low) bpzNormedAddCommGroupBilin :
    NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance

noncomputable local instance (priority := low) bpzNormedSpaceBilin :
    NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance

private theorem bpz_pos {ε : ℝ} (hε : 0 < ε) (u : ℂ) : 0 < Complex.normSq u + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (pow_pos hε 2)

private theorem bpzSoft_rpow_le_gen {ε : ℝ} (hε : 0 < ε) (a : ℝ) (z z' x : ℂ) :
    (Complex.normSq (x - z') + ε ^ 2) ^ a ≤
      (2 * (1 + ‖z - z'‖ ^ 2 / ε ^ 2)) ^ |a| * (Complex.normSq (x - z) + ε ^ 2) ^ a := by
  have hcomp : ∀ u v : ℂ, Complex.normSq (x - v) + ε ^ 2 ≤
      2 * (1 + ‖u - v‖ ^ 2 / ε ^ 2) * (Complex.normSq (x - u) + ε ^ 2) := fun u v => by
    have htri : ‖x - v‖ ≤ ‖x - u‖ + ‖u - v‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - u) (u - v)
    have hsq : ‖x - v‖ ^ 2 ≤ 2 * ‖x - u‖ ^ 2 + 2 * ‖u - v‖ ^ 2 := by
      nlinarith [norm_nonneg (x - v), norm_nonneg (x - u), norm_nonneg (u - v), sq_nonneg (‖x - u‖ - ‖u - v‖)]
    have hq : ‖u - v‖ ^ 2 = (‖u - v‖ ^ 2 / ε ^ 2) * ε ^ 2 := by field_simp
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [mul_nonneg (by positivity : 0 ≤ ‖u - v‖ ^ 2 / ε ^ 2) (sq_nonneg ‖x - u‖)]
  have hP := bpz_pos hε (x - z')
  have hQ := bpz_pos hε (x - z)
  have hC : 0 < 2 * (1 + ‖z - z'‖ ^ 2 / ε ^ 2) := by positivity
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, ← Real.mul_rpow hC.le hQ.le]
    exact Real.rpow_le_rpow hP.le (hcomp z z') ha
  · rw [abs_of_nonpos ha]
    have hrev : Complex.normSq (x - z) + ε ^ 2 ≤ (2 * (1 + ‖z - z'‖ ^ 2 / ε ^ 2)) * (Complex.normSq (x - z') + ε ^ 2) := by
      simpa [norm_sub_rev] using hcomp z' z
    calc (Complex.normSq (x - z') + ε ^ 2) ^ a
        ≤ ((Complex.normSq (x - z) + ε ^ 2) / (2 * (1 + ‖z - z'‖ ^ 2 / ε ^ 2))) ^ a :=
          Real.rpow_le_rpow_of_nonpos (div_pos hQ hC) ((div_le_iff₀ hC).2 (by linarith [mul_comm (2 * (1 + ‖z - z'‖ ^ 2 / ε ^ 2)) (Complex.normSq (x - z') + ε ^ 2)])) ha
      _ = _ := by rw [Real.div_rpow hQ.le hC.le, Real.rpow_neg hC.le]; ring

theorem bpzSoft_rpow_le_of_norm_le_one {ε : ℝ} (hε : 0 < ε) (a : ℝ) {z z' : ℂ}
    (hzz : ‖z - z'‖ ≤ 1) (x : ℂ) :
    (Complex.normSq (x - z') + ε ^ 2) ^ a ≤
      (2 * (1 + 1 / ε ^ 2)) ^ |a| * (Complex.normSq (x - z) + ε ^ 2) ^ a := by
  refine (bpzSoft_rpow_le_gen hε a z z' x).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (bpz_pos hε _).le _))
  refine Real.rpow_le_rpow (by positivity) ?_ (abs_nonneg a)
  have h1 : ‖z - z'‖ ^ 2 / ε ^ 2 ≤ 1 / ε ^ 2 := div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hzz) (by positivity)
  linarith

theorem bpzSoft_measurable_rpow (a ε : ℝ) (z : ℂ) :
    Measurable (fun x : ℂ => (Complex.normSq (x - z) + ε ^ 2) ^ a) :=
  (show Measurable (fun x : ℂ => Complex.normSq (x - z) + ε ^ 2) by fun_prop).pow_const a

private theorem bpzSoftDeriv_cont (a : ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Continuous (fun x : ℂ => bpzSoftDeriv a ε x z) :=
  (continuous_const.mul ((show Continuous fun x : ℂ => Complex.normSq (x - z) + ε ^ 2 by fun_prop).rpow_const
    fun _ => Or.inl (bpz_pos hε _).ne')).smul ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const))

private theorem bpzSoftDeriv2_cont (a : ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Continuous (fun x : ℂ => bpzSoftDeriv2 a ε x z) := by
  have hbase : Continuous (fun x : ℂ => Complex.normSq (x - z) + ε ^ 2) := by fun_prop
  have hL : Continuous (fun x : ℂ => innerSL ℝ (x - z)) := (innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)
  exact ((continuous_const.mul (hbase.rpow_const fun _ => Or.inl (bpz_pos hε _).ne')).smul
    ((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] ℝ)).continuous₂.comp₂ hL hL)).add
    ((continuous_const.mul (hbase.rpow_const fun _ => Or.inl (bpz_pos hε _).ne')).smul continuous_const)

private theorem bpzSoftDeriv_bound {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ} (hw0 : ∀ x, 0 ≤ w x) (x z : ℂ) :
    ‖w x • bpzSoftDeriv a ε x z‖ ≤ 2 * |a| / ε * ((Complex.normSq (x - z) + ε ^ 2) ^ a * w x) := by
  have hN := bpz_pos hε (x - z)
  have hu : (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) * ‖x - z‖ ≤ (Complex.normSq (x - z) + ε ^ 2) ^ a / ε := by
    rw [Real.rpow_sub_one hN.ne', div_mul_eq_mul_div, div_le_div_iff₀ hN hε]
    have hle : ‖x - z‖ * ε ≤ Complex.normSq (x - z) + ε ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [sq_nonneg (‖x - z‖ - ε)]
    exact (by ring : _ = (Complex.normSq (x - z) + ε ^ 2) ^ a * (‖x - z‖ * ε)).trans_le
      (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hN.le _))
  rw [norm_smul, Real.norm_of_nonneg (hw0 x)]
  have h1 := (norm_bpzSoftDeriv_le a ε x z).trans (by
    calc 2 * |a| * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) * ‖x - z‖
        = 2 * |a| * ((Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) * ‖x - z‖) := by ring
      _ ≤ 2 * |a| * ((Complex.normSq (x - z) + ε ^ 2) ^ a / ε) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = 2 * |a| / ε * (Complex.normSq (x - z) + ε ^ 2) ^ a := by ring)
  exact (mul_le_mul_of_nonneg_left h1 (hw0 x)).trans_eq (by ring)

private theorem bpzSoftDeriv2_bound {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ} (hw0 : ∀ x, 0 ≤ w x) (x z : ℂ) :
    ‖w x • bpzSoftDeriv2 a ε x z‖ ≤
      (4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2 * ((Complex.normSq (x - z) + ε ^ 2) ^ a * w x) := by
  have hN := bpz_pos hε (x - z)
  have hu : (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) ≤ (Complex.normSq (x - z) + ε ^ 2) ^ a / ε ^ 2 := by
    rw [Real.rpow_sub_one hN.ne']
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hN.le _) (by positivity) (le_add_of_nonneg_left (Complex.normSq_nonneg _))
  rw [norm_smul, Real.norm_of_nonneg (hw0 x)]
  have h1 : ‖bpzSoftDeriv2 a ε x z‖ ≤ (4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2 * (Complex.normSq (x - z) + ε ^ 2) ^ a :=
    (norm_bpzSoftDeriv2_le a ε x z hN).trans <|
      (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left h1 (hw0 x)).trans_eq (by ring)

theorem integrable_bpzSoftMass_of {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    ∀ z, Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m := fun z =>
  (hint.const_mul ((2 * (1 + ‖z₀ - z‖ ^ 2 / ε ^ 2)) ^ |a|)).mono'
    ((bpzSoft_measurable_rpow a ε z).mul hw).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (bpz_pos hε _).le _) (hw0 x)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (bpzSoft_rpow_le_gen hε a z₀ z x) (hw0 x))

theorem hasFDerivAt_bpzSoftMassReal {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    HasFDerivAt (bpzSoftMassReal a ε w m) (bpzSoftMassDeriv a ε w m z₀) z₀ :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := m)
    (F := fun z x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x)
    (F' := fun z x => w x • bpzSoftDeriv a ε x z)
    (bound := fun x => 2 * |a| / ε * (2 * (1 + 1 / ε ^ 2)) ^ |a| * ((Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => ((bpzSoft_measurable_rpow a ε z).mul hw).aestronglyMeasurable)
    hint (hw.aestronglyMeasurable.smul (bpzSoftDeriv_cont a hε z₀).aestronglyMeasurable)
    (Eventually.of_forall fun x z hz => (bpzSoftDeriv_bound hε hw0 x z).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (bpzSoft_rpow_le_of_norm_le_one hε a (by rw [Metric.mem_ball', dist_eq_norm] at hz; exact hz.le) x) (hw0 x))
        (by positivity)).trans_eq (by ring))
    (hint.const_mul _)
    (Eventually.of_forall fun x z _ => (hasFDerivAt_bpzSoft a ε x z (bpz_pos hε _)).mul_const (w x))

theorem hasFDerivAt_bpzSoftMassDeriv {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    HasFDerivAt (bpzSoftMassDeriv a ε w m) (bpzSoftMassDeriv2 a ε w m z₀) z₀ :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := m)
    (F := fun z x => w x • bpzSoftDeriv a ε x z)
    (F' := fun z x => w x • bpzSoftDeriv2 a ε x z)
    (bound := fun x => (4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2 * (2 * (1 + 1 / ε ^ 2)) ^ |a| *
      ((Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => hw.aestronglyMeasurable.smul (bpzSoftDeriv_cont a hε z).aestronglyMeasurable)
    ((hint.const_mul _).mono' (hw.aestronglyMeasurable.smul (bpzSoftDeriv_cont a hε z₀).aestronglyMeasurable)
      (Eventually.of_forall fun x => bpzSoftDeriv_bound hε hw0 x z₀))
    (hw.aestronglyMeasurable.smul (bpzSoftDeriv2_cont a hε z₀).aestronglyMeasurable)
    (Eventually.of_forall fun x z hz => (bpzSoftDeriv2_bound hε hw0 x z).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (bpzSoft_rpow_le_of_norm_le_one hε a (by rw [Metric.mem_ball', dist_eq_norm] at hz; exact hz.le) x) (hw0 x))
        (by positivity)).trans_eq (by ring))
    (hint.const_mul _)
    (Eventually.of_forall fun x z _ => (hasFDerivAt_bpzSoftDeriv a ε x z (bpz_pos hε _)).const_smul (w x))

theorem norm_bpzSoftMassDeriv_le {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    ‖bpzSoftMassDeriv a ε w m z₀‖ ≤ 2 * |a| / ε * bpzSoftMassReal a ε w m z₀ :=
  (norm_integral_le_integral_norm _).trans <|
    (integral_mono ((hint.const_mul _).mono' (hw.aestronglyMeasurable.smul (bpzSoftDeriv_cont a hε z₀).aestronglyMeasurable)
      (Eventually.of_forall fun x => bpzSoftDeriv_bound hε hw0 x z₀)).norm (hint.const_mul _)
      fun x => bpzSoftDeriv_bound hε hw0 x z₀).trans_eq (integral_const_mul _ _)

theorem norm_bpzSoftMassDeriv2_le {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    ‖bpzSoftMassDeriv2 a ε w m z₀‖ ≤
      (4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2 * bpzSoftMassReal a ε w m z₀ :=
  (norm_integral_le_integral_norm _).trans <|
    (integral_mono ((hint.const_mul _).mono' (hw.aestronglyMeasurable.smul (bpzSoftDeriv2_cont a hε z₀).aestronglyMeasurable)
      (Eventually.of_forall fun x => bpzSoftDeriv2_bound hε hw0 x z₀)).norm (hint.const_mul _)
      fun x => bpzSoftDeriv2_bound hε hw0 x z₀).trans_eq (integral_const_mul _ _)

end DOZZ.Proofs
