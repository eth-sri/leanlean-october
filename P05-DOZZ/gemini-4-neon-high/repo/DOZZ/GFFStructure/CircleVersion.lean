/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.GFFStructure.CircleCovariance
public import Mathlib.Probability.Process.Kolmogorov
public import DOZZ.GFFStructure.HolderVersions
public import Mathlib.Analysis.InnerProductSpace.ProdL2
/-! # Continuous circle-average versions -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal
namespace DOZZ.Proofs

/-- The radius-truncated logarithmic potential has an explicit transport error bound. -/
theorem integral_circle_logmax_sub_le (x y : ℂ) (r s : ℝ) :
    (∫ z, Real.log (max (Real.exp (-s)) ‖y - z‖) ∂circleMeasure x r) -
      Real.log (Real.exp (-s)) ≤
        (‖x - y‖ + |Real.exp (-r) - Real.exp (-s)|) / Real.exp (-s) := by
  let _ := circleMeasure_isProbability x r
  let a := Real.exp (-r); let b := Real.exp (-s); let D := ‖x - y‖ + |a - b|
  have hb : 0 < b := Real.exp_pos _
  have hD : 0 ≤ D := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hlog : Continuous (fun z : ℂ => Real.log (max b ‖y - z‖)) :=
    (continuous_const.max (continuous_const.sub continuous_id).norm).log
      fun _ => (hb.trans_le (le_max_left _ _)).ne'
  have hmean := integral_mono_ae
    (integrable_circleMeasure_of_circleIntegrable x r hlog.measurable hlog.continuousOn.circleIntegrable')
    (integrable_const (Real.log (b + D)))
    ((ae_norm_sub_center_circleMeasure x r).mono fun z hz => Real.log_le_log (hb.trans_le (le_max_left _ _)) <|
      max_le (le_add_of_nonneg_right hD) (by
        have hdist : ‖y - z‖ ≤ ‖x - y‖ + a := by
          calc ‖y - z‖ = ‖(y - x) + (x - z)‖ := by rw [sub_add_sub_cancel]
            _ ≤ ‖y - x‖ + ‖x - z‖ := norm_add_le _ _
            _ = ‖x - y‖ + a := by dsimp only at hz; rw [norm_sub_rev y x, norm_sub_rev x z, hz]
        have := le_abs_self (a - b); dsimp [D]; linarith))
  rw [integral_const, probReal_univ, one_smul] at hmean
  have hratio : Real.log (b + D) - Real.log b ≤ D / b := by
    have h := Real.log_le_sub_one_of_pos (div_pos (add_pos_of_pos_of_nonneg hb hD) hb)
    rw [Real.log_div (add_pos_of_pos_of_nonneg hb hD).ne' hb.ne',
      show (b + D) / b - 1 = D / b by field_simp; ring] at h
    exact h
  exact (sub_le_sub_right hmean _).trans hratio

private lemma circleAverage_increment_variance_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (x y : ℂ) (r s : ℝ) :
    variance (fun ω => Xc ω x r - Xc ω y s) P ≤ |r - s| +
      2 * (‖x - y‖ + |Real.exp (-r) - Real.exp (-s)|) / Real.exp (-s) := by
  let _ := hX.1
  have hv : variance (fun ω => Xc ω x r - Xc ω y s) P = r + s +
      2 * (∫ z, Real.log (max (Real.exp (-s)) ‖y - z‖) ∂circleMeasure x r) := by
    have hm : AEMeasurable (fun ω => Xc ω x r - Xc ω y s) P := ((hc.2.1 x r).sub (hc.2.1 y s)).aemeasurable
    rw [← covariance_self hm,
      covariance_fun_sub_fun_sub (hc.2.1 x r) (hc.2.1 y s) (hc.2.1 x r) (hc.2.1 y s),
      circleAverage_covariance_self X Xc hX hc, circleAverage_covariance_self X Xc hX hc,
      covariance_comm (fun ω => Xc ω y s), circleAverage_covariance_integral P X Xc hX hc,
      integral_integral_gffKernel_eq_logmax, circleSelfEnergy_eq, circleSelfEnergy_eq]
    ring
  rw [hv]
  have h := integral_circle_logmax_sub_le x y r s
  rw [Real.log_exp] at h
  have := le_abs_self (r - s)
  simp only [div_eq_mul_inv] at h ⊢; linarith

/-- The original circle witness as an element of the given probability space's L². -/
noncomputable def circleAverageL2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) (p : ℂ × ℝ) : Lp ℝ 2 P :=
  (hc.2.1 p.1 p.2).toLp (fun ω => Xc ω p.1 p.2)

/-- The chosen L² representative agrees with the original coordinate almost surely. -/
theorem circleAverageL2_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) (p : ℂ × ℝ) :
    circleAverageL2 hc p =ᵐ[P] fun ω => Xc ω p.1 p.2 :=
  MemLp.coeFn_toLp _

/-- Circle averages depend continuously on center and radius in L², before construction of
an almost surely continuous sample version. -/
theorem continuous_circleAverageL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    Continuous (circleAverageL2 hc) := by
  let _ := hX.1
  refine continuous_iff_continuousAt.mpr fun p => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hbound q : ‖circleAverageL2 hc q - circleAverageL2 hc p‖ ^ 2 ≤
      |q.2 - p.2| + 2 * (‖q.1 - p.1‖ + |Real.exp (-q.2) - Real.exp (-p.2)|) / Real.exp (-p.2) := by
    let D := circleAverageL2 hc q - circleAverageL2 hc p
    have hae : D =ᵐ[P] fun ω => Xc ω q.1 q.2 - Xc ω p.1 p.2 := by
      filter_upwards [Lp.coeFn_sub (circleAverageL2 hc q) (circleAverageL2 hc p),
        circleAverageL2_ae_eq hc q, circleAverageL2_ae_eq hc p] with ω hD hq hp
      rw [hD, Pi.sub_apply, hq, hp]
    have hmean : (∫ ω, D ω ∂P) = 0 := by
      rw [integral_congr_ae hae, integral_sub ((hc.2.1 q.1 q.2).integrable (by norm_num))
        ((hc.2.1 p.1 p.2).integrable (by norm_num)),
        (circleAverage_isGaussianProcess P X Xc hX hc).2,
        (circleAverage_isGaussianProcess P X Xc hX hc).2, sub_self]
    have hcov := covariance_L2_eq D D
    rw [hmean, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at hcov
    have hm : AEMeasurable (fun ω => Xc ω q.1 q.2 - Xc ω p.1 p.2) P := ((hc.2.1 q.1 q.2).sub (hc.2.1 p.1 p.2)).aemeasurable
    rw [← hcov, covariance_congr_ae hae hae, covariance_self hm]
    exact circleAverage_increment_variance_le P X Xc hX hc q.1 p.1 q.2 p.2
  have hb : Tendsto (fun q : ℂ × ℝ =>
      |q.2 - p.2| + 2 * (‖q.1 - p.1‖ + |Real.exp (-q.2) - Real.exp (-p.2)|) / Real.exp (-p.2)) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self, norm_zero, abs_zero, zero_add, mul_zero, zero_div, add_zero] using
      (show Continuous (fun q : ℂ × ℝ =>
        |q.2 - p.2| + 2 * (‖q.1 - p.1‖ + |Real.exp (-q.2) - Real.exp (-p.2)|) / Real.exp (-p.2)) by fun_prop).continuousAt.tendsto (x := p)
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (squeeze_zero (fun q : ℂ × ℝ => sq_nonneg ‖circleAverageL2 hc q - circleAverageL2 hc p‖) hbound hb)

/-- Coordinatewise modifications preserve the energy-limit clause of `DOZZ.IsCircleAverage` and L²
membership; the only separate requirement is its literal measurability clause. -/
theorem isCircleAverage_of_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc Y : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc)
    (hmeas : ∀ r, Measurable (fun p : Ω × ℂ => Y p.1 p.2 r))
    (heq : ∀ x r, (fun ω => Y ω x r) =ᵐ[P] (fun ω => Xc ω x r)) :
    IsCircleAverage P X Y :=
  ⟨hmeas, fun x r => MemLp.ae_eq (heq x r).symm (hc.2.1 x r), fun x r f hf => by
    have hcongr (n : ℕ) : eLpNorm (fun ω => X ω (f n) - Y ω x r) 2 P = eLpNorm (fun ω => X ω (f n) - Xc ω x r) 2 P :=
      eLpNorm_congr_ae ((heq x r).mono fun ω hω => by dsimp only at hω ⊢; rw [hω])
    simpa only [hcongr] using hc.2.2 x r f hf⟩

/-- Gaussian even moments are controlled by any nonnegative variance bound. -/
theorem hasGaussianLaw_integral_abs_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (U : Ω → ℝ) (hG : HasGaussianLaw U P)
    (hmean : (∫ ω, U ω ∂P) = 0) (m : ℕ) {B : ℝ}
    (hB : variance U P ≤ B) :
    (∫ ω, |U ω| ^ (2 * m) ∂P) ≤
      B ^ m * (∫ x : ℝ, |x| ^ (2 * m) ∂gaussianReal 0 1) := by
  let v := (variance U P).toNNReal
  let a := Real.sqrt (v : ℝ)
  have hv : (v : ℝ) = variance U P := Real.coe_toNNReal _ (variance_nonneg _ _)
  have ha2 : a ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => a * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1; exact NNReal.eq ha2
  have hi := integral_map hG.aemeasurable (show AEStronglyMeasurable (fun x : ℝ => |x| ^ (2 * m)) (P.map U) by fun_prop)
  rw [hG.map_eq_gaussianReal, hmean, ← hmap, integral_map (by fun_prop) (by fun_prop)] at hi
  rw [← hi, show (fun x : ℝ => |a * x| ^ (2 * m)) = fun x => (variance U P) ^ m * |x| ^ (2 * m) from funext fun x => by
    rw [abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg _), pow_mul, ha2, hv], integral_const_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (variance_nonneg _ _) hB _)
    (integral_nonneg fun x => pow_nonneg (abs_nonneg x) _)

/-- Every L² circle representative has zero expectation. -/
theorem circleAverageL2_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (p : ℂ × ℝ) :
    (∫ ω, circleAverageL2 hc p ω ∂P) = 0 := by
  rw [integral_congr_ae (circleAverageL2_ae_eq hc p)]
  exact (circleAverage_isGaussianProcess P X Xc hX hc).2 p.1 p.2

/-- Jointly continuous modification of the given witness (see [KRV, §2.1]). Continuity is not
asserted for an arbitrary original witness. -/
theorem exists_continuous_circleAverage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    ∃ Y : Ω → ℂ → ℝ → ℝ,
      IsCircleAverage P X Y ∧
      Measurable (fun p : Ω × (ℂ × ℝ) => Y p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Y ω p.1 p.2)) ∧
      (∀ x r, (fun ω => Y ω x r) =ᵐ[P] (fun ω => Xc ω x r)) := by
  let _ := hX.1
  have hlocal (S : ℝ) : ∃ Z : (ℂ × ℝ) → Ω → ℝ,
      (∀ p, Measurable (Z p)) ∧ (∀ ω, Continuous (fun p => Z p ω)) ∧
      ∀ p, Z p =ᵐ[P] fun ω => Xc ω p.1 (max S (min p.2 (S + 1))) := by
    let C := 2 * (5 + 2 * Real.exp (S + 1))
    let A := ∫ x : ℝ, |x| ^ 8 ∂gaussianReal 0 1
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hA : 0 ≤ A := integral_nonneg fun x => pow_nonneg (abs_nonneg x) _
    let M : ℝ≥0 := ⟨C ^ 4 * A, mul_nonneg (pow_nonneg hC _) hA⟩
    let clamp : WithLp 2 (ℂ × ℝ) → {p : ℂ × ℝ // p.2 ∈ Icc S (S + 1)} := fun p =>
      ⟨(p.fst, max S (min p.snd (S + 1))), ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩⟩
    have hlip : LipschitzWith 1 clamp := fun p q => by
      have hf : LipschitzWith 1 (fun p : WithLp 2 (ℂ × ℝ) => p.fst) :=
        LipschitzWith.of_edist_le (WithLp.edist_fst_le (p := 2))
      have hclip : LipschitzWith 1 (fun p : WithLp 2 (ℂ × ℝ) => max S (min p.snd (S + 1))) := by
        simpa only [max_comm] using ((LipschitzWith.of_edist_le (WithLp.edist_snd_le (p := 2))).min_const (S + 1)).max_const S
      change edist (p.fst, max S (min p.snd (S + 1))) (q.fst, max S (min q.snd (S + 1))) ≤ (1 : ℝ≥0∞) * edist p q
      simpa only [max_self, ENNReal.coe_one] using (hf.prodMk hclip) p q
    have hKstrip : IsKolmogorovProcess
        (fun p : {p : ℂ × ℝ // p.2 ∈ Icc S (S + 1)} => fun ω => Xc ω p.val.1 p.val.2) P 8 4 M := by
      refine IsKolmogorovProcess.mk_of_secondCountableTopology
        (fun p => circleAverage_measurable_eval X Xc hc p.val.1 p.val.2) (fun p q => ?_) (by norm_num) (by norm_num)
      let U : Ω → ℝ := fun ω => Xc ω p.val.1 p.val.2 - Xc ω q.val.1 q.val.2
      have hG : HasGaussianLaw U P := (circleAverage_isGaussianProcess P X Xc hX hc).1.hasGaussianLaw_fun_sub
      have hmean : (∫ ω, U ω ∂P) = 0 := by
        rw [integral_sub ((hc.2.1 p.val.1 p.val.2).integrable (by norm_num))
          ((hc.2.1 q.val.1 q.val.2).integrable (by norm_num)),
          (circleAverage_isGaussianProcess P X Xc hX hc).2,
          (circleAverage_isGaussianProcess P X Xc hX hc).2, sub_self]
      have hv : variance U P ≤ C * dist p q := by
        have hrs : |p.val.2 - q.val.2| ≤ 1 := abs_le.mpr ⟨by linarith [p.property.1, q.property.2], by linarith [p.property.2, q.property.1]⟩
        have hrel : |Real.exp (-p.val.2) - Real.exp (-q.val.2)| / Real.exp (-q.val.2) ≤ 2 * |p.val.2 - q.val.2| := by
          have h := Real.abs_exp_sub_one_le (x := q.val.2 - p.val.2) (by simpa only [abs_sub_comm] using hrs)
          rw [show Real.exp (q.val.2 - p.val.2) - 1 = (Real.exp (-p.val.2) - Real.exp (-q.val.2)) / Real.exp (-q.val.2) by
            rw [sub_div, div_self (Real.exp_ne_zero _), ← Real.exp_sub, show -p.val.2 - -q.val.2 = q.val.2 - p.val.2 by ring],
            abs_div, abs_of_pos (Real.exp_pos _)] at h
          simpa only [abs_sub_comm] using h
        have hcen : ‖p.val.1 - q.val.1‖ / Real.exp (-q.val.2) ≤ Real.exp (S + 1) * ‖p.val.1 - q.val.1‖ := by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr q.property.2) (norm_nonneg _)
        have hsum : ‖p.val.1 - q.val.1‖ + |p.val.2 - q.val.2| ≤ 2 * dist p q := by
          change _ ≤ 2 * max (dist p.val.1 q.val.1) (dist p.val.2 q.val.2)
          rw [dist_eq_norm, Real.dist_eq]
          linarith [le_max_left ‖p.val.1 - q.val.1‖ |p.val.2 - q.val.2|, le_max_right ‖p.val.1 - q.val.1‖ |p.val.2 - q.val.2|]
        have hbase := circleAverage_increment_variance_le P X Xc hX hc p.val.1 q.val.1 p.val.2 q.val.2
        rw [show 2 * (‖p.val.1 - q.val.1‖ + |Real.exp (-p.val.2) - Real.exp (-q.val.2)|) / Real.exp (-q.val.2) =
          2 * (‖p.val.1 - q.val.1‖ / Real.exp (-q.val.2)) + 2 * (|Real.exp (-p.val.2) - Real.exp (-q.val.2)| / Real.exp (-q.val.2)) by ring] at hbase
        dsimp [C]; nlinarith [norm_nonneg (p.val.1 - q.val.1), abs_nonneg (p.val.2 - q.val.2), Real.exp_pos (S + 1)]
      have hmom : (∫ ω, |U ω| ^ 8 ∂P) ≤ (C ^ 4 * A) * dist p q ^ 4 :=
        (hasGaussianLaw_integral_abs_pow_le U hG hmean 4 hv).trans_eq (by ring)
      have hi : Integrable (fun ω => |U ω| ^ 8) P := by
        simpa only [Real.norm_eq_abs] using (hG.memLp (p := (8 : ℝ≥0∞)) (by norm_num)).integrable_norm_pow'
      rw [show (∫⁻ ω, edist (Xc ω p.val.1 p.val.2) (Xc ω q.val.1 q.val.2) ^ (8 : ℝ) ∂P) = ENNReal.ofReal (∫ ω, |U ω| ^ 8 ∂P) from by
        rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => pow_nonneg (abs_nonneg _) 8)]
        exact lintegral_congr fun ω => by
          rw [edist_dist, Real.dist_eq]; simpa only [ENNReal.rpow_ofNat, U] using (ENNReal.ofReal_pow (abs_nonneg (U ω)) 8).symm]
      have hb := ENNReal.ofReal_le_ofReal hmom
      have hM : (M : ℝ) = C ^ 4 * A := rfl
      rw [← hM, ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_pow dist_nonneg 4, ENNReal.ofReal_coe_nnreal] at hb
      simpa only [edist_dist, ENNReal.rpow_ofNat] using hb
    have hK : IsKolmogorovProcess (fun t : WithLp 2 (ℂ × ℝ) => fun ω => Xc ω (clamp t).val.1 (clamp t).val.2) P 8 4 M :=
      ⟨fun s t => hKstrip.measurablePair (clamp s) (clamp t), fun s t =>
        (hKstrip.kolmogorovCondition (clamp s) (clamp t)).trans
          (mul_le_mul le_rfl (ENNReal.rpow_le_rpow (by simpa using hlip s t) hKstrip.q_pos.le) zero_le zero_le),
        hKstrip.p_pos, hKstrip.q_pos⟩
    have hcover := isCoverWithBoundedCoveringNumber_balls (WithLp 2 (ℂ × ℝ))
    rw [show Module.finrank ℝ (WithLp 2 (ℂ × ℝ)) = 3 by rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℝ)).finrank_eq, Module.finrank_prod]; norm_num] at hcover
    obtain ⟨Y, hYmeas, hYeq, hYholder⟩ := exists_modification_holder' hcover
      hK.IsAEKolmogorovProcess (fun _ => by finiteness) (by norm_num) (by norm_num)
    exact ⟨fun p => Y (WithLp.toLp 2 p), fun _ => hYmeas _,
      fun ω => ((continuous_iff_continuousAt (f := fun t => Y t ω)).mpr fun p => by
        obtain ⟨U, hU, hh⟩ := hYholder ω p; obtain ⟨C', hC'⟩ := hh (1 / 16) (by norm_num) (by norm_num)
        exact (hC'.continuousOn (by norm_num)).continuousAt hU).comp (WithLp.prod_continuous_toLp 2 ℂ ℝ),
      fun p => hYeq (WithLp.toLp 2 p)⟩
  choose Z hZmeas hZcont hZeq using fun k : ℤ => hlocal ((k : ℝ) / 2 - 1 / 4)
  let strip : ℤ → Set (ℂ × ℝ) := fun k => {p | (k : ℝ) / 2 - 1 / 4 < p.2 ∧ p.2 < (k : ℝ) / 2 + 3 / 4}
  obtain ⟨Y, _, hYcont, hYeq, hYjoint⟩ := exists_continuous_modification_of_open_cover P
    (fun p ω => Xc ω p.1 p.2) strip
    (fun _ => (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
    (fun p => ⟨⌊2 * p.2⌋, by
      have h1 := Int.floor_le (2 * p.2); have h2 := Int.lt_floor_add_one (2 * p.2)
      dsimp [strip]; constructor <;> linarith⟩)
    Z hZmeas hZcont fun k p hp => by
      simpa only [min_eq_left (by dsimp [strip] at hp; linarith [hp.2] : p.2 ≤ ((k : ℝ) / 2 - 1 / 4) + 1),
        max_eq_right hp.1.le] using hZeq k p
  exact ⟨fun ω x r => Y (x, r) ω,
    isCircleAverage_of_ae_eq P X Xc (fun ω x r => Y (x, r) ω) hc
      (fun _ => hYjoint.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      (fun x r => hYeq (x, r)),
    hYjoint, ae_of_all P hYcont, fun x r => hYeq (x, r)⟩

end DOZZ.Proofs
