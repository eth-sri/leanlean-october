/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Cylindrical integration for three-dimensional radial tests -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Topology Classical

namespace DOZZ.Proofs

/-- Radius after fixing the longitudinal coordinate and the transverse radius. -/
noncomputable def cylindricalRadius (x ρ : ℝ) : ℝ := Real.sqrt (x ^ 2 + ρ ^ 2)

/-- Ordinary complex-plane polar integration contributes the transverse angular factor `2π`. -/
theorem lintegral_complex_cylindricalRadius (x : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w : ℂ, F (cylindricalRadius x ‖w‖)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * F (cylindricalRadius x ρ) := by
  have hc : Continuous (cylindricalRadius x) := by unfold cylindricalRadius; fun_prop
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F (cylindricalRadius x p.1)) :=
    measurable_fst.ennreal_ofReal.mul (hF.comp (hc.measurable.comp measurable_fst))
  calc _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * F (cylindricalRadius x ‖Complex.polarCoord.symm p‖) :=
        (Complex.lintegral_comp_polarCoord_symm (fun w => F (cylindricalRadius x ‖w‖))).symm
    _ = ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 * F (cylindricalRadius x p.1) :=
        setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    _ = ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ _ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ρ * F (cylindricalRadius x ρ) :=
        setLIntegral_prod _ hm.aemeasurable
    _ = (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * F (cylindricalRadius x ρ)) * ENNReal.ofReal (2 * Real.pi) := by
        simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
          show Real.pi - -Real.pi = 2 * Real.pi by ring]
        exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = _ := mul_comm _ _

private lemma lintegral_radial_longitudinal (F H : ℝ → ℝ≥0∞) (hF : Measurable F) (hH : Measurable H) :
    (∫⁻ z : Fin 3 → ℝ, F ‖WithLp.toLp 2 z‖ * H (z 0)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ y in Ioi (0 : ℝ), (ENNReal.ofReal y * F y) * ∫⁻ x in Ioo (-y) y, H x := by
  let e : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℂ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) Complex.measurableEquivPi.symm)
  have he : MeasurePreserving e :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod Complex.volume_preserving_equiv_pi.symm).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have hrad (z : Fin 3 → ℝ) : cylindricalRadius (e z).1 ‖(e z).2‖ = ‖WithLp.toLp 2 z‖ := by
    have hsq := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 z)
    have hc : ‖(e z).2‖ ^ 2 = (z 1) ^ 2 + (z 2) ^ 2 := by
      change ‖Complex.measurableEquivPi.symm (Fin.tail z)‖ ^ 2 = (z 1) ^ 2 + (z 2) ^ 2
      rw [Complex.sq_norm]; simp [Complex.normSq_apply, Fin.tail, pow_two]
    have hsum : (z 0) ^ 2 + ‖(e z).2‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 := by
      rw [hc]; simpa [Fin.sum_univ_succ, add_assoc] using hsq.symm
    rw [cylindricalRadius, show (e z).1 = z 0 from rfl, hsum, Real.sqrt_sq (norm_nonneg _)]
  have h0 : (∫⁻ z : Fin 3 → ℝ, F ‖WithLp.toLp 2 z‖ * H (z 0)) =
      ∫⁻ p : ℝ × ℂ, F (cylindricalRadius p.1 ‖p.2‖) * H p.1 := by
    rw [← he.lintegral_comp_emb e.measurableEmbedding (fun p => F (cylindricalRadius p.1 ‖p.2‖) * H p.1)]
    exact lintegral_congr fun z => by rw [hrad z]; rfl
  have hsub (x : ℝ) : (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * F (cylindricalRadius x ρ)) =
      ∫⁻ y in Ioi |x|, ENNReal.ofReal y * F y := by
    have hpos {ρ : ℝ} (hρ : 0 < ρ) : 0 < cylindricalRadius x ρ := Real.sqrt_pos.2 (by nlinarith [sq_nonneg x, sq_pos_of_pos hρ])
    have hsq (ρ : ℝ) : (cylindricalRadius x ρ) ^ 2 = x ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)
    have hmono : StrictMonoOn (cylindricalRadius x) (Ioi 0) := fun a ha b hb hab => by
      have ha' : 0 < a := ha; have hb' : 0 < b := hb
      nlinarith [hsq a, hsq b, hpos ha', hpos hb']
    have himg : cylindricalRadius x '' Ioi 0 = Ioi |x| := by
      ext y; constructor
      · rintro ⟨ρ, hρ, rfl⟩
        have hρ' : 0 < ρ := hρ; change |x| < cylindricalRadius x ρ
        nlinarith [sq_abs x, sq_pos_of_pos hρ', abs_nonneg x, hpos hρ', hsq ρ]
      · intro hy
        change |x| < y at hy
        have hypos : 0 < y := (abs_nonneg x).trans_lt hy
        have hys : 0 < y ^ 2 - x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
        refine ⟨Real.sqrt (y ^ 2 - x ^ 2), Real.sqrt_pos.2 hys, ?_⟩
        rw [cylindricalRadius, Real.sq_sqrt hys.le, show x ^ 2 + (y ^ 2 - x ^ 2) = y ^ 2 by ring, Real.sqrt_sq hypos.le]
    have hder {ρ : ℝ} (hρ : 0 < ρ) : HasDerivAt (cylindricalRadius x) (ρ / cylindricalRadius x ρ) ρ := by
      have hnz : x ^ 2 + ρ ^ 2 ≠ 0 := by positivity
      have h1 := (((hasDerivAt_id ρ).pow 2).const_add (x ^ 2)).sqrt hnz
      simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h1
      change HasDerivAt (cylindricalRadius x) (2 * ρ / (2 * cylindricalRadius x ρ)) ρ at h1
      convert h1 using 1; ring
    have hch := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun ρ hρ => (hder hρ).hasDerivWithinAt) hmono.injOn (fun y => ENNReal.ofReal y * F y)
    rw [himg] at hch; rw [hch]
    exact setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => by
      rw [abs_of_pos (div_pos hρ (hpos hρ)), ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hρ.le (hpos hρ).le),
        div_mul_cancel₀ _ (hpos hρ).ne']
  have hradc : Continuous (fun p : ℝ × ℂ => cylindricalRadius p.1 ‖p.2‖) := by unfold cylindricalRadius; fun_prop
  rw [h0, show (volume : Measure (ℝ × ℂ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℂ,
    lintegral_prod _ (show AEMeasurable (fun p : ℝ × ℂ => F (cylindricalRadius p.1 ‖p.2‖) * H p.1) _ from
      ((hF.comp hradc.measurable).mul (hH.comp measurable_fst)).aemeasurable)]
  have hsec (x : ℝ) : (∫⁻ w : ℂ, F (cylindricalRadius x ‖w‖) * H x) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ y in Ioi |x|, ENNReal.ofReal y * F y * H x := by
    rw [lintegral_mul_const _ (show Measurable (fun w : ℂ => F (cylindricalRadius x ‖w‖)) from
        hF.comp (by unfold cylindricalRadius; fun_prop : Continuous fun w : ℂ => cylindricalRadius x ‖w‖).measurable),
      lintegral_complex_cylindricalRadius x F hF, hsub x, mul_assoc,
      ← lintegral_mul_const _ (show Measurable (fun y : ℝ => ENNReal.ofReal y * F y) from
        measurable_id.ennreal_ofReal.mul hF)]
  simp_rw [hsec]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  let strip : ℝ × ℝ → ℝ≥0∞ := fun p => if |p.1| < p.2 then ENNReal.ofReal p.2 * F p.2 * H p.1 else 0
  have hsm : Measurable strip := ((measurable_snd.ennreal_ofReal.mul (hF.comp measurable_snd)).mul (hH.comp measurable_fst)).ite
    (measurableSet_lt continuous_fst.abs.measurable measurable_snd) measurable_const
  calc _ = ∫⁻ x, ∫⁻ y, strip (x, y) := lintegral_congr fun x => (lintegral_indicator measurableSet_Ioi _).symm
    _ = ∫⁻ y, ∫⁻ x, strip (x, y) := lintegral_lintegral_swap hsm.aemeasurable
    _ = ∫⁻ y, (ENNReal.ofReal y * F y) * ∫⁻ x in Ioo (-y) y, H x := lintegral_congr fun y => by
        rw [← lintegral_const_mul _ hH, ← lintegral_indicator measurableSet_Ioo]
        exact lintegral_congr fun x => by simp only [strip, indicator, mem_Ioo, abs_lt]
    _ = _ := (setLIntegral_eq_of_support_subset fun y hy => by
        by_contra hpos; apply hy
        simp [Ioo_eq_empty_of_le (by linarith [le_of_not_gt hpos] : y ≤ -y)]).symm

/-- The longitudinal tilt average is nonnegative for either sign of nonzero drift. -/
theorem sinh_div_nonneg_longitudinal (c y : ℝ) (hc : c ≠ 0) (hy : 0 ≤ y) :
    0 ≤ Real.sinh (c * y) / c := by
  have h : (∫ x in Ioo (-y) y, Real.exp (c * x)) = 2 * (Real.sinh (c * y) / c) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_mul_left Real.exp hc, integral_exp, Real.sinh_eq]
    simp only [smul_eq_mul, mul_neg]; ring
  linarith [integral_nonneg (μ := volume.restrict (Ioo (-y) y)) fun x => (Real.exp_pos (c * x)).le]

/-- Weighted radial identity on the exact Euclidean three-coordinate carrier. -/
theorem lintegral_three_radial_exp (F : ℝ → ℝ≥0∞) (hF : Measurable F) (c : ℝ) (hc : c ≠ 0) :
    (∫⁻ z : Fin 3 → ℝ, F ‖WithLp.toLp 2 z‖ * ENNReal.ofReal (Real.exp (c * z 0))) =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ y in Ioi (0 : ℝ), F y * ENNReal.ofReal (y * Real.sinh (c * y) / c) := by
  rw [lintegral_radial_longitudinal F (fun x => ENNReal.ofReal (Real.exp (c * x))) hF (by fun_prop)]
  have hsec : (∫⁻ y in Ioi (0 : ℝ), (ENNReal.ofReal y * F y) * ∫⁻ x in Ioo (-y) y, ENNReal.ofReal (Real.exp (c * x))) =
      ENNReal.ofReal 2 * ∫⁻ y in Ioi (0 : ℝ), F y * ENNReal.ofReal (y * Real.sinh (c * y) / c) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hint : (∫⁻ x in Ioo (-y) y, ENNReal.ofReal (Real.exp (c * x))) = ENNReal.ofReal (2 * (Real.sinh (c * y) / c)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
          (((by fun_prop : Continuous fun x : ℝ => Real.exp (c * x)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
          (Eventually.of_forall fun _ => (Real.exp_pos _).le),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [hy.le]),
        intervalIntegral.integral_comp_mul_left Real.exp hc, integral_exp, Real.sinh_eq]
      congr 1; simp only [smul_eq_mul, mul_neg]; ring
    rw [hint, show y * Real.sinh (c * y) / c = y * (Real.sinh (c * y) / c) by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul hy.le]; ring
  rw [hsec, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]; congr 2; ring

/-- The Maxwell radial integration formula on the same Cartesian carrier. -/
theorem lintegral_three_radial_zero (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : Fin 3 → ℝ, F ‖WithLp.toLp 2 z‖) =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ y in Ioi (0 : ℝ), F y * ENNReal.ofReal (y ^ 2) := by
  have h := lintegral_radial_longitudinal F (fun _ => 1) hF measurable_const
  simp only [mul_one, lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioo] at h
  rw [h, show (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal y * F y * ENNReal.ofReal (y - -y)) =
      ENNReal.ofReal 2 * ∫⁻ y in Ioi (0 : ℝ), F y * ENNReal.ofReal (y ^ 2) by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioi fun y hy => by
      rw [show y - -y = 2 * y by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        pow_two, ENNReal.ofReal_mul hy.le]; ring,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
  congr 2; ring

end DOZZ.Proofs
