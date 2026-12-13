module

public import RequestProject.ReconBasic
public import RequestProject.ArcLength

/-!
# The Cauchy–Pompeiu formula for Lipschitz functions
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Real

noncomputable section

namespace PolyaNeumann

/-- **Cauchy–Pompeiu formula.** For a Lipschitz compactly supported `F`,
`∫_ℂ ∂̄F(z)/(z - w) dz = -π F(w)`. -/
theorem integral_dbar_div_sub {F : ℂ → ℂ} {K : NNReal} (hF : LipschitzWith K F)
    (hFc : HasCompactSupport F) (w : ℂ) : ∫ z, dbar F z / (z - w) = -(π * F w) := by
  -- Translate to `w = 0`
  set G : ℂ → ℂ := fun z => F (z + w)
  have hGl : LipschitzWith K G := LipschitzWith.of_dist_le_mul fun z z' => by simpa [G, dist_add_right] using hF.dist_le_mul (z + w) (z' + w)
  have hGc : HasCompactSupport G := hFc.comp_homeomorph (Homeomorph.addRight w)
  rw [← integral_add_right_eq_self (fun z => dbar F z / (z - w)) w]
  simp only [add_sub_cancel_right, show ∀ z, dbar F (z + w) = dbar G z from fun z => by simp only [dbar, G, fderiv_comp_add_right]]
  rw [show F w = G 0 by simp [G]]
  -- Polar coordinates around 0
  obtain ⟨R₀, hR₀⟩ := hGc.isCompact.isBounded.subset_ball (0 : ℂ)
  set R := max R₀ 1; have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsupp {z : ℂ} (hz : R ≤ ‖z‖) : z ∉ tsupport G := fun hzs => by
    have := hR₀ hzs; rw [mem_ball, dist_zero_right] at this; linarith [le_max_left R₀ 1]
  have hcm : Continuous fun p : ℝ × ℝ => circleMap 0 p.1 p.2 := by
    simp only [circleMap, zero_add]; fun_prop
  have hpcs (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp1 (L : ℂ →L[ℝ] ℂ) (t : ℝ) : L (Complex.exp (t * Complex.I)) = Real.cos t * L 1 + Real.sin t * L Complex.I := by
    rw [show Complex.exp (t * Complex.I) = (Real.cos t) • (1 : ℂ) + (Real.sin t) • Complex.I by
      rw [Complex.exp_mul_I, Complex.real_smul, Complex.real_smul, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_one],
      map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hexpI (L : ℂ →L[ℝ] ℂ) (t : ℝ) : L (Complex.I * Complex.exp (t * Complex.I)) = -(Real.sin t) * L 1 + Real.cos t * L Complex.I := by
    rw [show Complex.I * Complex.exp (t * Complex.I) = (-Real.sin t) • (1 : ℂ) + (Real.cos t) • Complex.I by
      rw [Complex.exp_mul_I, Complex.real_smul, Complex.real_smul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring_nf; rw [Complex.I_sq]; ring,
      map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
  set A : ℝ × ℝ → ℂ := fun p => fderiv ℝ G (circleMap 0 p.1 p.2) (Complex.exp (p.2 * Complex.I))
  set B : ℝ × ℝ → ℂ := fun p => fderiv ℝ G (circleMap 0 p.1 p.2) (Complex.I * Complex.exp (p.2 * Complex.I))
  have hD1 : Measurable fun p : ℝ × ℝ => fderiv ℝ G (circleMap 0 p.1 p.2) 1 := (measurable_fderiv_apply_const ℝ G 1).comp hcm.measurable
  have hDI : Measurable fun p : ℝ × ℝ => fderiv ℝ G (circleMap 0 p.1 p.2) Complex.I := (measurable_fderiv_apply_const ℝ G Complex.I).comp hcm.measurable
  have hAm : Measurable A := by
    rw [show A = fun p => (Real.cos p.2 : ℂ) * fderiv ℝ G (circleMap 0 p.1 p.2) 1 + (Real.sin p.2 : ℂ) * fderiv ℝ G (circleMap 0 p.1 p.2) Complex.I from funext fun _ => hexp1 _ _]
    exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).measurable.mul hD1).add
      ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).measurable.mul hDI)
  have hBm : Measurable B := by
    rw [show B = fun p => -(Real.sin p.2 : ℂ) * fderiv ℝ G (circleMap 0 p.1 p.2) 1 + (Real.cos p.2 : ℂ) * fderiv ℝ G (circleMap 0 p.1 p.2) Complex.I from funext fun _ => hexpI _ _]
    exact ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).measurable.neg.mul hD1).add
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).measurable.mul hDI)
  set Q : Set (ℝ × ℝ) := Ioc 0 R ×ˢ Ioo (-π) π
  have hQt : Q ⊆ polarCoord.target := by rw [polarCoord_target]; exact prod_mono Ioc_subset_Ioi_self subset_rfl
  have hQfin : volume Q < ⊤ := by rw [show Q = Ioc 0 R ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioo_lt_top
  have hAi : IntegrableOn A Q := Measure.integrableOn_of_bounded hQfin.ne hAm.aestronglyMeasurable (Eventually.of_forall fun p =>
    (ContinuousLinearMap.le_opNorm _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, mul_one]; exact norm_fderiv_le_of_lipschitz ℝ hGl))
  have hBi : IntegrableOn B Q := Measure.integrableOn_of_bounded hQfin.ne hBm.aestronglyMeasurable (Eventually.of_forall fun p =>
    (ContinuousLinearMap.le_opNorm _ _).trans (by rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]; exact norm_fderiv_le_of_lipschitz ℝ hGl))
  rw [← Complex.integral_comp_polarCoord_symm]
  have hpt : ∀ p ∈ polarCoord.target, p.1 • (dbar G (Complex.polarCoord.symm p) / Complex.polarCoord.symm p) = (A p + Complex.I * B p) / 2 := fun p hp => by
    rw [polarCoord_target] at hp
    have hr : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.1.ne'
    have key : (A p + Complex.I * B p) / 2 = Complex.exp (-(p.2 * Complex.I)) * dbar G (circleMap 0 p.1 p.2) := by
      dsimp only [A, B, dbar]; rw [hexp1, hexpI,
        show Complex.exp (-(p.2 * Complex.I)) = Real.cos p.2 - Real.sin p.2 * Complex.I by
          rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring]
      ring_nf; rw [Complex.I_sq]; ring
    rw [key, hpcs, circleMap, zero_add, Complex.real_smul]
    have he : Complex.exp (p.2 * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hee : Complex.exp (-(p.2 * Complex.I)) * Complex.exp (p.2 * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
    field_simp; linear_combination (-(dbar G ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)))) * hee
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpt,
    setIntegral_eq_of_subset_of_forall_diff_eq_zero polarCoord.open_target.measurableSet hQt fun p ⟨hpt, hpQ⟩ => by
      rw [polarCoord_target] at hpt
      have hpR : R < p.1 := by by_contra hle; exact hpQ ⟨⟨hpt.1, not_lt.mp hle⟩, hpt.2⟩
      have h0 : fderiv ℝ G (circleMap 0 p.1 p.2) = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) (hsupp (by simp [abs_of_nonneg hpt.1.le, hpR.le]))
      simp [A, B, h0],
    integral_div, integral_add hAi (hBi.const_mul _), integral_const_mul]
  -- A.e. differentiability in polar coordinates via Fubini
  have hae : ∀ᵐ p ∂((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioo (-π) π))), DifferentiableAt ℝ G (circleMap 0 p.1 p.2) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine ae_restrict_of_ae_restrict_of_subset hQt ?_
    set S : Set ℂ := {z | ¬DifferentiableAt ℝ G z}
    have hSm : MeasurableSet S := (measurableSet_of_differentiableAt ℝ G).compl
    have hl := Complex.lintegral_comp_polarCoord_symm (S.indicator (1 : ℂ → ENNReal))
    rw [lintegral_indicator_one hSm, ae_iff.mp (hGl.ae_differentiableAt (μ := volume))] at hl
    rw [lintegral_eq_zero_iff' (f := fun p : ℝ × ℝ => ENNReal.ofReal p.1 • S.indicator (1 : ℂ → ENNReal) (Complex.polarCoord.symm p))
      (((ENNReal.measurable_ofReal.comp measurable_fst).smul ((measurable_one.indicator hSm).comp measurable_complexPolarCoord_symm)).aemeasurable)] at hl
    filter_upwards [hl, ae_restrict_mem polarCoord.open_target.measurableSet] with p hp hpt
    have hr : 0 < p.1 := (polarCoord_target ▸ hpt).1
    simp only [Pi.zero_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero, not_le.mpr hr, false_or, indicator_apply_eq_zero, Pi.one_apply, one_ne_zero, imp_false, S, hpcs] at hp
    simpa using hp
  have hae1 := Measure.ae_ae_of_ae_prod hae
  have hae2 := (Measure.ae_ae_comm (show MeasurableSet {p : ℝ × ℝ | DifferentiableAt ℝ G (circleMap 0 p.1 p.2)} from (measurableSet_of_differentiableAt ℝ G).preimage hcm.measurable)).mp hae1
  have hvolQ : volume.restrict Q = (volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioo (-π) π)) := by rw [show Q = Ioc 0 R ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod, Measure.prod_restrict]
  have hrad : ∀ᵐ t ∂(volume.restrict (Ioo (-π) π)), ∫ r in Ioc 0 R, A (r, t) = -G 0 := by
    filter_upwards [hae2] with t ht
    have hglip : LipschitzWith (K * 1) (fun r => G (circleMap 0 r t)) := hGl.comp (LipschitzWith.of_dist_le_mul (K := 1) fun r r' => by
      rw [dist_eq_norm, circleMap, circleMap, zero_add, zero_add, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.dist_eq]; simp)
    rw [← intervalIntegral.integral_of_le hR0.le, intervalIntegral.integral_congr_ae (g := deriv fun r => G (circleMap 0 r t)) (by
      rw [uIoc_of_le hR0.le]; filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp ht] with r hr hrI
      have h1 : HasDerivAt (fun r : ℝ => circleMap 0 r t) (Complex.exp (t * Complex.I)) r := by
        simp only [circleMap, zero_add]; simpa using (hasDerivAt_id r).ofReal_comp.mul_const (Complex.exp (t * Complex.I))
      exact ((hr hrI).hasFDerivAt.comp_hasDerivAt r h1).deriv.symm),
      integral_deriv_of_lipschitz hglip]
    simp only [circleMap_zero_radius, Function.const_apply]
    rw [image_eq_zero_of_notMem_tsupport (hsupp (by simp [abs_of_nonneg hR0.le]))]; ring
  have hang : ∀ᵐ r ∂(volume.restrict (Ioc 0 R)), ∫ t in Ioo (-π) π, B (r, t) = 0 := by
    filter_upwards [hae1, ae_restrict_mem measurableSet_Ioc] with r hr hrI
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrI.1.ne'
    have hpi : -π ≤ π := by linarith [Real.pi_pos]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi, intervalIntegral.integral_congr_ae (g := fun t => (r : ℂ)⁻¹ * deriv (fun t => G (circleMap 0 r t)) t) (by
      rw [uIoc_of_le hpi]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hr, (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ π)] with t ht htπ htI
      have hd : deriv (fun t => G (circleMap 0 r t)) t = r * B (r, t) := by
        change deriv (G ∘ circleMap 0 r) t = _
        rw [((ht ⟨htI.1, lt_of_le_of_ne htI.2 htπ⟩).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap 0 r t)).deriv]
        dsimp only [B]; rw [circleMap, zero_add, show (r : ℂ) * Complex.exp (t * Complex.I) * Complex.I = (r : ℝ) • (Complex.I * Complex.exp (t * Complex.I)) by rw [Complex.real_smul]; ring, map_smul, Complex.real_smul]
      rw [hd]; field_simp),
      intervalIntegral.integral_const_mul, integral_deriv_of_lipschitz (γ := fun t => G (circleMap 0 r t)) (hGl.comp (lipschitzWith_circleMap 0 r))]
    rw [show circleMap 0 r π = circleMap 0 r (-π) by rw [show π = -π + 2 * π by ring, periodic_circleMap]; ring_nf, sub_self, mul_zero]
  rw [show ∫ p in Q, A p = ∫ t in Ioo (-π) π, ∫ r in Ioc 0 R, A (r, t) by rw [hvolQ, integral_prod_symm A (by rw [← hvolQ]; exact hAi)],
    show ∫ p in Q, B p = ∫ r in Ioc 0 R, ∫ t in Ioo (-π) π, B (r, t) by rw [hvolQ, integral_prod B (by rw [← hvolQ]; exact hBi)],
    integral_congr_ae hrad, integral_congr_ae hang]
  simp only [integral_const, smul_zero, mul_zero, add_zero]
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), Complex.real_smul]; push_cast; ring

end PolyaNeumann
