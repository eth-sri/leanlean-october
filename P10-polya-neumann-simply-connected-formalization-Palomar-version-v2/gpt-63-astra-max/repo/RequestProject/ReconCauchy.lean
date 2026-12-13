module

public import RequestProject.ReconBasic

/-! # The Cauchy–Pompeiu formula for smooth tests

In polar coordinates about `w` the factor `r` cancels the pole. The radial
derivative integrates to `-F w` and the angular derivative to zero.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open Set MeasureTheory Metric Complex
open scoped ComplexConjugate Real

lemma clm_apply_coords (D : ℂ →L[ℝ] ℂ) (z : ℂ) : D z = z.re * D 1 + z.im * D I := by
  rw [← real_smul,← real_smul,← map_smul,← map_smul,← map_add,real_smul,real_smul,mul_one,re_add_im]

lemma rotate_dbar (F : ℂ → ℂ) (w z : ℂ) :
    conj z * dbar F w = (fderiv ℝ F w z + I * fderiv ℝ F w (z * I)) / 2 := by
  rw [dbar,clm_apply_coords _ z,clm_apply_coords _ (z*I),Complex.mul_I_re,Complex.mul_I_im,
    show conj z = z.re - z.im * I by apply Complex.ext <;> simp]
  push_cast; ring_nf; simp [I_sq]; ring

theorem cauchy {F : ℂ → ℂ} (hf : TestFunction univ F) (w : ℂ) :
    (∫ z, dbar F z * (w-z)⁻¹) = π * F w := by
  obtain ⟨R,hR,hsub⟩ := hf.2.1.isCompact.isBounded.subset_ball_lt 0 w
  let e (t : ℝ) := exp (t*I)
  let A (p : ℝ × ℝ) := fderiv ℝ F (circleMap w p.1 p.2) (e p.2)
  let B (p : ℝ × ℝ) := fderiv ℝ F (circleMap w p.1 p.2) (e p.2 * I)
  have hc := hf.1.continuous_fderiv (by simp)
  have ha : Continuous A := by unfold A e circleMap; fun_prop
  have hb : Continuous B := by unfold B e circleMap; fun_prop
  have hd z := ((hf.1.differentiable (by simp)) z).hasFDerivAt
  have hrad t : ∫ r in Ioc 0 R, A (r,t) = -F w := by
    have hh r : HasDerivAt (fun s => circleMap w s t) (e t) r := by
      simpa [circleMap,e] using ((hasDerivAt_id r).ofReal_comp.mul_const (e t)).const_add w
    have h : circleMap w R t ∉ tsupport F := fun h => by
      have := hsub h
      simp [mem_ball,circleMap,dist_eq_norm,abs_of_pos hR] at this
    rw [← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => F (circleMap w r t))
        (fun r _ => (hd _).comp_hasDerivAt r (hh r))
        ((ha.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _),
      image_eq_zero_of_notMem_tsupport h,circleMap_zero_radius]; simp
  have hang r (hr : r ∈ Ioc 0 R) : ∫ t in Ioo (-π) π, B (r,t) = 0 := by
    have hh t : HasDerivAt (F ∘ circleMap w r) (r • B (r,t)) t := by
      convert (hd _).comp_hasDerivAt t (hasDerivAt_circleMap w r t) using 1
      unfold B e; simp only [circleMap,zero_add,← map_smul,Complex.real_smul,mul_assoc]
    apply smul_right_injective ℂ hr.1.ne'
    dsimp only
    rw [smul_zero,← integral_smul,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
        (by exact ((continuous_const (y := r)).smul (hb.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)]
    simp [circleMap,Complex.exp_neg]
  have hi : ∀ f : ℝ × ℝ → ℂ, Continuous f → Integrable f
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioo (-π) π))) := by
    intro f h
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  rw [← integral_add_left_eq_self _ w,← Complex.integral_comp_polarCoord_symm,_root_.polarCoord_target]
  have hp (p : ℝ × ℝ) : Complex.polarCoord.symm p = (p.1 : ℂ) * e p.2 := by
    rw [Complex.polarCoord_symm_apply]; simp [e,exp_mul_I]
  have hφ (p : ℝ × ℝ) (h : p ∈ Ioi 0 ×ˢ Ioo (-π) π) :
      p.1 • (dbar F (w + Complex.polarCoord.symm p) * (w - (w + Complex.polarCoord.symm p))⁻¹) =
        -((A p + I * B p) / 2) := by
    have hr : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr h.1.ne'
    rw [hp,show (A p + I * B p)/2 = _ from (rotate_dbar F (circleMap w p.1 p.2) (e p.2)).symm,
      sub_add_cancel_left,real_smul,inv_neg]
    have he : conj (e p.2) = (e p.2)⁻¹ := by simp [e,← exp_neg,← exp_conj]
    rw [he]; unfold circleMap e; field_simp
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hφ,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo)
      (prod_mono (Ioc_subset_Ioi_self : Ioc 0 R ⊆ Ioi 0) subset_rfl) ?_]
  · rw [Measure.volume_eq_prod,← Measure.prod_restrict, integral_neg,integral_div,
      integral_add (hi A ha) ((hi B hb).const_mul _),integral_const_mul,
      integral_prod_symm A (hi A ha),integral_prod B (hi B hb),
      setIntegral_congr_fun measurableSet_Ioc hang]
    simp_rw [hrad]
    rw [integral_zero,mul_zero,add_zero,setIntegral_const,Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),real_smul]
    push_cast; ring
  · intro p hp
    have h : R ≤ p.1 := le_of_not_ge fun h => hp.2 ⟨⟨hp.1.1,h⟩,hp.1.2⟩
    have hn : circleMap w p.1 p.2 ∉ tsupport F := fun hs => by
      have hh := hsub hs
      simp [mem_ball,circleMap,dist_eq_norm,abs_of_pos (hR.trans_le h)] at hh
      exact h.not_gt hh
    simp [A,B,fderiv_of_notMem_tsupport (𝕜 := ℝ) hn]

end PolyaNeumann
