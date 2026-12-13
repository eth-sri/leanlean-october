module

public import RequestProject.RiemannMappingCaratheodory
public import RequestProject.RiemannMappingEnergy
public import RequestProject.SmoothDomain
public import RequestProject.LocalConformalH1
public import RequestProject.DiskGeometry
public import RequestProject.SmoothCompactExtension
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set Metric Filter Complex MeasureTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

def riemannMappingClosedInverse (F : ℂ → ℂ) : ℂ → ℂ :=
  Function.invFunOn (riemannMappingClosedExtension F) (closedBall (0 : ℂ) 1)

def riemannMappingGreen (F : ℂ → ℂ) (w : ℂ) : ℝ :=
  -Real.log ‖riemannMappingClosedInverse F w‖

def riemannMappingGreenCorrection (F : ℂ → ℂ) (w : ℂ) : ℝ :=
  -Real.log ‖dslope (riemannMappingClosedInverse F) (F 0) w‖

private theorem fderiv_neg_log_norm_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (hne : f z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun w => -Real.log ‖f w‖) z v = -⟪f z, deriv f z * v⟫_ℝ / ‖f z‖ ^ 2 := by
  have ht := ((hf.restrictScalars ℝ).hasFDerivAt.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).const_mul (-(1 / 2 : ℝ))
  rw [show (fun w => -(1 / 2 : ℝ) * Real.log (‖f w‖ ^ 2)) = fun w => -Real.log ‖f w‖ from
    funext fun w => by rw [Real.log_pow]; ring] at ht
  have hh := congrArg (fun A : ℂ →L[ℝ] ℝ => A v) ht.fderiv
  have hfv : fderiv ℝ f z v = deriv f z * v := by rw [hf.fderiv_restrictScalars ℝ]; exact fderiv_eq_deriv_mul
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, hfv, two_smul] at hh
  rw [hh, div_eq_mul_inv]; ring

private theorem disk_mobius_sq_diff (a b : ℂ) :
    ‖1 - star a * b‖ ^ 2 - ‖b - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
    conj_re, conj_im, one_re, one_im, star_def]; ring

private theorem disk_mobius_ok {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    1 - star a * b ≠ 0 ∧ ‖(b - a) / (1 - star a * b)‖ < 1 := by
  have hsq : ‖b - a‖ ^ 2 < ‖1 - star a * b‖ ^ 2 := by
    linarith [disk_mobius_sq_diff a b, mul_pos (show 0 < 1 - ‖a‖ ^ 2 by nlinarith [norm_nonneg a]) (show 0 < 1 - ‖b‖ ^ 2 by nlinarith [norm_nonneg b])]
  have hn := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hd : 0 < ‖1 - star a * b‖ := (norm_nonneg _).trans_lt hn
  exact ⟨norm_ne_zero_iff.mp hd.ne', by rw [norm_div]; exact (div_lt_one hd).mpr hn⟩

section ActualMap

variable {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω)
    (hsc : SimplyConnectedSpace Ω) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hinj : InjOn F (ball (0 : ℂ) 1)) (himage : F '' ball (0 : ℂ) 1 = Ω)

include hb hS hsc hF hinj himage

local notation "G" => riemannMappingClosedExtension F
local notation "J" => riemannMappingClosedInverse F
local notation "Q" => dslope (riemannMappingClosedInverse F) (F 0)
local notation "Gc" => riemannMappingGreenCorrection F

omit hb hS hsc hF hinj in
theorem riemannMapping_pole_mem : F 0 ∈ Ω := himage ▸ mem_image_of_mem F (mem_ball_self zero_lt_one)

theorem riemannMappingClosedInverse_mem_right {w : ℂ} (hw : w ∈ closure Ω) :
    J w ∈ closedBall (0 : ℂ) 1 ∧ G (J w) = w :=
  Function.invFunOn_pos (by change w ∈ G '' closedBall (0 : ℂ) 1; rw [riemannMappingClosedExtension_closed_image hb hS.isLipschitzDomain hsc F hF hinj himage]; exact hw)

theorem riemannMappingClosedInverse_left {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : J (G z) = z :=
  have hx := Function.invFunOn_pos (⟨z, hz, rfl⟩ : G z ∈ G '' closedBall (0 : ℂ) 1)
  riemannMappingClosedExtension_injOn hb hS.isLipschitzDomain hsc F hF hinj himage hx.1 hz hx.2

private theorem inv_left_int {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : J (F z) = z := by
  rw [← riemannMappingClosedExtension_eqOn F hF hz]
  exact riemannMappingClosedInverse_left hb hS hsc F hF hinj himage (ball_subset_closedBall hz)

theorem riemannMappingClosedInverse_continuousOn : ContinuousOn J (closure Ω) := by
  obtain ⟨e, he⟩ := exists_riemannMapping_closedDisk_homeomorph hb hS.isLipschitzDomain hsc F hF hinj himage
  refine continuousOn_iff_continuous_domRestrict.mpr ((continuous_subtype_val.comp e.symm.continuous).congr fun w => ?_)
  have hG : G (e.symm w) = (w : ℂ) := by rw [← he (e.symm w), e.apply_symm_apply]
  exact (congrArg J hG.symm |>.trans (riemannMappingClosedInverse_left hb hS hsc F hF hinj himage (e.symm w).2)).symm

private theorem inv_mem_disk {w : ℂ} (hw : w ∈ Ω) : J w ∈ ball (0 : ℂ) 1 :=
  have hj := riemannMappingClosedInverse_mem_right hb hS hsc F hF hinj himage (subset_closure hw)
  (riemannMappingClosedExtension_mem_domain_iff hb hS.isLipschitzDomain hsc F hF hinj himage hj.1).mp (hj.2.symm ▸ hw)

theorem riemannMappingClosedInverse_differentiableOn : DifferentiableOn ℂ J Ω := by
  obtain ⟨K, hK, hKm, _, hFK⟩ := RiemannInterior.exists_holomorphic_inverse isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hF hinj
  rw [himage] at hK hKm hFK
  exact hK.congr fun w hw => (congrArg J (hFK w hw).symm).trans (inv_left_int hb hS hsc F hF hinj himage (hKm hw))

theorem riemannMappingClosedInverse_nonzero {w : ℂ} (hw : w ∈ closure Ω) (hne : w ≠ F 0) : J w ≠ 0 := fun hj0 => by
  have he := (riemannMappingClosedInverse_mem_right hb hS hsc F hF hinj himage hw).2
  rw [hj0, riemannMappingClosedExtension_eqOn F hF (mem_ball_self zero_lt_one)] at he; exact hne he.symm

theorem riemannMappingClosedInverse_norm_frontier {w : ℂ} (hw : w ∈ frontier Ω) : ‖J w‖ = 1 := by
  have hj := riemannMappingClosedInverse_mem_right hb hS hsc F hF hinj himage (frontier_subset_closure hw)
  refine le_antisymm (mem_closedBall_zero_iff.mp hj.1) (le_of_not_gt fun hn => (hS.1.1.frontier_eq ▸ hw).2 ?_)
  rw [← hj.2]
  exact (riemannMappingClosedExtension_mem_domain_iff hb hS.isLipschitzDomain hsc F hF hinj himage hj.1).mpr (mem_ball_zero_iff.mpr hn)

theorem riemannMappingGreen_frontier {w : ℂ} (hw : w ∈ frontier Ω) : riemannMappingGreen F w = 0 := by
  rw [riemannMappingGreen, riemannMappingClosedInverse_norm_frontier hb hS hsc F hF hinj himage hw, Real.log_one, neg_zero]

theorem riemannMappingGreen_continuousOn : ContinuousOn (riemannMappingGreen F) (closure Ω \ {F 0}) :=
  (((riemannMappingClosedInverse_continuousOn hb hS hsc F hF hinj himage).mono sdiff_subset).norm.log fun _ hw =>
    norm_ne_zero_iff.mpr (riemannMappingClosedInverse_nonzero hb hS hsc F hF hinj himage hw.1 hw.2)).neg

theorem riemannMappingGreen_harmonicOnNhd : HarmonicOnNhd (riemannMappingGreen F) (Ω \ {F 0}) := fun w hw => by
  have ha := ((riemannMappingClosedInverse_differentiableOn hb hS hsc F hF hinj himage).analyticOnNhd hS.1.1 w hw.1).harmonicAt_log_norm
    (riemannMappingClosedInverse_nonzero hb hS hsc F hF hinj himage (subset_closure hw.1) hw.2)
  convert ha.const_smul (c := (-1 : ℝ)) using 1; ext x; simp [riemannMappingGreen]

theorem riemannMappingGreen_fderiv {w : ℂ} (hw : w ∈ Ω) (hne : w ≠ F 0) (v : ℂ) :
    fderiv ℝ (riemannMappingGreen F) w v = -⟪J w, deriv J w * v⟫_ℝ / ‖J w‖ ^ 2 :=
  fderiv_neg_log_norm_hol ((riemannMappingClosedInverse_differentiableOn hb hS hsc F hF hinj himage).differentiableAt (hS.1.1.mem_nhds hw))
    (riemannMappingClosedInverse_nonzero hb hS hsc F hF hinj himage (subset_closure hw) hne) v

private theorem poleQ_diff : DifferentiableOn ℂ Q Ω :=
  (Complex.differentiableOn_dslope (hS.1.1.mem_nhds (riemannMapping_pole_mem F himage))).mpr
    (riemannMappingClosedInverse_differentiableOn hb hS hsc F hF hinj himage)

private theorem poleQ_cont : ContinuousOn Q (closure Ω) :=
  (continuousOn_dslope (mem_of_superset (hS.1.1.mem_nhds (riemannMapping_pole_mem F himage)) subset_closure)).mpr
    ⟨riemannMappingClosedInverse_continuousOn hb hS hsc F hF hinj himage,
      (riemannMappingClosedInverse_differentiableOn hb hS hsc F hF hinj himage).differentiableAt
        (hS.1.1.mem_nhds (riemannMapping_pole_mem F himage))⟩

private theorem inv_inj : InjOn J (closure Ω) := fun _ hw _ hv he =>
  (riemannMappingClosedInverse_mem_right hb hS hsc F hF hinj himage hw).2.symm.trans
    ((congrArg G he).trans (riemannMappingClosedInverse_mem_right hb hS hsc F hF hinj himage hv).2)

private theorem poleQ_ne {w : ℂ} (hw : w ∈ closure Ω) : Q w ≠ 0 := by
  by_cases he : w = F 0
  · subst w; rw [dslope_same]
    exact RiemannInterior.deriv_ne_zero_of_injOn hS.1.1 (riemannMappingClosedInverse_differentiableOn hb hS hsc F hF hinj himage)
      ((inv_inj hb hS hsc F hF hinj himage).mono subset_closure) (riemannMapping_pole_mem F himage)
  · rw [dslope_of_ne _ he, slope, inv_left_int hb hS hsc F hF hinj himage (mem_ball_self zero_lt_one), vsub_eq_sub, sub_zero, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr he)) (riemannMappingClosedInverse_nonzero hb hS hsc F hF hinj himage hw he)

theorem riemannMappingGreenCorrection_continuousOn : ContinuousOn Gc (closure Ω) :=
  ((poleQ_cont hb hS hsc F hF hinj himage).norm.log fun _ hw => norm_ne_zero_iff.mpr (poleQ_ne hb hS hsc F hF hinj himage hw)).neg

theorem riemannMappingGreenCorrection_harmonicOnNhd : HarmonicOnNhd Gc Ω := fun w hw => by
  have ha := ((poleQ_diff hb hS hsc F hF hinj himage).analyticOnNhd hS.1.1 w hw).harmonicAt_log_norm
    (poleQ_ne hb hS hsc F hF hinj himage (subset_closure hw))
  convert ha.const_smul (c := (-1 : ℝ)) using 1; ext x; simp [riemannMappingGreenCorrection]

theorem riemannMappingGreenCorrection_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) Gc Ω := fun w hw => by
  have hne := poleQ_ne hb hS hsc F hF hinj himage (subset_closure hw)
  exact (((((poleQ_diff hb hS hsc F hF hinj himage).analyticOnNhd hS.1.1 w hw).restrictScalars (𝕜 := ℝ)).contDiffAt.norm ℝ hne).log
    (norm_ne_zero_iff.mpr hne)).neg.contDiffWithinAt

theorem exists_riemannMappingGreenCorrectionH1 :
    ∃ u : NeumannH1 Ω,
      (h1Value Ω u : ℂ → ℂ) =ᵐ[volume.restrict Ω] (fun w => (Gc w : ℂ)) ∧
      ∀ i : Fin 2, (h1Gradient Ω i u : ℂ → ℂ) =ᵐ[volume.restrict Ω] (fun w => (fderiv ℝ Gc w (coordDir i) : ℂ)) := by
  have hJdiff := riemannMappingClosedInverse_differentiableOn hb hS hsc F hF hinj himage
  have hJinj := (inv_inj hb hS hsc F hF hinj himage).mono subset_closure
  have hQdiff := poleQ_diff hb hS hsc F hF hinj himage
  have hQc := (hQdiff.deriv hS.1.1).continuousOn
  have hGcc := riemannMappingGreenCorrection_continuousOn hb hS hsc F hF hinj himage
  have hGcs := riemannMappingGreenCorrection_contDiffOn hb hS hsc F hF hinj himage
  have hJim : J '' Ω = ball (0 : ℂ) 1 := Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact inv_mem_disk hb hS hsc F hF hinj himage hw)
    fun z hz => ⟨F z, himage ▸ mem_image_of_mem F hz, inv_left_int hb hS hsc F hF hinj himage hz⟩
  have hJsq : IntegrableOn (fun w => ‖deriv J w‖ ^ 2) Ω := by
    have hc : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (J '' Ω) := hJim.symm ▸ integrableOn_const unitDisk_bounded.measure_lt_top.ne
    simpa only [mul_one] using localConformal_integrable_weight hS.1.1 hJdiff hJinj hc
  have hJm : MemLp (deriv J) 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm ((hJdiff.deriv hS.1.1).continuousOn.aestronglyMeasurable hS.1.1.measurableSet)).mpr hJsq
  letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa only [Measure.restrict_apply_univ] using hb.measure_lt_top⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hS.1.1.mem_nhds (riemannMapping_pole_mem F himage))
  obtain ⟨B, _, hB⟩ := ((isCompact_closedBall (F 0) r).image_of_continuousOn (hQc.mono hball)).isBounded.subset_ball_lt 0 (0 : ℂ)
  have hQm : MemLp (deriv Q) 2 (volume.restrict Ω) := by
    refine ((hJm.norm.const_mul r⁻¹).add (memLp_const (B + r⁻¹ ^ 2))).mono' (hQc.aestronglyMeasurable hS.1.1.measurableSet) ?_
    filter_upwards [ae_restrict_mem hS.1.1.measurableSet] with w hw
    dsimp only [Pi.add_apply]
    by_cases hwb : w ∈ closedBall (F 0) r
    · have := hB (mem_image_of_mem (deriv Q) hwb); simp only [mem_ball, dist_zero_right] at this
      have : 0 ≤ r⁻¹ * ‖deriv J w‖ + r⁻¹ ^ 2 := by positivity
      linarith
    · rw [mem_closedBall, dist_eq_norm] at hwb
      have hdist : r ≤ ‖w - F 0‖ := (lt_of_not_ge hwb).le
      have hdpos : 0 < ‖w - F 0‖ := hr.trans_le hdist
      have hne : w ≠ F 0 := sub_ne_zero.mp (norm_ne_zero_iff.mp hdpos.ne')
      have hJn : ‖J w‖ ≤ 1 := mem_closedBall_zero_iff.mp (riemannMappingClosedInverse_mem_right hb hS hsc F hF hinj himage (subset_closure hw)).1
      have hQd : deriv Q w = (deriv J w * (w - F 0) - J w) / (w - F 0) ^ 2 := by
        have heq : Q =ᶠ[𝓝 w] fun z => J z / (z - F 0) := Filter.eventually_of_mem (eventually_ne_nhds hne) fun z hz => by
          rw [dslope_of_ne _ hz, slope, inv_left_int hb hS hsc F hF hinj himage (mem_ball_self zero_lt_one),
            vsub_eq_sub, sub_zero, smul_eq_mul]
          simp only [div_eq_mul_inv, mul_comm]
        rw [heq.deriv_eq]
        have hd := ((hJdiff.differentiableAt (hS.1.1.mem_nhds hw)).hasDerivAt.div ((hasDerivAt_id w).sub_const (F 0)) (sub_ne_zero.mpr hne)).deriv
        simp only [Pi.div_def, mul_one, id] at hd; exact hd
      rw [hQd, norm_div, norm_pow]
      have hstep : ‖deriv J w * (w - F 0) - J w‖ / ‖w - F 0‖ ^ 2 ≤ ‖deriv J w‖ / r + 1 / r ^ 2 := calc
        _ ≤ (‖deriv J w * (w - F 0)‖ + ‖J w‖) / ‖w - F 0‖ ^ 2 := div_le_div_of_nonneg_right (norm_sub_le _ _) (sq_nonneg _)
        _ = ‖deriv J w‖ / ‖w - F 0‖ + ‖J w‖ / ‖w - F 0‖ ^ 2 := by rw [norm_mul]; field_simp [hdpos.ne']
        _ ≤ ‖deriv J w‖ / r + 1 / r ^ 2 := add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) hr hdist)
          ((div_le_div_of_nonneg_right hJn (sq_nonneg _)).trans (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hr) ((sq_le_sq₀ hr.le hdpos.le).mpr hdist)))
      have heq : ‖deriv J w‖ / r + 1 / r ^ 2 = r⁻¹ * ‖deriv J w‖ + r⁻¹ ^ 2 := by rw [div_eq_mul_inv, one_div, inv_pow]; ring
      linarith [show 0 ≤ B by exact (norm_nonneg _).trans (show ‖deriv Q (F 0)‖ < B by simpa only [mem_ball, dist_zero_right] using hB (mem_image_of_mem (deriv Q) (mem_closedBall_self hr.le))).le]
  obtain ⟨c, hc, hcn⟩ := hb.isCompact_closure.exists_forall_le' (poleQ_cont hb hS hsc F hF hinj himage).norm
    fun _ hw => norm_pos_iff.mpr (poleQ_ne hb hS hsc F hF hinj himage hw)
  have hcfderiv {w : ℂ} (hw : w ∈ Ω) (v : ℂ) : fderiv ℝ (fun z => (Gc z : ℂ)) w v = (fderiv ℝ Gc w v : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ Gc) w v = _
    rw [fderiv_comp w Complex.ofRealCLM.differentiableAt ((hGcs.differentiableOn (by simp)).differentiableAt (hS.1.1.mem_nhds hw))]
    simp
  have hcs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (Gc z : ℂ)) Ω := Complex.ofRealCLM.contDiff.comp_contDiffOn hGcs
  obtain ⟨Bv, _, hBv⟩ := (hb.isCompact_closure.image_of_continuousOn hGcc).isBounded.subset_ball_lt 0 (0 : ℝ)
  have hu : MemLp (fun w => (Gc w : ℂ)) 2 (volume.restrict Ω) :=
    MemLp.of_bound ((Complex.ofRealCLM.continuous.comp_continuousOn (hGcc.mono subset_closure)).aestronglyMeasurable hS.1.1.measurableSet) Bv
      (Filter.eventually_of_mem (ae_restrict_mem hS.1.1.measurableSet) fun w hw => by
        have h := hBv (mem_image_of_mem Gc (subset_closure hw)); simp only [mem_ball, dist_zero_right] at h
        simpa only [Complex.norm_real] using h.le)
  have hg (i : Fin 2) : MemLp (fun w => fderiv ℝ (fun z => (Gc z : ℂ)) w (coordDir i)) 2 (volume.restrict Ω) := by
    refine (hQm.norm.const_mul c⁻¹).mono'
      (((hcs.continuousOn_fderiv_of_isOpen hS.1.1 (by simp)).clm_apply continuousOn_const).aestronglyMeasurable hS.1.1.measurableSet) ?_
    filter_upwards [ae_restrict_mem hS.1.1.measurableSet] with w hw
    rw [hcfderiv hw, Complex.norm_real]
    have hne := poleQ_ne hb hS hsc F hF hinj himage (subset_closure hw)
    change ‖fderiv ℝ (fun w => -Real.log ‖Q w‖) w (coordDir i)‖ ≤ _
    rw [fderiv_neg_log_norm_hol (hQdiff.differentiableAt (hS.1.1.mem_nhds hw)) hne, norm_div, norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
    calc _ ≤ (‖Q w‖ * ‖deriv Q w * coordDir i‖) / ‖Q w‖ ^ 2 := div_le_div_of_nonneg_right (norm_inner_le_norm _ _) (sq_nonneg _)
      _ = ‖deriv Q w‖ / ‖Q w‖ := by rw [norm_mul, norm_coordDir, mul_one]; field_simp [(norm_pos_iff.mpr hne).ne']
      _ ≤ ‖deriv Q w‖ / c := div_le_div_of_nonneg_left (norm_nonneg _) hc (hcn w (subset_closure hw))
      _ = c⁻¹ * ‖deriv Q w‖ := by rw [div_eq_mul_inv, mul_comm]
  refine ⟨h1Vector (isWeakGradient_of_contDiffOn hS.1.1 hcs hu hg), by rw [h1Value_h1Vector]; exact hu.coeFn_toLp, fun i => ?_⟩
  rw [h1Gradient_h1Vector]
  filter_upwards [(hg i).coeFn_toLp, ae_restrict_mem hS.1.1.measurableSet] with w hw hwΩ
  rw [hw, hcfderiv hwΩ]

theorem riemannMappingGreenCorrection_eq {w : ℂ} (hw : w ∈ closure Ω) (hne : w ≠ F 0) :
    Gc w = riemannMappingGreen F w + Real.log ‖w - F 0‖ := by
  have hnJ := norm_ne_zero_iff.mpr (riemannMappingClosedInverse_nonzero hb hS hsc F hF hinj himage hw hne)
  have hnd := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [riemannMappingGreenCorrection, dslope_of_ne _ hne, slope, inv_left_int hb hS hsc F hF hinj himage (mem_ball_self zero_lt_one),
    vsub_eq_sub, sub_zero, smul_eq_mul, norm_mul, norm_inv, Real.log_mul (inv_ne_zero hnd) hnJ, Real.log_inv, riemannMappingGreen]; ring

theorem exists_riemannMappingGreenCorrection_smooth_boundary_data :
    ∃ b : smoothTraceTests, ∀ w ∈ frontier Ω, Gc w = (b w).re := by
  have hku : frontier Ω ⊆ ({F 0} : Set ℂ)ᶜ := fun w hw he => (hS.1.1.frontier_eq ▸ (he : w = F 0) ▸ hw).2 (riemannMapping_pole_mem F himage)
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℂ => (Real.log ‖w - F 0‖ : ℂ)) {F 0}ᶜ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn fun w hw =>
      (((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hw)).log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw))).contDiffWithinAt
  obtain ⟨b, hbtest, hbe⟩ := exists_smooth_compact_extension (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    isOpen_compl_singleton hku hs
  refine ⟨⟨b, hbtest⟩, fun w hw => ?_⟩
  change Gc w = (b w).re
  rw [(hbe w hw).self_of_nhds, Complex.ofReal_re,
    riemannMappingGreenCorrection_eq hb hS hsc F hF hinj himage (frontier_subset_closure hw) (hku hw),
    riemannMappingGreen_frontier hb hS hsc F hF hinj himage hw, zero_add]

theorem exists_riemannMappingGreen_inward_ray_lower {p : ℂ} (hp : p ∈ frontier Ω) :
    ∃ b : ℂ, ∃ δ A : ℝ, ‖b‖ = 1 ∧ 0 < δ ∧ 0 < A ∧
      ∀ t : ℝ, 0 < t → t < δ → p + (t : ℂ) * b ∈ Ω ∧
        p + (t : ℂ) * b ≠ F 0 ∧ A * t ≤ riemannMappingGreen F (p + (t : ℂ) * b) := by
  -- 1. Interior tangent ball at `p` from the smooth graph chart
  obtain ⟨c, r, h, _, f, hc, hr, hh, hf, _, hf0, _, hgraph⟩ := hS.2 p hp
  have hf2 : ContDiff ℝ (1 + 1 : ℕ) f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨K, hK⟩ := hf2.deriv'.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (-1 : ℝ) 1) isCompact_Icc
  have hquad (x : ℝ) (hx : |x| ≤ 1) : |f x - f 0 - deriv f 0 * x| ≤ (K : ℝ) * x ^ 2 := by
    have hsub : uIcc (0 : ℝ) x ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc (by norm_num) (abs_le.mp hx)
    have hg (y : ℝ) : HasDerivAt (fun y => f y - f 0 - deriv f 0 * y) (deriv f y - deriv f 0) y := by
      have h := ((hf.differentiable (by simp) y).hasDerivAt.sub_const (f 0)).sub ((hasDerivAt_id y).const_mul (deriv f 0))
      simp only [mul_one] at h; exact h
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => (hg y).differentiableAt)
      (fun y hy => by
        rw [(hg y).deriv]
        have hh := hK.dist_le_mul y (hsub hy) 0 (by norm_num)
        simp only [dist_eq_norm, sub_zero, Real.norm_eq_abs] at hh
        have hsm : |y| ≤ |x| := abs_le.mpr (by rcases mem_uIcc.mp hy with hy | hy <;> constructor <;> linarith [neg_abs_le x, le_abs_self x, abs_nonneg x])
        exact hh.trans (mul_le_mul_of_nonneg_left hsm K.coe_nonneg))
      (convex_uIcc (0 : ℝ) x) left_mem_uIcc right_mem_uIcc
    simpa only [mul_zero, sub_self, sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] using hm
  let a := deriv f 0; let n : ℂ := -(a : ℂ) + Complex.I; let C := ‖n‖
  have hC : 0 < C := norm_pos_iff.mpr fun he => by have := congrArg Complex.im he; norm_num [n] at this
  have hCsq : C ^ 2 = a ^ 2 + 1 := by rw [← Complex.normSq_eq_norm_sq]; simp [n, Complex.normSq_apply]; ring
  obtain ⟨ρ, hρ, hρe⟩ := exists_between (show 0 < min (min (r / (2 * C)) (h / (2 * C))) (min (1 / (2 * C)) (1 / (2 * ((K : ℝ) + 1)))) by positivity)
  have hρr : 2 * ρ * C < r := by have := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp (hρe.trans_le ((min_le_left _ _).trans (min_le_left _ _))); nlinarith
  have hρh : 2 * ρ * C < h := by have := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp (hρe.trans_le ((min_le_left _ _).trans (min_le_right _ _))); nlinarith
  have hρ1 : 2 * ρ * C < 1 := by have := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp (hρe.trans_le ((min_le_right _ _).trans (min_le_left _ _))); nlinarith
  have hρM : 2 * ρ * (K : ℝ) ≤ 1 := by have := (lt_div_iff₀ (show 0 < 2 * ((K : ℝ) + 1) by positivity)).mp (hρe.trans_le ((min_le_right _ _).trans (min_le_right _ _))); nlinarith
  let v : ℂ := p + (ρ : ℂ) * n / c; let R := ρ * C
  have hR : 0 < R := mul_pos hρ hC
  have hvc : ‖v - p‖ = R := by simp [v, hc, Real.norm_of_nonneg hρ.le, R, C]
  have hcne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
  have hball : ball v R ⊆ Ω := fun w hw => by
    have hwR : ‖w - v‖ < R := by simpa only [mem_ball, dist_eq_norm] using hw
    have hwp : ‖w - p‖ < 2 * ρ * C := by linarith [norm_sub_le_norm_sub_add_norm_sub w v p, hvc]
    let z := c * (w - p)
    have hz : ‖z‖ = ‖w - p‖ := by simp [z, hc]
    refine (hgraph w ((Complex.abs_re_le_norm z).trans_lt (by linarith)) ((Complex.abs_im_le_norm z).trans_lt (by linarith))).mpr ?_
    have hfx : f z.re ≤ a * z.re + (K : ℝ) * z.re ^ 2 := by
      have := (abs_le.mp (hquad z.re ((Complex.abs_re_le_norm z).trans_lt (by linarith)).le)).2; rw [hf0] at this; linarith
    have hs : (z.re + ρ * a) ^ 2 + (z.im - ρ) ^ 2 < ρ ^ 2 * (a ^ 2 + 1) := by
      have hzv : ‖z - (ρ : ℂ) * n‖ < R := by
        rw [show z - (ρ : ℂ) * n = c * (w - v) by dsimp [z, v]; field_simp [hcne]; ring, norm_mul, hc, one_mul]; exact hwR
      have ht := (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hzv
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, show (z - (ρ : ℂ) * n).re = z.re + ρ * a by simp [n],
        show (z - (ρ : ℂ) * n).im = z.im - ρ by simp [n], show R ^ 2 = ρ ^ 2 * (a ^ 2 + 1) by dsimp [R]; rw [mul_pow, hCsq]] at ht
      nlinarith
    have hy : a * z.re + (K : ℝ) * z.re ^ 2 < z.im := by
      by_contra hn
      nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * ρ * (K : ℝ) by linarith) (sq_nonneg z.re),
        mul_le_mul_of_nonneg_left (le_of_not_gt hn) (show 0 ≤ 2 * ρ by positivity), sq_nonneg z.im]
    exact hfx.trans_lt hy
  -- 2. Schwarz-lemma Green lower barrier on `ball v R`
  let aJ := J v
  have haJ : ‖aJ‖ < 1 := mem_ball_zero_iff.mp (inv_mem_disk hb hS hsc F hF hinj himage (hball (mem_ball_self hR)))
  let M : ℂ → ℂ := fun w => (J w - aJ) / (1 - star aJ * J w)
  have hJb := (riemannMappingClosedInverse_differentiableOn hb hS hsc F hF hinj himage).mono hball
  have hM : DifferentiableOn ℂ M (ball v R) :=
    (hJb.sub_const aJ).div ((differentiableOn_const 1).sub ((differentiableOn_const (star aJ)).mul hJb)) fun w hw =>
      (disk_mobius_ok haJ (mem_ball_zero_iff.mp (inv_mem_disk hb hS hsc F hF hinj himage (hball hw)))).1
  have hM0 : M v = 0 := by simp [M, aJ]
  have hmaps : MapsTo M (ball v R) (closedBall (M v) 1) := fun w hw => by
    rw [hM0]; exact mem_closedBall_zero_iff.mpr (disk_mobius_ok haJ (mem_ball_zero_iff.mp (inv_mem_disk hb hS hsc F hF hinj himage (hball hw)))).2.le
  let A := (1 - ‖aJ‖) ^ 2 / (2 * R)
  have hA : 0 < A := div_pos (sq_pos_of_pos (sub_pos.mpr haJ)) (by positivity)
  -- 3. Restrict to the unit inward ray from `p` toward `v`
  let b : ℂ := (R : ℂ)⁻¹ * (v - p)
  have hb1 : ‖b‖ = 1 := by simp [b, Real.norm_of_nonneg hR.le, hvc, inv_mul_cancel₀ hR.ne']
  have hpne : p ≠ F 0 := fun he => (hS.1.1.frontier_eq ▸ he ▸ hp).2 (riemannMapping_pole_mem F himage)
  let δ := min R (‖p - F 0‖ / 2)
  refine ⟨b, δ, A, hb1, lt_min hR (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpne)) two_pos), hA, fun t ht htδ => ?_⟩
  have htR : t < R := htδ.trans_le (min_le_left _ _)
  have htP : t < ‖p - F 0‖ / 2 := htδ.trans_le (min_le_right _ _)
  have hdist : ‖p + (t : ℂ) * b - v‖ = R - t := by
    rw [show p + (t : ℂ) * b - v = ((t / R - 1 : ℝ) : ℂ) * (v - p) by dsimp [b]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR.ne']; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((div_lt_one hR).mpr htR).le), hvc]
    field_simp [hR.ne']; ring
  have hwball : p + (t : ℂ) * b ∈ ball v R := by rw [mem_ball, dist_eq_norm, hdist]; linarith
  have hwne : p + (t : ℂ) * b ≠ F 0 := fun he => by
    have hn : ‖p + (t : ℂ) * b - p‖ = t := by rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, hb1, mul_one]
    rw [he, norm_sub_rev] at hn; linarith
  refine ⟨hball hwball, hwne, ?_⟩
  let w := p + (t : ℂ) * b
  have hn : ‖J w‖ < 1 := mem_ball_zero_iff.mp (inv_mem_disk hb hS hsc F hF hinj himage (hball hwball))
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hM hmaps hwball
  rw [hM0, dist_zero_right, dist_eq_norm] at hsch
  have hbound : ‖(J w - aJ) / (1 - star aJ * J w)‖ ≤ ‖w - v‖ / R := hsch.trans_eq (by ring)
  let d := ‖1 - star aJ * J w‖; let u := ‖w - v‖ / R
  have hdpos : 0 < d := norm_pos_iff.mpr (disk_mobius_ok haJ hn).1
  have hu0 : 0 ≤ u := div_nonneg (norm_nonneg _) hR.le
  have hu1 : u ≤ 1 := ((div_lt_one hR).mpr (by rw [hdist]; linarith)).le
  have hn2 : ‖J w - aJ‖ ^ 2 ≤ u ^ 2 * d ^ 2 := by
    simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hu0 hdpos.le)).mpr ((div_le_iff₀ hdpos).mp (norm_div (J w - aJ) (1 - star aJ * J w) ▸ hbound))
  have hlow : 1 - ‖aJ‖ ≤ d := by
    have h1 := norm_sub_norm_le (1 : ℂ) (star aJ * J w); rw [norm_one, norm_mul, norm_star] at h1
    nlinarith only [h1, mul_le_mul_of_nonneg_left hn.le (norm_nonneg aJ)]
  have hdefect : (1 - ‖aJ‖) ^ 2 / 2 * (1 - u) ≤ 1 - ‖J w‖ := by
    have hsq := (sq_le_sq₀ (sub_nonneg.mpr haJ.le) hdpos.le).mpr hlow
    have hu2 : u ^ 2 ≤ u := by nlinarith only [hu0, hu1]
    have hid := disk_mobius_sq_diff aJ (J w)
    have hmid : d ^ 2 * (1 - u ^ 2) ≤ (1 - ‖aJ‖ ^ 2) * (1 - ‖J w‖ ^ 2) := by
      dsimp [d] at hn2 ⊢; simp only [star_def] at hn2 hid ⊢; nlinarith only [hn2, hid]
    have h1 : (1 - ‖aJ‖) ^ 2 * (1 - u ^ 2) ≤ d ^ 2 * (1 - u ^ 2) := mul_le_mul_of_nonneg_right hsq (by nlinarith only [hu0, hu1])
    have h2 : (1 - ‖aJ‖ ^ 2) * (1 - ‖J w‖ ^ 2) ≤ 1 - ‖J w‖ ^ 2 := by
      nlinarith only [sq_nonneg ‖aJ‖, show 0 ≤ 1 - ‖J w‖ ^ 2 by nlinarith only [hn, norm_nonneg (J w)]]
    have h3 : (1 - ‖aJ‖) ^ 2 * (1 - u) ≤ (1 - ‖aJ‖) ^ 2 * (1 - u ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [hu2]) (sq_nonneg _)
    nlinarith only [h1, h2, h3, hmid, sq_nonneg (1 - ‖J w‖)]
  have hlog := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (riemannMappingClosedInverse_nonzero hb hS hsc F hF hinj himage (subset_closure (hball hwball)) hwne))
  have halg : A * t = (1 - ‖aJ‖) ^ 2 / 2 * (1 - u) := by dsimp [A, u]; rw [hdist]; field_simp [hR.ne']; ring
  rw [halg, riemannMappingGreen]; linarith only [hdefect, hlog]

end ActualMap

end PolyaNeumann

end
