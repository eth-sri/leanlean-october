module

public import RequestProject.RiemannMappingCapWinding
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set Metric Filter MeasureTheory Complex
open scoped Topology ComplexConjugate Real

local notation "D" => ball (0 : ℂ) 1
local notation "CD" => closedBall (0 : ℂ) 1
local notation "S1" => sphere (0 : ℂ) 1

def riemannMappingClosedExtension (F : ℂ → ℂ) : ℂ → ℂ := extendFrom D F

theorem riemannMappingClosedExtension_eqOn (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F D) :
    EqOn (riemannMappingClosedExtension F) F D := fun z hz => extendFrom_extends hF.continuousOn z hz

private theorem diffContOnCl_eq_zero_of_circle_patch (G : ℂ → ℂ) (hG : DiffContOnCl ℂ G D)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {d : ℝ} (hd : 0 < d) (hzero : ∀ z ∈ S1, ‖z - ζ‖ < d → G z = 0) :
    EqOn G 0 D := by
  let C : ℂ → ℂ := fun w => circleIntegral (fun z => (z - w)⁻¹ * G z) 0 1
  let g : ℝ → ℂ := fun θ => deriv (circleMap 0 1) θ * G (circleMap 0 1 θ)
  have hgc : Continuous g := ((contDiff_circleMap 0 1 : ContDiff ℝ 1 (circleMap (0 : ℂ) 1)).continuous_deriv_one).mul
    (hG.continuousOn_ball.comp_continuous (continuous_circleMap 0 1) fun θ => sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ))
  have hCint : C = fun w : ℂ => ∫ θ in (0 : ℝ)..(2 * π), g θ / (circleMap 0 1 θ - w) := funext fun w =>
    intervalIntegral.integral_congr fun θ _ => by simp only [g, div_eq_mul_inv]; ring
  have hCd : DifferentiableOn ℂ C (ball ζ (d / 2)) := by
    rw [hCint]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π)) hgc.continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, Real.two_pi_pos.le⟩)
    have hsep {θ : ℝ} (hfar : d ≤ ‖circleMap 0 1 θ - ζ‖) {w : ℂ} (hw : w ∈ ball ζ (d / 2)) : d / 2 ≤ ‖circleMap 0 1 θ - w‖ := by
      have hw' : ‖w - ζ‖ < d / 2 := by simpa only [mem_ball, dist_eq_norm] using hw
      have ht := norm_add_le (circleMap 0 1 θ - w) (w - ζ); rw [sub_add_sub_cancel] at ht; linarith
    intro w₀ hw₀
    have hmeas (w : ℂ) : AEStronglyMeasurable (fun θ : ℝ => g θ / (circleMap 0 1 θ - w)) (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
      (hgc.measurable.div ((measurable_circleMap 0 1).sub measurable_const)).aestronglyMeasurable
    have hFi : Integrable (fun θ : ℝ => g θ / (circleMap 0 1 θ - w₀)) (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
      (integrable_const (M / (d / 2))).mono' (hmeas w₀) (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioc) fun θ hθ => by
        by_cases hn : ‖circleMap 0 1 θ - ζ‖ < d
        · rw [show g θ = 0 by simp [g, hzero _ (circleMap_mem_sphere 0 zero_le_one θ) hn], zero_div, norm_zero]; positivity
        · rw [norm_div]; exact div_le_div₀ hM0 (hM θ ⟨hθ.1.le, hθ.2⟩) (half_pos hd) (hsep (le_of_not_gt hn) hw₀))
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (0 : ℝ) (2 * π)))
      (F := fun w θ => g θ / (circleMap 0 1 θ - w)) (F' := fun w θ => g θ / (circleMap 0 1 θ - w) ^ 2)
      (bound := fun _ : ℝ => M / (d / 2) ^ 2) (isOpen_ball.mem_nhds hw₀) (Eventually.of_forall hmeas) hFi
      (hgc.measurable.div (((measurable_circleMap 0 1).sub measurable_const).pow_const 2)).aestronglyMeasurable
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioc) fun θ hθ w hw => by
        by_cases hn : ‖circleMap 0 1 θ - ζ‖ < d
        · rw [show g θ = 0 by simp [g, hzero _ (circleMap_mem_sphere 0 zero_le_one θ) hn], zero_div, norm_zero]; positivity
        · rw [norm_div, norm_pow]; exact div_le_div₀ hM0 (hM θ ⟨hθ.1.le, hθ.2⟩) (sq_pos_of_pos (half_pos hd))
            ((sq_le_sq₀ (half_pos hd).le (norm_nonneg _)).mpr (hsep (le_of_not_gt hn) hw)))
      (integrable_const _) (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioc) fun θ _ w hw => by
        by_cases hn : ‖circleMap 0 1 θ - ζ‖ < d
        · simp only [show g θ = 0 by simp [g, hzero _ (circleMap_mem_sphere 0 zero_le_one θ) hn], zero_div]; exact hasDerivAt_const w 0
        · have h := (hasDerivAt_const w (g θ)).div ((hasDerivAt_const w (circleMap 0 1 θ)).sub (hasDerivAt_id w))
            (norm_pos_iff.mp ((half_pos hd).trans_le (hsep (le_of_not_gt hn) hw)))
          simpa only [Pi.div_def, Pi.sub_def, id, zero_mul, mul_neg, mul_one, zero_sub, neg_neg] using h)
    exact (by simpa only [intervalIntegral.integral_of_le Real.two_pi_pos.le] using hdiff.2 : HasDerivAt _ _ w₀).differentiableAt.differentiableWithinAt
  have hCinside (w : ℂ) (hw : w ∈ D) : C w = (2 * π * I : ℂ) * G w := by simpa only [C, smul_eq_mul] using hG.circleIntegral_sub_inv_smul hw
  let e := min (d / 4) (1 / 2 : ℝ)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have hehalf : e < d / 2 := (min_le_left _ _).trans_lt (by linarith)
  have heone : e < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let wout : ℂ := (1 + e) • ζ; let win : ℂ := (1 - e) • ζ
  have hwout : wout ∈ ball ζ (d / 2) := by
    rw [mem_ball, dist_eq_norm, show wout - ζ = e • ζ by simp only [wout, Complex.real_smul]; push_cast; ring, norm_smul, hζ, mul_one, Real.norm_eq_abs, abs_of_pos he]; exact hehalf
  have hCzero : EqOn C 0 (ball ζ (d / 2)) :=
    (hCd.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball ζ (d / 2)).isPreconnected hwout
      (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds (by
        change 1 < ‖wout‖; simp only [wout, norm_smul, Real.norm_eq_abs, hζ, mul_one, abs_of_pos (by linarith : 0 < 1 + e)]; linarith)) fun w hw => by
        have hsub : DiffContOnCl ℂ (fun z : ℂ => z - w) D := ((differentiable_id : Differentiable ℂ (fun z : ℂ => z)).sub_const w).diffContOnCl
        have hquot := (hsub.inv fun z hz hzw => not_le_of_gt hw ((sub_eq_zero.mp hzw) ▸ mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hz))).smul hG
        simpa only [C, Pi.inv_apply, Pi.zero_apply, smul_eq_mul] using hquot.circleIntegral_eq_zero zero_le_one)
  have hwinD : win ∈ D := by rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, hζ, mul_one, abs_of_pos (sub_pos.mpr heone)]; linarith
  have hwinB : win ∈ ball ζ (d / 2) := by
    rw [mem_ball, dist_eq_norm, show win - ζ = (-e) • ζ by simp only [win, Complex.real_smul]; push_cast; ring, norm_smul, hζ, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos he]; exact hehalf
  have hcne : (2 * π * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  exact (hG.differentiableOn.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected hwinD (by
    filter_upwards [isOpen_ball.mem_nhds hwinD, isOpen_ball.mem_nhds hwinB] with w hwD hwB
    exact (mul_eq_zero.mp ((hCinside w hwD).symm.trans (hCzero hwB))).resolve_left hcne)

section ClosedExt

variable {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hsc : SimplyConnectedSpace Ω) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F D) (hinj : InjOn F D) (himage : F '' D = Ω)

include hb hL hsc hF hinj himage

local notation "G" => riemannMappingClosedExtension F

private theorem exists_lim_closed {z : ℂ} (hz : z ∈ CD) : ∃ p : ℂ, Tendsto F (𝓝[D] z) (𝓝 p) :=
  (eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz)).elim
    (fun hn => let ⟨p, hp, _⟩ := riemannMapping_exists_unique_boundary_limit hb hL hsc F hF hinj himage hn; ⟨p, hp.2⟩)
    (fun hn => ⟨F z, hF.continuousOn z (mem_ball_zero_iff.mpr hn)⟩)

theorem riemannMappingClosedExtension_continuousOn : ContinuousOn G CD :=
  continuousOn_extendFrom (closure_ball (0 : ℂ) one_ne_zero).symm.subset fun _ hz => exists_lim_closed hb hL hsc F hF hinj himage hz

theorem riemannMappingClosedExtension_mem_frontier {ζ : ℂ} (hζ : ‖ζ‖ = 1) : G ζ ∈ frontier Ω := by
  obtain ⟨p, hp, _⟩ := riemannMapping_exists_unique_boundary_limit hb hL hsc F hF hinj himage hζ
  rw [riemannMappingClosedExtension, extendFrom_eq (by rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, hζ]) hp.2]
  exact hp.1

theorem riemannMappingClosedExtension_closed_image : G '' CD = closure Ω := by
  have hcl : closure D = CD := closure_ball (0 : ℂ) one_ne_zero
  have hGc := riemannMappingClosedExtension_continuousOn hb hL hsc F hF hinj himage
  have hopen : G '' D = Ω := (riemannMappingClosedExtension_eqOn F hF).image_eq.trans himage
  have him : G '' CD ⊆ closure (G '' D) := by rw [← hcl]; exact (hcl.symm ▸ hGc).image_closure
  exact hopen ▸ Subset.antisymm him
    (closure_minimal (image_mono ball_subset_closedBall) ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hGc).isClosed)

theorem riemannMappingClosedExtension_sphere_image : G '' S1 = frontier Ω := by
  refine Subset.antisymm (by rintro _ ⟨ζ, hζ, rfl⟩; exact riemannMappingClosedExtension_mem_frontier hb hL hsc F hF hinj himage (by simpa [mem_sphere] using hζ))
    fun w hw => ?_
  obtain ⟨z, hz, he⟩ := (riemannMappingClosedExtension_closed_image hb hL hsc F hF hinj himage).symm ▸ frontier_subset_closure hw
  refine ⟨z, ?_, he⟩
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz) with hn | hn
  · simpa [mem_sphere] using hn
  · exact ((hL.1.1.frontier_eq ▸ hw).2 (himage ▸ ⟨z, mem_ball_zero_iff.mpr hn, (riemannMappingClosedExtension_eqOn F hF (mem_ball_zero_iff.mpr hn)).symm.trans he⟩)).elim

theorem riemannMappingClosedExtension_mem_domain_iff {z : ℂ} (hz : z ∈ CD) : G z ∈ Ω ↔ z ∈ D :=
  ⟨fun hzin => (eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz)).elim
    (fun hn => ((hL.1.1.frontier_eq ▸ riemannMappingClosedExtension_mem_frontier hb hL hsc F hF hinj himage hn).2 hzin).elim)
    mem_ball_zero_iff.mpr,
    fun hzD => by rw [riemannMappingClosedExtension_eqOn F hF hzD, ← himage]; exact mem_image_of_mem F hzD⟩

theorem riemannMappingClosedExtension_injOn : InjOn G CD := by
  have hGc := riemannMappingClosedExtension_continuousOn hb hL hsc F hF hinj himage
  have hEq := riemannMappingClosedExtension_eqOn F hF
  have hGhol : DifferentiableOn ℂ G D := hF.congr fun _ hz => hEq hz
  have hzeroD : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one
  have hhalfD : (1 / 2 : ℂ) ∈ D := by rw [mem_ball_zero_iff]; norm_num
  have hnonconst (p : ℂ) : ¬ EqOn G (fun _ => p) D := fun he => by
    have := hinj hzeroD hhalfD ((hEq hzeroD).symm.trans ((he hzeroD).trans ((he hhalfD).symm.trans (hEq hhalfD))))
    norm_num at this
  have hmem_int {z w : ℂ} (hz : z ∈ D) (hw : w ∈ CD) (he : G z = G w) : z = w := by
    have hwD := (riemannMappingClosedExtension_mem_domain_iff hb hL hsc F hF hinj himage hw).mp
      (he ▸ (riemannMappingClosedExtension_mem_domain_iff hb hL hsc F hF hinj himage (ball_subset_closedBall hz)).mpr hz)
    exact hinj hz hwD (by rwa [hEq hz, hEq hwD] at he)
  intro z hz w hw he
  by_cases hzD : z ∈ D
  · exact hmem_int hzD hw he
  by_cases hwD : w ∈ D
  · exact (hmem_int hwD hz he.symm).symm
  have hzn : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hz) (le_of_not_gt fun hn => hzD (mem_ball_zero_iff.mpr hn))
  by_contra hzw
  let p := G z; let A := CD ∩ G ⁻¹' {p}
  have hp : p ∈ frontier Ω := riemannMappingClosedExtension_mem_frontier hb hL hsc F hF hinj himage hzn
  -- Connectedness of the boundary fiber `A`
  have hAconn : IsPreconnected A := by
    have hAk : IsCompact A := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hGc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) inter_subset_left
    refine isPreconnected_iff_subset_of_disjoint_closed.mpr fun u v hu hv hAuv hAdisj => ?_
    obtain ⟨U, V, hUo, hVo, hKuU, hKvV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hAk.inter_right hu) (hAk.inter_right hv)
      (Set.disjoint_left.mpr fun _ hzu hzv => by have : _ ∈ A ∩ (u ∩ v) := ⟨hzu.1, hzu.2, hzv.2⟩; rwa [hAdisj] at this)
    let T := CD \ (U ∪ V)
    have hGTk : IsCompact (G '' T) := ((isCompact_closedBall (0 : ℂ) 1).diff (hUo.union hVo)).image_of_continuousOn (hGc.mono sdiff_subset)
    obtain ⟨d, hd, hdball⟩ := Metric.isOpen_iff.mp hGTk.isClosed.isOpen_compl p fun ⟨z', hz', he'⟩ =>
      hz'.2 ((hAuv ⟨hz'.1, he'⟩).elim (fun h => Or.inl (hKuU ⟨⟨hz'.1, he'⟩, h⟩)) (fun h => Or.inr (hKvV ⟨⟨hz'.1, he'⟩, h⟩)))
    obtain ⟨c, r, h, _, _, hch, hBball⟩ := exists_small_chart hL hp hd
    let B := chartBox p c r h
    obtain ⟨J, hJ, hJm, hJF, hFJ⟩ := RiemannInterior.exists_holomorphic_inverse isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hF hinj
    rw [himage] at hJ hJm hFJ
    let S := J '' (Ω ∩ B)
    have hSc : IsPreconnected S := (isPreconnected_chart_inter hch).image J (hJ.continuousOn.mono inter_subset_left)
    have hSUV : S ⊆ U ∪ V := fun z' hz' => by
      by_contra hn; obtain ⟨w', hw', rfl⟩ := hz'
      exact hdball (hBball (by rw [hEq (hJm hw'.1), hFJ w' hw'.1]; exact hw'.2)) ⟨J w', ⟨ball_subset_closedBall (hJm hw'.1), hn⟩, rfl⟩
    have hAcl : A ⊆ closure S := fun ζ hζ => by
      have hζcl : ζ ∈ closure D := by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hζ.1
      let : NeBot (𝓝[D] ζ) := mem_closure_iff_nhdsWithin_neBot.mp hζcl
      have hlim : Tendsto F (𝓝[D] ζ) (𝓝 p) := by
        have ht := tendsto_extendFrom (exists_lim_closed hb hL hsc F hF hinj himage hζ.1)
        change Tendsto F (𝓝[D] ζ) (𝓝 (G ζ)) at ht; rwa [show G ζ = p from hζ.2] at ht
      exact mem_closure_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) (by
        filter_upwards [self_mem_nhdsWithin, hlim.eventually ((isOpen_chartBox p c r h).mem_nhds hch.center_mem_box)] with x hx hxB
        exact ⟨F x, ⟨himage ▸ mem_image_of_mem F hx, hxB⟩, hJF x hx⟩)
    rcases hSc.subset_or_subset hUo hVo hUV hSUV with hSU | hSV
    · left; have hcl := closure_minimal (hSU.trans hUV.subset_compl_right) hVo.isClosed_compl
      exact fun x hx => (hAuv hx).elim id fun hxv => (hcl (hAcl hx) (hKvV ⟨hx, hxv⟩)).elim
    · right; have hcl := closure_minimal (hSV.trans hUV.symm.subset_compl_right) hUo.isClosed_compl
      exact fun x hx => (hAuv hx).elim (fun hxu => (hcl (hAcl hx) (hKuU ⟨hx, hxu⟩)).elim) id
  have hAs : A ⊆ S1 := fun v hv => by
    have hvD : v ∉ D := fun hvD => (hL.1.1.frontier_eq ▸ hp).2
      (hv.2 ▸ (riemannMappingClosedExtension_mem_domain_iff hb hL hsc F hF hinj himage hv.1).mpr hvD)
    simpa [mem_sphere] using le_antisymm (mem_closedBall_zero_iff.mp hv.1) (le_of_not_gt fun hn => hvD (mem_ball_zero_iff.mpr hn))
  have hGp : DiffContOnCl ℂ (fun v => G v - p) D := (DiffContOnCl.mk_ball hGhol hGc).sub_const p
  have hηex : ∃ η : ℂ, ‖η‖ = 1 ∧ η ∉ A := by
    by_contra hno; push Not at hno
    exact hnonconst p fun v hv => sub_eq_zero.mp (diffContOnCl_eq_zero_of_circle_patch (fun v => G v - p) hGp (by norm_num : ‖(1 : ℂ)‖ = 1)
      zero_lt_one (fun v hvs _ => sub_eq_zero.mpr (hno v (by simpa [mem_sphere] using hvs)).2) hv)
  obtain ⟨η, hη, hηA⟩ := hηex
  -- Extract a circle patch inside `A` using `arg (-conj η * ·)`
  let u : ℂ → ℂ := fun v => -conj η * v
  have hηc : η * conj η = 1 := by rw [mul_conj, normSq_eq_norm_sq, hη]; norm_num
  have huinv (v : ℂ) : (-η) * u v = v := by dsimp [u]; calc (-η) * (-conj η * v) = (η * conj η) * v := by ring
    _ = v := by rw [hηc, one_mul]
  have hunorm {v : ℂ} (hv : v ∈ S1) : ‖u v‖ = 1 := by
    have hvn : ‖v‖ = 1 := by simpa [mem_sphere] using hv
    simp [u, hη, hvn]
  have huslit (v : ℂ) (hv : v ∈ A) : u v ∈ slitPlane := by
    rw [mem_slitPlane_iff]; by_cases him : (u v).im = 0
    · left; have hsq : (u v).re * (u v).re = 1 := by have ht := normSq_eq_norm_sq (u v); rw [normSq_apply, hunorm (hAs hv), him] at ht; nlinarith
      have hor : (u v).re = 1 ∨ (u v).re = -1 := mul_self_eq_mul_self_iff.mp (by simpa using hsq)
      rw [hor.resolve_right fun hr => hηA ((show v = η by calc v = (-η) * u v := (huinv v).symm
        _ = (-η) * (-1) := congrArg _ (Complex.ext (by simpa using hr) (by simpa using him))
        _ = η := by ring) ▸ hv)]; exact zero_lt_one
    · exact Or.inr him
  let f : ℂ → ℝ := fun v => arg (u v)
  have hfconn : IsPreconnected (f '' A) := hAconn.image f fun v hv => ((continuousAt_arg (huslit v hv)).comp (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
  have hf_inj {v₁ v₂ : ℂ} (hv₁ : v₁ ∈ S1) (hv₂ : v₂ ∈ S1) (hfe : f v₁ = f v₂) : v₁ = v₂ :=
    (huinv v₁).symm.trans ((congrArg (fun x => (-η) * x) (ext_norm_arg_iff.mpr ⟨(hunorm hv₁).trans (hunorm hv₂).symm, hfe⟩)).trans (huinv v₂))
  have hbuild {a b : ℝ} (hab : a < b) (ha : a ∈ f '' A) (hb' : b ∈ f '' A) : False := by
    obtain ⟨ζ, hζA, hζm⟩ := hfconn.Icc_subset ha hb' (show (a + b) / 2 ∈ Icc a b by constructor <;> linarith)
    have hfζ : ContinuousAt f ζ := (continuousAt_arg (huslit ζ hζA)).comp (continuous_const.mul continuous_id).continuousAt
    obtain ⟨d, hd, hdb⟩ := Metric.mem_nhds_iff.mp (hfζ (isOpen_Ioo.mem_nhds (show f ζ ∈ Ioo a b by rw [hζm]; constructor <;> linarith)))
    have hzero := diffContOnCl_eq_zero_of_circle_patch (fun v => G v - p) hGp (by simpa [mem_sphere] using hAs hζA) hd fun v hvs hvn => by
      have hfz : f v ∈ Ioo a b := hdb (by simpa [mem_ball, dist_eq_norm] using hvn)
      obtain ⟨w', hw'A, hwe⟩ := hfconn.Icc_subset ha hb' ⟨hfz.1.le, hfz.2.le⟩
      exact sub_eq_zero.mpr ((hf_inj hvs (hAs hw'A) hwe.symm).symm ▸ hw'A).2
    exact hnonconst p fun v hv => sub_eq_zero.mp (hzero hv)
  rcases lt_or_gt_of_ne (fun he' => hzw (hf_inj (hAs ⟨hz, rfl⟩) (hAs ⟨hw, he.symm⟩) he')) with hlt | hgt
  · exact hbuild hlt ⟨z, ⟨hz, rfl⟩, rfl⟩ ⟨w, ⟨hw, he.symm⟩, rfl⟩
  · exact hbuild hgt ⟨w, ⟨hw, he.symm⟩, rfl⟩ ⟨z, ⟨hz, rfl⟩, rfl⟩

theorem exists_riemannMapping_closedDisk_homeomorph :
    ∃ e : CD ≃ₜ closure Ω, ∀ z : CD, (e z : ℂ) = G z := by
  have hGc := riemannMappingClosedExtension_continuousOn hb hL hsc F hF hinj himage
  have hGinj := riemannMappingClosedExtension_injOn hb hL hsc F hF hinj himage
  have hGim := riemannMappingClosedExtension_closed_image hb hL hsc F hF hinj himage
  let f : CD → closure Ω := fun z => ⟨G z, hGim ▸ mem_image_of_mem G z.2⟩
  have hfb : Function.Bijective f := ⟨fun z w he => Subtype.ext (hGinj z.2 w.2 (congrArg Subtype.val he)),
    fun w => let ⟨z, hz, hze⟩ := (hGim.symm ▸ w.2 : w.1 ∈ G '' CD); ⟨⟨z, hz⟩, Subtype.ext hze⟩⟩
  have : CompactSpace CD := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  let e : CD ≃ closure Ω := Equiv.ofBijective f hfb
  have hec : Continuous e := hGc.domRestrict.subtype_mk _
  exact ⟨hec.homeoOfEquivCompactToT2, fun _ => rfl⟩

end ClosedExt

end PolyaNeumann

end
