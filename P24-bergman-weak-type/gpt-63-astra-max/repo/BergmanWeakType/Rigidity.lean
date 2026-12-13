/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/
module

public import BergmanWeakType.WeightedSharp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Tactic.Bound
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # Characterizing disks by the positive constant -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Metric Filter
open scoped Topology ENNReal ComplexConjugate
namespace BergmanWeakType

/-! ## Reproduction on a disk

At squared radius `s`, the angular integral for evaluation at `a` is
`(z f(z))'` evaluated at `s a` by the differentiated Cauchy formula.
Integrating in `s` therefore recovers `f(a)`.
-/

variable {a : ℂ} {f : ℂ → ℂ}

theorem reproduce (ha : a ∈ disk) (hf : DifferentiableOn ℂ f disk)
    : let v := ∫ z, kernel a z * f z ∂diskArea
      v ≠ 0 → v = f a := by
  dsimp
  intro hn
  have hi := Integrable.of_integral_ne_zero hn
  let H z := z * f z
  have hH : DifferentiableOn ℂ H disk := differentiableOn_id.mul hf
  have h r (hr : r ∈ U) : circleAverage (fun z ↦ kernel a z * f z) 0 r =
      deriv H ((↑(r^2:ℝ):ℂ) * a) := by
    rw [circleAverage_eq_circleIntegral hr.1.ne']
    have hsub := hH.mono (closedBall_subset_ball hr.2)
    have hm : ((↑(r^2:ℝ):ℂ) * a) ∈ ball 0 r := by
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,norm_of_nonneg (sq_nonneg _)]
      nlinarith [hr.1,hr.2,mem_disk_iff.mp ha]
    have h₁ := Complex.hasDerivAt_circleIntegral_sub_inv_smul
      (ContinuousOn.circleIntegrable hr.1.le (hsub.continuousOn.mono sphere_subset_closedBall))
      (show _ ∉ sphere 0 |r| by rw [abs_of_pos hr.1]; exact ne_of_lt (mem_ball.mp hm))
    have h₂ := (hH.hasDerivAt (isOpen_ball.mem_nhds (ball_subset_ball hr.2.le hm))).const_smul
      (2 * π * Complex.I)
    have h₃ := (h₁.congr_of_eventuallyEq ((isOpen_ball.eventually_mem hm).mono fun z hz ↦
      (hsub.circleIntegral_sub_inv_smul hz).symm)).unique h₂
    rw [← inv_smul_smul₀ Complex.two_pi_I_ne_zero (deriv H _),← h₃]
    congr 1
    apply circleIntegral.integral_congr hr.1.le
    intro z hz
    simp [H,kernel,← mem_sphere_zero_iff_norm.mp hz,
      ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    field_simp
  have hd : MapsTo (fun t:ℝ ↦ (t:ℂ)*a) (uIcc 0 1) disk := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht ↦ (convex_ball ..).smul_mem_of_zero_mem (mem_ball_self zero_lt_one) ha ht
  have hh t (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt (fun t:ℝ ↦ (t:ℂ)*f (t*a)) (deriv H (t*a)) t := by
    have h := hf.hasDerivAt (isOpen_ball.mem_nhds (hd ht))
    apply HasDerivAt.comp_ofReal (e := fun z ↦ z * f (z*a))
    apply ((hasDerivAt_id' _).mul (h.comp (t:ℂ) ((hasDerivAt_id' _).mul_const a))).congr_deriv
    rw [show deriv H _ = _ from ((hasDerivAt_id' _).mul h).deriv]
    grind
  rw [integral_disk (fun s ↦ deriv H (s*a)) hi h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hh
      (((hH.analyticOnNhd isOpen_ball).deriv.continuousOn.comp (by fun_prop) hd).intervalIntegrable)]
  simp

variable (a : ℂ) {R : ℝ} (hR : 0 < R)

theorem affine_diff : DifferentiableOn ℂ (affine a hR) disk :=
  (differentiableOn_id.const_smul (-R)).const_add a

/-! Transport the disk bound along a similarity. -/
include hR in
theorem ball_bound [IsFiniteMeasure (area.restrict (ball a R))] {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel (ball a R) K) :
    weakTypeConstant (area.restrict (ball a R)) (domainPositiveProjection (ball a R) K) ≤ 1 := by
  let e := affine a hR
  have he := e.measurableEmbedding
  have hm := affine_area a hR
  -- Reproduce the standard column, then use disk reproduction on the given column.
  have eq {x y} (hx : x ∈ disk) (hy : y ∈ disk) : R^2 * ‖K (e x) (e y)‖ = ‖kernel x y‖ := by
    have h := affine_bij a hR
    have h' := ((Equiv.bijOn_symm).mpr h).mapsTo
    let g := fun z ↦ kernel z x
    have hn z (hz : z ∈ closedBall 0 1) : 1-z*star x ≠ 0 := by
      simpa [mul_comm] using star_ne_zero.mpr (Complex.slitPlane_ne_zero (denom_slit hx hz))
    have hd : DifferentiableOn ℂ g (closedBall 0 1) := by unfold g kernel; fun_prop (disch := exact hn)
    have df : DifferentiableOn ℂ (g ∘ e.symm) (ball a R) :=
      hd.comp ((differentiableOn_id.const_add (-a)).const_smul (-R)⁻¹) (h'.mono_right ball_subset_closedBall)
    have hL : MemLp (g ∘ e.symm) 2 (area.restrict (ball a R)) := by
      obtain ⟨C,hC⟩ := (isCompact_closedBall ..).exists_bound_of_continuousOn hd.continuousOn
      exact MemLp.of_bound (df.continuousOn.aestronglyMeasurable measurableSet_ball) C
        ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦ hC _
          (ball_subset_closedBall (h' hz)))
    let F z := K (e z) (e y)
    have he : kernel x y = (R^2:ℝ) • ∫ z, kernel x z * F z ∂diskArea := by
      have h₁ := hK.reproduces _ df hL _ (h.mapsTo hy)
      rw [hm,integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
        he.integral_map,Function.comp_apply,e.symm_apply_apply] at h₁
      have h₂ (w z) : conj (kernel w z) = kernel z w := by simp [kernel,mul_comm]
      unfold g at h₁
      rw [← h₂,← h₁, RCLike.conj_smul, ← integral_conj]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_disk] with z hz
      simp [F,e,h₂,mul_comm,hK.hermitian _ (h.mapsTo hz) _ (h.mapsTo hy)]
    have dF := (hK.holomorphic _ (h.mapsTo hy)).comp (affine_diff a hR) h.mapsTo
    rw [he,reproduce (f := F) hx dF,norm_smul,norm_of_nonneg (sq_nonneg _)]
    intro hn
    rw [hn] at he
    simp [kernel] at he
    exact Complex.slitPlane_ne_zero (denom_slit hx (ball_subset_closedBall hy)) he
  apply sInf_le
  intro f hf' t ht
  rw [hm, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top, he.integrable_map_iff] at hf'
  have hle := weighted_bound (α := 0) (by simp) (f ∘ e) (by simpa using hf') t ht
  simp [weightedPositiveProjection, gammaConstant] at hle
  rw [hm, Measure.smul_apply, he.map_apply, lintegral_smul_measure, he.lintegral_map, one_mul,
    smul_eq_mul, mul_left_comm]
  apply mul_le_mul_right
  convert hle using 2
  apply measure_congr
  filter_upwards [ae_disk] with z hz
  simp only [mem_preimage, mem_ofPred_eq,domainPositiveProjection,hm,lintegral_smul_measure,
    smul_eq_mul,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [he.lintegral_map]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_disk] with w hw
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    eq hz hw]
  simp

/-! ## From a sharp weak bound to the disk via square-root barriers

Let `b` be a nearest exterior point to `x`, and take `u(z)²=(z-b)/(x-b)`
with `u(x)=1`. Then `u(z)+t` stays uniformly away from zero. This gives both a bounded
peak near the boundary (t = 1) and bounded approximants to the Cauchy
kernel (t → 0), without any smoothness of the boundary.
-/

variable {Ω : Set ℂ} {K : ℂ → ℂ → ℂ} {x : ℂ}

theorem whole (hb : Bornology.IsBounded Ω) {f : ℂ → ℂ} (hf : Integrable f (area.restrict Ω))
    {t : ℝ} (ht : 0 < t) (he : ∀ x ∈ Ω, ENNReal.ofReal t ≤ domainPositiveProjection Ω K f x) :
    ENNReal.ofReal t * area Ω / (∫⁻ z in Ω, ‖f z‖ₑ ∂area) ≤
    weakTypeConstant (area.restrict Ω) (domainPositiveProjection Ω K) := by
  apply le_sInf
  intro C hC
  apply ENNReal.div_le_of_le_mul
  apply le_of_tendsto ((ENNReal.continuous_mul_const hb.measure_lt_top.ne).comp
    ENNReal.continuous_ofReal |>.continuousWithinAt (s := Iio t))
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  refine le_trans (mul_le_mul_right ?_ _) (hC f hf s hs.1)
  rw [← Measure.restrict_eq_self area (Subset.rfl : Ω ⊆ Ω)]
  exact measure_mono fun z hz ↦ ((ENNReal.ofReal_lt_ofReal_iff ht).mpr hs.2).trans_le (he z hz)

section
variable [IsFiniteMeasure (area.restrict Ω)] (hK : IsBergmanKernel Ω K)
include hK in

theorem row_one (hx : x ∈ Ω) :
    ∫ z in Ω, K x z ∂area = 1 := by
  simpa using hK.reproduces (fun _ ↦ 1) (differentiableOn_const _) (memLp_const _) x hx

variable (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : IsSimplyConnected Ω)
include ho hb hc

set_option maxHeartbeats 600000 in
theorem barrier (hx : x ∈ Ω) : ∃ b ∈ Ωᶜ, ‖x-b‖ = infDist x Ωᶜ ∧ ball x ‖x-b‖ ⊆ Ω ∧
      ∃ F : ℝ → ℂ → ℂ, (∀ z ∈ Ω, Tendsto (F · z) (𝓝[>] 0) (𝓝 ((x-b)/(z-b)))) ∧
        ∀ t ∈ Ioc (0:ℝ) 1, F t x = 1 ∧ DifferentiableOn ℂ (F t) Ω ∧
          MemLp (F t) 2 (area.restrict Ω) ∧ ∀ z ∈ Ω,
            ‖F t z‖ ≤ 36/t^2 ∧ ‖F t z‖ ≤ 64*‖x-b‖*‖z-b‖⁻¹ := by
  have h : Ωᶜ.Nonempty := (ne_univ_iff_exists_notMem Ω).mp fun h ↦ NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)
  obtain ⟨b,hb,he⟩ := ho.isClosed_compl.exists_infDist_eq_dist h x
  have hs : ball x (dist x b) ⊆ Ω := by
    simpa [he] using (ball_infDist_subset_compl (s := Ωᶜ) (x := x))
  -- Normalize the root at x. The inscribed ball goes to the right lobe of a lemniscate.
  have h0 z (hz : z ∈ Ω) := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hb)
  obtain ⟨v,hv,ev⟩ := Complex.exists_continuousOn_pow_eq hc ho
    (show ContinuousOn (fun z ↦ z-b) Ω by fun_prop)
    (fun ⟨z,hz,h⟩ ↦ h0 z hz h) two_ne_zero
  have nv z (hz : z ∈ Ω) : v z ≠ 0 := by grind
  have dv : DifferentiableOn ℂ v Ω := by
    intro z hz
    exact (HasDerivAt.of_comp_left (hv.continuousAt (ho.mem_nhds hz))
      (hasDerivAt_pow 2 (v z)) ((hasDerivAt_id' z).sub_const b) (by simp_all)
      (Eventually.of_forall ev)).differentiableAt.differentiableWithinAt
  let u z := v z / v x
  have du : DifferentiableOn ℂ u Ω := dv.div_const _
  have e z : u z ^ 2 = (z-b)/(x-b) := by grind
  have ex : u x = 1 := div_self (nv x hx)
  have hp := norm_pos_iff.mpr (h0 x hx)
  rw [dist_eq_norm] at he hs
  have hB z : z ∈ ball x ‖x-b‖ ↔ ‖u z^2-1‖ < 1 := by
    rw [e,div_sub_one (h0 x hx),sub_sub_sub_cancel_right,norm_div, div_lt_one hp,mem_ball_iff_norm]
  have hi z (hz : ‖u z^2-1‖ < 1) : 0 ≤ (u z).re := by
    by_contra! h
    obtain ⟨w,hw,hw'⟩ := (convex_ball ..).isPreconnected.intermediate_value₂
      ((hB z).mpr hz) (mem_ball_self hp) (Complex.continuous_re.comp_continuousOn (du.continuousOn.mono hs)) continuousOn_const
      h.le (by simp [ex])
    have h' := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt ((hB w).mp hw))).1
    simp [sq] at h' hw'
    nlinarith
  let F t z := ((↑(1+t:ℝ):ℂ) / (u z + t))^2
  refine ⟨b,hb,he.symm,hs,F,fun z hz ↦ ?_,fun t ht ↦ ?_⟩
  · have nz := div_ne_zero (nv z hz) (nv x hx)
    simpa [F,e] using (show ContinuousWithinAt (F · z) (Ioi 0) 0 by fun_prop (disch := simpa)).tendsto
  obtain ⟨h,ht⟩ := ht
  have nt : ‖(t:ℂ)‖ = t := by simp [abs_of_pos h]
  have hd z : t ≤ 3*‖u z + t‖ := by
    by_contra! hl
    have ha : ‖u z^2-1‖ < 1 := by
      rw [show u z^2-1 = u z^2-(t:ℂ)^2+ ↑(t^2-1:ℝ) by simp]
      apply (norm_add_le ..).trans_lt
      rw [Complex.norm_real, Real.norm_of_nonpos (by nlinarith : t^2-1 ≤ 0),sq_sub_sq,norm_mul]
      have hu := norm_le_add_norm_add (u z) (t:ℂ)
      have hw := norm_sub_le (u z) (t:ℂ)
      nlinarith [norm_nonneg (u z - t)]
    have hw := Complex.re_le_norm (u z+t)
    simp at hw
    grind
  have hne z : 0 < ‖u z+t‖ := by grind
  have nx := norm_pos_iff.mp (hne x)
  rw [ex] at nx
  have d : DifferentiableOn ℂ (F t) Ω := by fun_prop (disch := intro z _; simpa using hne z)
  suffices H : ∀ z ∈ Ω, ‖F t z‖ ≤ 36/t^2 ∧ ‖F t z‖ ≤ 64*‖x-b‖*‖z-b‖⁻¹ from
    ⟨by simp [F,ex,nx], d,
      MemLp.of_bound (d.continuousOn.aestronglyMeasurable ho.measurableSet) _
        ((ae_restrict_mem ho.measurableSet).mono fun z hz ↦ (H z hz).1), H⟩
  intro z hz
  have hu := norm_le_add_norm_add (u z) (t:ℂ)
  have h1 := hd z
  have h2 := hne z
  have h3 := norm_pos_iff.mpr (h0 z hz)
  have h4 : ‖u z‖^2 ≤ (4*‖u z+t‖)^2 := by bound
  rw [norm_pow,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [← norm_pow, e,norm_div,div_le_iff₀ hp] at h4
  grw [show 1+t ≤ 2 by linarith]
  constructor <;> field_simp <;> nlinarith

include hK

/-- A constant kernel row gives the area mean value property. Approximate
`(x-b)/(z-b)` by bounded holomorphic functions. They have mean one on both
the whole domain and the inscribed ball, whereas the limiting function
has real part at most one half outside the ball. -/
theorem disk_of_row (hx : x ∈ Ω) {c : ℂ} (hn : c ≠ 0) (he : ∀ z ∈ Ω, K x z = c) :
    ∃ b R, 0 < R ∧ Ω = ball b R := by
  obtain ⟨b,hb',_,hs,F,hF,h⟩ := barrier ho hb hc hx
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hx hb'))
  let E := Ω \ ball x ‖x-b‖
  have hE : Bornology.IsBounded E := hb.subset sdiff_subset
  have : IsFiniteMeasure (area.restrict E) := isFiniteMeasure_restrict.mpr hE.measure_lt_top.ne
  have hm : MeasurableSet E := ho.measurableSet.diff measurableSet_ball
  have hmean t (ht : t ∈ Ioc (0:ℝ) 1) : ∫ z in E, F t z ∂area = ↑(area.real E) := by
    obtain ⟨hf,d,hi,_⟩ := h t ht
    let f z := F t z - 1
    have df : DifferentiableOn ℂ f Ω := d.sub_const _
    have hf' : f x = 0 := sub_eq_zero.mpr hf
    have hi' : MemLp f 2 _ := hi.sub (memLp_const _)
    have hr := hK.reproduces _ df hi' x hx
    rw [setIntegral_congr_fun ho.measurableSet (fun z hz ↦ congrArg (· * f z) (he z hz)),
      integral_const_mul,hf',mul_eq_zero] at hr
    have hz : ∫ z in E, f z ∂area = 0 := by
      rw [setIntegral_sdiff measurableSet_ball (hi'.integrable (by simp)) hs,hr.resolve_left hn,
        zero_sub, neg_eq_zero]
      -- The same vanishing mean on the inscribed ball, by disk reproduction at zero.
      have hd := (df.mono hs).comp (affine_diff x hp) (affine_bij x hp).mapsTo
      have hh := reproduce (a := 0) (by simp) hd
      simp [kernel,affine,hf'] at hh
      rw [affine_area x hp,integral_smul_measure,(affine x hp).measurableEmbedding.integral_map]
      simp [affine,hh]
    rw [integral_sub (IntegrableOn.mono_set (hi.integrable (by simp)) sdiff_subset) (integrable_const _),
      sub_eq_zero] at hz
    simpa using hz
  refine ⟨x,_,hp,Subset.antisymm ?_ hs⟩
  rw [← interior_closedBall _ hp.ne',ho.subset_interior_iff]
  intro z hz
  by_contra hz'
  have hp : 0 < area.real E := ENNReal.toReal_pos (ne_of_gt <|
    ((ho.inter isClosed_closedBall.isOpen_compl).measure_pos area ⟨z,hz,hz'⟩).trans_le
      (measure_mono (inter_subset_inter_right _ (compl_subset_compl.mpr ball_subset_closedBall))))
        hE.measure_lt_top.ne
  let g z := (x-b)/(z-b)
  have hi : IntegrableOn (fun z ↦ 64*‖x-b‖*‖z-b‖⁻¹) E area := by
    apply Integrable.const_mul
    obtain ⟨r,hr⟩ := hE.subset_ball b
    have h : IntegrableOn (fun z : ℂ ↦ ‖z‖⁻¹) (ball 0 r) area :=
      integrableOn_ball_of_norm_le_rpow (by simp) (α := 1) (by simp)
        (C := 1) (by filter_upwards with z; simp [rpow_neg (norm_nonneg _)]) (by fun_prop)
    exact (((measurePreserving_sub_right area b).integrableOn_comp_preimage
      (Homeomorph.subRight b).measurableEmbedding).mpr h).mono_set fun z hz ↦
        mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp (hr hz))
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  have he : ∫ z in E, g z ∂area = ↑(area.real E) := by
    refine tendsto_nhds_unique (tendsto_integral_filter_of_dominated_convergence
      _ ?_ ?_ hi ?_) (tendsto_const_nhds.congr' (ht.mono fun t h ↦ (hmean t h).symm))
    · exact ht.mono fun t ht ↦ ((h t ht).2.1.continuousOn.mono sdiff_subset).aestronglyMeasurable hm
    · exact ht.mono fun t ht ↦ (ae_restrict_mem hm).mono fun z hz ↦ ((h t ht).2.2.2 z hz.1).2
    exact (ae_restrict_mem hm).mono fun z hz ↦ hF z hz.1
  have ig := Integrable.of_integral_ne_zero (he.trans_ne (Complex.ofReal_ne_zero.mpr hp.ne'))
  have hle := setIntegral_mono_on ig.re (integrable_const (1/2)) hm ?_
  · erw [integral_re ig,he,setIntegral_const,smul_eq_mul] at hle
    change area.real E ≤ _ at hle; linarith
  intro z hz
  have h : ‖g z‖ ≤ ‖1 - g z‖ := by
    rw [one_sub_div (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz.1 hb')),
      sub_sub_sub_cancel_right,norm_div,norm_div]
    gcongr; exact le_of_not_gt (mt mem_ball_iff_norm.mpr hz.2)
  have h' := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr h
  simp [← Complex.normSq_eq_norm_sq,Complex.normSq_sub] at h'
  change (g z).re ≤ 1 / 2
  linarith

/- Increase the test function on a thin boundary strip. The barriers there
force any nearly minimizing row into one fixed compact subset. -/
set_option maxHeartbeats 1000000 in
theorem rigidity
    (hw : weakTypeConstant (area.restrict Ω) (domainPositiveProjection Ω K) = 1) :
    ∃ b R, 0 < R ∧ Ω = ball b R := by
  let μ := area.restrict Ω
  have hp := ENNReal.toReal_pos (ho.measure_pos area hc.nonempty).ne' hb.measure_lt_top.ne
  have he := tendsto_measure_thickening_of_isClosed (μ := μ)
    ⟨1,one_pos,measure_ne_top _ _⟩ ho.isClosed_compl
  rw [show μ Ωᶜ = 0 by simp [μ,Measure.restrict_apply ho.measurableSet.compl]] at he
  obtain ⟨δ,hδ,hE⟩ := (Eventually.and (self_mem_nhdsWithin (s := Ioi (0:ℝ))) (he.eventually_lt_const
    (show 0 < ENNReal.ofReal (area.real Ω / 100) by positivity))).exists
  let E := thickening δ Ωᶜ
  have hm : MeasurableSet E := isOpen_thickening.measurableSet
  have hE' : μ.real E < area.real Ω / 100 := ENNReal.toReal_lt_of_lt_ofReal hE
  let D := (thickening (δ/128) Ωᶜ)ᶜ
  have hd : D ⊆ Ω := compl_subset_comm.mpr (self_subset_thickening (by positivity) _)
  have hdc := isCompact_iff_isClosed_bounded.mpr
    ⟨isOpen_thickening.isClosed_compl, hb.subset hd⟩
  let m (x : D) := ∫⁻ z, ‖K x z‖ₑ ∂μ
  have low t (ht : 0 < t) : ∃ x, m x < ENNReal.ofReal (1+t) := by
    let f z := 1+t/2 + E.indicator (fun _ ↦ 50*t) z
    have hf : Integrable f μ := (integrable_const _).add ((integrable_const _).indicator hm)
    have h1 z : 1 ≤ f z := by unfold f indicator; split <;> linarith
    by_contra! hn
    suffices h : ∀ x ∈ Ω, ENNReal.ofReal (1+t) ≤ domainPositiveProjection Ω K (fun z ↦ ↑(f z)) x by
      have hg := (whole hb hf.ofReal (by positivity) h).trans_eq hw
      rw [ENNReal.div_le_iff_le_mul (.inr ENNReal.one_ne_top) (.inr one_ne_zero),one_mul,
        ← ofReal_integral_norm_eq_lintegral_enorm hf.ofReal,
        ← ofReal_measureReal hb.measure_lt_top.ne,← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)] at hg
      simp_rw [RCLike.norm_ofReal,abs_of_nonneg (zero_le_one.trans (h1 _))] at hg
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hm),integral_const,
        measureReal_restrict_apply_univ,integral_indicator_const _ hm,
        smul_eq_mul,smul_eq_mul] at hg
      nlinarith
    intro x hx
    simp [domainPositiveProjection, ← ofReal_norm,
      Real.norm_of_nonneg (zero_le_one.trans (h1 _))]
    by_cases hx' : x ∈ D
    · refine le_trans (hn ⟨x,hx'⟩) (lintegral_mono fun z ↦ ?_)
      rw [ofReal_norm]
      exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.mpr (h1 _))
    obtain ⟨b,hb',he,_,F,_,hF⟩ := barrier ho hb hc hx
    obtain ⟨hxF,dF,hi,hv⟩ := hF 1 (by simp)
    let g z := 1 + t * F 1 z
    have hg z (hz : z ∈ Ω) : ‖g z‖ ≤ f z := by
      refine (norm_add_le ..).trans ?_
      rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
      obtain ⟨h1,h2⟩ := hv z hz
      unfold f indicator
      split
      · nlinarith
      rename_i hz'
      have hl' : δ ≤ ‖z-b‖ := by
        rw [← dist_eq_norm]; exact not_lt.mp fun h ↦ hz' (mem_thickening_iff.mpr ⟨b,hb',h⟩)
      have hl := (mem_thickening_iff_infDist_lt ⟨b,hb'⟩).mp (not_not.mp hx')
      rw [← div_eq_mul_inv, le_div_iff₀] at h2
      · nlinarith
      · linarith
    have hg' := hK.reproduces g ((differentiableOn_const _).add (dF.const_mul _))
      ((memLp_const (1:ℂ)).add (hi.const_mul (t:ℂ))) x hx
    rw [show ENNReal.ofReal (1+t) = ‖g x‖ₑ by
      rw [show g x = ↑(1+t:ℝ) by simp [g,hxF], ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)], ← hg']
    refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    rw [enorm_mul,ofReal_norm,← ofReal_norm (g z)]
    bound
  -- Fatou gives lower semicontinuity on the fixed compact set.
  have := isCompact_iff_compactSpace.mp hdc
  have hl : LowerSemicontinuous m := by
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro a
    refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le' fun x ↦ (hK.squareIntegrable _ (hd x.2)).aemeasurable.enorm)
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    exact ((hK.holomorphic z hz).continuousOn.enorm.comp_continuous
      continuous_subtype_val (fun x : D ↦ hd x.2)).continuousAt.tendsto.liminf_eq.ge
  obtain ⟨x,_⟩ := low 1 one_pos
  obtain ⟨⟨x,hx⟩,_,ha⟩ := (hl.lowerSemicontinuousOn univ).exists_isMinOn ⟨x,mem_univ _⟩ isCompact_univ
  have h : (∫⁻ z in Ω, ‖K x z‖ₑ ∂area) ≤ 1 := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨y,hy⟩ := low ε hε
    simpa [ENNReal.ofReal_add] using (ha (mem_univ y)).trans hy.le
  -- Equality in the triangle inequality forces a real, hence constant, column.
  replace hx := hd hx
  have hi := (hK.squareIntegrable x hx).integrable (by simp)
  have hm := row_one hK hx
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi,ENNReal.ofReal_le_one] at h
  have hle z := Complex.re_le_norm (K x z)
  have he := (integral_eq_iff_of_ae_le hi.re hi.norm (Eventually.of_forall hle)).mp
    (le_antisymm (integral_mono hi.re hi.norm hle) (by erw [integral_re hi,hm]; exact h))
  have hd := hK.holomorphic x hx
  have e := hK.hermitian _ hx
  have d := hd.continuousOn.star.congr e
  have hz z (hz : z ∈ Ω) : (K z x).im = 0 := by
    have h' := Measure.eqOn_open_of_ae_eq he ho (Complex.continuous_re.comp_continuousOn d) d.norm hz
    simp [e z hz] at h'
    exact h'.2.symm
  obtain ⟨c,hc'⟩ := (hd.analyticOnNhd ho).eq_const_of_im_eq_const hz ho hc.isPathConnected.isConnected
  have he z (hz : z ∈ Ω) : K x z = star c := by simp_all
  refine disk_of_row hK ho hb hc hx ?_ he
  intro hn
  rw [setIntegral_congr_fun ho.measurableSet he,hn] at hm
  simp at hm

end

/-- Among bounded simply connected domains, positive weak constant one characterizes disks. -/
theorem positive_constant_eq_one_iff_disk (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (hconnected : IsSimplyConnected Ω)
    (K : ℂ → ℂ → ℂ) (hK : IsBergmanKernel Ω K) :
    weakTypeConstant (area.restrict Ω) (domainPositiveProjection Ω K) = 1 ↔
      ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧ Ω = Metric.ball c R := by
  have : IsFiniteMeasure (area.restrict Ω) := isFiniteMeasure_restrict.mpr hbounded.measure_lt_top.ne
  refine ⟨rigidity hK hopen hbounded hconnected,fun h ↦ ?_⟩
  apply le_antisymm
  · obtain ⟨c,R,hR,rfl⟩ := h
    exact ball_bound c hR hK
  have hp := hopen.measure_pos area hconnected.nonempty
  have ht : ∀ x ∈ Ω, ENNReal.ofReal 1 ≤ domainPositiveProjection Ω K 1 x := by
    intro x hx
    simpa [domainPositiveProjection,row_one hK hx] using
      enorm_integral_le_lintegral_enorm (μ := area.restrict Ω) (K x)
  simpa [ENNReal.div_self hp.ne' hbounded.measure_lt_top.ne] using
    whole hbounded (integrable_const (1:ℂ)) one_pos ht

end BergmanWeakType
