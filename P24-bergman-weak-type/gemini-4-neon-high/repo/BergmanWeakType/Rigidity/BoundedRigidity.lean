/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/
module

public import BergmanWeakType.Weighted
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Ascoli

/-! # Riemann mapping and disk characterization by positive Bergman weak type constant one -/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Function Filter Complex Real
open scoped ENNReal Pointwise Topology ComplexConjugate Real Uniformity UniformConvergence

namespace BergmanWeakType

/-! ### Möbius automorphisms and Riemann mapping theorem -/

private def mob (a w : ℂ) : ℂ := (w - a) / (1 - star a * w)

private theorem mob_den {a w : ℂ} (ha : ‖a‖ ≤ 1) (hw : ‖w‖ < 1) : 1 - star a * w ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ ((mul_le_of_le_one_left (norm_nonneg w) ha).trans_lt hw).ne' <| by
    rw [← norm_star, ← norm_mul, ← h, norm_one]

private theorem mob_lt {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : ‖mob a w‖ < 1 := by
  rw [mob, norm_div, div_lt_one (norm_pos_iff.mpr (mob_den ha.le hw))]
  have hnsq : ‖1 - star a * w‖ ^ 2 - ‖w - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im,
      mul_re, mul_im, Complex.star_def, conj_re, conj_im]; ring
  nlinarith [mul_pos (show 0 < 1 - ‖a‖ ^ 2 by nlinarith [norm_nonneg a])
    (show 0 < 1 - ‖w‖ ^ 2 by nlinarith [norm_nonneg w]), norm_nonneg (w - a), norm_nonneg (1 - star a * w)]

private theorem mob_inv {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : mob a (mob (-a) w) = w := by
  have h1 : 1 + w * star a ≠ 0 := by
    rw [mul_comm]; simpa [sub_neg_eq_add] using mob_den (a := -a) (by simpa using ha.le) hw
  rw [mob, div_eq_iff (mob_den ha.le (mob_lt (by simpa) hw)), mob]
  simp only [sub_neg_eq_add, star_neg, neg_mul, mul_comm (star a) w]
  field_simp [h1]; ring

private theorem deriv_inv_mul {U V : Set ℂ} {φ ψ : ℂ → ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hφ : DifferentiableOn ℂ φ U) (hψ : DifferentiableOn ℂ ψ V) (hinv : InvOn ψ φ U V)
    (hmap : MapsTo φ U V) {z : ℂ} (hz : z ∈ U) : deriv ψ (φ z) * deriv φ z = 1 :=
  (((hψ.differentiableAt (hV.mem_nhds (hmap hz))).hasDerivAt.comp z
    (hφ.differentiableAt (hU.mem_nhds hz)).hasDerivAt).congr_of_eventuallyEq
      ((hU.eventually_mem hz).mono fun _ hw ↦ (hinv.1 hw).symm)).unique (hasDerivAt_id z)

private theorem hurwitz_ne_zero {ι : Type*} {U : Set ℂ} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hF : ∀ᶠ i in l, ∀ x ∈ U, F i x ≠ 0)
    (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hf : TendstoLocallyUniformlyOn F f l U) :
    EqOn f 0 U ∨ ∀ x ∈ U, f x ≠ 0 := by
  have hfd : DifferentiableOn ℂ f U := hf.differentiableOn hFd hUo
  rw [or_iff_not_imp_left]; intro hf₀ c hc hfc
  rcases (hfd.analyticAt (hUo.mem_nhds hc)).eventually_eq_zero_or_eventually_ne_zero with hfc₀ | hfc₀
  · exact hf₀ <| (hfd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hc hfc₀
  · obtain ⟨R, hR₀, hRU, hfR⟩ : ∃ R > 0, closedBall c R ⊆ U ∧ ∀ w ∈ sphere c R, f w ≠ 0 := by
      rw [eventually_nhdsWithin_iff] at hfc₀
      rcases Metric.nhds_basis_closedBall.eventually_iff.mp (hfc₀.and <| hUo.eventually_mem hc) with ⟨R, hR₀, hR⟩
      exact ⟨R, hR₀, fun _ hw ↦ (hR hw).2,
        fun _ hw ↦ (hR (sphere_subset_closedBall hw)).1 (ne_of_mem_sphere hw hR₀.ne')⟩
    obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere c R).exists_isMinOn ⟨c + R, by simp [abs_of_pos hR₀]⟩
      (hfd.continuousOn.mono (sphere_subset_closedBall.trans hRU)).norm
    have hm : 0 < ‖f w₀‖ := norm_pos_iff.mpr (hfR w₀ hw₀)
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).mp hf _ hRU (isCompact_closedBall c R))
      (‖f w₀‖ / 2) (half_pos hm)
    obtain ⟨i, ⟨hi₀, hiD⟩, hiU⟩ := ((hF.and hFd).and hunif).exists
    have hbd : ∀ w ∈ frontier (ball c R), ‖(F i w)⁻¹‖ ≤ (‖f w₀‖ / 2)⁻¹ := fun w hw ↦ by
      have hws := frontier_ball_subset_sphere hw
      rw [norm_inv]
      exact inv_anti₀ (half_pos hm) (by
        linarith [norm_sub_norm_le (f w) (F i w), show ‖f w₀‖ ≤ ‖f w‖ from hmin hws,
          show ‖f w - F i w‖ < ‖f w₀‖ / 2 by simpa only [dist_eq_norm] using hiU w (sphere_subset_closedBall hws)])
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (((hiD.inv hi₀).mono hRU).diffContOnCl_ball subset_rfl) hbd (subset_closure (mem_ball_self hR₀))
    exact ((inv_strictAnti₀ (norm_pos_iff.mpr (hi₀ c hc))
      (by simpa only [dist_eq_norm, hfc, zero_sub, norm_neg] using hiU c (mem_closedBall_self hR₀.le))).trans_le
      (by simpa using hmax)).false

private theorem exists_biholomorphic_unitBall {U : Set ℂ} (hUo : IsOpen U) (hbdd : Bornology.IsBounded U)
    (hUc : IsSimplyConnected U) :
    ∃ φ ψ : ℂ → ℂ,
      DifferentiableOn ℂ φ disk ∧ DifferentiableOn ℂ ψ U ∧
      BijOn φ disk U ∧ InvOn ψ φ disk U ∧
      (∀ z ∈ disk, deriv φ z ≠ 0) := by
  obtain ⟨x₀, hx₀⟩ := hUc.nonempty
  have hUp : IsPreconnected U := hUc.isPathConnected.isConnected.isPreconnected
  have ⟨ψ, hψ, hbij⟩ : ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ U ∧ BijOn ψ U disk := by
    set 𝔖 : Set (Set ℂ) := {K | K ⊆ U ∧ IsCompact K}
    set F : (ℂ →ᵤ[𝔖] ℂ) → (ℂ → ℂ) := fun f ↦ UniformOnFun.toFun _ f
    have hF {f : ℂ →ᵤ[𝔖] ℂ} {t} : TendstoLocallyUniformlyOn F (F f) (𝓝[t] f) U := by
      simpa [tendstoLocallyUniformlyOn_iff_forall_isCompact hUo,
        UniformOnFun.tendsto_iff_tendstoUniformlyOn, 𝔖] using
        (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto id (𝓝[t] f) (𝓝 f))
    set s : Set (ℂ →ᵤ[𝔖] ℂ) :=
      {f | MapsTo (F f) U disk ∧ InjOn (F f) U ∧ DifferentiableOn ℂ (F f) U ∧ F f x₀ = 0}
    have hsd : ∀ f ∈ s, DifferentiableOn ℂ (F f) U := fun _ hf ↦ hf.2.2.1
    obtain ⟨R, hR⟩ := hbdd.subset_ball x₀
    have hR₀ : 0 < R := by simpa using hR hx₀
    let f₁ := UniformOnFun.ofFun 𝔖 fun z : ℂ ↦ (z - x₀) / (R : ℂ)
    have hf₁ : f₁ ∈ s := ⟨fun z hz ↦ by
      simp only [F, f₁, UniformOnFun.toFun_ofFun, mem_disk_iff, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hR₀.le, div_lt_one hR₀, ← dist_eq_norm]
      exact mem_ball.mp (hR hz),
      fun _ _ _ _ hab ↦ by simpa [F, f₁, ofReal_ne_zero.mpr hR₀.ne'] using hab,
      by simp only [F, f₁, UniformOnFun.toFun_ofFun]; fun_prop, by simp [F, f₁]⟩
    have hcmpct := ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun _ ↦ And.right)
      (α := ℂ) (s := s) (F := F) .id
      (by
        rintro K ⟨hKU, -⟩ z hz
        obtain ⟨r, hr₀, hr⟩ := nhds_basis_ball.mem_iff.mp (hUo.mem_nhds <| hKU hz)
        refine (Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ⟨min r (r * ε / 2), by positivity, fun x hx i ↦ ?_⟩).equicontinuousWithinAt K
        rw [dist_comm]
        exact (dist_le_div_mul_dist_of_mapsTo_ball ((hsd _ i.2).mono hr) (fun w hw ↦
          (dist_le_norm_add_norm _ _).trans (by
            linarith [(mem_disk_iff _).mp (i.2.1 (hr hw)), (mem_disk_iff _).mp (i.2.1 (hr (mem_ball_self hr₀)))]))
          (lt_min_iff.mp hx).1 : _ ≤ (2 / r) * _).trans_lt <| (mul_lt_mul_of_pos_left (lt_min_iff.mp hx).2 (by positivity)).trans_eq (by field_simp [hr₀.ne']))
      (fun K hK x hx ↦ ⟨closedBall 0 1, isCompact_closedBall _ _, fun _ hi ↦
        ball_subset_closedBall <| hi.1 (hK.1 hx)⟩)
    have hcl : closure s ⊆
        {f | MapsTo (F f) U disk ∧ ((∃ C, EqOn (F f) (const ℂ C) U) ∨ InjOn (F f) U) ∧
          DifferentiableOn ℂ (F f) U ∧ F f x₀ = 0} := fun f hf ↦ by
      rw [mem_closure_iff_nhdsWithin_neBot] at hf
      have htend := hF (f := f) (t := s)
      have hdf : DifferentiableOn ℂ (F f) U := htend.differentiableOn (eventually_mem_nhdsWithin.mono hsd) hUo
      have hf_le : ∀ z ∈ U, ‖F f z‖ ≤ 1 := fun z hz ↦
        le_of_tendsto (htend.tendsto_at hz).norm <| eventually_mem_nhdsWithin.mono fun _ hg ↦
          ((mem_disk_iff _).mp (hg.1 hz)).le
      have hfx₀ : F f x₀ = 0 := tendsto_nhds_unique (htend.tendsto_at hx₀) <|
        tendsto_const_nhds.congr' <| eventually_mem_nhdsWithin.mono fun _ hg ↦ hg.2.2.2.symm
      refine ⟨?_, ?_, hdf, hfx₀⟩
      · by_contra hnb
        obtain ⟨z, hzU, hz⟩ : ∃ z ∈ U, 1 ≤ ‖F f z‖ := by simpa [MapsTo] using hnb
        have heq := eqOn_of_isPreconnected_of_isMaxOn_norm hUp hUo hdf hzU
          (fun y hy ↦ (hf_le y hy).trans hz) hx₀
        simp only [const_apply, hfx₀] at heq; norm_num [← heq] at hz
      · rw [or_iff_not_imp_left]; intro hfU x hx y hy hxy; by_contra! hne
        obtain ⟨r, hr₀, hrU, hry⟩ : ∃ r > 0, ball x r ⊆ U ∧ y ∉ ball x r := by
          simp_rw [← subset_compl_singleton_iff, ← subset_inter_iff, ← Metric.mem_nhds_iff]
          simp [hUo.mem_nhds hx, hne]
        exact hurwitz_ne_zero isOpen_ball (convex_ball x r).isPreconnected
          (eventually_mem_nhdsWithin.mono fun _ hg z hz ↦
            sub_ne_zero.mpr <| hg.2.1.ne_iff (hrU hz) hy |>.mpr (ne_of_mem_of_not_mem hz hry))
          (eventually_mem_nhdsWithin.mono fun _ hg ↦ (hg.2.2.1.mono hrU).sub_const _)
          ((htend.mono hrU).fun_sub ((htend.tendsto_at hy).tendstoUniformlyOn_const _).tendstoLocallyUniformlyOn)
          |>.resolve_left (fun heq ↦ hfU ⟨F f y,
            (hdf.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUp hx
              ((heq.eventuallyEq_of_mem (ball_mem_nhds _ hr₀)).mono fun _ hz ↦ sub_eq_zero.mp hz)⟩)
          x (by simpa) (by rwa [sub_eq_zero])
    have hcont : ContinuousOn (fun f ↦ ‖deriv (F f) x₀‖) (closure s) :=
      .mono (.norm fun _ _ ↦ (hF.deriv (eventually_mem_nhdsWithin.mono fun _ hg ↦ hg.2.2.1) hUo).tendsto_at hx₀) hcl
    rcases hcmpct.exists_isMaxOn ⟨f₁, subset_closure hf₁⟩ hcont with ⟨f₀, hf₀_mem, hf₀_max⟩
    have hdf₀_x₀ : 0 < ‖deriv (F f₀) x₀‖ := by
      have hd : HasDerivAt (F f₁) (1 / (R : ℂ)) x₀ := ((hasDerivAt_id x₀).sub_const x₀).div_const _
      exact lt_of_lt_of_le (by simp [hd.deriv, hR₀.ne']) (hf₀_max <| subset_closure hf₁)
    rcases hcl hf₀_mem with ⟨hf₀_mapsTo, hf₀_inj, hf₀_diff, hf₀_x₀⟩
    replace hf₀_inj : InjOn (F f₀) U := hf₀_inj.resolve_left fun ⟨C, hC⟩ ↦ by
      rw [(hC.eventuallyEq_of_mem (hUo.mem_nhds hx₀)).deriv_eq] at hdf₀_x₀
      unfold const at hdf₀_x₀; simp at hdf₀_x₀
    refine ⟨F f₀, hf₀_diff, ⟨hf₀_mapsTo, hf₀_inj, ?_⟩⟩
    by_contra! hsurj
    obtain ⟨c, hc1, hc⟩ : ∃ c ∈ disk, ∀ z ∈ U, F f₀ z ≠ c := by simpa [SurjOn, subset_def] using hsurj
    rw [mem_disk_iff] at hc1
    have hmob_inj {a : ℂ} (ha : ‖a‖ < 1) : InjOn (mob a) disk := fun u hu v hv huv ↦ by
      have hi {w : ℂ} (hw : w ∈ disk) : mob (-a) (mob a w) = w := by
        simpa [neg_neg] using mob_inv (a := -a) (by simpa) ((mem_disk_iff w).mp hw)
      rw [← hi hu, ← hi hv, huv]
    have hmob_hd {a : ℂ} (ha : ‖a‖ < 1) {p : ℂ → ℂ} {z p' : ℂ} (hpz : ‖p z‖ < 1) (hp : HasDerivAt p p' z) :
        HasDerivAt (fun w ↦ mob a (p w)) ((1 - (‖a‖ ^ 2 : ℝ)) / (1 - star a * p z) ^ 2 * p') z := by
      convert (hp.sub_const a).fun_div ((hp.const_mul (star a)).const_sub 1) (mob_den ha.le hpz) using 1
      · rfl
      · rw [show ((‖a‖ ^ 2 : ℝ) : ℂ) = star a * a by simpa [← starRingEnd_apply] using (conj_mul' a).symm]; ring
    let h (z : ℂ) : ℂ := mob c (F f₀ z)
    have hh_ne {z : ℂ} (hz : z ∈ U) : h z ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr (hc z hz)) (mob_den hc1.le ((mem_disk_iff _).mp (hf₀_mapsTo hz)))
    have hh_cont : ContinuousOn h U :=
      (hf₀_diff.continuousOn.sub continuousOn_const).div
        (continuousOn_const.sub (continuousOn_const.mul hf₀_diff.continuousOn))
        fun z hz ↦ mob_den hc1.le ((mem_disk_iff _).mp (hf₀_mapsTo hz))
    obtain ⟨g, hg_cont, hg_sq⟩ := Complex.exists_continuousOn_pow_eq hUc hUo hh_cont
      (by rintro ⟨z, hz, h0⟩; exact hh_ne hz h0) two_ne_zero
    have hg_lt {z : ℂ} (hz : z ∈ U) : ‖g z‖ < 1 := by
      rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← norm_pow, hg_sq z]
      exact mob_lt hc1 ((mem_disk_iff _).mp (hf₀_mapsTo hz))
    have hg_ne {z : ℂ} (hz : z ∈ U) : g z ≠ 0 := fun h0 ↦ hh_ne hz (by simpa [h0] using (hg_sq z).symm)
    have hdg {z : ℂ} (hz : z ∈ U) : HasDerivAt g
        ((1 - (‖c‖ ^ 2 : ℝ)) / (2 * g z * (1 - star c * F f₀ z) ^ 2) * deriv (F f₀) z) z := by
      convert (hasDerivAt_pow 2 (g z)).of_comp_left (hg_cont.continuousAt (hUo.mem_nhds hz))
        (hmob_hd hc1 ((mem_disk_iff _).mp (hf₀_mapsTo hz)) (hf₀_diff.hasDerivAt (hUo.mem_nhds hz)))
        (by simp [hg_ne hz]) (.of_forall hg_sq) using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hg_ne hz, mob_den hc1.le ((mem_disk_iff _).mp (hf₀_mapsTo hz))]
    let G (z : ℂ) : ℂ := mob (g x₀) (g z)
    have hGmap : MapsTo G U disk := fun z hz ↦ (mem_disk_iff _).mpr (mob_lt (hg_lt hx₀) (hg_lt hz))
    have hGinj : InjOn G U := fun a ha b hb hab ↦
      hf₀_inj ha hb (hmob_inj hc1 (hf₀_mapsTo ha) (hf₀_mapsTo hb) <| by
        change h a = h b; rw [← hg_sq a, ← hg_sq b, hmob_inj (hg_lt hx₀)
          ((mem_disk_iff _).mpr (hg_lt ha)) ((mem_disk_iff _).mpr (hg_lt hb)) hab])
    have hGdiff : DifferentiableOn ℂ G U := fun z hz ↦
      (hmob_hd (hg_lt hx₀) (hg_lt hz) (hdg hz)).differentiableAt.differentiableWithinAt
    have hGgt : ‖deriv (F f₀) x₀‖ < ‖deriv G x₀‖ := by
      set t := ‖g x₀‖ with ht_def; have ht0 : 0 < t := norm_pos_iff.mpr (hg_ne hx₀); have ht1 : t < 1 := hg_lt hx₀
      have hct : ‖c‖ = t ^ 2 := by
        rw [← norm_neg, ← show g x₀ ^ 2 = -c by simpa [h, mob, hf₀_x₀] using hg_sq x₀, norm_pow]
      have hcsq : 1 - star (g x₀) * g x₀ = ((1 - t ^ 2 : ℝ) : ℂ) := by
        simpa [← starRingEnd_apply] using conj_mul' (g x₀)
      rw [(hmob_hd ht1 ht1 (hdg hx₀)).deriv, hcsq, hf₀_x₀]
      simp only [mul_zero, sub_zero, ← ofReal_one, ← ofReal_sub, norm_mul, norm_div, norm_pow,
        Complex.norm_real, hct, ← ht_def, Real.norm_of_nonneg (show 0 ≤ 1 - t ^ 2 by nlinarith),
        Real.norm_of_nonneg (show 0 ≤ 1 - (t ^ 2) ^ 2 by nlinarith),
        Complex.norm_ofNat, norm_one, one_pow, mul_one]
      have h1t : 0 < 1 - t ^ 2 := by nlinarith
      have hfac : 1 < (1 - t ^ 2) / (1 - t ^ 2) ^ 2 * ((1 - (t ^ 2) ^ 2) / (2 * t)) := by
        field_simp [h1t.ne', ht0.ne']; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht1.ne)]
      nlinarith
    rw [isMaxOn_iff] at hf₀_max
    exact (hf₀_max (UniformOnFun.ofFun _ G) (subset_closure ⟨hGmap, hGinj, hGdiff, by simp [F, G, mob]⟩)).not_gt hGgt
  let φ := invFunOn ψ U
  have hinv : InvOn φ ψ U disk := hbij.invOn_invFunOn
  have hφbij : BijOn φ disk U := hbij.symm hinv.symm
  have hnc {x : ℂ} (hx : x ∈ U) : ¬∀ᶠ z in 𝓝 x, ψ z = ψ x := fun h ↦
    not_isOpen_singleton x <| isOpen_singleton_of_finite_mem_nhds x
      (by filter_upwards [h, hUo.eventually_mem hx] with z hz hzU; exact hinv.1.injOn hzU hx hz)
      (finite_singleton x)
  have hcont : ∀ y ∈ disk, ContinuousAt φ y := fun y hy ↦ by
    let x := φ y; have hx := hφbij.mapsTo hy
    have hopen : 𝓝 (ψ x) ≤ Filter.map ψ (𝓝 x) :=
      (hψ.analyticAt (hUo.mem_nhds hx)).eventually_constant_or_nhds_le_map_nhds.resolve_left (hnc hx)
    rw [hinv.2 hy] at hopen
    calc Filter.map φ (𝓝 y) ≤ Filter.map φ (Filter.map ψ (𝓝 x)) := Filter.map_mono hopen
      _ = Filter.map (φ ∘ ψ) (𝓝 x) := Filter.map_map
      _ ≤ 𝓝 x := tendsto_id.congr' <| (hUo.eventually_mem hx).mono fun _ hz ↦ (hinv.1 hz).symm
  have hφ : DifferentiableOn ℂ φ disk := fun y hy ↦ by
    let x := φ y; have hx := hφbij.mapsTo hy
    refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (hcont y hy)).differentiableAt.differentiableWithinAt
    have hcrit : ∀ᶠ z in 𝓝[≠] x, deriv ψ z ≠ 0 := by
      rcases ((hψ.analyticOnNhd hUo).deriv x hx).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
      · obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_ball.mem_iff.mp (hzero.and (hUo.eventually_mem hx))
        exact (hnc hx <| Eventually.mono (ball_mem_nhds x hr) fun _ hz ↦
          isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
            (hψ.mono fun _ hw ↦ (hrU hw).2) (fun _ hw ↦ (hrU hw).1) hz (mem_ball_self hr)).elim
      · exact hne
    rw [eventually_nhdsWithin_iff] at hcrit
    filter_upwards [((hcont y hy).tendsto.eventually hcrit).filter_mono nhdsWithin_le_nhds,
      (isOpen_ball.eventually_mem hy).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzB hzneq
    have hneq : φ z ≠ x := fun heq ↦ hzneq (show z = y by rw [← hinv.2 hzB, heq, hinv.2 hy])
    exact ((hψ.differentiableAt (hUo.mem_nhds (hφbij.mapsTo hzB))).hasDerivAt.of_local_left_inverse
      (hcont z hzB) (hz hneq) ((isOpen_ball.eventually_mem hzB).mono fun _ hw ↦ hinv.2 hw)).differentiableAt
  exact ⟨φ, ψ, hφ, hψ, hφbij, hinv.symm, fun z hz ↦
    right_ne_zero_of_mul_eq_one (deriv_inv_mul isOpen_ball hUo hφ hψ hinv.symm hφbij.mapsTo hz)⟩

private instance : IsFiniteMeasureOnCompacts area :=
  IsFiniteMeasureOnCompacts.smul volume ENNReal.ofReal_ne_top

private instance : Measure.IsOpenPosMeasure area :=
  Measure.isOpenPosMeasure_smul volume (by positivity)

/-! ### Holomorphic change of variables for normalized area -/

private theorem det_complex_deriv (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, normSq_eq_norm_sq]

private theorem hasFDerivWithinAt_of_diff {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) {w : ℂ} (hw : w ∈ U) :
    HasFDerivWithinAt φ ((ContinuousLinearMap.toSpanSingleton ℂ (deriv φ w)).restrictScalars ℝ) U w :=
  ((hφ.differentiableAt (hU.mem_nhds hw)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

private theorem area_lintegral_image_eq {U : Set ℂ} {φ : ℂ → ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hinj : InjOn φ U) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in φ '' U, g z ∂area =
      ∫⁻ w in U, ENNReal.ofReal (‖deriv φ w‖ ^ 2) * g (φ w) ∂area := by
  simp only [area, Measure.restrict_smul, lintegral_smul_measure]
  congr 1
  simpa only [det_complex_deriv, abs_sq] using
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU.measurableSet
      (fun _ hw ↦ hasFDerivWithinAt_of_diff hU hφ hw) hinj g

private theorem area_integral_image_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hinj : InjOn φ U)
    (g : ℂ → E) :
    ∫ z in φ '' U, g z ∂area = ∫ w in U, (‖deriv φ w‖ ^ 2 : ℝ) • g (φ w) ∂area := by
  simp only [area, Measure.restrict_smul, integral_smul_measure]
  congr 1
  simpa only [det_complex_deriv, abs_sq] using
    integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet
      (fun _ hw ↦ hasFDerivWithinAt_of_diff hU hφ hw) hinj g

/-! ### Reproducing property of the unit disk kernel and biholomorphic pullback -/

private theorem isBergmanKernel_disk : IsBergmanKernel disk kernel where
  holomorphic w hw :=
    (((differentiableOn_const 1).sub (differentiableOn_id.mul_const (star w))).inv
      fun z hz ↦ by
        simpa using mob_den (a := star z) (w := star w) (by simpa using ((mem_disk_iff z).mp hz).le)
          (by simpa using (mem_disk_iff w).mp hw)).pow 2
  hermitian _ _ _ _ := by simp [kernel, star_mul]
  squareIntegrable z hz :=
    MemLp.of_bound (μ := diskArea)
      (by rw [show kernel z = weightedKernel 0 z from funext fun _ ↦ (weightedKernel_zero _ _).symm]
          exact (continuousOn_weightedKernel 0 hz).aestronglyMeasurable (μ := area) measurableSet_disk)
      ((1 - ‖z‖)⁻¹ ^ 2)
      (ae_mem_disk.mono fun w hw ↦ by
        rw [show ‖kernel z w‖ = ‖1 - z * star w‖⁻¹ ^ 2 by simp [kernel]]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
          (inv_anti₀ (sub_pos.mpr ((mem_disk_iff z).mp hz)) (kernel_denominator_norm_lower z hw)) 2)
  reproduces f hf hfi z hz := by
    have hz1 : ‖z‖ < 1 := (mem_disk_iff z).mp hz
    let a (r : ℝ) : ℂ := (r : ℂ) ^ 2 * z
    have hmap : MapsTo a (Icc 0 1) disk := fun r hr ↦ by
      rw [mem_disk_iff, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) (by nlinarith [hr.1, hr.2])).trans_lt hz1
    let g w : ℂ := w * f w
    have hg : DifferentiableOn ℂ g disk := differentiableOn_id.mul hf
    have hcirc {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
        circleAverage (fun w ↦ kernel z w * f w) 0 r = deriv g (a r) := by
      have ha : a r ∈ ball 0 r := by
        simp only [a, mem_ball, dist_zero_right, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        nlinarith [hr.1, hr.2, norm_nonneg z]
      have hint : ∀ w ∈ sphere (0 : ℂ) r, (w - 0)⁻¹ • (kernel z w * f w) = ((w - a r) ^ 2)⁻¹ • g w := fun w hw ↦ by
        have hwNorm : ‖w‖ = r := by simpa [abs_of_pos hr.1] using hw
        have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hwNorm; linarith [hr.1]
        have hden : 1 - z * conj w = (w - a r) / w := (eq_div_iff hw0).mpr <| by
          have hwstar : w * conj w = (r : ℂ) ^ 2 := by simpa [hwNorm] using mul_conj' w
          dsimp [a]; linear_combination -z * hwstar
        simp only [sub_zero, smul_eq_mul, kernel, g, ← starRingEnd_apply]
        rw [hden]; field_simp [hw0, sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hw ha)]
      rw [circleAverage_eq_circleIntegral hr.1.ne', circleIntegral.integral_congr hr.1.le hint]
      exact two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable isOpen_ball
        (closedBall_subset_ball hr.2) hg ha
    have hderiv (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2 * f (a s)) ((2 * r) • deriv g (a r)) r := by
      have hfd := (hf.differentiableAt (isOpen_ball.mem_nhds (hmap hr))).hasDerivAt
      have hgd : deriv g (a r) = f (a r) + a r * deriv f (a r) := by
        simpa [g, Pi.mul_def] using ((hasDerivAt_id (a r)).mul hfd).deriv
      rw [hgd]
      convert ((((hasDerivAt_id' (r : ℂ)).pow 2).mul
        (hfd.comp (r : ℂ) (((hasDerivAt_id' (r : ℂ)).pow 2).mul_const z)))).comp_ofReal using 1
      · rfl
      · simp [a, real_smul]; ring
    have hcont : ContinuousOn (fun r : ℝ ↦ (2 * r) • deriv g (a r)) (Icc 0 1) :=
      (by fun_prop : ContinuousOn (fun r : ℝ ↦ 2 * r) (Icc 0 1)).smul
        ((hg.analyticOnNhd isOpen_ball).deriv.continuousOn.comp (by unfold a; fun_prop) hmap)
    have hint_k : Integrable (fun w ↦ kernel z w * f w) diskArea := by
      simpa using integrable_weightedKernel_mul (α := 0) (by norm_num)
        (by simpa using hfi.integrable (μ := diskArea) (by norm_num)) hz
    rw [show (∫ w, kernel z w * f w ∂area.restrict disk) = ∫ w, kernel z w * f w ∂diskArea from rfl,
      integral_diskArea_eq_circleAverage hint_k,
      setIntegral_congr_fun measurableSet_Ioo fun _ hr ↦ by rw [hcirc hr],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simpa [a] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hderiv r (by simpa [uIcc_of_le zero_le_one] using hr))
      (hcont.intervalIntegrable_of_Icc zero_le_one)

private theorem IsBergmanKernel.disk_coordinate_formula {Ω : Set ℂ} {K : ℂ → ℂ → ℂ}
    {φ ψ : ℂ → ℂ} (hK : IsBergmanKernel Ω K) (hΩ : IsOpen Ω)
    (hφ : DifferentiableOn ℂ φ disk) (hψ : DifferentiableOn ℂ ψ Ω)
    (hbij : BijOn φ disk Ω) (hinv : InvOn ψ φ disk Ω) :
    ∀ z ∈ disk, ∀ w ∈ disk, K (φ z) (φ w) = kernel z w / (deriv φ z * star (deriv φ w)) := by
  have hψbij : BijOn ψ Ω disk := hbij.symm hinv.symm
  have hd {u : ℂ} (hu : u ∈ disk) : deriv ψ (φ u) * deriv φ u = 1 :=
    deriv_inv_mul isOpen_ball hΩ hφ hψ hinv hbij.mapsTo hu
  have hcol {U : Set ℂ} {L : ℂ → ℂ → ℂ} (hL : IsBergmanKernel U L) (hUm : MeasurableSet U)
      {z : ℂ} (hz : z ∈ U) : MemLp (fun w ↦ L w z) 2 (area.restrict U) :=
    (memLp_congr_ae <| (ae_restrict_mem hUm).mono fun w hw ↦ (hL.hermitian w hw z hz).symm).mp
      (hL.squareIntegrable z hz).star
  have hmemLp {U V : Set ℂ} {g f : ℂ → ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
      (hgb : BijOn g U V) (hfc : ContinuousOn f V) (hfi : MemLp f 2 (area.restrict V)) :
      MemLp (fun w ↦ deriv g w * f (g w)) 2 (area.restrict U) := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      (((hg.analyticOnNhd hU).deriv.continuousOn.mul
        (hfc.comp hg.continuousOn hgb.mapsTo)).aestronglyMeasurable hU.measurableSet)).mpr ?_
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hfi
    rw [← hgb.image_eq, area_lintegral_image_eq hU hg hgb.injOn] at h
    exact (lintegral_congr fun w ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat,
        norm_mul, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _), mul_pow,
        ENNReal.ofReal_pow (norm_nonneg _)]).trans_lt h
  let P (z w : ℂ) : ℂ := deriv φ z * K (φ z) (φ w) * star (deriv φ w)
  have hP : IsBergmanKernel disk P := by
    refine ⟨fun w hw ↦ ((hφ.analyticOnNhd isOpen_ball).deriv.differentiableOn.mul
        ((hK.holomorphic (φ w) (hbij.mapsTo hw)).comp hφ hbij.mapsTo)).mul_const _,
      fun z hz w hw ↦ by
        simp only [P, star_mul, star_star, hK.hermitian (φ w) (hbij.mapsTo hw) (φ z) (hbij.mapsTo hz)]; ring,
      fun z hz ↦ (memLp_congr_ae <| (ae_restrict_mem isOpen_ball.measurableSet).mono fun w hw ↦ by
        simp only [Pi.star_apply, star_mul, P]
        rw [← hK.hermitian (φ z) (hbij.mapsTo hz) (φ w) (hbij.mapsTo hw)]; ring).mp
        ((hmemLp isOpen_ball hφ hbij (hK.holomorphic (φ z) (hbij.mapsTo hz)).continuousOn
          (hcol hK hΩ.measurableSet (hbij.mapsTo hz))).star.const_mul (deriv φ z)),
      fun f hf hfi z hz ↦ ?_⟩
    let F v := deriv ψ v * f (ψ v)
    have hrep := congrArg (deriv φ z * ·) <|
      hK.reproduces F ((hψ.analyticOnNhd hΩ).deriv.differentiableOn.mul (hf.comp hψ hψbij.mapsTo))
        (hmemLp hΩ hψ hψbij hf.continuousOn hfi) (φ z) (hbij.mapsTo hz)
    rw [← hbij.image_eq, area_integral_image_eq (U := disk) isOpen_ball hφ hbij.injOn, ← integral_const_mul] at hrep
    trans ∫ w in disk, deriv φ z * (‖deriv φ w‖ ^ 2 : ℝ) • (K (φ z) (φ w) * F (φ w)) ∂area
    · refine integral_congr_ae <| (ae_restrict_mem isOpen_ball.measurableSet).mono fun w hw ↦ ?_
      dsimp only [P, F]; rw [hinv.1 hw, real_smul, ofReal_pow, ← mul_conj']; simp only [starRingEnd_apply]
      linear_combination -(deriv φ z * K (φ z) (φ w) * star (deriv φ w) * f w) * hd hw
    · rw [hrep]; dsimp [F]; rw [hinv.1 hz]
      linear_combination f z * hd hz
  intro z hz w hw
  have huniq : P z w = kernel z w := by
    have h1 := isBergmanKernel_disk.reproduces (fun u ↦ P u w) (hP.holomorphic w hw)
      (hcol hP isOpen_ball.measurableSet hw) z hz
    have h2 := hP.reproduces (fun u ↦ kernel u z) (isBergmanKernel_disk.holomorphic z hz)
      (hcol isBergmanKernel_disk isOpen_ball.measurableSet hz) w hw
    rw [← h1, isBergmanKernel_disk.hermitian z hz w hw, ← h2, ← starRingEnd_apply, ← integral_conj]
    refine integral_congr_ae <| (ae_restrict_mem isOpen_ball.measurableSet).mono fun u hu ↦ ?_
    dsimp only; rw [map_mul, starRingEnd_apply, starRingEnd_apply,
      ← hP.hermitian u hu w hw, ← isBergmanKernel_disk.hermitian z hz u hu, mul_comm]
  exact (eq_div_iff (mul_ne_zero (right_ne_zero_of_mul_eq_one (hd hz))
    (star_ne_zero.mpr (right_ne_zero_of_mul_eq_one (hd hw))))).mpr (by
    dsimp [P] at huniq; rw [starRingEnd_apply] at huniq; linear_combination huniq)

/-! ### Universal lower bound and witness lemma -/

private theorem measure_univ_div_mass_le_weakTypeConstant
    {μ : Measure ℂ} {T : (ℂ → ℂ) → ℂ → ℝ≥0∞} {f : ℂ → ℂ}
    (hf : Integrable f μ) (hout : ∀ᵐ z ∂μ, 1 ≤ T f z) :
    μ univ / (∫⁻ z, ‖f z‖ₑ ∂μ) ≤ weakTypeConstant μ T := by
  refine le_sInf fun C hC ↦ ENNReal.div_le_of_le_mul <| ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ?_
  by_cases ha0 : a = 0; · simp [ha0]
  have hatop : a ≠ ⊤ := ne_top_of_lt ha
  have hlevel : {z | a < T f z} =ᵐ[μ] univ := hout.mono fun _ hz ↦ propext (iff_true_intro (ha.trans_le hz))
  have hb := hC f hf a.toReal (ENNReal.toReal_pos ha0 hatop)
  rwa [ENNReal.ofReal_toReal hatop, measure_congr hlevel] at hb

/-! ### Nondisk cancellation gap and disk similarity -/

private theorem one_lt_domainPositiveProjection_constant_of_not_disk {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconn : IsSimplyConnected Ω)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel Ω K)
    (hnd : ¬∃ c : ℂ, ∃ R : ℝ, 0 < R ∧ Ω = ball c R) :
    1 < weakTypeConstant (area.restrict Ω) (domainPositiveProjection Ω K) := by
  have : IsFiniteMeasure (area.restrict Ω) := isFiniteMeasure_restrict.mpr hbdd.measure_lt_top.ne
  obtain ⟨φ, ψ, hφ, hψ, hbij, hinv, hne⟩ := exists_biholomorphic_unitBall hΩ hbdd hconn
  let B := ball (0 : ℂ) (1 / 2); let B' := closedBall (0 : ℂ) (1 / 2); let D' := closedBall (0 : ℂ) 1
  let g ζ w := deriv φ w * kernel ζ w
  have hq : DifferentiableOn ℂ (deriv φ) disk := (hφ.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hden {ζ w : ℂ} (hζ : ‖ζ‖ ≤ 1) (hw : w ∈ disk) : 1 - ζ * star w ≠ 0 := by
    simpa using mob_den (a := star ζ) (w := star w) (by simpa) (by simpa using (mem_disk_iff w).mp hw)
  have hsub2 : B' ⊆ disk := closedBall_subset_ball (by norm_num)
  have hsub2o : B ⊆ disk := ball_subset_closedBall.trans hsub2
  have hprod : ContinuousOn (fun p : ℂ × ℂ ↦ g p.1 p.2) (D' ×ˢ B') :=
    (hq.continuousOn.comp continuous_snd.continuousOn fun _ hp ↦ hsub2 hp.2).mul
      (((continuousOn_const.sub (continuous_fst.continuousOn.mul continuous_snd.star.continuousOn)).inv₀
        fun p hp ↦ hden (by simpa [D'] using hp.1) (hsub2 hp.2)).pow 2)
  have : IsFiniteMeasure (area.restrict B) := isFiniteMeasure_restrict.mpr isBounded_ball.measure_lt_top.ne
  have hμ : ∀ᵐ w ∂area.restrict B, w ∈ B' := (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hw ↦ ball_subset_closedBall hw
  have hcontInt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : ℂ → ℂ → E}
      (hF : ContinuousOn (fun p : ℂ × ℂ ↦ F p.1 p.2) (D' ×ˢ B')) :
      ContinuousOn (fun ζ ↦ ∫ w in B, F ζ w ∂area) D' := by
    simpa only [one_smul] using continuousOn_integral_compact (isCompact_closedBall _ _)
      hμ (isCompact_closedBall _ _) (integrable_const (1 : ℝ)) hF
  let I ζ := ‖∫ w in B, g ζ w ∂area‖; let J ζ := ∫ w in B, ‖g ζ w‖ ∂area
  have hc_cont {ζ : ℂ} (hζ : ζ ∈ D') : ContinuousOn (g ζ) B' :=
    hprod.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hw ↦ ⟨hζ, hw⟩
  have hi {ζ : ℂ} (hζ : ζ ∈ D') : IntegrableOn (g ζ) B area :=
    ((hc_cont hζ).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hJpos {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : 0 < J ζ :=
    (integral_pos_iff_support_of_nonneg (fun _ ↦ norm_nonneg _) (hi (by simpa [D'] using hζ)).norm).mpr <|
      (measure_ball_pos area (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)).trans_le (by
        rw [← Measure.restrict_apply_self area B]
        exact measure_mono fun w hw ↦ norm_ne_zero_iff.mpr <|
          mul_ne_zero (hne w (hsub2o hw)) (pow_ne_zero 2 (inv_ne_zero (hden hζ (hsub2o hw)))))
  have hlt : ∀ ζ ∈ D', I ζ < J ζ := fun ζ hζ ↦ by
    have hζn : ‖ζ‖ ≤ 1 := by simpa [D'] using hζ
    refine lt_of_le_of_ne (norm_integral_le_integral_norm _) fun heq ↦ hnd ?_
    let c := ∫ w in B, g ζ w ∂area
    have hIne : c ≠ 0 := norm_pos_iff.mp (by dsimp [I] at heq; rw [heq]; exact hJpos hζn)
    have hphase : ∀ w ∈ B, (g ζ w / c).im = 0 :=
      Measure.eqOn_open_of_ae_eq
        (((integral_eq_iff_of_ae_le ((hi hζ).div_const c).re ((hi hζ).div_const c).norm
          (.of_forall fun _ ↦ re_le_norm _)).mp (by
            dsimp [I, J] at heq
            rw [integral_re ((hi hζ).div_const c), integral_div, div_self hIne]
            simp only [norm_div, integral_div]; rw [← heq, div_self (norm_ne_zero_iff.mpr hIne)]; rfl)).mono
          fun w hw ↦ abs_re_eq_norm.mp (by change (g ζ w / c).re = _ at hw; rw [hw, abs_of_nonneg (norm_nonneg _)]))
        isOpen_ball (continuous_im.comp_continuousOn (((hc_cont hζ).mono ball_subset_closedBall).div_const c)) continuousOn_const
    let G w := deriv φ w * (1 - star ζ * w) ^ 2 / c
    have hGd : DifferentiableOn ℂ G disk :=
      (hq.mul (((differentiableOn_const 1).sub ((differentiableOn_const (star ζ)).mul differentiableOn_id)).pow 2)).div_const c
    have hinner : ∀ w ∈ B, (G w).im = 0 := fun w hw ↦ by
      have hd := hden hζn (hsub2o hw)
      have hform : G w = (g ζ w / c) * (‖1 - ζ * star w‖ ^ 4 : ℝ) := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ofReal_pow, ofReal_pow, ← mul_conj']
        dsimp [G, g, kernel]; simp only [map_sub, map_one, map_mul, starRingEnd_self_apply, ← starRingEnd_apply] at hd ⊢
        field_simp [hd, hIne]
      rw [hform, mul_im, ofReal_im, hphase w hw]; ring
    obtain ⟨d, hd⟩ := ((hGd.analyticOnNhd isOpen_ball).mono hsub2o).eq_const_of_im_eq_const
      hinner isOpen_ball ⟨⟨0, mem_ball_self (by norm_num)⟩, (convex_ball 0 (1 / 2)).isPreconnected⟩
    have hall : EqOn G (fun _ ↦ d) disk :=
      (hGd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball (0 : ℂ) 1).isPreconnected (by simp [disk])
        ((isOpen_ball.eventually_mem (mem_ball_self (by norm_num))).mono fun _ hw ↦ hd _ hw)
    have hderiv : ∀ w ∈ disk, deriv φ w * (1 - star ζ * w) ^ 2 = deriv φ 0 := fun w hw ↦ by
      have hv := (hall hw).trans (hall (show (0 : ℂ) ∈ disk by simp [disk])).symm
      dsimp [G] at hv; simpa using (div_left_inj' hIne).mp hv
    let a := φ 0; let b := deriv φ 0; let H w := a + b * w / (1 - star ζ * w)
    have hb : b ≠ 0 := hne 0 (by simp)
    have hmob : ∀ w ∈ disk, φ w = H w := by
      have hH (w : ℂ) (hw : w ∈ disk) : HasDerivAt H (deriv φ w) w := by
        have hn := mob_den hζn ((mem_disk_iff w).mp hw)
        convert (((hasDerivAt_id' w).const_mul b).div
          ((hasDerivAt_const w 1).sub ((hasDerivAt_id' w).const_mul (star ζ))) hn).const_add a using 1
        simp only [Pi.sub_apply, (eq_div_iff (pow_ne_zero 2 hn)).mpr (hderiv w hw)]; ring
      intro w hw
      have heq' := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        (hφ.sub fun w hw ↦ (hH w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ by simpa using (((hφ w hw).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.sub (hH w hw)).deriv)
        hw (show (0 : ℂ) ∈ disk by simp [disk])
      exact sub_eq_zero.mp (by simpa [H, a] using heq')
    have him : Ω = H '' disk := hbij.image_eq.symm.trans (image_congr hmob)
    have hζlt : ‖ζ‖ < 1 := lt_of_le_of_ne hζn fun hζ1 ↦ by
      obtain ⟨M, hM0, hM⟩ := (him ▸ hbdd).exists_pos_norm_le
      have hζm : star ζ * ζ = 1 := by simpa [hζ1, ← starRingEnd_apply] using conj_mul' ζ
      have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
      let K := M + ‖a‖ + 1; let t := K / (K + ‖b‖)
      have hK : 0 < K := by dsimp [K]; positivity
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hw : (t : ℂ) * ζ ∈ disk := by simp [abs_of_nonneg ht0.le, hζ1, ht1]
      have h1t : 1 - star ζ * ((t : ℂ) * ζ) = ((1 - t : ℝ) : ℂ) := by
        rw [mul_left_comm, hζm, mul_one]; push_cast; ring
      have htr := (norm_sub_le (H ((t : ℂ) * ζ)) a).trans (add_le_add (hM _ ⟨_, hw, rfl⟩) le_rfl)
      rw [show H ((t : ℂ) * ζ) - a = b * ((t : ℂ) * ζ) / ((1 - t : ℝ) : ℂ) by dsimp only [H]; rw [add_sub_cancel_left, h1t],
        norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg (sub_nonneg.mpr ht1.le), hζ1, mul_one,
        div_le_iff₀ (sub_pos.mpr ht1)] at htr
      have heqK : ‖b‖ * t = K * (1 - t) := by dsimp [t]; field_simp [(by positivity : K + ‖b‖ ≠ 0)]; ring
      linarith [mul_lt_mul_of_pos_right (show M + ‖a‖ < K by dsimp [K]; linarith) (sub_pos.mpr ht1)]
    let d : ℝ := 1 - ‖ζ‖ ^ 2
    have hd : 0 < d := by dsimp [d]; nlinarith [norm_nonneg ζ]
    have hdc : (d : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
    have hζsq : (d : ℂ) = 1 - star ζ * ζ := by simpa [d, ← starRingEnd_apply] using (conj_mul' ζ).symm
    let c₀ := a + b * ζ / (d : ℂ)
    have hf {w : ℂ} (hw : w ∈ disk) : H w - c₀ = (b / (d : ℂ)) * mob ζ w := by
      have hn := mob_den hζlt.le ((mem_disk_iff w).mp hw); have hn' : 1 - w * star ζ ≠ 0 := by rwa [mul_comm]
      dsimp only [H, c₀, mob]; field_simp [hn, hn', hdc]; rw [hζsq]; ring
    refine ⟨c₀, ‖b‖ / d, div_pos (norm_pos_iff.mpr hb) hd, him.trans ?_⟩
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ball_iff_norm, hf hw, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le]
      exact mul_lt_of_lt_one_right (div_pos (norm_pos_iff.mpr hb) hd) (mob_lt hζlt ((mem_disk_iff w).mp hw))
    · intro hz
      let u := (z - c₀) / (b / (d : ℂ))
      have hu : ‖u‖ < 1 := by
        dsimp [u]; rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le,
          div_lt_one (div_pos (norm_pos_iff.mpr hb) hd)]; exact mem_ball_iff_norm.mp hz
      have hw : mob (-ζ) u ∈ disk := (mem_disk_iff _).mpr (mob_lt (by simpa using hζlt) hu)
      refine ⟨mob (-ζ) u, hw, sub_eq_zero.mp ?_⟩
      rw [show H (mob (-ζ) u) - z = (H (mob (-ζ) u) - c₀) - (z - c₀) by ring, hf hw, mob_inv hζlt hu]
      dsimp [u]; field_simp [hb, hdc]; ring
  have hIcont : ContinuousOn I D' := (hcontInt hprod).norm
  have hJcont : ContinuousOn J D' := hcontInt hprod.norm
  obtain ⟨ζ₀, hζ₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, by simp⟩
    (hIcont.div hJcont fun ζ hζ ↦ (hJpos (by simpa [D'] using hζ)).ne')
  let η : ℝ := 1 - I ζ₀ / J ζ₀
  have hη : 0 < η := sub_pos.mpr ((div_lt_one (hJpos (by simpa [D'] using hζ₀))).mpr (hlt ζ₀ hζ₀))
  have hη1 : η ≤ 1 := by linarith [div_nonneg (show 0 ≤ I ζ₀ from norm_nonneg _) (hJpos (by simpa [D'] using hζ₀)).le]
  have hgap_disk : ∀ z ∈ disk, I z ≤ (1 - η) * J z := fun z hz ↦ by
    have hbound := (div_le_iff₀ (hJpos ((mem_disk_iff z).mp hz).le)).mp (hmax (ball_subset_closedBall hz))
    dsimp [η]; dsimp only [Pi.div_apply] at hbound; linear_combination hbound
  let E := φ '' B
  have hEeq : E = Ω ∩ ψ ⁻¹' B := by
    ext w; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨hbij.mapsTo (hsub2o hu), by simpa [hinv.1 (hsub2o hu)] using hu⟩
    · rintro ⟨hwΩ, hψw⟩; exact ⟨ψ w, hψw, hinv.2 hwΩ⟩
  have hEopen : IsOpen E := hEeq ▸ hψ.continuousOn.isOpen_inter_preimage hΩ isOpen_ball
  have hEsub : E ⊆ Ω := hEeq ▸ inter_subset_left
  let μ := area.restrict Ω
  have hre : μ.restrict E = area.restrict E := by
    rw [Measure.restrict_restrict hEopen.measurableSet, inter_eq_left.mpr hEsub]
  have hEpos : μ E ≠ 0 := by
    rw [Measure.restrict_apply hEopen.measurableSet, inter_eq_left.mpr hEsub]
    exact (hEopen.measure_pos area ⟨φ 0, 0, mem_ball_self (by norm_num), rfl⟩).ne'
  let f w : ℂ := 1 - E.indicator (fun _ ↦ (η : ℂ)) w
  have hf : Integrable f μ := (integrable_const (1 : ℂ)).sub ((integrable_const (η : ℂ)).indicator hEopen.measurableSet)
  have hfn1 {w : ℂ} (hw : w ∈ E) : ‖f w‖ₑ = ENNReal.ofReal (1 - η) := by
    simp [f, hw, ← ofReal_one, ← ofReal_sub, ← ofReal_norm, Real.norm_of_nonneg (sub_nonneg.mpr hη1)]
  have hfn2 {w : ℂ} (hw : w ∉ E) : ‖f w‖ₑ = 1 := by simp [f, hw]
  have hmass : (∫⁻ z, ‖f z‖ₑ ∂μ) < μ univ := by
    rw [← lintegral_add_compl _ hEopen.measurableSet,
      setLIntegral_congr_fun hEopen.measurableSet fun _ ↦ hfn1,
      setLIntegral_congr_fun hEopen.measurableSet.compl fun _ ↦ hfn2,
      setLIntegral_const, setLIntegral_const, one_mul, ← measure_add_measure_compl hEopen.measurableSet]
    exact ENNReal.add_lt_add_right (measure_ne_top _ _)
      (by simpa only [one_mul] using
        ENNReal.mul_lt_mul_left hEpos (measure_ne_top _ _) (ENNReal.ofReal_lt_one.mpr (show 1 - η < 1 by linarith)))
  have hout : ∀ᵐ a ∂μ, 1 ≤ domainPositiveProjection Ω K f a := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with a ha
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn ha
    have hjac {w : ℂ} (hw : w ∈ disk) : (‖deriv φ w‖ ^ 2 : ℝ) • K (φ z) (φ w) = g z w / deriv φ z := by
      rw [hK.disk_coordinate_formula hΩ hφ hψ hbij hinv z hz w hw, real_smul, ofReal_pow, ← mul_conj']
      simp only [g, starRingEnd_apply]; field_simp [hne z hz, hne w hw, star_ne_zero.mpr (hne w hw)]
    have hIE : (∫ w in E, K (φ z) w ∂area) = (∫ w in B, g z w ∂area) / deriv φ z := by
      rw [area_integral_image_eq isOpen_ball (hφ.mono hsub2o) (hbij.injOn.mono hsub2o), ← integral_div]
      exact integral_congr_ae <| (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hw ↦ hjac (hsub2o hw)
    have hJE : (∫ w in E, ‖K (φ z) w‖ ∂area) = J z / ‖deriv φ z‖ := by
      rw [area_integral_image_eq isOpen_ball (hφ.mono hsub2o) (hbij.injOn.mono hsub2o), ← integral_div]
      exact integral_congr_ae <| (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hw ↦ by
        simpa only [norm_smul, Real.norm_eq_abs, abs_sq, norm_div, smul_eq_mul] using congrArg norm (hjac (hsub2o hw))
    have hgap : ‖∫ w in E, K (φ z) w ∂μ‖ ≤ (1 - η) * ∫ w in E, ‖K (φ z) w‖ ∂μ := by
      rw [hre, hIE, hJE, norm_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hgap_disk z hz) (norm_nonneg _)
    have hk : Integrable (K (φ z)) μ := (hK.squareIntegrable (φ z) ha).integrable (by norm_num)
    have h1 : (∫ w, K (φ z) w ∂μ) = 1 := by
      simpa using hK.reproduces (fun _ ↦ 1) (differentiableOn_const 1) (memLp_const 1) (φ z) ha
    have hsurp : 1 ≤ (1 - η) * (∫ w in E, ‖K (φ z) w‖ ∂μ) + ∫ w in Eᶜ, ‖K (φ z) w‖ ∂μ := by
      have htri := norm_add_le (∫ w in E, K (φ z) w ∂μ) (∫ w in Eᶜ, K (φ z) w ∂μ)
      rw [integral_add_compl hEopen.measurableSet hk, h1, norm_one] at htri
      linarith [norm_integral_le_integral_norm (μ := μ.restrict Eᶜ) (K (φ z))]
    have hof (s : Set ℂ) := ofReal_integral_eq_lintegral_ofReal (μ := μ.restrict s)
      hk.norm.integrableOn (.of_forall fun _ ↦ norm_nonneg _)
    rw [show domainPositiveProjection Ω K f (φ z) =
        ENNReal.ofReal ((1 - η) * (∫ w in E, ‖K (φ z) w‖ ∂μ) + ∫ w in Eᶜ, ‖K (φ z) w‖ ∂μ) by
      rw [domainPositiveProjection, ← lintegral_add_compl _ hEopen.measurableSet,
        setLIntegral_congr_fun hEopen.measurableSet fun _ hw ↦ by rw [hfn1 hw, mul_comm],
        setLIntegral_congr_fun hEopen.measurableSet.compl fun _ hw ↦ by rw [hfn2 hw, mul_one],
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hη1) (integral_nonneg fun _ ↦ norm_nonneg _))
          (integral_nonneg fun _ ↦ norm_nonneg _),
        ENNReal.ofReal_mul (sub_nonneg.mpr hη1), hof E, hof Eᶜ]]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hsurp
  exact ((ENNReal.lt_div_iff_mul_lt (.inr ENNReal.one_ne_top) (.inr one_ne_zero)).mpr
    (by simpa only [one_mul] using hmass)).trans_le (measure_univ_div_mass_le_weakTypeConstant hf hout)

/-- Among bounded simply connected domains, positive weak constant one characterizes disks. -/
theorem positive_constant_eq_one_iff_disk (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (hconnected : IsSimplyConnected Ω)
    (K : ℂ → ℂ → ℂ) (hK : IsBergmanKernel Ω K) :
    weakTypeConstant (area.restrict Ω) (domainPositiveProjection Ω K) = 1 ↔
      ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧ Ω = Metric.ball c R := by
  constructor
  · intro hc; by_contra hnd
    exact lt_irrefl 1 (hc ▸ one_lt_domainPositiveProjection_constant_of_not_disk hopen hbounded hconnected hK hnd)
  · rintro ⟨c, R, hR, rfl⟩
    have : IsFiniteMeasure (area.restrict (ball c R)) :=
      isFiniteMeasure_restrict.mpr isBounded_ball.measure_lt_top.ne
    refine le_antisymm (sInf_le fun f hf t ht ↦ ?_) ?_
    · let φ w : ℂ := c + (R : ℂ) * w; let ψ z : ℂ := (z - c) / (R : ℂ)
      have hRne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
      have hφ : DifferentiableOn ℂ φ disk := by fun_prop
      have hψ : DifferentiableOn ℂ ψ (ball c R) := by fun_prop
      have hder (w : ℂ) : deriv φ w = (R : ℂ) := by simp [φ]
      have hlr (w : ℂ) : ψ (φ w) = w := by simp [φ, ψ, hRne]
      have hrl (z : ℂ) : φ (ψ z) = z := by simp [φ, ψ, mul_div_cancel₀ _ hRne]
      have him : φ '' disk = ball c R := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩
          simpa [φ, mem_ball_iff_norm, Real.norm_of_nonneg hR.le, mul_lt_iff_lt_one_right hR] using (mem_disk_iff w).mp hw
        · intro hz
          exact ⟨ψ z, by
            simpa [ψ, mem_disk_iff, Real.norm_of_nonneg hR.le, div_lt_one hR] using mem_ball_iff_norm.mp hz, hrl z⟩
      have hinv : InvOn ψ φ disk (ball c R) := ⟨fun w _ ↦ hlr w, fun z _ ↦ hrl z⟩
      have hbij : BijOn φ disk (ball c R) := ⟨fun _ hw ↦ him ▸ mem_image_of_mem φ hw, hinv.1.injOn, him ▸ surjOn_image φ disk⟩
      let e : ℂ ≃ᵐ ℂ := ⟨⟨φ, ψ, hlr, hrl⟩, by change Measurable φ; fun_prop, by change Measurable ψ; fun_prop⟩
      have hμ : area.restrict (ball c R) = ENNReal.ofReal (R ^ 2) • Measure.map e diskArea := by
        ext S hS
        rw [Measure.smul_apply, smul_eq_mul, e.map_apply,
          show (area.restrict (ball c R)) S = ∫⁻ w in φ '' disk, S.indicator 1 w ∂area by
            rw [him]; exact (lintegral_indicator_one hS).symm,
          area_lintegral_image_eq (U := disk) isOpen_ball hφ hbij.injOn]
        simp only [hder, Complex.norm_real, Real.norm_of_nonneg hR.le]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator_one (e.measurable hS)]; rfl
      have hg : Integrable (fun w ↦ f (φ w)) diskArea :=
        e.measurableEmbedding.integrable_map_iff.mp <|
          (integrable_smul_measure (by positivity : ENNReal.ofReal (R ^ 2) ≠ 0) ENNReal.ofReal_ne_top).mp (hμ ▸ hf)
      have hproj {z : ℂ} (hz : z ∈ disk) :
          domainPositiveProjection (ball c R) K f (φ z) = positiveProjection (fun w ↦ f (φ w)) z := by
        rw [domainPositiveProjection, hμ, lintegral_smul_measure, e.measurableEmbedding.lintegral_map,
          smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr_ae <| ae_mem_disk.mono fun w hw ↦ ?_
        dsimp only; rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg R)]; congr 2
        rw [show e w = φ w from rfl, hK.disk_coordinate_formula isOpen_ball hφ hψ hbij hinv z hz w hw,
          hder, hder, norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hR.le]
        field_simp [hR.ne']
      have hlvl : diskArea (e ⁻¹' {z | ENNReal.ofReal t < domainPositiveProjection (ball c R) K f z}) =
          diskArea {w | ENNReal.ofReal t < positiveProjection (fun u ↦ f (φ u)) w} :=
        measure_congr <| ae_mem_disk.mono fun w hw ↦ by
          simp only [mem_preimage, mem_ofPred_eq]; rw [show e w = φ w from rfl, hproj hw]
      rw [hμ, Measure.smul_apply, smul_eq_mul, e.map_apply, hlvl, lintegral_smul_measure, e.measurableEmbedding.lintegral_map, one_mul, smul_eq_mul, ← mul_assoc,
        mul_comm (ENNReal.ofReal t), mul_assoc]
      exact mul_le_mul_right (by
        have h0 := isWeakTypeBound_weightedPositiveProjection (α := 0) (by norm_num) (fun w ↦ f (φ w)) (by simpa using hg) t ht
        simpa [e, gammaConstant] using h0) _
    · have hout : ∀ᵐ z ∂area.restrict (ball c R), 1 ≤ domainPositiveProjection (ball c R) K (fun _ ↦ 1) z := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
        have h1 : (∫ w, K z w ∂area.restrict (ball c R)) = 1 := by
          simpa using hK.reproduces (fun _ ↦ 1) (differentiableOn_const 1) (memLp_const 1) z hz
        have hn := enorm_integral_le_lintegral_enorm (μ := area.restrict (ball c R)) (fun w ↦ K z w)
        rw [h1] at hn; simpa [domainPositiveProjection, ← ofReal_norm] using hn
      simpa [ENNReal.div_self (measure_ball_pos area c hR).ne' (by simpa using measure_ne_top (area.restrict (ball c R)) univ)] using
        measure_univ_div_mass_le_weakTypeConstant (integrable_const (1 : ℂ)) hout

end BergmanWeakType
