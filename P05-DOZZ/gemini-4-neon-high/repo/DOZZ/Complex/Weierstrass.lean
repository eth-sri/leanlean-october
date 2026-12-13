/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Complex.Identity
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue

/-! # Finite-dimensional Weierstrass theorem -/

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open scoped Real

namespace DOZZ.Proofs

private lemma cauchy_deriv_bound {c : ℂ} {r M : ℝ} (hr : 0 < r)
    {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (Metric.ball c r))
    (hb : ∀ w ∈ Metric.sphere c r, ‖g w‖ ≤ M) :
    ‖deriv g c‖ ≤ M / r := by
  have hci := hg.deriv_eq_smul_circleIntegral hr
  have hnorm : ‖(2 * Real.pi * I : ℂ) • deriv g c‖ ≤ 2 * Real.pi * r * (M / r ^ 2) := by
    rw [← hci]
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun w hw => ?_
    have hwr : ‖w - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hwr, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (hb w hw) (sq_nonneg r)
  have h2pi : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [norm_smul, h2pi] at hnorm
  have hpi : 0 < 2 * Real.pi := by positivity
  have heq : 2 * Real.pi * r * (M / r ^ 2) = 2 * Real.pi * (M / r) := by field_simp [hr.ne']
  rw [heq] at hnorm
  exact le_of_mul_le_mul_left hnorm hpi

private lemma fderiv_eq_sum_pderiv {N : ℕ} {g : (Fin N → ℂ) → ℂ} {z : Fin N → ℂ}
    (hg : DifferentiableAt ℂ g z) :
    fderiv ℂ g z = ∑ i : Fin N, deriv (fun w => g (Function.update z i w)) (z i) •
      (ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ) := by
  ext v
  have hv : v = ∑ i : Fin N, v i • Pi.single i (1 : ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  congr 1
  have hu : HasDerivAt (Function.update z i) (Pi.single i (1 : ℂ)) (z i) := by
    convert (hasFDerivAt_update z (z i)).hasDerivAt using 1
    ext j; by_cases hj : j = i <;> simp [hj]
  have hg' : HasFDerivAt g (fderiv ℂ g z) (Function.update z i (z i)) := by simpa using hg.hasFDerivAt
  simpa [Function.comp_def] using (hg'.comp_hasDerivAt (z i) hu).deriv.symm

theorem norm_coordinate_proj_le_one {N : ℕ} (i : Fin N) :
    ‖(ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simpa using norm_le_pi_norm z i

/-- Proof of `DOZZ.differentiableOn_of_tendstoLocallyUniformlyOn_fin`: the locally uniform limit is
jointly holomorphic, with locally uniform convergence of its full complex Fréchet derivative. -/
theorem differentiableOn_of_tendstoLocallyUniformlyOn_fin {N : ℕ}
    (U : Set (Fin N → ℂ)) (hU : IsOpen U)
    (F : ℕ → (Fin N → ℂ) → ℂ) (f : (Fin N → ℂ) → ℂ)
    (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hlim : TendstoLocallyUniformlyOn F f atTop U) :
    DifferentiableOn ℂ f U ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℂ (F n)) (fderiv ℂ f) atTop U := by
  have hfcont : ContinuousOn f U := hlim.continuousOn (Eventually.of_forall fun n => (hF n).continuousOn).frequently
  let pd (g : (Fin N → ℂ) → ℂ) (i : Fin N) (z : Fin N → ℂ) : ℂ := deriv (fun w => g (Function.update z i w)) (z i)
  have hlocal : ∀ a ∈ U, ∃ r > 0, DifferentiableOn ℂ f (Metric.ball a r) ∧
      TendstoUniformlyOn (fun n => fderiv ℂ (F n)) (fderiv ℂ f) atTop (Metric.ball a r) := by
    intro a ha
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds ha)
    set r : ℝ := ε / 3
    have hr : 0 < r := by positivity
    have hKsub : Metric.closedBall a (2 * r) ⊆ U := fun z hz => hball (by
      rw [Metric.mem_ball]; exact (Metric.mem_closedBall.1 hz).trans_lt (by dsimp [r]; linarith))
    have hKcomp : IsCompact (Metric.closedBall a (2 * r)) := isCompact_closedBall a (2 * r)
    have hunif : TendstoUniformlyOn F f atTop (Metric.closedBall a (2 * r)) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKcomp).1 (hlim.mono hKsub)
    have hupd_mem : ∀ {z : Fin N → ℂ}, z ∈ Metric.ball a r → ∀ i w, w ∈ Metric.closedBall (z i) r →
        Function.update z i w ∈ Metric.closedBall a (2 * r) := fun {z} hz i w hw => by
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
      intro j; rw [Pi.sub_apply]; by_cases hj : j = i
      · subst hj
        have h1 : ‖w - z j‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        have h2 : ‖z j - a j‖ ≤ r := (norm_le_pi_norm (z - a) j).trans (by simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.1 hz).le)
        simpa [Function.update_self] using (show ‖w - a j‖ ≤ ‖w - z j‖ + ‖z j - a j‖ by
          simpa [sub_add_sub_cancel] using norm_add_le (w - z j) (z j - a j)).trans (by linarith)
      · rw [Function.update_of_ne hj]
        exact ((norm_le_pi_norm (z - a) j).trans (by simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.1 hz).le)).trans (by linarith)
    have hF_slice : ∀ n z, z ∈ Metric.ball a r → ∀ i,
        DiffContOnCl ℂ (fun w => F n (Function.update z i w)) (Metric.ball (z i) r) := fun n z hz i => by
      have hd : DifferentiableOn ℂ (fun w => F n (Function.update z i w)) (Metric.closedBall (z i) r) :=
        (hF n).comp (fun w _ => (hasFDerivAt_update z w).differentiableAt.differentiableWithinAt)
          fun w hw => hKsub (hupd_mem hz i w hw)
      exact (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl
    have hf_slice : ∀ z ∈ Metric.ball a r, ∀ i,
        DiffContOnCl ℂ (fun w => f (Function.update z i w)) (Metric.ball (z i) r) := fun z hz i => by
      have hupd_cont : Continuous (Function.update z i) := continuous_pi fun j => by
        by_cases hj : j = i
        · subst hj; simpa [Function.update_self] using continuous_id'
        · simp [Function.update_of_ne hj, continuous_const]
      have hcont_s : ContinuousOn (fun w => f (Function.update z i w)) (Metric.closedBall (z i) r) :=
        (hfcont.mono hKsub).comp hupd_cont.continuousOn fun w hw => hupd_mem hz i w hw
      have hlim_s : TendstoUniformlyOn (fun n w => F n (Function.update z i w))
          (fun w => f (Function.update z i w)) atTop (Metric.ball (z i) r) :=
        (hunif.comp (Function.update z i)).mono fun w hw => hupd_mem hz i w (Metric.ball_subset_closedBall hw)
      have hdiff_s : DifferentiableOn ℂ (fun w => f (Function.update z i w)) (Metric.ball (z i) r) :=
        hlim_s.tendstoLocallyUniformlyOn.differentiableOn
          (Eventually.of_forall fun n => (hF_slice n z hz i).differentiableOn) Metric.isOpen_ball
      exact ⟨hdiff_s, hcont_s.mono Metric.closure_ball_subset_closedBall⟩
    have hpd_cont : ∀ i, ContinuousOn (pd f i) (Metric.ball a r) := fun i => by
      have huc : UniformContinuousOn f (Metric.closedBall a (2 * r)) :=
        hKcomp.uniformContinuousOn_of_continuous (hfcont.mono hKsub)
      rw [Metric.continuousOn_iff]
      intro z hz η hη
      obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1 huc (r * η / 2) (by positivity)
      refine ⟨δ, hδ, fun z' hz' hzz' => ?_⟩
      let g : ℂ → ℂ := fun w => f (Function.update z i w) - f (Function.update z' i (w - z i + z' i))
      have hshift : Differentiable ℂ (fun w : ℂ => w - z i + z' i) := by fun_prop
      have hmap : MapsTo (fun w : ℂ => w - z i + z' i) (Metric.ball (z i) r) (Metric.ball (z' i) r) := fun w hw => by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hg : DiffContOnCl ℂ g (Metric.ball (z i) r) :=
        (hf_slice z hz i).sub ((hf_slice z' hz' i).comp ⟨hshift.differentiableOn, hshift.continuous.continuousOn⟩ hmap)
      have hderiv_g : deriv g (z i) = pd f i z - pd f i z' := by
        have hd1 : DifferentiableAt ℂ (fun w => f (Function.update z i w)) (z i) :=
          (hf_slice z hz i).differentiableAt Metric.isOpen_ball (Metric.mem_ball_self hr)
        have hd2 : DifferentiableAt ℂ (fun w => f (Function.update z' i w)) (z i - z i + z' i) := by
          simpa using (hf_slice z' hz' i).differentiableAt Metric.isOpen_ball (Metric.mem_ball_self hr)
        have h1 : HasDerivAt (fun w : ℂ => w - z i + z' i) 1 (z i) := by
          simpa using ((hasDerivAt_id (z i)).sub_const (z i)).add_const (z' i)
        change deriv (fun w => f (Function.update z i w) - ((fun u => f (Function.update z' i u)) ∘ fun w => w - z i + z' i) w) (z i) = _
        rw [deriv_fun_sub hd1 (hd2.comp (z i) h1.differentiableAt),
          deriv_comp (z i) hd2 h1.differentiableAt, h1.deriv, mul_one]
        simp [pd]
      have hbd : ∀ w ∈ Metric.sphere (z i) r, ‖g w‖ ≤ r * η / 2 := fun w hw => by
        have hws : ‖w - z i‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
        have h1 : Function.update z i w ∈ Metric.closedBall a (2 * r) := hupd_mem hz i w (Metric.sphere_subset_closedBall hw)
        have h2 : Function.update z' i (w - z i + z' i) ∈ Metric.closedBall a (2 * r) :=
          hupd_mem hz' i _ (by rw [Metric.mem_closedBall, dist_eq_norm]; simp [hws])
        have hdist : dist (Function.update z i w) (Function.update z' i (w - z i + z' i)) = dist z z' := by
          rw [dist_eq_norm, dist_eq_norm]; congr 1; funext j; by_cases hj : j = i <;> [subst hj; simp [Function.update_of_ne hj]]
          simp [sub_eq_add_neg]; ring
        exact (by simpa [g, dist_eq_norm] using hδf _ h1 _ h2 (by rw [hdist, dist_comm]; exact hzz') : ‖g w‖ < r * η / 2).le
      have hcb := cauchy_deriv_bound hr hg hbd
      rw [hderiv_g, show r * η / 2 / r = η / 2 by field_simp [hr.ne'], ← dist_eq_norm, dist_comm] at hcb
      exact hcb.trans_lt (half_lt_self hη)
    have hf_hasFDeriv : ∀ z ∈ Metric.ball a r,
        HasFDerivAt f (∑ i : Fin N, pd f i z • (ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ)) z := by
      intro z hz
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hnhds : ∀ᶠ y in 𝓝 z, y ∈ Metric.ball a r ∧ ∀ i : Fin N, ‖pd f i y - pd f i z‖ ≤ c / ((N : ℝ) + 1) :=
        Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hz) (Filter.eventually_all.2 fun i => by
          have hci := (hpd_cont i z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)
          filter_upwards [hci.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < c / ((N : ℝ) + 1)))] with y hy
          simpa [Metric.mem_ball, dist_eq_norm] using hy.le)
      obtain ⟨δ, hδ, hδy⟩ := Metric.mem_nhds_iff.1 hnhds
      filter_upwards [Metric.ball_mem_nhds (0 : Fin N → ℂ) hδ] with h hh
      have hhδ : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hh
      let y (k : ℕ) : Fin N → ℂ := fun j => if j.1 < k then z j + h j else z j
      have hstep : ∀ i : Fin N, ‖f (y (i.1 + 1)) - f (y i.1) - pd f i z * h i‖ ≤ c / ((N : ℝ) + 1) * ‖h‖ := fun i => by
        let γ : ℝ → ℂ := fun t => z i + (t : ℂ) * h i
        let φ : ℝ → ℂ := fun t => f (Function.update (y i.1) i (γ t)) - pd f i z * γ t
        have hmem : ∀ t ∈ Icc (0 : ℝ) 1, Function.update (y i.1) i (γ t) ∈ Metric.ball z δ := fun t ht => by
          rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
          intro j; rw [Pi.sub_apply]; by_cases hj : j = i
          · subst hj
            simp only [Function.update_self, γ, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg ht.1]
            exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt ((norm_le_pi_norm h j).trans_lt hhδ)
          · simp only [Function.update_of_ne hj, y]
            split_ifs
            · simpa using (norm_le_pi_norm h j).trans_lt hhδ
            · simpa using hδ
        have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivAt φ ((pd f i (Function.update (y i.1) i (γ t)) - pd f i z) * h i) t := fun t ht => by
          have hyt := (hδy (hmem t ht)).1
          have hγc : HasDerivAt (fun s : ℂ => z i + s * h i) (h i) (t : ℂ) := by
            simpa using ((hasDerivAt_id (t : ℂ)).mul_const (h i)).const_add (z i)
          have hfd : HasDerivAt (fun w => f (Function.update (y i.1) i w))
              (pd f i (Function.update (y i.1) i (γ t))) (γ t) := by
            have hd := (hf_slice (Function.update (y i.1) i (γ t)) hyt i).differentiableAt Metric.isOpen_ball (Metric.mem_ball_self hr)
            simpa [pd, Function.update_idem, Function.update_self] using hd.hasDerivAt
          have hcomb := ((hfd.comp (t : ℂ) hγc).sub (hγc.const_mul (pd f i z))).comp_ofReal
          simpa [φ, γ, Function.comp_def, sub_mul] using hcomb
        have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hderiv t ht).differentiableAt)
          (fun t ht => by
            rw [(hderiv t ht).deriv, norm_mul]
            exact mul_le_mul ((hδy (hmem t ht)).2 i) (norm_le_pi_norm h i) (norm_nonneg _) (by positivity))
          (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
        have hφ1 : Function.update (y i.1) i (γ 1) = y (i.1 + 1) := by
          funext j; by_cases hj : j = i
          · subst hj; simp [y, γ]
          · have hne : j.1 ≠ i.1 := fun h => hj (Fin.ext h)
            simp [Function.update_of_ne hj, y, le_iff_lt_or_eq, hne]
        have hφ0 : Function.update (y i.1) i (γ 0) = y i.1 := by
          funext j; by_cases hj : j = i
          · subst hj; simp [y, γ]
          · simp [Function.update_of_ne hj]
        have hsub : φ 1 - φ 0 = f (y (i.1 + 1)) - f (y i.1) - pd f i z * h i := by
          dsimp only [φ]; rw [hφ1, hφ0]; simp only [γ, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]; ring
        simpa [hsub] using hmv
      have htele : f (z + h) - f z - (∑ i : Fin N, pd f i z • (ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ)) h =
          ∑ i : Fin N, (f (y (i.1 + 1)) - f (y i.1) - pd f i z * h i) := by
        rw [sum_apply, Finset.sum_sub_distrib,
          show (∑ i : Fin N, (f (y (i.1 + 1)) - f (y i.1))) = f (y N) - f (y 0) from by
            rw [Fin.sum_univ_eq_sum_range (fun k => f (y (k + 1)) - f (y k)), Finset.sum_range_sub (fun k => f (y k))]]
        have hy0 : y 0 = z := by funext j; simp [y]
        have hyN : y N = z + h := by funext j; simp [y, j.2]
        rw [hy0, hyN]
        simp [ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [htele]
      calc ‖∑ i : Fin N, (f (y (i.1 + 1)) - f (y i.1) - pd f i z * h i)‖
          ≤ ∑ i : Fin N, ‖f (y (i.1 + 1)) - f (y i.1) - pd f i z * h i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, c / ((N : ℝ) + 1) * ‖h‖ := Finset.sum_le_sum fun i _ => hstep i
        _ = ((N : ℝ) / ((N : ℝ) + 1)) * (c * ‖h‖) := by simp; ring
        _ ≤ 1 * (c * ‖h‖) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
        _ = c * ‖h‖ := one_mul _
    refine ⟨r, hr, fun z hz => (hf_hasFDeriv z hz).differentiableAt.differentiableWithinAt, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (r * η / ((N : ℝ) + 1)) (by positivity)] with n hn z hz
    have hFn_at : DifferentiableAt ℂ (F n) z := (hF n).differentiableAt (hU.mem_nhds (hKsub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))))
    rw [dist_eq_norm, norm_sub_rev, fderiv_eq_sum_pderiv hFn_at, (hf_hasFDeriv z hz).fderiv, ← Finset.sum_sub_distrib]
    have hpi : ∀ i : Fin N, ‖pd (F n) i z - pd f i z‖ ≤ η / ((N : ℝ) + 1) := fun i => by
      have hg : DiffContOnCl ℂ (fun w => F n (Function.update z i w) - f (Function.update z i w)) (Metric.ball (z i) r) :=
        (hF_slice n z hz i).sub (hf_slice z hz i)
      have hdg : deriv (fun w => F n (Function.update z i w) - f (Function.update z i w)) (z i) = pd (F n) i z - pd f i z :=
        (((hF_slice n z hz i).differentiableAt Metric.isOpen_ball (Metric.mem_ball_self hr)).hasDerivAt.sub
          ((hf_slice z hz i).differentiableAt Metric.isOpen_ball (Metric.mem_ball_self hr)).hasDerivAt).deriv
      have hcb := cauchy_deriv_bound (M := r * η / ((N : ℝ) + 1)) hr hg fun w hw => by
        have hlt := hn _ (hupd_mem hz i w (Metric.sphere_subset_closedBall hw))
        simpa [dist_eq_norm, norm_sub_rev] using hlt.le
      rwa [hdg, show r * η / ((N : ℝ) + 1) / r = η / ((N : ℝ) + 1) by field_simp [hr.ne']] at hcb
    calc ‖∑ i : Fin N, (pd (F n) i z • (ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ) -
            pd f i z • ContinuousLinearMap.proj i)‖
        ≤ ∑ i : Fin N, ‖(pd (F n) i z - pd f i z) • (ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq (congrArg norm (by ext x; simp [sub_mul])))
      _ ≤ ∑ _i : Fin N, η / ((N : ℝ) + 1) := Finset.sum_le_sum fun i _ => by
          rw [norm_smul]
          exact (mul_le_mul (hpi i) (norm_coordinate_proj_le_one i) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      _ = (N : ℝ) / ((N : ℝ) + 1) * η := by simp; ring
      _ < 1 * η := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 (by linarith)) hη
      _ = η := one_mul _
  exact ⟨fun a ha => by
      obtain ⟨r, hr, hd, _⟩ := hlocal a ha
      exact (hd.differentiableAt (Metric.ball_mem_nhds a hr)).differentiableWithinAt,
    by rw [Metric.tendstoLocallyUniformlyOn_iff]; intro ε hε a ha
       obtain ⟨r, hr, _, hder⟩ := hlocal a ha
       exact ⟨Metric.ball a r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hr),
         Metric.tendstoUniformlyOn_iff.1 hder ε hε⟩⟩

end DOZZ.Proofs
