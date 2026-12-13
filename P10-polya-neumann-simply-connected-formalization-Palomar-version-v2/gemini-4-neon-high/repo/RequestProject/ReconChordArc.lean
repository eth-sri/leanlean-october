module

public import RequestProject.ReconBasic
public import RequestProject.BoundaryChart
public import RequestProject.ArcLength

/-!
# Lipschitz extension of boundary traces
-/

@[expose] public section

open MeasureTheory Set Filter Metric Topology
open scoped ComplexConjugate Real

noncomputable section

namespace PolyaNeumann

/-- Every closed Lipschitz function on `[0, 2π]` is the trace along `γ` of a Lipschitz compactly
supported function on `ℂ`. -/
theorem exists_lipschitz_extension_of_trace {Ω : Set ℂ} (hL : IsLipschitzDomain Ω) {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) {h : ℝ → ℂ}
    {K : NNReal} (hK : LipschitzOnWith K h (Icc 0 (2 * π))) (hper : h (2 * π) = h 0) :
    ∃ V : ℂ → ℂ, (∃ K' : NNReal, LipschitzWith K' V) ∧ HasCompactSupport V ∧
      ∀ θ ∈ Icc 0 (2 * π), V (γ θ) = h θ := by
  classical
  obtain ⟨Kγ, hKγ⟩ := hγ.lipschitz; obtain ⟨c0, hc0, hspeed⟩ := hγ.const_speed
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hmem (s : ℝ) : γ s ∈ frontier Ω := by
    have hm := toIcoMod_mem_Ico h2π 0 s
    rw [← show γ (toIcoMod h2π 0 s) = γ s by rw [toIcoMod, hγ.periodic.sub_zsmul_eq], ← hγ.image]
    exact mem_image_of_mem γ (Ico_subset_Icc_self (by simpa using hm))
  have heq_of {s s' : ℝ} (hss : |s - s'| < 2 * π) (he : γ s = γ s') : s = s' := by
    have e1 (u : ℝ) : γ (toIcoMod h2π 0 u) = γ u := by rw [toIcoMod, hγ.periodic.sub_zsmul_eq]
    obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod h2π).mp (hγ.injOn (by simpa using toIcoMod_mem_Ico h2π 0 s)
      (by simpa using toIcoMod_mem_Ico h2π 0 s') (by rw [e1, e1, he]))
    rw [zsmul_eq_mul] at hn
    have hn0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast (show |(n : ℝ)| < 1 by
      have : |(n : ℝ) * (2 * π)| < 2 * π := by rw [← hn, abs_sub_comm]; exact hss
      rw [abs_mul, abs_of_pos h2π] at this; nlinarith))
    simp [hn0] at hn; linarith
  -- Local chord-arc bound in a boundary chart
  have hloc (θ₀ : ℝ) : ∃ ε > 0, ∃ c1 > 0, ∀ s ∈ Ioo (θ₀ - ε) (θ₀ + ε), ∀ s' ∈ Ioo (θ₀ - ε) (θ₀ + ε),
      c1 * |s - s'| ≤ ‖γ s - γ s'‖ := by
    obtain ⟨c, r, hh, Kc, f, hch⟩ := hL.exists_chart (hmem θ₀)
    obtain ⟨ε0, hε0, hball⟩ := Metric.mem_nhds_iff.mp ((hKγ.continuous.continuousAt (x := θ₀)).preimage_mem_nhds
      ((isOpen_chartBox (γ θ₀) c r hh).mem_nhds ⟨by simp [hch.2.1], by simp [hch.2.2.1]⟩))
    set ε := min ε0 (π / 2); set U := Ioo (θ₀ - ε) (θ₀ + ε)
    have hε : 0 < ε := lt_min hε0 (by positivity)
    have hε1 : ε ≤ ε0 := min_le_left _ _; have hε2 : ε ≤ π / 2 := min_le_right _ _
    have hU {s : ℝ} (hs : s ∈ U) : γ s ∈ chartBox (γ θ₀) c r hh := hball (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hε1])
    have hcone (s : ℝ) (hs : s ∈ U) (s' : ℝ) (hs' : s' ∈ U) : ‖γ s - γ s'‖ ≤ (1 + Kc) * |(c * (γ s - γ s')).re| := by
      have := norm_sub_le_of_frontier hL.1.1 hch (hmem s) (hmem s') (hU hs) (hU hs')
      rwa [show (c * (γ s - γ θ₀)).re - (c * (γ s' - γ θ₀)).re = (c * (γ s - γ s')).re by simp only [mul_sub, Complex.sub_re]; ring] at this
    have hinj : InjOn (fun s => (c * γ s).re) U := fun s hs s' hs' he => heq_of
      (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2, min_le_right ε0 (π / 2), Real.pi_pos])
      (eq_of_frontier_of_re_eq hL.1.1 hch (hmem s) (hmem s') (hU hs) (hU hs') (by simp only [mul_sub, Complex.sub_re]; exact congrArg (· - _) he))
    have key (c' : ℂ) (hc' : ‖c'‖ = 1) (hco : ∀ s ∈ U, ∀ s' ∈ U, ‖γ s - γ s'‖ ≤ (1 + Kc) * |(c' * (γ s - γ s')).re|)
        (hmono : StrictMonoOn (fun s => (c' * γ s).re) U) : ∀ s ∈ U, ∀ s' ∈ U, c0 / (1 + Kc) * |s - s'| ≤ ‖γ s - γ s'‖ := by
      have hK1 : (0 : ℝ) < 1 + Kc := by positivity
      have hcre : Continuous fun v : ℂ => (c' * v).re := Complex.continuous_re.comp (continuous_const.mul continuous_id)
      have hle_cone {s s' : ℝ} (hs : s ∈ U) (hs' : s' ∈ U) (hss : s ≤ s') : c0 / (1 + Kc) * (s' - s) ≤ (c' * (γ s' - γ s)).re := by
        have hae : ∀ᵐ u, u ∈ U → c0 / (1 + Kc) ≤ (c' * deriv γ u).re := by
          filter_upwards [hKγ.ae_differentiableAt, hspeed] with u hd hsp hu
          have ht := hd.hasDerivAt.tendsto_slope_zero
          have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), u + t ∈ U := by
            have : Tendsto (fun t : ℝ => u + t) (𝓝 0) (𝓝 u) := by simpa using (continuous_const_add u).tendsto (0 : ℝ)
            exact nhdsWithin_le_nhds (this (isOpen_Ioo.mem_nhds hu))
          have h1 : ‖deriv γ u‖ ≤ (1 + Kc) * |(c' * deriv γ u).re| := (isClosed_le continuous_norm (continuous_const.mul hcre.abs)).mem_of_tendsto ht (by
            filter_upwards [hev] with t ht1
            show ‖t⁻¹ • (γ (u + t) - γ u)‖ ≤ (1 + Kc) * |(c' * (t⁻¹ • (γ (u + t) - γ u))).re|
            rw [norm_smul, Complex.real_smul, mul_left_comm, Complex.re_ofReal_mul, abs_mul, Real.norm_eq_abs]
            linarith [mul_le_mul_of_nonneg_left (hco _ ht1 u hu) (abs_nonneg t⁻¹)])
          have h2 : 0 ≤ (c' * deriv γ u).re := (isClosed_le continuous_const hcre).mem_of_tendsto ht (by
            filter_upwards [hev, self_mem_nhdsWithin] with t ht1 ht0
            show 0 ≤ (c' * (t⁻¹ • (γ (u + t) - γ u))).re
            rw [Complex.real_smul, mul_left_comm, Complex.re_ofReal_mul, mul_sub, Complex.sub_re]
            rcases lt_or_gt_of_ne (show t ≠ 0 from ht0) with hneg | hpos
            · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hneg.le) (by linarith [hmono ht1 hu (by linarith)])
            · exact mul_nonneg (inv_nonneg.mpr hpos.le) (by linarith [hmono hu ht1 (by linarith)]))
          rw [hsp, abs_of_nonneg h2] at h1; rw [div_le_iff₀ hK1]; linarith
        have hd_i : IntervalIntegrable (fun u => (c' * deriv γ u).re) volume s s' :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hss).mpr (Measure.integrableOn_of_bounded (M := ‖c'‖ * Kγ) measure_Ioc_lt_top.ne
            (Complex.measurable_re.comp ((measurable_deriv γ).const_mul c')).aestronglyMeasurable
            (Eventually.of_forall fun u => (Complex.abs_re_le_norm _).trans (by rw [norm_mul]; gcongr; exact norm_deriv_le_of_lipschitz hKγ)))
        have hftc : (c' * (γ s' - γ s)).re = ∫ u in s..s', (c' * deriv γ u).re := by
          rw [← integral_deriv_of_lipschitz hKγ s s', ← intervalIntegral.integral_const_mul]
          simpa using (Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) hss).mpr
            (Measure.integrableOn_of_bounded (μ := volume) (M := Kγ) measure_Ioc_lt_top.ne (measurable_deriv γ).aestronglyMeasurable
              (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hKγ))).const_mul c')).symm
        rw [hftc, ← show ∫ _ in s..s', c0 / (1 + Kc) = c0 / (1 + Kc) * (s' - s) by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
        refine intervalIntegral.integral_mono_ae_restrict hss intervalIntegrable_const hd_i ?_
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hae] with u hu hu'; exact hu ⟨by linarith [hs.1, hu'.1], by linarith [hs'.2, hu'.2]⟩
      intro s hs s' hs'
      have hre (w : ℂ) : (c' * w).re ≤ ‖w‖ := (Complex.re_le_norm _).trans (by rw [norm_mul, hc', one_mul])
      rcases le_total s s' with hle | hle
      · rw [abs_sub_comm, abs_of_nonneg (by linarith), norm_sub_rev]; exact (hle_cone hs hs' hle).trans (hre _)
      · rw [abs_of_nonneg (by linarith)]; exact (hle_cone hs' hs hle).trans (hre _)
    refine ⟨ε, hε, c0 / (1 + Kc), by positivity, ?_⟩
    rcases (Complex.continuous_re.comp (continuous_const.mul hKγ.continuous)).continuousOn.strictMonoOn_of_injOn_Ioo (by linarith) hinj with hm | hm
    · exact key c hch.1 hcone hm
    · exact key (-c) (by rw [norm_neg, hch.1]) (fun s hs s' hs' => by rw [neg_mul, Complex.neg_re, abs_neg]; exact hcone s hs s' hs')
        (fun s hs s' hs' hlt => by simp only [neg_mul, Complex.neg_re, neg_lt_neg_iff]; exact hm hs hs' hlt)
  -- Globalize chord-arc bound by compactness
  let cd (θ θ' : ℝ) : ℝ := min |θ - θ'| (2 * π - |θ - θ'|)
  obtain ⟨c, hc, hca⟩ : ∃ c > 0, ∀ θ ∈ Icc 0 (2 * π), ∀ θ' ∈ Icc 0 (2 * π), c * cd θ θ' ≤ ‖γ θ - γ θ'‖ := by
    choose ε hε c1 hc1 hloc using hloc
    let U (θ₀ : ℝ) := Ioo (θ₀ - ε θ₀) (θ₀ + ε θ₀)
    obtain ⟨t, -, hcov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).elim_nhds_subcover U (fun x _ => Ioo_mem_nhds (by linarith [hε x]) (by linarith [hε x]))
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc (c := fun i : t => U i) (fun i : t => isOpen_Ioo) (fun x hx => by obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hcov hx); exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩)
    have htne : t.Nonempty := by obtain ⟨i, -⟩ := hleb 0 ⟨le_rfl, h2π.le⟩; exact ⟨i, i.2⟩
    set cmin := t.inf' htne c1; have hcmin0 : 0 < cmin := (Finset.lt_inf'_iff _).mpr fun i _ => hc1 i
    have hnear {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * π)) {θ'' : ℝ} (hθ'' : |θ - θ''| < δ) : cmin * |θ - θ''| ≤ ‖γ θ - γ θ''‖ := by
      obtain ⟨i, hi⟩ := hleb θ hθ
      exact (mul_le_mul_of_nonneg_right (Finset.inf'_le _ i.2) (abs_nonneg _)).trans
        (hloc i θ (hi (mem_ball_self hδ)) θ'' (hi (by rw [mem_ball, Real.dist_eq, abs_sub_comm]; exact hθ'')))
    set P := (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)) ∩ {q | δ ≤ cd q.1 q.2}
    obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ q ∈ P, m ≤ ‖γ q.1 - γ q.2‖ := by
      rcases P.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun q hq => by rw [he] at hq; exact hq.elim⟩
      have hPc : IsCompact P := (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const (by unfold cd; fun_prop))
      obtain ⟨q, hq, hqm⟩ := hPc.exists_isMinOn hne (by have := hKγ.continuous; fun_prop : Continuous fun q : ℝ × ℝ => ‖γ q.1 - γ q.2‖).continuousOn
      refine ⟨‖γ q.1 - γ q.2‖, lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 => ?_), fun q' hq' => hqm hq'⟩
      have he : γ q.1 = γ q.2 := sub_eq_zero.mp (norm_eq_zero.mp h0)
      have habs : |q.1 - q.2| ≤ 2 * π := abs_le.mpr ⟨by linarith [hq.1.1.1, hq.1.2.2], by linarith [hq.1.1.2, hq.1.2.1]⟩
      rcases habs.lt_or_eq with hlt | heq
      · have hqδ := hq.2; rw [mem_setOf_eq] at hqδ; dsimp [cd] at hqδ; rw [heq_of hlt he, sub_self, abs_zero] at hqδ; linarith [min_le_left (0 : ℝ) (2 * π - 0)]
      · have hqδ := hq.2; rw [mem_setOf_eq] at hqδ; dsimp [cd] at hqδ; rw [heq, sub_self] at hqδ; linarith [min_le_right (2 * π) (0 : ℝ)]
    refine ⟨min cmin (m / (2 * π)), lt_min hcmin0 (by positivity), fun θ hθ θ' hθ' => ?_⟩
    have hd0 : 0 ≤ cd θ θ' := le_min (abs_nonneg _) (by rw [sub_nonneg, abs_le]; constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2])
    have hd2 : cd θ θ' ≤ 2 * π := (min_le_left _ _).trans (abs_le.mpr ⟨by linarith [hθ.1, hθ'.2], by linarith [hθ.2, hθ'.1]⟩)
    by_cases hfar : δ ≤ cd θ θ'
    · calc min cmin (m / (2 * π)) * cd θ θ' ≤ m / (2 * π) * (2 * π) := mul_le_mul (min_le_right _ _) hd2 hd0 (by positivity)
        _ = m := by field_simp
        _ ≤ ‖γ θ - γ θ'‖ := hm (θ, θ') ⟨⟨hθ, hθ'⟩, hfar⟩
    · rcases min_lt_iff.mp (not_le.mp hfar) with h1 | h1
      · exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) hd0 hcmin0.le).trans (hnear hθ h1)
      · obtain ⟨θ'', hγeq, habs⟩ : ∃ θ'', γ θ'' = γ θ' ∧ |θ - θ''| = 2 * π - |θ - θ'| := by
          rcases le_total θ θ' with hle | hle
          · exact ⟨θ' - 2 * π, hγ.periodic.sub_eq θ', by rw [abs_of_nonneg (by linarith [hθ.1, hθ'.2]), abs_of_nonpos (by linarith)]; ring⟩
          · exact ⟨θ' + 2 * π, hγ.periodic θ', by rw [abs_of_nonpos (by linarith [hθ.2, hθ'.1]), abs_of_nonneg (by linarith)]; ring⟩
        have := hnear hθ (by rwa [habs]); rw [hγeq, habs] at this
        exact (mul_le_mul (min_le_left _ _) (min_le_right _ _) hd0 hcmin0.le).trans this
  -- `h` is Lipschitz with respect to the chord on `S = γ '' [0, 2π]`
  have hchord {θ θ' : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * π)) (hθ' : θ' ∈ Icc (0 : ℝ) (2 * π)) : ‖h θ - h θ'‖ ≤ (K / c) * ‖γ θ - γ θ'‖ := by
    have hd {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) (2 * π)) (hy : y ∈ Icc (0 : ℝ) (2 * π)) : ‖h x - h y‖ ≤ K * |x - y| := by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hK.dist_le_mul x hx y hy
    have hcd : ‖h θ - h θ'‖ ≤ K * cd θ θ' := by
      dsimp only [cd]; rw [mul_min_of_nonneg _ _ (NNReal.coe_nonneg K)]
      refine le_min (hd hθ hθ') ?_
      rcases le_total θ θ' with hle | hle
      · rw [show h θ - h θ' = (h θ - h 0) + (h (2 * π) - h θ') by rw [hper]; ring]
        have a1 := hd hθ ⟨le_rfl, h2π.le⟩; have a2 := hd ⟨h2π.le, le_rfl⟩ hθ'
        rw [abs_of_nonpos (by linarith)]; rw [sub_zero, abs_of_nonneg hθ.1] at a1; rw [abs_of_nonneg (by linarith [hθ'.2])] at a2
        linarith [norm_add_le (h θ - h 0) (h (2 * π) - h θ')]
      · rw [show h θ - h θ' = (h θ - h (2 * π)) + (h 0 - h θ') by rw [hper]; ring]
        have a1 := hd hθ ⟨h2π.le, le_rfl⟩; have a2 := hd ⟨le_rfl, h2π.le⟩ hθ'
        rw [abs_of_nonneg (by linarith)]; rw [abs_of_nonpos (by linarith [hθ.2])] at a1; rw [zero_sub, abs_neg, abs_of_nonneg hθ'.1] at a2
        linarith [norm_add_le (h θ - h (2 * π)) (h 0 - h θ')]
    refine hcd.trans ?_; rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    calc (K : ℝ) * cd θ θ' * c = K * (c * cd θ θ') := by ring
      _ ≤ K * ‖γ θ - γ θ'‖ := by gcongr; exact hca θ hθ θ' hθ'
  -- Extend from `S ∪ {‖z‖ ≥ R + 1}` to `ℂ` via Kirszbraun / McShane (`extend_real`)
  set S : Set ℂ := γ '' Icc 0 (2 * π)
  obtain ⟨R, hR⟩ := (isCompact_Icc.image hKγ.continuous).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
  choose! θof hθof using fun p (hp : p ∈ S) => hp
  have hval {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * π)) : h (θof (γ θ)) = h θ := by
    have hm : γ θ ∈ S := mem_image_of_mem γ hθ
    have h0 := hchord (hθof _ hm).1 hθ; rw [(hθof _ hm).2, sub_self, norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  set T : Set ℂ := S ∪ {z | R + 1 ≤ ‖z‖}; set V0 : ℂ → ℂ := fun z => if z ∈ S then h (θof z) else 0
  set L : ℝ := max (K / c) Mh; have hL0 : 0 ≤ L := le_max_of_le_left (by positivity)
  have hfar {z w : ℂ} (hz : z ∈ S) (hw : R + 1 ≤ ‖w‖) : 1 ≤ ‖z - w‖ := by
    have := hR hz; rw [mem_closedBall, dist_zero_right] at this; rw [norm_sub_rev]; linarith [norm_sub_norm_le w z]
  have hnotS {w : ℂ} (hw : R + 1 ≤ ‖w‖) : w ∉ S := fun hS => by linarith [hfar hS hw, show ‖w - w‖ = 0 by simp]
  have hV0lip : ∀ z ∈ T, ∀ w ∈ T, ‖V0 z - V0 w‖ ≤ L * ‖z - w‖ := fun z hz w hw => by
    rcases hz with hzS | hzF <;> rcases hw with hwS | hwF
    · simp only [V0, if_pos hzS, if_pos hwS]; obtain ⟨θ, hθ, rfl⟩ := hzS; obtain ⟨θ', hθ', rfl⟩ := hwS
      rw [hval hθ, hval hθ']; exact (hchord hθ hθ').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · simp only [V0, if_pos hzS, if_neg (hnotS hwF), sub_zero]
      exact (hMh _ (hθof z hzS).1).trans ((le_max_right (K / c : ℝ) Mh).trans (by nlinarith [hfar hzS hwF]))
    · simp only [V0, if_neg (hnotS hzF), if_pos hwS, zero_sub, norm_neg]
      exact (hMh _ (hθof w hwS).1).trans ((le_max_right (K / c : ℝ) Mh).trans (by rw [norm_sub_rev]; nlinarith [hfar hwS hzF]))
    · simp only [V0, if_neg (hnotS hzF), if_neg (hnotS hwF), sub_zero, norm_zero]; positivity
  set Ln : NNReal := ⟨L, hL0⟩
  obtain ⟨g1, hg1, hg1e⟩ := (LipschitzOnWith.of_dist_le_mul (K := Ln) (f := fun z : ℂ => (V0 z).re) (s := T) fun z hz w hw => by
    rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (hV0lip z hz w hw)).extend_real
  obtain ⟨g2, hg2, hg2e⟩ := (LipschitzOnWith.of_dist_le_mul (K := Ln) (f := fun z : ℂ => (V0 z).im) (s := T) fun z hz w hw => by
    rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (hV0lip z hz w hw)).extend_real
  refine ⟨fun z => (g1 z : ℂ) + (g2 z : ℂ) * Complex.I, ⟨2 * Ln, LipschitzWith.of_dist_le_mul fun z w => ?_⟩,
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (R + 1)) fun z hz => ?_, fun θ hθ => ?_⟩
  · rw [dist_eq_norm, show (g1 z : ℂ) + (g2 z : ℂ) * Complex.I - ((g1 w : ℂ) + (g2 w : ℂ) * Complex.I) =
      ((g1 z - g1 w : ℝ) : ℂ) + ((g2 z - g2 w : ℝ) : ℂ) * Complex.I by push_cast; ring]
    have a1 := hg1.dist_le_mul z w; have a2 := hg2.dist_le_mul z w; rw [Real.dist_eq] at a1 a2
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    push_cast; linarith
  · rw [mem_closedBall, dist_zero_right, not_le] at hz
    have e1 := hg1e (Or.inr hz.le); have e2 := hg2e (Or.inr hz.le)
    simp only [V0, if_neg (hnotS hz.le), Complex.zero_re, Complex.zero_im] at e1 e2; rw [← e1, ← e2]; simp
  · have hm : γ θ ∈ S := mem_image_of_mem γ hθ
    have e1 := hg1e (Or.inl hm); have e2 := hg2e (Or.inl hm)
    simp only [V0, if_pos hm, hval hθ] at e1 e2; dsimp only; rw [← e1, ← e2]; exact Complex.re_add_im (h θ)

end PolyaNeumann
