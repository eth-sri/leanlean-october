module

public import RequestProject.ReconBasic
public import RequestProject.BoundaryChart
public import RequestProject.ArcLength

/-!
# Lipschitz extension of boundary traces

For a bounded Lipschitz domain `Ω` with boundary parametrization `γ`, the parametrization is
bi-Lipschitz onto `∂Ω` (with respect to the distance on the circle, `chord_arc`), so every
closed Lipschitz function `h` on `[0, 2π]` is the trace `V ∘ γ` of a Lipschitz compactly
supported `V : ℂ → ℂ` (`exists_lipschitz_extension_of_trace`).

The chord-arc estimate is proved locally in a boundary chart: there the boundary is a Lipschitz
graph, the abscissa `x(s)` of `γ(s)` is strictly monotone, and the constant speed of `γ`
together with the cone condition `|γ'| ≤ (1 + K)|x'|` gives `|x'| ≥ c₀/(1 + K)`. A compactness
argument makes the estimate global.
-/

@[expose] public section

open MeasureTheory Set Filter Metric Topology
open scoped ComplexConjugate Real

noncomputable section

namespace PolyaNeumann

variable {Ω : Set ℂ} {γ : ℝ → ℂ}

lemma IsBoundaryParam.mem_frontier (hγ : IsBoundaryParam Ω γ) (s : ℝ) : γ s ∈ frontier Ω := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hm := toIcoMod_mem_Ico h2π 0 s
  have he : γ (toIcoMod h2π 0 s) = γ s := by
    rw [toIcoMod, hγ.periodic.sub_zsmul_eq]
  rw [← he, ← hγ.image]
  exact mem_image_of_mem γ (Ico_subset_Icc_self (by simpa using hm))

lemma IsBoundaryParam.eq_of_eq (hγ : IsBoundaryParam Ω γ) {s s' : ℝ} (hss : |s - s'| < 2 * π)
    (he : γ s = γ s') : s = s' := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hm := toIcoMod_mem_Ico h2π 0 s
  have hm' := toIcoMod_mem_Ico h2π 0 s'
  have e1 : γ (toIcoMod h2π 0 s) = γ s := by rw [toIcoMod, hγ.periodic.sub_zsmul_eq]
  have e2 : γ (toIcoMod h2π 0 s') = γ s' := by rw [toIcoMod, hγ.periodic.sub_zsmul_eq]
  have heq : toIcoMod h2π 0 s = toIcoMod h2π 0 s' :=
    hγ.injOn (by simpa using hm) (by simpa using hm') (by rw [e1, e2, he])
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod h2π).mp heq
  rw [zsmul_eq_mul] at hn
  have hlt : |(n : ℝ)| < 1 := by
    have : |(n : ℝ) * (2 * π)| < 2 * π := by rw [← hn, abs_sub_comm]; exact hss
    rw [abs_mul, abs_of_pos h2π] at this
    nlinarith
  have hn0 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.mp this
  rw [hn0] at hn
  simp at hn
  linarith

/-- **Lower bound in a cone.** If, on an interval, a constant-speed Lipschitz curve satisfies the
cone condition `‖γ s - γ s'‖ ≤ L |Re(c(γ s - γ s'))|` and `Re(c γ)` is strictly increasing, then
`Re(c γ)` grows at least at rate `c₀ / L`. -/
lemma lower_bound_of_cone {Kγ : NNReal} (hK : LipschitzWith Kγ γ) {a b : ℝ} {c : ℂ} {L c0 : ℝ}
    (hL : 0 < L) (hspeed : ∀ᵐ θ, ‖deriv γ θ‖ = c0)
    (hcone : ∀ s ∈ Ioo a b, ∀ s' ∈ Ioo a b, ‖γ s - γ s'‖ ≤ L * |(c * (γ s - γ s')).re|)
    (hmono : StrictMonoOn (fun s => (c * γ s).re) (Ioo a b)) {s s' : ℝ} (hs : s ∈ Ioo a b)
    (hs' : s' ∈ Ioo a b) (hss : s ≤ s') :
    c0 / L * (s' - s) ≤ (c * (γ s' - γ s)).re := by
  have hpt : ∀ u ∈ Ioo a b, ∀ v, HasDerivAt γ v u → ‖v‖ ≤ L * |(c * v).re| ∧ 0 ≤ (c * v).re := by
    intro u hu v hv
    have ht := hv.tendsto_slope_zero
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), u + t ∈ Ioo a b := by
      have : Tendsto (fun t : ℝ => u + t) (𝓝 0) (𝓝 u) := by
        simpa using (continuous_const_add u).tendsto (0 : ℝ)
      exact nhdsWithin_le_nhds (this (isOpen_Ioo.mem_nhds hu))
    have hcre : Continuous fun v : ℂ => (c * v).re :=
      Complex.continuous_re.comp (continuous_const.mul continuous_id)
    constructor
    · refine (isClosed_le continuous_norm (continuous_const.mul hcre.abs)).mem_of_tendsto ht ?_
      filter_upwards [hev] with t ht1
      show ‖t⁻¹ • (γ (u + t) - γ u)‖ ≤ L * |(c * (t⁻¹ • (γ (u + t) - γ u))).re|
      rw [norm_smul, Complex.real_smul, mul_left_comm, Complex.re_ofReal_mul, abs_mul,
        Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_left (hcone _ ht1 u hu) (abs_nonneg t⁻¹)
      linarith
    · refine (isClosed_le continuous_const hcre).mem_of_tendsto ht ?_
      filter_upwards [hev, self_mem_nhdsWithin] with t ht1 ht0
      show 0 ≤ (c * (t⁻¹ • (γ (u + t) - γ u))).re
      rw [Complex.real_smul, mul_left_comm, Complex.re_ofReal_mul, mul_sub, Complex.sub_re]
      rcases lt_or_gt_of_ne (show t ≠ 0 from ht0) with hneg | hpos
      · have : (c * γ (u + t)).re < (c * γ u).re := hmono ht1 hu (by linarith)
        exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hneg.le) (by linarith)
      · have : (c * γ u).re < (c * γ (u + t)).re := hmono hu ht1 (by linarith)
        exact mul_nonneg (inv_nonneg.mpr hpos.le) (by linarith)
  have hae : ∀ᵐ u, u ∈ Ioo a b → c0 / L ≤ (c * deriv γ u).re := by
    filter_upwards [hK.ae_differentiableAt, hspeed] with u hd hsp hu
    obtain ⟨h1, h2⟩ := hpt u hu _ hd.hasDerivAt
    rw [hsp, abs_of_nonneg h2] at h1
    rw [div_le_iff₀ hL]
    linarith
  have hd : IntervalIntegrable (fun u => (c * deriv γ u).re) volume s s' := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hss).mpr ?_
    refine Measure.integrableOn_of_bounded (M := ‖c‖ * Kγ) measure_Ioc_lt_top.ne
      (Complex.measurable_re.comp ((measurable_deriv γ).const_mul c)).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    gcongr
    exact norm_deriv_le_of_lipschitz hK
  have hftc : (c * (γ s' - γ s)).re = ∫ u in s..s', (c * deriv γ u).re := by
    rw [← integral_deriv_of_lipschitz hK s s', ← intervalIntegral.integral_const_mul]
    have := (Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) hss).mpr
        (Measure.integrableOn_of_bounded (μ := volume) (M := Kγ) measure_Ioc_lt_top.ne
          (measurable_deriv γ).aestronglyMeasurable
          (Eventually.of_forall fun u => norm_deriv_le_of_lipschitz hK))).const_mul c))
    simpa using this.symm
  rw [hftc]
  have hconst : ∫ _ in s..s', c0 / L = c0 / L * (s' - s) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [← hconst]
  refine intervalIntegral.integral_mono_ae_restrict hss intervalIntegrable_const hd ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hae] with u hu hu'
  exact hu ⟨by linarith [hs.1, hu'.1], by linarith [hs'.2, hu'.2]⟩

/-- **Local chord-arc estimate.** -/
lemma local_chord_arc (hL : IsLipschitzDomain Ω) (hγ : IsBoundaryParam Ω γ) (θ₀ : ℝ) :
    ∃ ε > 0, ∃ c1 > 0, ∀ s ∈ Ioo (θ₀ - ε) (θ₀ + ε), ∀ s' ∈ Ioo (θ₀ - ε) (θ₀ + ε),
      c1 * |s - s'| ≤ ‖γ s - γ s'‖ := by
  obtain ⟨Kγ, hKγ⟩ := hγ.lipschitz
  obtain ⟨c0, hc0, hspeed⟩ := hγ.const_speed
  have hΩo : IsOpen Ω := hL.1.1
  obtain ⟨c, r, h, K, f, hch⟩ := hL.exists_chart (hγ.mem_frontier θ₀)
  have hc : ‖c‖ = 1 := hch.1
  have hbox : γ ⁻¹' chartBox (γ θ₀) c r h ∈ 𝓝 θ₀ :=
    hKγ.continuous.continuousAt.preimage_mem_nhds ((isOpen_chartBox _ _ _ _).mem_nhds
      ⟨by simp [hch.2.1], by simp [hch.2.2.1]⟩)
  obtain ⟨ε0, hε0, hball⟩ := Metric.mem_nhds_iff.mp hbox
  set ε := min ε0 (π / 2) with hε
  have hεpos : 0 < ε := lt_min hε0 (by positivity)
  have hε1 : ε ≤ ε0 := min_le_left _ _
  have hε2 : ε ≤ π / 2 := min_le_right _ _
  set U := Ioo (θ₀ - ε) (θ₀ + ε) with hUdef
  have hU : ∀ s ∈ U, γ s ∈ chartBox (γ θ₀) c r h := fun s hs => hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hcone : ∀ s ∈ U, ∀ s' ∈ U, ‖γ s - γ s'‖ ≤ (1 + K) * |(c * (γ s - γ s')).re| := by
    intro s hs s' hs'
    have := norm_sub_le_of_frontier hΩo hch (hγ.mem_frontier s) (hγ.mem_frontier s')
      (hU s hs) (hU s' hs')
    have e : (c * (γ s - γ θ₀)).re - (c * (γ s' - γ θ₀)).re = (c * (γ s - γ s')).re := by
      simp only [mul_sub, Complex.sub_re]; ring
    rwa [e] at this
  have hdist : ∀ s ∈ U, ∀ s' ∈ U, |s - s'| < 2 * π := fun s hs s' hs' => by
    rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2, Real.pi_pos]
  have hinj : InjOn (fun s => (c * γ s).re) U := by
    intro s hs s' hs' he
    have hre : (c * (γ s - γ θ₀)).re = (c * (γ s' - γ θ₀)).re := by
      simp only [mul_sub, Complex.sub_re]
      simp only at he
      rw [he]
    exact hγ.eq_of_eq (hdist s hs s' hs') (eq_of_frontier_of_re_eq hΩo hch (hγ.mem_frontier s)
      (hγ.mem_frontier s') (hU s hs) (hU s' hs') hre)
  have hcont : ContinuousOn (fun s => (c * γ s).re) U :=
    (Complex.continuous_re.comp (continuous_const.mul hKγ.continuous)).continuousOn
  have hK1 : (0 : ℝ) < 1 + K := by positivity
  -- in either orientation we get the bound
  have key : ∀ c' : ℂ, ‖c'‖ = 1 → (∀ s ∈ U, ∀ s' ∈ U,
      ‖γ s - γ s'‖ ≤ (1 + K) * |(c' * (γ s - γ s')).re|) →
      StrictMonoOn (fun s => (c' * γ s).re) U →
      ∀ s ∈ U, ∀ s' ∈ U, c0 / (1 + K) * |s - s'| ≤ ‖γ s - γ s'‖ := by
    intro c' hc' hcone' hmono' s hs s' hs'
    have hre : ∀ w : ℂ, (c' * w).re ≤ ‖w‖ := fun w =>
      (Complex.re_le_norm _).trans (by rw [norm_mul, hc', one_mul])
    rcases le_total s s' with hle | hle
    · have := lower_bound_of_cone hKγ hK1 hspeed hcone' hmono' hs hs' hle
      rw [abs_sub_comm, abs_of_nonneg (by linarith), norm_sub_rev]
      exact this.trans (hre _)
    · have := lower_bound_of_cone hKγ hK1 hspeed hcone' hmono' hs' hs hle
      rw [abs_of_nonneg (by linarith)]
      exact this.trans (hre _)
  refine ⟨ε, hεpos, c0 / (1 + K), by positivity, ?_⟩
  rcases hcont.strictMonoOn_of_injOn_Ioo (by linarith) hinj with hm | hm
  · exact key c hc hcone hm
  · refine key (-c) (by rw [norm_neg, hc]) (fun s hs s' hs' => ?_) (fun s hs s' hs' hlt => ?_)
    · rw [neg_mul, Complex.neg_re, abs_neg]; exact hcone s hs s' hs'
    · simp only [neg_mul, Complex.neg_re, neg_lt_neg_iff]
      exact hm hs hs' hlt

/-- The distance on the circle `ℝ / 2πℤ`, for parameters in `[0, 2π]`. -/
def circDist (θ θ' : ℝ) : ℝ := min |θ - θ'| (2 * π - |θ - θ'|)

/-- **Chord-arc estimate.** The boundary parametrization is bi-Lipschitz from the circle onto
`∂Ω`. -/
theorem chord_arc (hL : IsLipschitzDomain Ω) (hγ : IsBoundaryParam Ω γ) :
    ∃ c > 0, ∀ θ ∈ Icc 0 (2 * π), ∀ θ' ∈ Icc 0 (2 * π), c * circDist θ θ' ≤ ‖γ θ - γ θ'‖ := by
  obtain ⟨Kγ, hKγ⟩ := hγ.lipschitz
  have h2π : (0 : ℝ) < 2 * π := by positivity
  choose ε hε c1 hc1 hloc using local_chord_arc hL hγ
  set U : ℝ → Set ℝ := fun θ₀ => Ioo (θ₀ - ε θ₀) (θ₀ + ε θ₀) with hUdef
  obtain ⟨t, -, hcov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).elim_nhds_subcover U
    (fun x _ => Ioo_mem_nhds (by linarith [hε x]) (by linarith [hε x]))
  have hcov' : Icc (0 : ℝ) (2 * π) ⊆ ⋃ i : t, U i := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun i : t => isOpen_Ioo) hcov'
  have htne : t.Nonempty := by
    obtain ⟨i, -⟩ := hleb 0 ⟨le_rfl, h2π.le⟩
    exact ⟨i, i.2⟩
  set cmin := t.inf' htne c1 with hcmin
  have hcmin0 : 0 < cmin := (Finset.lt_inf'_iff _).mpr fun i _ => hc1 i
  -- near pairs
  have hnear : ∀ θ ∈ Icc (0 : ℝ) (2 * π), ∀ θ'', |θ - θ''| < δ →
      cmin * |θ - θ''| ≤ ‖γ θ - γ θ''‖ := by
    intro θ hθ θ'' hθ''
    obtain ⟨i, hi⟩ := hleb θ hθ
    have h1 : θ ∈ U i := hi (mem_ball_self hδ)
    have h2 : θ'' ∈ U i := hi (by rw [mem_ball, Real.dist_eq, abs_sub_comm]; exact hθ'')
    exact (mul_le_mul_of_nonneg_right (Finset.inf'_le _ i.2) (abs_nonneg _)).trans
      (hloc i θ h1 θ'' h2)
  -- far pairs
  have hcd : Continuous fun q : ℝ × ℝ => circDist q.1 q.2 := by
    unfold circDist; fun_prop
  set P := (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)) ∩ {q | δ ≤ circDist q.1 q.2} with hP
  have hPc : IsCompact P :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const hcd)
  have hcg : Continuous fun q : ℝ × ℝ => ‖γ q.1 - γ q.2‖ := by
    have := hKγ.continuous; fun_prop
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ q ∈ P, m ≤ ‖γ q.1 - γ q.2‖ := by
    rcases P.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun q hq => by rw [he] at hq; exact hq.elim⟩
    obtain ⟨q, hq, hqmin⟩ := hPc.exists_isMinOn hne hcg.continuousOn
    refine ⟨‖γ q.1 - γ q.2‖, ?_, fun q' hq' => hqmin hq'⟩
    rcases (norm_nonneg (γ q.1 - γ q.2)).lt_or_eq with hpos | hzero
    · exact hpos
    exfalso
    have he : γ q.1 = γ q.2 := sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
    obtain ⟨⟨hq1, hq2⟩, hqδ⟩ := hq
    simp only [mem_setOf_eq, circDist] at hqδ
    have habs : |q.1 - q.2| ≤ 2 * π := by
      rw [abs_le]; constructor <;> linarith [hq1.1, hq1.2, hq2.1, hq2.2]
    rcases habs.lt_or_eq with hlt | heq
    · have := hγ.eq_of_eq hlt he
      rw [this, sub_self, abs_zero] at hqδ
      linarith [min_le_left (0 : ℝ) (2 * π - 0)]
    · rw [heq, sub_self] at hqδ
      linarith [min_le_right (2 * π) (0 : ℝ)]
  refine ⟨min cmin (m / (2 * π)), lt_min hcmin0 (by positivity), fun θ hθ θ' hθ' => ?_⟩
  have hd0 : 0 ≤ circDist θ θ' := by
    unfold circDist
    refine le_min (abs_nonneg _) ?_
    rw [sub_nonneg, abs_le]; constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
  have hd2 : circDist θ θ' ≤ 2 * π := by
    unfold circDist
    refine (min_le_left _ _).trans ?_
    rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
  by_cases hfar : δ ≤ circDist θ θ'
  · calc min cmin (m / (2 * π)) * circDist θ θ' ≤ m / (2 * π) * (2 * π) :=
          mul_le_mul (min_le_right _ _) hd2 hd0 (by positivity)
      _ = m := by field_simp
      _ ≤ ‖γ θ - γ θ'‖ := hm (θ, θ') ⟨⟨hθ, hθ'⟩, hfar⟩
  · push_neg at hfar
    unfold circDist at hfar ⊢
    rcases min_lt_iff.mp hfar with h1 | h1
    · calc min cmin (m / (2 * π)) * min |θ - θ'| (2 * π - |θ - θ'|) ≤ cmin * |θ - θ'| :=
            mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (abs_nonneg _) (by
              rw [sub_nonneg, abs_le]; constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]))
              hcmin0.le
        _ ≤ ‖γ θ - γ θ'‖ := hnear θ hθ θ' h1
    · obtain ⟨θ'', hγeq, habs⟩ : ∃ θ'', γ θ'' = γ θ' ∧ |θ - θ''| = 2 * π - |θ - θ'| := by
        rcases le_total θ θ' with hle | hle
        · refine ⟨θ' - 2 * π, hγ.periodic.sub_eq θ', ?_⟩
          rw [abs_of_nonneg (by linarith [hθ.1, hθ'.2]), abs_of_nonpos (by linarith)]
          ring
        · refine ⟨θ' + 2 * π, hγ.periodic θ', ?_⟩
          rw [abs_of_nonpos (by linarith [hθ.2, hθ'.1]), abs_of_nonneg (by linarith)]
          ring
      have := hnear θ hθ θ'' (by rw [habs]; exact h1)
      rw [hγeq, habs] at this
      calc min cmin (m / (2 * π)) * min |θ - θ'| (2 * π - |θ - θ'|)
          ≤ cmin * (2 * π - |θ - θ'|) :=
            mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (abs_nonneg _) (by
              rw [sub_nonneg, abs_le]; constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]))
              hcmin0.le
        _ ≤ ‖γ θ - γ θ'‖ := this

/-- A closed Lipschitz function on `[0, 2π]` is Lipschitz for the circle distance. -/
lemma norm_sub_le_circDist {h : ℝ → ℂ} {K : NNReal} (hK : LipschitzOnWith K h (Icc 0 (2 * π)))
    (hper : h (2 * π) = h 0) {θ θ' : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) (hθ' : θ' ∈ Icc 0 (2 * π)) :
    ‖h θ - h θ'‖ ≤ K * circDist θ θ' := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hd : ∀ x ∈ Icc (0 : ℝ) (2 * π), ∀ y ∈ Icc (0 : ℝ) (2 * π), ‖h x - h y‖ ≤ K * |x - y| :=
    fun x hx y hy => by
      have := hK.dist_le_mul x hx y hy
      rwa [dist_eq_norm, Real.dist_eq] at this
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * π) := ⟨le_rfl, h2π.le⟩
  have h1 : 2 * π ∈ Icc (0 : ℝ) (2 * π) := ⟨h2π.le, le_rfl⟩
  unfold circDist
  rw [mul_min_of_nonneg _ _ (NNReal.coe_nonneg K)]
  refine le_min (hd θ hθ θ' hθ') ?_
  rcases le_total θ θ' with hle | hle
  · have e : h θ - h θ' = (h θ - h 0) + (h (2 * π) - h θ') := by rw [hper]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have a1 := hd θ hθ 0 h0
    have a2 := hd (2 * π) h1 θ' hθ'
    rw [abs_of_nonpos (by linarith)]
    rw [sub_zero, abs_of_nonneg hθ.1] at a1
    rw [abs_of_nonneg (by linarith [hθ'.2])] at a2
    nlinarith
  · have e : h θ - h θ' = (h θ - h (2 * π)) + (h 0 - h θ') := by rw [hper]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have a1 := hd θ hθ (2 * π) h1
    have a2 := hd 0 h0 θ' hθ'
    rw [abs_of_nonneg (by linarith)]
    rw [abs_of_nonpos (by linarith [hθ.2])] at a1
    rw [zero_sub, abs_neg, abs_of_nonneg hθ'.1] at a2
    nlinarith

/-- Closed Lipschitz functions of the parameter vanishing at the origin extend to bounded Lipschitz
functions on `ℂ`, with uniform constants. -/
theorem exists_lipschitz_extension_of_trace (hL : IsLipschitzDomain Ω) (hγ : IsBoundaryParam Ω γ) :
    ∃ C : NNReal, ∀ (h : ℝ → ℂ) (M : NNReal), LipschitzOnWith M h (Icc 0 (2 * π)) → h 0 = 0 →
      h (2 * π) = 0 → ∃ V : ℂ → ℂ, LipschitzWith (C * M) V ∧ (∀ z, ‖V z‖ ≤ C * M) ∧
        ∀ θ ∈ Icc 0 (2 * π), V (γ θ) = h θ := by
  classical
  obtain ⟨Kγ, hKγ⟩ := hγ.lipschitz
  obtain ⟨c, hc, hca⟩ := chord_arc hL hγ
  set S : Set ℂ := γ '' Icc 0 (2 * π)
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 ≤ R ∧ ∀ z ∈ S, ‖z‖ ≤ R := by
    obtain ⟨R, hR⟩ := (isCompact_Icc.image hKγ.continuous).isBounded.exists_norm_le
    exact ⟨max R 0, le_max_right _ _, fun z hz => (hR z hz).trans (le_max_left _ _)⟩
  set c' : NNReal := ⟨c, hc.le⟩
  set D : NNReal := lipschitzExtensionConstant ℂ * (c'⁻¹ + ⟨2 * π, by positivity⟩) with hD
  refine ⟨D * (1 + ⟨2 * (R + 1), by positivity⟩), fun h M hM h0 h2 => ?_⟩
  have hchord : ∀ θ ∈ Icc (0 : ℝ) (2 * π), ∀ θ' ∈ Icc (0 : ℝ) (2 * π),
      ‖h θ - h θ'‖ ≤ M / c * ‖γ θ - γ θ'‖ := fun θ hθ θ' hθ' => by
    refine (norm_sub_le_circDist hM (h2.trans h0.symm) hθ hθ').trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc, mul_comm _ c]
    exact mul_le_mul_of_nonneg_left (hca θ hθ θ' hθ') M.2
  choose! θof hθof using fun p (hp : p ∈ S) => hp
  have hval : ∀ θ ∈ Icc (0 : ℝ) (2 * π), h (θof (γ θ)) = h θ := fun θ hθ => by
    have hm : γ θ ∈ S := mem_image_of_mem γ hθ
    have := hchord _ (hθof _ hm).1 θ hθ
    rw [(hθof _ hm).2, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  -- the function on `S ∪ {‖z‖ ≥ R + 1}`
  set V0 : ℂ → ℂ := fun z => if z ∈ S then h (θof z) else 0 with hV0
  have hnS : ∀ w : ℂ, R + 1 ≤ ‖w‖ → V0 w = 0 := fun w hw =>
    ite_eq_right fun h' => by linarith [hR w h']
  have hSF : ∀ z ∈ S, ∀ w : ℂ, R + 1 ≤ ‖w‖ → ‖V0 z - V0 w‖ ≤ 2 * π * M * ‖z - w‖ := fun z hz w hw => by
    have h1 := hM.dist_le_mul _ (hθof z hz).1 0 ⟨le_rfl, by positivity⟩
    have h3 := (hθof z hz).1
    rw [h0, dist_zero_right, Real.dist_eq, sub_zero, abs_of_nonneg h3.1] at h1
    have h4 : 1 ≤ ‖z - w‖ := by linarith [hR z hz, norm_sub_norm_le w z, norm_sub_rev w z]
    rw [hnS w hw, sub_zero, hV0]
    simp only [hz, ite_true]
    calc ‖h (θof z)‖ ≤ M * (2 * π) := h1.trans (by gcongr; exact h3.2)
      _ = 2 * π * M * 1 := by ring
      _ ≤ 2 * π * M * ‖z - w‖ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hlip : LipschitzOnWith ((c'⁻¹ + ⟨2 * π, by positivity⟩) * M) V0 (S ∪ {z | R + 1 ≤ ‖z‖}) := by
    have hle : ∀ z w, ‖V0 z - V0 w‖ ≤ M / c * ‖z - w‖ ∨ ‖V0 z - V0 w‖ ≤ 2 * π * M * ‖z - w‖ →
        dist (V0 z) (V0 w) ≤ ((c'⁻¹ + ⟨2 * π, by positivity⟩) * M : NNReal) * dist z w := fun z w h => by
      rw [dist_eq_norm, dist_eq_norm]
      change _ ≤ (c⁻¹ + 2 * π) * M * ‖z - w‖
      have h5 : 0 ≤ c⁻¹ * M * ‖z - w‖ := by positivity
      have h6 : 0 ≤ 2 * π * M * ‖z - w‖ := by positivity
      rcases h with h | h
      · rw [div_eq_inv_mul] at h; linarith
      · linarith
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => hle z w ?_
    rcases hz with hz | hz <;> rcases hw with hw | hw
    · obtain ⟨θ, hθ, rfl⟩ := hz
      obtain ⟨θ', hθ', rfl⟩ := hw
      simp only [hV0, S, mem_image_of_mem γ hθ, mem_image_of_mem γ hθ', ite_true, hval θ hθ, hval θ' hθ']
      exact Or.inl (hchord θ hθ θ' hθ')
    · exact Or.inr (hSF z hz w hw)
    · exact Or.inr (by rw [norm_sub_rev, norm_sub_rev z]; exact hSF w hw z hz)
    · exact Or.inl (by rw [hnS z hz, hnS w hw, sub_zero, norm_zero]; positivity)
  obtain ⟨V, hV, hVe⟩ := hlip.extend_finite_dimension
  replace hV : LipschitzWith (D * M) V := by rwa [hD, mul_assoc]
  have hV1 : LipschitzWith (D * (1 + ⟨2 * (R + 1), by positivity⟩) * M) V := hV.weaken (by
    gcongr; exact le_mul_of_one_le_right' le_self_add)
  refine ⟨V, hV1, fun z => ?_, fun θ hθ => ?_⟩
  · by_cases hz : R + 1 ≤ ‖z‖
    · rw [← hVe (Or.inr hz), hnS z hz, norm_zero]; positivity
    · have h1 : V ((R + 1 : ℝ) : ℂ) = 0 := by
        have h' : R + 1 ≤ ‖((R + 1 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
        rw [← hVe (Or.inr h'), hnS _ h']
      have h3 := hV.dist_le_mul z ((R + 1 : ℝ) : ℂ)
      rw [h1, dist_zero_right, dist_eq_norm] at h3
      have h4 : ‖z - ((R + 1 : ℝ) : ℂ)‖ ≤ 2 * (R + 1) := (norm_sub_le _ _).trans (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith)
      refine h3.trans ((mul_le_mul_of_nonneg_left h4 (D * M).2).trans ?_)
      change (D * M : ℝ) * (2 * (R + 1)) ≤ D * (1 + 2 * (R + 1)) * M
      have : (0 : ℝ) ≤ D * M := by positivity
      linarith
  · rw [← hVe (Or.inl (mem_image_of_mem γ hθ))]
    simp only [hV0, S, mem_image_of_mem γ hθ, ite_true, hval θ hθ]

end PolyaNeumann
