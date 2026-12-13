/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.CutoffUIBound

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # The bad region of regularized Coulomb masses

The bad region consists of small disks about the roots and the exterior of a large disk. Once the
cutoff scale is below the disk radius, the cutoff Coulomb mass of the bad region has a small
moment, uniformly over compact parameter sets: the root disks are cutoff weighted masses of small
disks, and the far exterior decays by exact exterior scaling. -/

/-- The bad region: disks of radius `ρ` about the roots and the exterior of the disk of radius
`1/ρ`. -/
def coulombBadRegion {N : ℕ} (z : Fin N → ℂ) (ρ : ℝ) : Set ℂ :=
  (⋃ k, Metric.ball (z k) ρ) ∪ {x : ℂ | 1 / ρ < ‖x‖}

theorem measurableSet_coulombBadRegion {N : ℕ} (z : Fin N → ℂ) (ρ : ℝ) :
    MeasurableSet (coulombBadRegion z ρ) :=
  (MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet).union
    (measurableSet_lt measurable_const measurable_norm)

theorem mem_coulombBadRegion_compl {N : ℕ} (z : Fin N → ℂ) (ρ : ℝ) (x : ℂ) :
    x ∈ (coulombBadRegion z ρ)ᶜ ↔ ‖x‖ ≤ 1 / ρ ∧ ∀ k, ρ ≤ ‖x - z k‖ := by
  simp only [coulombBadRegion, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion,
    Metric.mem_ball, dist_eq_norm, not_or, not_exists, not_lt, Set.mem_ofPred_eq]
  tauto

/-- The bad part of a weighted mass is at most the sum of its root and exterior pieces. -/
theorem lintegral_coulombBadRegion_le {N : ℕ} (μ : Measure ℂ) (G : ℂ → ℝ≥0∞)
    (hG : Measurable G) (z : Fin N → ℂ) (ρ : ℝ) :
    ∫⁻ x in coulombBadRegion z ρ, G x ∂μ ≤
      ∑ k, ∫⁻ x in Metric.ball (z k) ρ, G x ∂μ + ∫⁻ x in {x : ℂ | 1 / ρ < ‖x‖}, G x ∂μ := by
  have hBm : ∀ k, MeasurableSet (Metric.ball (z k) ρ) := fun k =>
    Metric.isOpen_ball.measurableSet
  rw [← lintegral_indicator (measurableSet_coulombBadRegion z ρ)]
  calc ∫⁻ x, (coulombBadRegion z ρ).indicator G x ∂μ
      ≤ ∫⁻ x, (∑ k, (Metric.ball (z k) ρ).indicator G x +
          {x : ℂ | 1 / ρ < ‖x‖}.indicator G x) ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ coulombBadRegion z ρ
        · rw [Set.indicator_of_mem hx]
          rcases hx with hx | hx
          · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
            refine le_trans ?_ (le_add_right le_rfl)
            exact le_of_eq_of_le (Set.indicator_of_mem hk G).symm (Finset.single_le_sum (f := fun j => (Metric.ball (z j) ρ).indicator G x)
              (fun _ _ => zero_le) (Finset.mem_univ k))
          · rw [Set.indicator_of_mem hx]
            simp
        · rw [Set.indicator_of_notMem hx]
          exact zero_le
    _ = _ := by
        simp [lintegral_add_left (Finset.measurable_fun_sum _ fun k _ => hG.indicator (hBm k)),
          lintegral_finsetSum _ fun k _ => hG.indicator (hBm k),
          lintegral_indicator (measurableSet_lt measurable_const measurable_norm),
          lintegral_indicator (hBm _)]

/-- The far exterior coefficient: `(2/ρ)^{βt} (ρ R₀)^{ξ} ≤ 2^{Et} R₀^{4t} ρ^κ`. -/
theorem farExterior_coeff_le {ρ R0 β E t ξ κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hR0 : 1 ≤ R0)
    (hβE : β ≤ E) (ht : 0 < t) (hξ : ξ ≤ 4 * t) (hκ : κ ≤ ξ - β * t) :
    (2 * (1 / ρ)) ^ (β * t) * ((1 / ρ) / R0) ^ (-ξ) ≤ 2 ^ (E * t) * R0 ^ (4 * t) * ρ ^ κ := by
  have hR0pos : 0 < R0 := by linarith
  conv_lhs => lhs; rw [Real.mul_rpow (by norm_num) (by positivity), one_div, Real.inv_rpow hρ.le,
    ← Real.rpow_neg hρ.le]
  rw [div_div, one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
    neg_neg, Real.mul_rpow hρ.le hR0pos.le]
  conv_lhs => equals 2 ^ (β * t) * R0 ^ ξ * ρ ^ (ξ - β * t) =>
    rw [sub_eq_add_neg, Real.rpow_add hρ]
    ring
  bound

/-- Cutoff moments of the bad part are uniformly small once the cutoff scale is below the disk
radius. -/
theorem cutoffUI_bad_cutoff_moment_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (partition : GMCChartPartition)
    (N : ℕ) (S : Set (ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ))) (hS : IsCompact S) {tst : ℝ}
    (htst : 0 < tst)
    (hroot : ∀ c ∈ S, ∀ k, 0 < weightedCutoffSlack (c.1, c.2.2.1 k, tst))
    (hinf : ∀ c ∈ S, 0 < weightedCutoffSlack (c.1, max c.2.2.2 0, tst))
    {ρs : ℝ} (hρs : 0 < ρs) (hρs1 : ρs ≤ 1)
    (hsep : ∀ c ∈ S, ∀ j k, j ≠ k → 2 * ρs ≤ ‖c.2.1 j - c.2.1 k‖) :
    ∃ ρ1 : ℝ, 0 < ρ1 ∧ ∃ A : ℝ≥0∞, A < ⊤ ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ c ∈ S, ∀ ρ : ℝ, 0 < ρ →
      ρ ≤ ρ1 → ∀ r : ℝ, Real.log (1 / ρ) ≤ r →
        ∫⁻ ω, (∫⁻ x in coulombBadRegion c.2.1 ρ,
          coulombCutoffWeight partition c.1 c.2.2.1 c.2.1 c.2.2.2 r x
            ∂regularizedGMC P Xc c.1 r ω) ^ tst ∂P ≤ A * ENNReal.ofReal (ρ ^ κ) := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  have hadmInf : ∀ c ∈ S, 0 < c.1 ∧ c.1 < 2 ∧ 0 < tst ∧ tst < 4 / c.1 ^ 2 ∧
      tst < 2 / c.1 * (Q c.1 - max c.2.2.2 0) := by
    intro c hc
    have h := (weightedCutoffSlack_pos_iff _).mp (hinf c hc)
    exact ⟨h.1, h.2.1, h.2.2.2.1, (lt_min_iff.mp h.2.2.2.2).1, (lt_min_iff.mp h.2.2.2.2).2⟩
  -- uniform sizes
  obtain ⟨Zs0, hZs0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c => ∑ j, ‖c.2.1 j‖) (by fun_prop)
  obtain ⟨E0, hE0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c =>
      ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2|) (by fun_prop)
  set Zs : ℝ := max Zs0 0 with hZsdef
  set E : ℝ := max E0 0 with hEdef
  have hZs : 0 ≤ Zs := le_max_right _ _
  have hE : 0 ≤ E := le_max_right _ _
  have hZc : ∀ c ∈ S, ∑ j, ‖c.2.1 j‖ ≤ Zs := fun c hc => by
    have h := hZs0 c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)] at h
    bound
  have hEsum : ∀ c ∈ S, ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2| ≤ E := fun c hc => by
    have h := hE0 c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (Finset.sum_nonneg fun j _ =>
      abs_nonneg _) (abs_nonneg _))] at h
    exact h.trans (le_max_left _ _)
  have hEα : ∀ c ∈ S, ∀ j, |c.1 * c.2.2.1 j| ≤ E := fun c hc j => by
    have := Finset.single_le_sum (f := fun j => |c.1 * c.2.2.1 j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)
    grind
  have hEinf : ∀ c ∈ S, |c.1 * c.2.2.2| ≤ E := fun c hc => by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (c.1 * c.2.2.1 j))
    linarith [hEsum c hc]
  -- uniform decay rates
  have hne : ∀ c ∈ S, c.1 ≠ 0 := fun c hc => (hadmInf c hc).1.ne'
  have hconton : ∀ f : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) → ℝ,
      (∀ c ∈ S, ContinuousAt f c) → ContinuousOn f S := fun f hf c hc =>
    (hf c hc).continuousWithinAt
  have hζr : ∀ k, ∀ᶠ κ in 𝓝[>] 0, ∀ c ∈ S,
      κ ≤ c.1 * (Q c.1 - c.2.2.1 k) * tst - c.1 ^ 2 * tst ^ 2 / 2 := by
    intro k
    refine eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => ?_) fun c hc => ?_
    · have h := hne c hc
      simp only [Q]
      fun_prop
    · have h := (weightedCutoffSlack_pos_iff _).mp (hroot c hc k)
      obtain ⟨hγ0, -, -, -, ht⟩ := h
      have ht2 := (lt_min_iff.mp ht).2
      have h1 : c.1 * tst / 2 < Q c.1 - c.2.2.1 k := by
        have h := mul_lt_mul_of_pos_left ht2 (by positivity : (0 : ℝ) < c.1 / 2)
        have hl : c.1 / 2 * (2 / c.1 * (Q c.1 - c.2.2.1 k)) = Q c.1 - c.2.2.1 k := by
          field_simp
        linarith
      have hexp : c.1 * (Q c.1 - c.2.2.1 k) * tst - c.1 ^ 2 * tst ^ 2 / 2 =
          c.1 * tst * ((Q c.1 - c.2.2.1 k) - c.1 * tst / 2) := by ring
      rw [hexp]
      positivity
  have hζi : ∀ᶠ κ in 𝓝[>] 0, ∀ c ∈ S,
      κ ≤ 2 * tst + c.1 ^ 2 * tst / 2 - c.1 ^ 2 * tst ^ 2 / 2 - max (c.1 * c.2.2.2) 0 * tst := by
    refine eventually_le_of_isCompact_of_pos hS (by fun_prop) fun c hc => ?_
    obtain ⟨hγ0, -, -, -, htinf⟩ := hadmInf c hc
    have h1 : c.1 * tst / 2 < Q c.1 - max c.2.2.2 0 := by
      have h := mul_lt_mul_of_pos_left htinf (by positivity : (0 : ℝ) < c.1 / 2)
      have hl : c.1 / 2 * (2 / c.1 * (Q c.1 - max c.2.2.2 0)) = Q c.1 - max c.2.2.2 0 := by
        field_simp
      linarith
    have hexp : 2 * tst + c.1 ^ 2 * tst / 2 - c.1 ^ 2 * tst ^ 2 / 2 -
        max (c.1 * c.2.2.2) 0 * tst = c.1 * tst * ((Q c.1 - max c.2.2.2 0) - c.1 * tst / 2) := by
      conv_lhs => arg 2; arg 1; equals c.1 * max c.2.2.2 0 =>
        rw [mul_max_of_nonneg _ _ hγ0.le, mul_zero]
      have h2 : 2 * tst + c.1 ^ 2 * tst / 2 = c.1 * Q c.1 * tst := by rw [show c.1 * Q c.1 = 2 + c.1 ^ 2 / 2 by
                                                                        rw [Q]
                                                                        field_simp]; ring
      linear_combination h2
    exact hexp ▸ mul_pos (mul_pos hγ0 htst) (by linarith)
  obtain ⟨κ, ⟨hκr, hκi⟩, hκ0⟩ := ((eventually_all.mpr hζr).and hζi).and self_mem_nhdsWithin
    |>.exists
  have hκpos : 0 < κ := hκ0
  -- partition supports and the exterior radius
  obtain ⟨Rf, Ri, hRf, hRi, hsuppf, hsuppi⟩ := partition_support_bounds partition
  set R0 : ℝ := max (2 * Zs + 2) Rf with hR0def
  have hR0Z : 2 * Zs + 2 ≤ R0 := le_max_left _ _
  have hR02 : 2 ≤ R0 := le_trans (by linarith) hR0Z
  have hsuppf' : ∀ x, partition.finiteWeight x ≠ 0 → ‖x‖ < R0 := fun x hx =>
    lt_of_lt_of_le (hsuppf x hx) (le_max_right _ _)
  -- pointwise bounds for the weight
  obtain ⟨CR, hCR0, hCR⟩ := coulombCutoffWeight_le_root partition N hZs hE hρs hρs1 hRi hsuppi
  obtain ⟨CE, hCE0, hCE⟩ := coulombCutoffWeight_le_exterior partition N hZs hE hR0Z hsuppf'
  -- the uniform weighted cutoff bounds at the roots
  have hCk : ∀ k : Fin N, ∃ C : ℝ, 0 < C ∧ ∀ c ∈ S, ∀ δ R : ℝ, 0 < δ → δ ≤ R → R ≤ 1 →
      (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc c.1 (c.2.2.1 k) (c.2.1 k) R δ ω)
        tst ∂P) ≤ ENNReal.ofReal (C * Real.rpow R
          (c.1 * (Q c.1 - c.2.2.1 k) * tst - c.1 ^ 2 * tst ^ 2 / 2)) := by
    intro k
    have hcont : ContinuousOn (fun c =>
        (c.1, c.2.2.1 k, tst)) S :=
      (continuous_fst.continuousOn).prodMk ((continuous_apply k |>.comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousOn.prodMk
          continuousOn_const)
    obtain ⟨C, hC, hCb⟩ := weightedCutoff_bound_uniform_compact P X hX Xc hXc _
      (hS.image_of_continuousOn hcont) (by
        rintro _ ⟨c, hc, rfl⟩
        exact hroot c hc k) (closedBall 0 Zs) (isCompact_closedBall _ _) 1 one_pos
    refine ⟨C, hC, fun c hc δ R hδ hδR hR1 => ?_⟩
    have hzk : c.2.1 k ∈ closedBall 0 Zs := by
      simpa using (Finset.single_le_sum (fun j _ => norm_nonneg _)
        (Finset.mem_univ k)).trans (hZc c hc)
    exact hCb _ ⟨c, hc, rfl⟩ _ hzk δ R hδ hδR hR1
  choose Ck hCkpos hCkb using hCk
  -- the zero-charge disk bound
  have hcont0 : ContinuousOn (fun c =>
      (c.1, (0 : ℝ), tst)) S :=
    (continuous_fst.continuousOn).prodMk (continuousOn_const.prodMk continuousOn_const)
  have hadm0 : ∀ c ∈ S, 0 < weightedCutoffSlack (c.1, 0, tst) := by
    intro c hc
    obtain ⟨hγ0, hγ2, ht0, ht4, -⟩ := hadmInf c hc
    have hQ0 : 0 < Q c.1 := by rw [Q]; positivity
    refine (weightedCutoffSlack_pos_iff _).mpr ⟨hγ0, hγ2, by exact hQ0, ht0, ?_⟩
    refine lt_min ht4 ?_
    have : 4 / c.1 ^ 2 < 2 / c.1 * (Q c.1 - 0) := by
      rw [sub_zero, Q]
      field_simp
      linarith only [pow_pos hγ0 2]
    linarith
  obtain ⟨C0, hC0, hC0b⟩ := weightedCutoff_bound_uniform_compact P X hX Xc hXc _
    (hS.image_of_continuousOn hcont0) (by
      rintro _ ⟨c, hc, rfl⟩
      exact hadm0 c hc) (closedBall 0 0) (isCompact_closedBall _ _) (2 * R0 + 1) (by linarith)
  set K0 : ℝ≥0∞ := ENNReal.ofReal (C0 * (2 * R0 + 1) ^ (4 * tst)) with hK0
  have hdisk : ∀ c ∈ S, ∀ r : ℝ, 0 ≤ r →
      ∫⁻ ω, regularizedGMC P Xc c.1 r ω (Metric.ball 0 (2 * R0 + 1)) ^ tst ∂P ≤ K0 := by
    intro c hc r hr
    obtain ⟨hγ0, hγ2, -, -, -⟩ := hadmInf c hc
    have hδ : Real.exp (-r) ≤ 2 * R0 + 1 :=
      (Real.exp_le_one_iff.mpr (by linarith)).trans (by linarith)
    have h := hC0b _ ⟨c, hc, rfl⟩ 0 (mem_closedBall_self le_rfl) _ _
      (Real.exp_pos _) hδ le_rfl
    simp only [cutoffWeightedGmcBallMass_zero_charge] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC0.le))
    have hexp : c.1 * (Q c.1 - 0) * tst - c.1 ^ 2 * tst ^ 2 / 2 ≤ 4 * tst := by
      have hγsq : c.1 ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ hγ2 hγ0.le two_ne_zero
      have hQt : c.1 * (Q c.1 - 0) * tst = (2 + c.1 ^ 2 / 2) * tst := by rw [sub_zero]
                                                                         rw [Q]; field_simp
      have h1 : c.1 ^ 2 * tst < 2 ^ 2 * tst := mul_lt_mul_of_pos_right hγsq htst
      have h2 : 0 ≤ c.1 ^ 2 * tst ^ 2 := by positivity
      linarith only [hQt, h1, h2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
  -- the uniform constant
  set Gm : ℝ≥0∞ := ((1 - ENNReal.ofReal ((1 / 2) ^ κ) ^ (1 / max 1 tst)) ^ max 1 tst)⁻¹
    with hGm
  set A : ℝ≥0∞ := 2 ^ tst * (2 ^ tst * (N ^ tst *
      ∑ k, ENNReal.ofReal CR ^ tst * ENNReal.ofReal (Ck k)) +
    ENNReal.ofReal CE ^ tst * (ENNReal.ofReal (2 ^ (E * tst) * R0 ^ (4 * tst)) * K0 * Gm))
    with hA
  have hfin : ∀ x : ℝ≥0∞, x ≠ ⊤ → x ^ tst < ⊤ := fun x => ENNReal.rpow_lt_top_of_nonneg htst.le
  refine ⟨min ρs (1 / R0), lt_min hρs (by positivity), A, ?_, κ, hκpos, ?_⟩
  · have hGmt : Gm < ⊤ := geometric_factor_lt_top hκpos
    refine ENNReal.mul_lt_top (hfin _ (by norm_num)) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · refine ENNReal.mul_lt_top (hfin _ (by norm_num)) (ENNReal.mul_lt_top
        (hfin _ (ENNReal.natCast_ne_top N)) (ENNReal.sum_lt_top.mpr fun k _ =>
          ENNReal.mul_lt_top (hfin _ ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top))
    · exact ENNReal.mul_lt_top (hfin _ ENNReal.ofReal_ne_top) (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hGmt)
  intro c hc ρ hρ hρ1 r hr
  obtain ⟨hγ0, hγ2, -, -, -⟩ := hadmInf c hc
  have hρs' : ρ ≤ ρs := hρ1.trans (min_le_left _ _)
  have hρR0 : ρ ≤ 1 / R0 := hρ1.trans (min_le_right _ _)
  have hρ1' : ρ ≤ 1 := hρs'.trans hρs1
  have hinvρ : R0 ≤ 1 / ρ := by
    rw [le_div_iff₀ hρ]
    rw [le_div_iff₀ (by linarith)] at hρR0
    linarith
  have hr0 : 0 ≤ r := le_trans (Real.log_nonneg (by linarith)) hr
  have hδρ : Real.exp (-r) ≤ ρ := by
    have := Real.exp_le_exp.mpr (neg_le_neg hr)
    rwa [Real.log_div one_ne_zero hρ.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hρ]
      at this
  -- the pieces, pointwise in the sample
  set cw : Fin N → Ω → ℝ≥0∞ := fun k ω =>
    cutoffWeightedGmcBallMass P Xc c.1 (c.2.2.1 k) (c.2.1 k) ρ (Real.exp (-r)) ω with hcw
  set V : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in {x : ℂ | 1 / ρ ≤ ‖x‖},
    ENNReal.ofReal (‖x‖ ^ max (c.1 * c.2.2.2) 0) ∂regularizedGMC P Xc c.1 r ω with hV
  have hGm : Measurable (coulombCutoffWeight partition c.1 c.2.2.1 c.2.1 c.2.2.2 r) :=
    measurable_coulombCutoffWeight partition _ _ _ _ r
  have hpt : ∀ ω, (∫⁻ x in coulombBadRegion c.2.1 ρ,
      coulombCutoffWeight partition c.1 c.2.2.1 c.2.1 c.2.2.2 r x ∂regularizedGMC P Xc c.1 r ω) ≤
        ∑ k, ENNReal.ofReal CR * cw k ω + 0 * 0 + ENNReal.ofReal CE * V ω := by
    intro ω
    set μ : Measure ℂ := regularizedGMC P Xc c.1 r ω with hμ
    have hne0 : ∀ᵐ x ∂μ, x ≠ 0 := by
      rw [ae_iff]
      simpa using regularizedGMC_singleton_eq_zero P Xc _ r ω 0
    refine (lintegral_coulombBadRegion_le μ _ hGm _ ρ).trans ?_
    rw [mul_zero, add_zero]
    refine add_le_add (Finset.sum_le_sum fun k _ => ?_) ?_
    · simp [hcw]
      have hw : Measurable fun x =>
          ENNReal.ofReal ((‖x - c.2.1 k‖ + Real.exp (-r)) ^ (-c.1 * c.2.2.1 k)) :=
        ENNReal.measurable_ofReal.comp (((measurable_id.sub_const _).norm.add_const _).pow_const _)
      rw [cutoffWeightedGmcBallMass]
      conv_rhs => rhs; lhs; lhs; arg 4; simp
      rw [← lintegral_const_mul _ hw]
      refine setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet ?_
      filter_upwards [hne0] with x hx0 hx
      exact hCR _ _ _ _ r k x hr0 (hZc c hc) (hEα c hc) (hEinf c hc)
        (fun j => hsep c hc j k) (Metric.ball_subset_ball hρs' hx) hx0
    · simp only [hV]
      have hpow : Measurable fun x : ℂ => ENNReal.ofReal (‖x‖ ^ max (c.1 * c.2.2.2) 0) :=
        ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)
      rw [← lintegral_const_mul _ hpow]
      refine le_trans ?_ (lintegral_mono_set fun x hx =>
        le_of_lt (show 1 / ρ < ‖x‖ from hx))
      refine setLIntegral_mono' (measurableSet_lt measurable_const measurable_norm)
        fun x hx => ?_
      grind
  have hcwm : ∀ k, AEMeasurable (cw k) P := fun k =>
    (measurable_cutoffWeightedGmcBallMass P X hX Xc hXc _ _ _ _ _).aemeasurable
  have hEm : MeasurableSet {x : ℂ | 1 / ρ ≤ ‖x‖} :=
    measurableSet_le measurable_const measurable_norm
  have hVm : AEMeasurable V P := by
    have hf : Measurable fun x : ℂ => ENNReal.ofReal (‖x‖ ^ max (c.1 * c.2.2.2) 0) :=
      ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)
    have h := (Measure.measurable_lintegral (hf.indicator hEm)).comp
      (regularizedGMC_measurable P X hX Xc hXc c.1 r)
    refine Measurable.aemeasurable ?_
    convert h using 1
    funext ω
    simp only [Function.comp_apply, hV, lintegral_indicator hEm]
  have hmom := lintegral_rpow_le_of_le_pieces _ cw (fun _ => 0) V (fun _ => ENNReal.ofReal CR) 0
    (ENNReal.ofReal CE) hcwm aemeasurable_const hVm (Eventually.of_forall hpt) htst
  refine hmom.trans ?_
  -- bound the moments of the pieces
  have hcwb : ∀ k, ∫⁻ ω, cw k ω ^ tst ∂P ≤ ENNReal.ofReal (Ck k) * ENNReal.ofReal (ρ ^ κ) := by
    intro k
    refine (hCkb k c hc _ ρ (Real.exp_pos _) hδρ hρ1').trans ?_
    rw [← ENNReal.ofReal_mul (hCkpos k).le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hCkpos k).le)
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1' (hκr k c hc)
  have hVb : ∫⁻ ω, V ω ^ tst ∂P ≤
      ENNReal.ofReal (2 ^ (E * tst) * R0 ^ (4 * tst)) * K0 * Gm * ENNReal.ofReal (ρ ^ κ) := by
    have hK0b : ∀ r' : ℝ, 0 ≤ r' →
        ∫⁻ ω, regularizedGMC P Xc c.1 r' ω (exteriorAnnulus R0 0) ^ tst ∂P ≤ K0 := by
      intro r' hr'
      refine le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono ?_) htst.le)
        (hdisk c hc r' hr')
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      have := hx.2
      simp only [zero_add, pow_one] at this
      linarith
    have hext := cutoff_exterior_power_moment_le P X hX Xc hXc c.1 (le_trans hR02 hinvρ)
      (le_max_right (c.1 * c.2.2.2) 0) htst (fun r' hr' =>
        exteriorAnnulus_moment_le_far P X hX Xc hXc c.1 hR02 hinvρ hK0b hr') hr0
    refine hext.trans ?_
    have hβE : max (c.1 * c.2.2.2) 0 ≤ E := max_le ((le_abs_self _).trans (hEinf c hc)) hE
    have hξ : 2 * tst + c.1 ^ 2 * tst / 2 - c.1 ^ 2 * tst ^ 2 / 2 ≤ 4 * tst := by
      have hγsq : c.1 ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ hγ2 hγ0.le two_ne_zero
      have h1 : c.1 ^ 2 * tst < 2 ^ 2 * tst := mul_lt_mul_of_pos_right hγsq htst
      have h2 : 0 ≤ c.1 ^ 2 * tst ^ 2 := by positivity
      linarith only [h1, h2]
    have hcoeff := farExterior_coeff_le (κ := κ) hρ hρ1' (by linarith : (1 : ℝ) ≤ R0)
      hβE htst hξ (by linarith [hκi c hc])
    have hG := geometric_factor_le hκpos (hκi c hc) (le_refl tst)
    refine le_of_eq_of_le (b := ENNReal.ofReal ((2 * (1 / ρ)) ^ (max (c.1 * c.2.2.2) 0 * tst) *
        (1 / ρ / R0) ^ (-(2 * tst + c.1 ^ 2 * tst / 2 - c.1 ^ 2 * tst ^ 2 / 2))) * K0 *
      ((1 - ENNReal.ofReal ((1 / 2) ^ (2 * tst + c.1 ^ 2 * tst / 2 -
        c.1 ^ 2 * tst ^ 2 / 2 - max (c.1 * c.2.2.2) 0 * tst)) ^ (1 / max 1 tst)) ^
          max 1 tst)⁻¹) ?_ ?_
    · rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_assoc
        (ENNReal.ofReal _) (ENNReal.ofReal _) K0]
    refine le_of_le_of_eq (b := ENNReal.ofReal (2 ^ (E * tst) * R0 ^ (4 * tst) * ρ ^ κ) * K0 * Gm) ?_ ?_
    · gcongr
    rw [ENNReal.ofReal_mul (by positivity)]
    ring
  simp only [ENNReal.zero_rpow_of_pos htst, zero_mul, add_zero, hA]
  refine le_of_le_of_eq (b := 2 ^ tst * (2 ^ tst * (N ^ tst *
    ∑ k, ENNReal.ofReal CR ^ tst * (ENNReal.ofReal (Ck k) * ENNReal.ofReal (ρ ^ κ))) +
    ENNReal.ofReal CE ^ tst * (ENNReal.ofReal (2 ^ (E * tst) * R0 ^ (4 * tst)) * K0 * Gm *
      ENNReal.ofReal (ρ ^ κ)))) ?_ ?_
  · gcongr with k hk
    exact hcwb k
  conv_lhs => arg 2; arg 1; arg 2; arg 2; equals (∑ k, ENNReal.ofReal CR ^ tst * ENNReal.ofReal (Ck k)) * ENNReal.ofReal (ρ ^ κ) =>
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  ring

/-! # The bad region of limiting Coulomb masses

The limiting Coulomb mass of the bad region also has a small moment, uniformly over compact
parameter sets. Near a root the Coulomb weight is the root singularity times a bounded factor, so
the root disks are weighted local masses, whose moments are bounded by the uniform cutoff weighted
bounds through Fatou's lemma; the far exterior is bounded by the far exterior cutoff moments in
the same way. -/

/-- Far exterior cutoff moments of the power weight at infinity, uniformly over a compact
parameter set. -/
theorem cutoffUI_far_exterior_moment_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (N : ℕ) (S : Set (ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ))) (hS : IsCompact S) {tst : ℝ}
    (htst : 0 < tst)
    (hinf : ∀ c ∈ S, 0 < weightedCutoffSlack (c.1, max c.2.2.2 0, tst))
    {E : ℝ} (hE : 0 ≤ E) (hEinf : ∀ c ∈ S, |c.1 * c.2.2.2| ≤ E) {R0 : ℝ} (hR0 : 2 ≤ R0) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ c ∈ S, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / R0 →
      ∀ r : ℝ, 0 ≤ r →
        ∫⁻ ω, (∫⁻ x in {x : ℂ | 1 / ρ ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ max (c.1 * c.2.2.2) 0)
          ∂regularizedGMC P Xc c.1 r ω) ^ tst ∂P ≤ A * ENNReal.ofReal (ρ ^ κ) := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  have hadmInf : ∀ c ∈ S, 0 < c.1 ∧ c.1 < 2 ∧ 0 < tst ∧ tst < 4 / c.1 ^ 2 ∧
      tst < 2 / c.1 * (Q c.1 - max c.2.2.2 0) := by
    intro c hc
    have h := (weightedCutoffSlack_pos_iff _).mp (hinf c hc)
    exact ⟨h.1, h.2.1, h.2.2.2.1, (lt_min_iff.mp h.2.2.2.2).1, (lt_min_iff.mp h.2.2.2.2).2⟩
  have hζi : ∀ᶠ κ in 𝓝[>] 0, ∀ c ∈ S,
      κ ≤ 2 * tst + c.1 ^ 2 * tst / 2 - c.1 ^ 2 * tst ^ 2 / 2 - max (c.1 * c.2.2.2) 0 * tst := by
    refine eventually_le_of_isCompact_of_pos hS (by fun_prop) fun c hc => ?_
    obtain ⟨hγ0, -, -, -, htinf⟩ := hadmInf c hc
    have h1 : c.1 * tst / 2 < Q c.1 - max c.2.2.2 0 := by
      have h := mul_lt_mul_of_pos_left htinf (by positivity : (0 : ℝ) < c.1 / 2)
      have hl : c.1 / 2 * (2 / c.1 * (Q c.1 - max c.2.2.2 0)) = Q c.1 - max c.2.2.2 0 := by
        field_simp
      linarith
    have hexp : 2 * tst + c.1 ^ 2 * tst / 2 - c.1 ^ 2 * tst ^ 2 / 2 -
        max (c.1 * c.2.2.2) 0 * tst = c.1 * tst * ((Q c.1 - max c.2.2.2 0) - c.1 * tst / 2) := by
      conv_lhs => arg 2; arg 1; equals c.1 * max c.2.2.2 0 =>
        rw [mul_max_of_nonneg _ _ hγ0.le, mul_zero]
      have h2 : 2 * tst + c.1 ^ 2 * tst / 2 = c.1 * Q c.1 * tst := by rw [show c.1 * Q c.1 = 2 + c.1 ^ 2 / 2 by
                                                                        rw [Q]
                                                                        field_simp]; ring
      linear_combination h2
    exact hexp ▸ mul_pos (mul_pos hγ0 htst) (by linarith)
  obtain ⟨κ, hκi, hκ0⟩ := (hζi.and self_mem_nhdsWithin).exists
  have hκpos := hκ0
  -- the zero-charge disk bound
  have hcont0 : ContinuousOn (fun c =>
      (c.1, (0 : ℝ), tst)) S :=
    (continuous_fst.continuousOn).prodMk (continuousOn_const.prodMk continuousOn_const)
  have hadm0 : ∀ c ∈ S, 0 < weightedCutoffSlack (c.1, 0, tst) := by
    intro c hc
    obtain ⟨hγ0, hγ2, ht0, ht4, -⟩ := hadmInf c hc
    refine (weightedCutoffSlack_pos_iff _).mpr ⟨hγ0, hγ2, by rw [Q]; positivity, ht0, ?_⟩
    refine lt_min ht4 ?_
    have : 4 / c.1 ^ 2 < 2 / c.1 * (Q c.1 - 0) := by
      rw [sub_zero, Q]
      field_simp
      linarith only [pow_pos hγ0 2]
    linarith
  obtain ⟨C0, hC0, hC0b⟩ := weightedCutoff_bound_uniform_compact P X hX Xc hXc _
    (hS.image_of_continuousOn hcont0) (by
      grind) (closedBall 0 0) (isCompact_closedBall _ _) (2 * R0 + 1) (by linarith)
  set K0 : ℝ≥0∞ := ENNReal.ofReal (C0 * (2 * R0 + 1) ^ (4 * tst)) with hK0
  have hdisk : ∀ c ∈ S, ∀ r : ℝ, 0 ≤ r →
      ∫⁻ ω, regularizedGMC P Xc c.1 r ω (Metric.ball 0 (2 * R0 + 1)) ^ tst ∂P ≤ K0 := by
    intro c hc r hr
    obtain ⟨hγ0, hγ2, -, -, -⟩ := hadmInf c hc
    have h := hC0b _ ⟨c, hc, rfl⟩ 0 (mem_closedBall_self le_rfl) (Real.exp (-r)) (2 * R0 + 1)
      (Real.exp_pos _) ((Real.exp_le_one_iff.mpr (by linarith)).trans (by linarith)) le_rfl
    simp only [cutoffWeightedGmcBallMass_zero_charge] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC0.le))
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have hγsq := pow_lt_pow_left₀ hγ2 hγ0.le two_ne_zero
    have hQt : c.1 * (Q c.1 - 0) * tst = (2 + c.1 ^ 2 / 2) * tst := by rw [sub_zero]
                                                                       rw [Q]; field_simp
    have h1 := mul_lt_mul_of_pos_right hγsq htst
    have h2 : 0 ≤ c.1 ^ 2 * tst ^ 2 := by positivity
    linarith only [hQt, h1, h2]
  set Gm : ℝ≥0∞ := ((1 - ENNReal.ofReal ((1 / 2) ^ κ) ^ (1 / max 1 tst)) ^ max 1 tst)⁻¹
    with hGm
  refine ⟨ENNReal.ofReal (2 ^ (E * tst) * R0 ^ (4 * tst)) * K0 * Gm,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (geometric_factor_lt_top hκpos), κ, hκpos, fun c hc ρ hρ hρR0 r hr => ?_⟩
  obtain ⟨hγ0, hγ2, -, -, -⟩ := hadmInf c hc
  have hinvρ : R0 ≤ 1 / ρ := by
    rw [le_div_iff₀ hρ]
    rw [le_div_iff₀ (by linarith)] at hρR0
    linarith
  have hK0b : ∀ r' : ℝ, 0 ≤ r' →
      ∫⁻ ω, regularizedGMC P Xc c.1 r' ω (exteriorAnnulus R0 0) ^ tst ∂P ≤ K0 := by
    intro r' hr'
    refine le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono ?_) htst.le)
      (hdisk c hc r' hr')
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have := hx.2
    simp only [zero_add, pow_one] at this
    linarith
  refine (cutoff_exterior_power_moment_le P X hX Xc hXc c.1 (le_trans hR0 hinvρ)
    (le_max_right (c.1 * c.2.2.2) 0) htst (fun r' hr' =>
      exteriorAnnulus_moment_le_far P X hX Xc hXc c.1 hR0 hinvρ hK0b hr') hr).trans ?_
  have hξ : 2 * tst + c.1 ^ 2 * tst / 2 - c.1 ^ 2 * tst ^ 2 / 2 ≤ 4 * tst := by
    have h2 : 0 ≤ c.1 ^ 2 * tst ^ 2 := by positivity
    linarith only [(mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hγ2 hγ0.le two_ne_zero) htst), h2]
  have hcoeff := farExterior_coeff_le (κ := κ) hρ (hρR0.trans (by bound)) (by linarith : (1 : ℝ) ≤ R0)
    (max_le ((le_abs_self _).trans (hEinf c hc)) hE) htst hξ (by linarith [hκi c hc])
  have hG := geometric_factor_le hκpos (hκi c hc) (le_refl tst)
  refine le_of_eq_of_le (b := ENNReal.ofReal ((2 * (1 / ρ)) ^ (max (c.1 * c.2.2.2) 0 * tst) *
      (1 / ρ / R0) ^ (-(2 * tst + c.1 ^ 2 * tst / 2 - c.1 ^ 2 * tst ^ 2 / 2))) * K0 *
    ((1 - ENNReal.ofReal ((1 / 2) ^ (2 * tst + c.1 ^ 2 * tst / 2 -
      c.1 ^ 2 * tst ^ 2 / 2 - max (c.1 * c.2.2.2) 0 * tst)) ^ (1 / max 1 tst)) ^
        max 1 tst)⁻¹) ?_ ?_
  · rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_assoc
      (ENNReal.ofReal _) (ENNReal.ofReal _) K0]
  refine le_of_le_of_eq (b := ENNReal.ofReal (2 ^ (E * tst) * R0 ^ (4 * tst) * ρ ^ κ) * K0 * Gm) ?_ ?_
  · gcongr
  rw [ENNReal.ofReal_mul (by positivity)]
  ring

/-- Limit moments of the bad part are uniformly small. -/
theorem cutoffUI_bad_limit_moment_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Mfam : ℝ → Ω → Measure ℂ) (hMfam : ∀ γ ∈ Set.Ioo (0 : ℝ) 2, IsGMCOf P X γ (Mfam γ))
    (N : ℕ) (S : Set (ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ))) (hS : IsCompact S) {tst : ℝ}
    (htst : 0 < tst)
    (hrootp : ∀ c ∈ S, ∀ k, 0 < weightedCutoffSlack (c.1, max (c.2.2.1 k) 0, tst))
    (hinf : ∀ c ∈ S, 0 < weightedCutoffSlack (c.1, max c.2.2.2 0, tst))
    {ρs : ℝ} (hρs : 0 < ρs) (hρs1 : ρs ≤ 1)
    (hsep : ∀ c ∈ S, ∀ j k, j ≠ k → 2 * ρs ≤ ‖c.2.1 j - c.2.1 k‖) :
    ∃ ρ1 : ℝ, 0 < ρ1 ∧ ∃ A : ℝ≥0∞, A < ⊤ ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ c ∈ S, ∀ ρ : ℝ, 0 < ρ →
      ρ ≤ ρ1 →
        ∫⁻ ω, (∫⁻ x in coulombBadRegion c.2.1 ρ, coulombWeight c.1 c.2.2.1 c.2.1 c.2.2.2 x
          ∂Mfam c.1 ω) ^ tst ∂P ≤ A * ENNReal.ofReal (ρ ^ κ) := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  have hadmInf : ∀ c ∈ S, 0 < c.1 ∧ c.1 < 2 := fun c hc => by
    have h := (weightedCutoffSlack_pos_iff _).mp (hinf c hc)
    grind
  -- uniform sizes
  obtain ⟨Zs0, hZs0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c => ∑ j, ‖c.2.1 j‖) (by fun_prop)
  obtain ⟨E0, hE0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c =>
      ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2|) (by fun_prop)
  set Zs : ℝ := max Zs0 0 with hZsdef
  set E : ℝ := max E0 0 with hEdef
  have hZs : 0 ≤ Zs := le_max_right _ _
  have hE : 0 ≤ E := le_max_right _ _
  have hZc : ∀ c ∈ S, ∑ j, ‖c.2.1 j‖ ≤ Zs := fun c hc => by
    have h := hZs0 c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)] at h
    bound
  have hEsum : ∀ c ∈ S, ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2| ≤ E := fun c hc => by
    have h := hE0 c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (Finset.sum_nonneg fun j _ =>
      abs_nonneg _) (abs_nonneg _))] at h
    exact h.trans (le_max_left _ _)
  have hEinf : ∀ c ∈ S, |c.1 * c.2.2.2| ≤ E := fun c hc => by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (c.1 * c.2.2.1 j))
    linarith [hEsum c hc]
  have hSα : ∀ c ∈ S, ∑ j, |c.1 * c.2.2.1 j| ≤ N * E := fun c hc => by
    refine le_of_le_of_eq (b := ∑ _j : Fin N, E) ?_ ?_
    · exact Finset.sum_le_sum fun j _ => by
        have := Finset.single_le_sum (f := fun j => |c.1 * c.2.2.1 j|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ j)
        grind
    simp
  -- uniform decay rate at the roots
  have hne : ∀ c ∈ S, c.1 ≠ 0 := fun c hc => (hadmInf c hc).1.ne'
  have hconton : ∀ f : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) → ℝ,
      (∀ c ∈ S, ContinuousAt f c) → ContinuousOn f S := fun f hf c hc =>
    (hf c hc).continuousWithinAt
  have hζr : ∀ k, ∀ᶠ κ in 𝓝[>] 0, ∀ c ∈ S,
      κ ≤ c.1 * (Q c.1 - max (c.2.2.1 k) 0) * tst - c.1 ^ 2 * tst ^ 2 / 2 := by
    intro k
    refine eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => ?_) fun c hc => ?_
    · have h := hne c hc
      simp only [Q]
      fun_prop
    · have h := (weightedCutoffSlack_pos_iff _).mp (hrootp c hc k)
      obtain ⟨hγ0, -, -, -, ht⟩ := h
      have h1 : c.1 * tst / 2 < Q c.1 - max (c.2.2.1 k) 0 := by
        have h := mul_lt_mul_of_pos_left (lt_min_iff.mp ht).2 (by positivity : (0 : ℝ) < c.1 / 2)
        have hl : c.1 / 2 * (2 / c.1 * (Q c.1 - max (c.2.2.1 k) 0)) =
            Q c.1 - max (c.2.2.1 k) 0 := by
          field_simp
        linarith
      conv_rhs => equals c.1 * tst * ((Q c.1 - max (c.2.2.1 k) 0) - c.1 * tst / 2) => ring
      positivity
  obtain ⟨κr, hκr, hκr0⟩ := ((eventually_all.mpr hζr).and self_mem_nhdsWithin).exists
  -- the far exterior
  set R0 : ℝ := 2 * Zs + 2 with hR0def
  have hR02 : 2 ≤ R0 := by linarith
  obtain ⟨Ae, hAe, κe, hκe, hfarb⟩ := cutoffUI_far_exterior_moment_le P X hX Xc hXc N S hS htst
    hinf hE hEinf hR02
  set κ : ℝ := min κr κe with hκdef
  have hκpos := lt_min hκr0 hκe
  -- the uniform weighted cutoff bounds at the roots, for the nonnegative parts of the charges
  have hCk : ∀ k : Fin N, ∃ C : ℝ, 0 < C ∧ ∀ c ∈ S, ∀ δ R : ℝ, 0 < δ → δ ≤ R → R ≤ 1 →
      (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc c.1 (max (c.2.2.1 k) 0) (c.2.1 k) R δ
        ω) tst ∂P) ≤ ENNReal.ofReal (C * Real.rpow R
          (c.1 * (Q c.1 - max (c.2.2.1 k) 0) * tst - c.1 ^ 2 * tst ^ 2 / 2)) := by
    intro k
    have hcont : ContinuousOn (fun c =>
        (c.1, max (c.2.2.1 k) 0, tst)) S := by
      refine (continuous_fst.continuousOn).prodMk (ContinuousOn.prodMk ?_ continuousOn_const)
      exact (Continuous.max (continuous_apply k |>.comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))) continuous_const).continuousOn
    obtain ⟨C, hC, hCb⟩ := weightedCutoff_bound_uniform_compact P X hX Xc hXc _
      (hS.image_of_continuousOn hcont) (by
        rintro _ ⟨c, hc, rfl⟩
        exact hrootp c hc k) (closedBall 0 Zs) (isCompact_closedBall _ _) 1 one_pos
    refine ⟨C, hC, fun c hc δ R hδ hδR hR1 => ?_⟩
    refine hCb _ ⟨c, hc, rfl⟩ _ ?_ δ R hδ hδR hR1
    simpa using (Finset.single_le_sum (fun j _ => norm_nonneg _)
      (Finset.mem_univ k)).trans (hZc c hc)
  choose Ck hCkpos hCkb using hCk
  -- the uniform constant
  set CRl : ℝ := ((2 + 2 * Zs) / ρs) ^ ((N + 1) * E) with hCRl
  set CEl : ℝ := 2 ^ (N * E) with hCEl
  set A : ℝ≥0∞ := 2 ^ tst * (2 ^ tst * (N ^ tst *
      ∑ k, ENNReal.ofReal CRl ^ tst * ENNReal.ofReal (Ck k)) + ENNReal.ofReal CEl ^ tst * Ae)
    with hA
  have hfin : ∀ x : ℝ≥0∞, x ≠ ⊤ → x ^ tst < ⊤ := fun x => ENNReal.rpow_lt_top_of_nonneg htst.le
  refine ⟨min ρs (1 / R0), lt_min hρs (by positivity), A, ?_, κ, hκpos, ?_⟩
  · refine ENNReal.mul_lt_top (hfin _ (by norm_num)) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · exact ENNReal.mul_lt_top (hfin _ (by norm_num)) (ENNReal.mul_lt_top
        (hfin _ (ENNReal.natCast_ne_top N)) (ENNReal.sum_lt_top.mpr fun k _ =>
          ENNReal.mul_lt_top (hfin _ ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top))
    · exact ENNReal.mul_lt_top (hfin _ ENNReal.ofReal_ne_top) hAe
  intro c hc ρ hρ hρ1
  obtain ⟨hγ0, hγ2⟩ := hadmInf c hc
  have hρs' := hρ1.trans (min_le_left _ _)
  have hρR0 := hρ1.trans (min_le_right _ _)
  have hρ1' := hρs'.trans hρs1
  have hinvρ : R0 ≤ 1 / ρ := by
    rw [le_div_iff₀ hρ]
    rw [le_div_iff₀ (by linarith)] at hρR0
    linarith
  set M : Ω → Measure ℂ := Mfam c.1 with hMdef
  have hM := hMfam _ ⟨hγ0, hγ2⟩
  have hatoms :=
    ae_all_iff.mpr fun k => gmc_singleton_mass_eq_zero_ae P X hX c.1 hγ0 hγ2 M hM (c.2.1 k)
  set W : Fin N → Ω → ℝ≥0∞ := fun k ω =>
    weightedGmcBallMass c.1 (M ω) (max (c.2.2.1 k) 0) (c.2.1 k) ρ with hW
  set V : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in {x : ℂ | 1 / ρ ≤ ‖x‖},
    ENNReal.ofReal (‖x‖ ^ max (c.1 * c.2.2.2) 0) ∂M ω with hV
  -- constants are uniform
  have hS0 : 0 ≤ ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2| :=
    add_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) (abs_nonneg _)
  have hSE : ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2| ≤ (N + 1) * E := by
    linarith [hSα c hc, hEinf c hc]
  have hCEle : ENNReal.ofReal (2 ^ (∑ j, |c.1 * c.2.2.1 j|)) ≤ ENNReal.ofReal CEl :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hSα c hc))
  have hzR : ∀ j, 2 * ‖c.2.1 j‖ ≤ 1 / ρ := fun j => by
    have := (Finset.single_le_sum (fun j _ => norm_nonneg _)
      (Finset.mem_univ j)).trans (hZc c hc)
    linarith
  -- the pointwise bound
  have hpt : ∀ᵐ ω ∂P, (∫⁻ x in coulombBadRegion c.2.1 ρ,
      coulombWeight c.1 c.2.2.1 c.2.1 c.2.2.2 x ∂M ω) ≤
        ∑ k, ENNReal.ofReal CRl * W k ω + 0 * 0 + ENNReal.ofReal CEl * V ω := by
    filter_upwards [hatoms] with ω hω
    refine (lintegral_coulombBadRegion_le _ _ (measurable_coulombWeight _ _ _ _) _ ρ).trans
      ?_
    rw [mul_zero, add_zero]
    refine add_le_add (Finset.sum_le_sum fun k _ => ?_) ?_
    · have hw : Measurable fun x =>
          ENNReal.rpow (ENNReal.ofReal ‖x - c.2.1 k‖) (-c.1 * max (c.2.2.1 k) 0) :=
        (ENNReal.continuous_rpow_const).measurable.comp
          (ENNReal.measurable_ofReal.comp (measurable_id.sub_const _).norm)
      simp only [hW]
      rw [weightedGmcBallMass, ← lintegral_const_mul _ hw]
      refine lintegral_mono_ae ?_
      filter_upwards [(ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hω k))), ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hxk hx
      have hroot := coulombWeight_le_root c.1 c.2.2.1 _ c.2.2.2 k hρs hρs1
        (fun j => hsep c hc j k) (Metric.ball_subset_ball hρs' hx) hxk
      refine hroot.trans (mul_le_mul' ?_ ?_)
      · refine ENNReal.ofReal_le_ofReal (real_rpow_le_rpow_of_le_of_le ?_ ?_ hS0 hSE)
        · rw [le_div_iff₀ hρs]
          linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => norm_nonneg (c.2.1 j))]
        · exact div_le_div_of_nonneg_right (by linarith [hZc c hc]) hρs.le
      refine ENNReal.rpow_le_rpow_of_exponent_ge ?_ ?_
      · rw [Metric.mem_ball, dist_eq_norm] at hx
        exact ENNReal.ofReal_le_one.mpr (by linarith)
      have := mul_le_mul_of_nonneg_left (le_max_left (c.2.2.1 k) 0) hγ0.le
      linarith
    · simp only [hV]
      have hpow : Measurable fun x : ℂ => ENNReal.ofReal (‖x‖ ^ max (c.1 * c.2.2.2) 0) :=
        ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)
      rw [← lintegral_const_mul _ hpow]
      refine le_trans ?_ (lintegral_mono_set fun x hx =>
        le_of_lt (show 1 / ρ < ‖x‖ from hx))
      refine setLIntegral_mono' (measurableSet_lt measurable_const measurable_norm)
        fun x hx => ?_
      have hx1 : 1 ≤ ‖x‖ := by
        have : 1 ≤ 1 / ρ := by linarith
        exact this.trans (le_of_lt hx)
      refine (coulombWeight_le_exterior c.1 c.2.2.1 c.2.1 c.2.2.2
        (by linarith : (1 : ℝ) ≤ 1 / ρ) hzR hx).trans
        (mul_le_mul' hCEle ?_)
      rw [ENNReal.rpow_eq_pow, ENNReal.ofReal_rpow_of_pos (by linarith)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hx1
        (le_max_left _ _))
  have hmom := lintegral_rpow_le_of_le_pieces _ W (fun _ => 0) V (fun _ => ENNReal.ofReal CRl) 0
    (ENNReal.ofReal CEl) (fun k =>
      gmc_weighted_mass_aemeasurable P X hX c.1 hγ0 hγ2 M hM _ _ _) aemeasurable_const (gmc_setLIntegral_aemeasurable P X hX c.1 hγ0 hγ2 M hM _
      (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)) _
      (measurableSet_le measurable_const measurable_norm)) hpt htst
  refine hmom.trans ?_
  -- the piece moments
  have hWb : ∀ k, ∫⁻ ω, W k ω ^ tst ∂P ≤ ENNReal.ofReal (Ck k) * ENNReal.ofReal (ρ ^ κ) := by
    intro k
    have h := weightedGmcBallMoment_le_of_cutoff P X hX c.1 hγ0 hγ2 M hM Xc hXc
      (max (c.2.2.1 k) 0) (le_max_right _ _) (c.2.1 k) ρ hρ tst htst
      (ENNReal.ofReal (Ck k) * ENNReal.ofReal (ρ ^ κ)) (fun δ hδ hδρ => by
        refine (hCkb k c hc δ ρ hδ hδρ hρ1').trans ?_
        rw [← ENNReal.ofReal_mul (hCkpos k).le]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hCkpos k).le)
        exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1' ((min_le_left _ _).trans (hκr k c hc)))
    exact h
  have hVb : ∫⁻ ω, V ω ^ tst ∂P ≤ Ae * ENNReal.ofReal (ρ ^ κ) := by
    refine (gmc_exterior_power_moment_le_of_cutoff P X hX c.1 hγ0 hγ2 M hM Xc hXc
      (R := 1 / ρ) (le_max_right (c.1 * c.2.2.2) 0) htst (Ae * ENNReal.ofReal (ρ ^ κe))
      (fun r hr => hfarb c hc ρ hρ hρR0 r hr)).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1' (min_le_right _ _)
  simp only [ENNReal.zero_rpow_of_pos htst, zero_mul, add_zero, hA]
  refine le_of_le_of_eq (b := 2 ^ tst * (2 ^ tst * (N ^ tst *
    ∑ k, ENNReal.ofReal CRl ^ tst * (ENNReal.ofReal (Ck k) * ENNReal.ofReal (ρ ^ κ))) +
    ENNReal.ofReal CEl ^ tst * (Ae * ENNReal.ofReal (ρ ^ κ)))) ?_ ?_
  · gcongr with k hk
    exact hWb k
  conv_lhs => arg 2; arg 1; arg 2; arg 2; equals (∑ k, ENNReal.ofReal CRl ^ tst * ENNReal.ofReal (Ck k)) *
    ENNReal.ofReal (ρ ^ κ) =>
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  ring

/-! # Uniform higher moments of regularized Coulomb masses

On a compact admissible set of couplings, roots and charges, a common exponent `(1 + η) s` keeps
part of the slack below every threshold. Positive orders are raised to an order bounded away from
zero and controlled by the uniform positive bound; nonpositive orders use one fixed exterior disk,
on which the regularized weight is bounded below, together with the γ-uniform inverse moments of
cutoff disk masses. -/

/-- Nonpositive moments of regularized Coulomb masses, uniformly over couplings in a compact
subset of `(0, 2)`, bounded roots and charges, cutoffs, and orders in `[tmin, 0]`. -/
theorem regularizedCoulombMass_moment_uniform_nonpos
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (partition : GMCChartPartition)
    (N : ℕ) (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓ2 : Γ ⊆ Set.Ioo 0 2) {Zs E tmin : ℝ}
    (hZs : 0 ≤ Zs) (htmin : tmin ≤ 0) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ γ ∈ Γ, ∀ (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf t r : ℝ),
      ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E → tmin ≤ t → t ≤ 0 → 0 ≤ r →
      ∫⁻ ω, ENNReal.rpow (regularizedCoulombMass P Xc γ partition α z αinf r ω) t ∂P ≤ K := by
  let _ : IsProbabilityMeasure P := hX.1
  set R0 : ℝ := 2 * Zs + 2 with hR0
  obtain ⟨c, hc, hcb⟩ := coulombCutoffWeight_ge_ball partition N (E := E) hZs (le_refl R0)
  set B : Set ℂ := Metric.ball (R0 + 1 : ℝ) (1 / 8) with hB
  set q : ℝ := -tmin + 1 with hq
  have hq0 : 0 < q := by linarith
  obtain ⟨Ci, hCi, hCib⟩ := equatorGFF_regularizedGMC_inverse_moment_uniform P X hX Xc hXc Γ hΓ
    hΓ2 B Metric.isOpen_ball ⟨_, Metric.mem_ball_self (by norm_num)⟩ q hq0
  set cm : ℝ≥0∞ := ENNReal.ofReal (min c 1) with hcm
  have hcm0 : cm ≠ 0 := (ENNReal.ofReal_pos.mpr (lt_min hc one_pos)).ne'
  have hcmt : cm ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨cm ^ (-q) * (1 + ENNReal.ofReal Ci), ENNReal.mul_lt_top
    (ENNReal.rpow_ne_top_of_ne_zero hcm0 hcmt).lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩), ?_⟩
  intro γ hγ α z αinf t r hZ hEα hEinf htt ht0 hr
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hlow : ∀ ω, cm * regularizedGMC P Xc γ r ω B ≤
      regularizedCoulombMass P Xc γ partition α z αinf r ω := by
    intro ω
    rw [regularizedCoulombMass_eq_lintegral P X hX Xc hXc]
    calc _ = ∫⁻ _x in B, cm ∂regularizedGMC P Xc γ r ω :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in B, coulombCutoffWeight partition γ α z αinf r x ∂regularizedGMC P Xc γ r ω := by
          refine setLIntegral_mono' hBm fun x hx => ?_
          exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
            (hcb γ α z αinf r x hr hZ hEα hEinf hx)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hMm : AEMeasurable (fun ω => regularizedGMC P Xc γ r ω B ^ (-q)) P :=
    ((Measure.measurable_coe hBm).comp
      (regularizedGMC_measurable P X hX Xc hXc γ r)).aemeasurable.pow_const _
  calc ∫⁻ ω, ENNReal.rpow (regularizedCoulombMass P Xc γ partition α z αinf r ω) t ∂P
      ≤ ∫⁻ ω, cm ^ (-q) * (1 + regularizedGMC P Xc γ r ω B ^ (-q)) ∂P := by
        apply lintegral_mono
        intro ω
        refine le_trans (ennreal_rpow_antitone_of_nonpos (hlow ω) ht0) ?_
        rw [ennreal_mul_rpow_of_ne_zero_ne_top _ _ hcm0 hcmt t]
        refine mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.mpr (min_le_right _ _)) (by linarith)) ?_
        rcases le_total 1 (regularizedGMC P Xc γ r ω B) with h1 | h1
        · exact ((ennreal_rpow_antitone_of_nonpos h1 ht0).trans_eq
            (ENNReal.one_rpow t)).trans le_self_add
        · exact (ENNReal.rpow_le_rpow_of_exponent_ge h1 (by linarith)).trans le_add_self
    _ = cm ^ (-q) * (1 + ∫⁻ ω, regularizedGMC P Xc γ r ω B ^ (-q) ∂P) := by
        have h1m : AEMeasurable (fun ω => 1 + regularizedGMC P Xc γ r ω B ^ (-q)) P :=
          aemeasurable_const.add hMm
        rw [lintegral_const_mul'' _ h1m, lintegral_add_left' aemeasurable_const, lintegral_const,
          measure_univ, mul_one]
    _ ≤ cm ^ (-q) * (1 + ENNReal.ofReal Ci) := by
        bound

/-- Uniform higher moments of regularized Coulomb masses on compact admissible parameter sets: the
moment half of the extended-Seiberg cutoff uniform integrability. -/
theorem regularizedCoulombMass_higher_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (partition : GMCChartPartition)
    {N : ℕ} (S : Set (ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ))) (hS : IsCompact S)
    (hadm : ∀ c ∈ S,
      0 < c.1 ∧ c.1 < 2 ∧ Function.Injective c.2.1 ∧
      (∀ k, c.2.2.1 k < Q c.1) ∧ c.2.2.2 < Q c.1 ∧
      (2 * Q c.1 - (∑ k, c.2.2.1 k + c.2.2.2)) / c.1 < 4 / c.1 ^ 2 ∧
      (∀ k, (2 * Q c.1 - (∑ k, c.2.2.1 k + c.2.2.2)) / c.1 <
        2 / c.1 * (Q c.1 - c.2.2.1 k)) ∧
      (2 * Q c.1 - (∑ k, c.2.2.1 k + c.2.2.2)) / c.1 <
        2 / c.1 * (Q c.1 - c.2.2.2)) :
    ∃ η : ℝ, 0 < η ∧ ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ c ∈ S, ∀ r : ℝ, 0 ≤ r →
      ∫⁻ ω, ENNReal.rpow
        (regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω)
        ((1 + η) * ((2 * Q c.1 - (∑ k, c.2.2.1 k + c.2.2.2)) / c.1)) ∂P ≤ B := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  set sf : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) → ℝ := fun c =>
    (2 * Q c.1 - (∑ k, c.2.2.1 k + c.2.2.2)) / c.1 with hsf
  have hne : ∀ c ∈ S, c.1 ≠ 0 := fun c hc => (hadm c hc).1.ne'
  have hconton : ∀ f : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) → ℝ,
      (∀ c ∈ S, ContinuousAt f c) → ContinuousOn f S := fun f hf c hc =>
    (hf c hc).continuousWithinAt
  have hsfc : ContinuousOn sf S := hconton _ fun c hc => by
    have h := hne c hc
    simp only [hsf, Q]
    fun_prop
  -- uniform sizes
  obtain ⟨σ0, hσ0⟩ := hS.exists_bound_of_continuousOn hsfc
  obtain ⟨Zs0, hZs0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c => ∑ j, ‖c.2.1 j‖) (by fun_prop)
  obtain ⟨E0, hE0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c =>
      ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2|) (by fun_prop)
  set σ : ℝ := max σ0 0 with hσdef
  set Zs : ℝ := max Zs0 0 with hZsdef
  set E : ℝ := max E0 0 with hEdef
  have hσ : 0 ≤ σ := le_max_right _ _
  have hZs : 0 ≤ Zs := le_max_right _ _
  have hE : 0 ≤ E := le_max_right _ _
  have hsσ : ∀ c ∈ S, |sf c| ≤ σ := fun c hc =>
    (by exact hσ0 c hc : |sf c| ≤ σ0).trans (le_max_left _ _)
  have hZc : ∀ c ∈ S, ∑ j, ‖c.2.1 j‖ ≤ Zs := fun c hc => by
    have h := hZs0 c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hEsum : ∀ c ∈ S, ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2| ≤ E := fun c hc => by
    have h := hE0 c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (Finset.sum_nonneg fun j _ =>
      abs_nonneg _) (abs_nonneg _))] at h
    exact h.trans (le_max_left _ _)
  have hEα : ∀ c ∈ S, ∀ j, |c.1 * c.2.2.1 j| ≤ E := fun c hc j => by
    have := Finset.single_le_sum (f := fun j => |c.1 * c.2.2.1 j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)
    linarith [hEsum c hc, abs_nonneg (c.1 * c.2.2.2)]
  have hEinf : ∀ c ∈ S, |c.1 * c.2.2.2| ≤ E := fun c hc => by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (c.1 * c.2.2.1 j))
    linarith [hEsum c hc]
  -- uniform slack, threshold size and root separation
  have e1 : ∀ᶠ ε in 𝓝[>] 0, ∀ c ∈ S, ε ≤ 4 / c.1 ^ 2 - sf c :=
    eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
      have h := hne c hc
      simp only [hsf, Q]
      fun_prop (disch := positivity)) fun c hc => sub_pos.mpr (hadm c hc).2.2.2.2.2.1
  have e2 : ∀ k, ∀ᶠ ε in 𝓝[>] 0, ∀ c ∈ S, ε ≤ 2 / c.1 * (Q c.1 - c.2.2.1 k) - sf c :=
    fun k => eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
      have h := hne c hc
      simp only [hsf, Q]
      fun_prop) fun c hc => sub_pos.mpr ((hadm c hc).2.2.2.2.2.2.1 k)
  have e3 : ∀ᶠ ε in 𝓝[>] 0, ∀ c ∈ S, ε ≤ 2 / c.1 * (Q c.1 - c.2.2.2) - sf c :=
    eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
      have h := hne c hc
      simp only [hsf, Q]
      fun_prop) fun c hc => sub_pos.mpr (hadm c hc).2.2.2.2.2.2.2
  have e4 : ∀ᶠ ε in 𝓝[>] 0, ∀ c ∈ S, ε ≤ 4 / c.1 ^ 2 :=
    eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
      have h := hne c hc
      fun_prop (disch := positivity)) fun c hc => by
        have := (hadm c hc).1
        positivity
  have e6 : ∀ᶠ ε in 𝓝[>] 0, ∀ c ∈ S, ε ≤ 2 / c.1 * (Q c.1 - c.2.2.2) :=
    eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
      have h := hne c hc
      simp only [Q]
      fun_prop) fun c hc =>
        mul_pos (div_pos two_pos (hadm c hc).1) (sub_pos.mpr (hadm c hc).2.2.2.2.1)
  have e7 : ∀ j k : Fin N, ∀ᶠ ε in 𝓝[>] 0,
      j ≠ k → ∀ c ∈ S, 2 * ε ≤ ‖c.2.1 j - c.2.1 k‖ := by
    intro j k
    by_cases hjk : j = k
    · exact Eventually.of_forall fun _ h => absurd hjk h
    · filter_upwards [eventually_le_of_isCompact_of_pos hS
       
        (by fun_prop)
        fun c hc => half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
          ((hadm c hc).2.2.1.ne hjk)))] with ε hε _ c hc
      linarith [hε c hc]
  obtain ⟨ε, h1, h2, h3, h4, h5, h6, h7, hε0, hε8⟩ := (e1.and ((eventually_all.mpr e2).and
    (e3.and (e4.and ((eventually_all.mpr (fun k => eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
      have h := hne c hc
      simp only [Q]
      fun_prop) fun c hc =>
        mul_pos (div_pos two_pos (hadm c hc).1) (sub_pos.mpr ((hadm c hc).2.2.2.1 k)))).and (e6.and ((eventually_all.mpr fun j =>
      eventually_all.mpr (e7 j)).and (Ioo_mem_nhdsGT (show 0 < 1 / 8 by
        norm_num))))))))).exists
  -- the common exponent and the raised order
  set η : ℝ := min 1 (ε / (2 * (σ + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (div_pos hε0 (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηg : η * σ ≤ ε / 2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (2 * (σ + 1))))
      (by positivity : (0 : ℝ) ≤ σ + 1)
    rw [← hη] at h
    have h' : ε / (2 * (σ + 1)) * (σ + 1) = ε / 2 := by field_simp
    linarith only [h, h', hη0]
  set tstar : ℝ := ε / 4 with htstar
  set τ : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) → ℝ := fun c => max ((1 + η) * sf c) tstar
    with hτ
  have hτc : ContinuousOn τ S := ContinuousOn.sup (continuousOn_const.mul hsfc) continuousOn_const
  -- the raised order is admissible
  have hτth : ∀ c ∈ S, ∀ th : ℝ, ε ≤ th → ε ≤ th - sf c → τ c < th := by
    intro c hc th hth hths
    rcases le_total ((1 + η) * sf c) tstar with h | h
    · simp [hτ, max_eq_right h]
      linarith
    · simp [hτ, max_eq_left h]
      have hs0 : 0 < sf c := by
        by_contra hneg
        push Not at hneg
        have : (1 + η) * sf c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
        linarith
      have hηs : η * sf c ≤ ε / 2 := le_trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hsσ c hc)) hη0.le) hηg
      linarith
  have hτpos : ∀ c ∈ S, 0 < τ c := fun c hc =>
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hinf : ∀ c ∈ S, 0 < weightedCutoffSlack (c.1, max c.2.2.2 0, τ c) := by
    intro c hc
    obtain ⟨hγ0, hγ2, -, -, hαinfQ, -⟩ := hadm c hc
    have hQ0 : 0 < Q c.1 := by rw [Q]; positivity
    have hb := hτth c hc _ (h4 c hc) (h1 c hc)
    refine (weightedCutoffSlack_pos_iff _).mpr ⟨hγ0, hγ2, max_lt hαinfQ hQ0, hτpos c hc,
      lt_min hb ?_⟩
    rcases le_total c.2.2.2 0 with h0 | h0
    · rw [max_eq_right h0, sub_zero]
      have : 4 / c.1 ^ 2 < 2 / c.1 * Q c.1 := by
        rw [Q]
        field_simp
        linarith only [sq_pos_of_pos hγ0]
      linarith
    · rw [max_eq_left h0]
      exact hτth c hc _ (h6 c hc) (h3 c hc)
  obtain ⟨Kp, hKp, hKpb⟩ := regularizedCoulombMass_moment_uniform_pos P X hX Xc hXc partition
    N S hS τ hτc (by
      intro c hc k
      obtain ⟨hγ0, hγ2, -, hαQ, -⟩ := hadm c hc
      exact (weightedCutoffSlack_pos_iff _).mpr ⟨hγ0, hγ2, hαQ k, hτpos c hc,
        lt_min (hτth c hc _ (h4 c hc) (h1 c hc)) (hτth c hc _ (h5 k c hc) (h2 k c hc))⟩) hinf hε0 (hε8.le.trans (by norm_num))
    (fun c hc j k hjk => h7 j k hjk c hc)
  have hΓ : IsCompact (Prod.fst '' S) :=
    hS.image continuous_fst
  have hΓ2 : Prod.fst '' S ⊆ Set.Ioo 0 2 := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨(hadm c hc).1, (hadm c hc).2.1⟩
  obtain ⟨Kn, hKn, hKnb⟩ := regularizedCoulombMass_moment_uniform_nonpos P X hX Xc hXc partition
    N _ hΓ hΓ2 (E := E) hZs (by linarith : -2 * σ ≤ 0)
  refine ⟨η, hη0, 1 + Kp + Kn, ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.one_lt_top, hKp⟩, hKn⟩, fun c hc r hr => ?_⟩
  rcases le_or_gt (sf c) 0 with hs | hs
  · -- nonpositive Seiberg exponent
    have ht0 : (1 + η) * sf c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hs
    have htmin : -2 * σ ≤ (1 + η) * sf c := by
      have := (abs_le.mp (hsσ c hc)).1
      linarith only [this, mul_nonneg (sub_nonneg.2 hη1) (neg_nonneg.2 hs)]
    exact (hKnb _ ⟨c, hc, rfl⟩ _ _ _ _ r (hZc c hc) (hEα c hc) (hEinf c hc)
      htmin ht0 hr).trans le_add_self
  · -- positive Seiberg exponent: raise the order
    have ht : 0 < (1 + η) * sf c := mul_pos (by linarith) hs
    have hle : (1 + η) * sf c ≤ τ c := le_max_left _ _
    refine le_trans (lintegral_mono fun ω => weightedGrid_ennreal_rpow_le_one_add_rpow _ ht hle) ?_
    simp
    refine le_trans ?_ le_self_add
    gcongr; exact hKpb c hc r hr

end DOZZ.Proofs
