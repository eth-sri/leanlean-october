/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.CutoffUIBad
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.GMC.SharpMoments.LimitExteriorFatou
public import DOZZ.GMC.SharpMoments.WeightedUniformGrid

/-! # The bad region of limiting Coulomb masses -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace DOZZ.Proofs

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
  have hadmInf : ∀ c ∈ S, 0 < c.1 ∧ c.1 < 2 ∧ 0 < tst ∧ tst < 4 / c.1 ^ 2 ∧
      tst < 2 / c.1 * (Q c.1 - max c.2.2.2 0) := fun c hc => by
    have h := (weightedCutoffSlack_pos_iff _).mp (hinf c hc)
    exact ⟨h.1, h.2.1, h.2.2.2.1, (lt_min_iff.mp h.2.2.2.2).1, (lt_min_iff.mp h.2.2.2.2).2⟩
  -- Uniform sizes of centers and charges
  obtain ⟨Zs0, hZs0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) => ∑ j, ‖c.2.1 j‖) (by fun_prop)
  obtain ⟨E0, hE0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) => ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2|) (by fun_prop)
  set Zs := max Zs0 0; set E := max E0 0; set R0 := 2 * Zs + 2
  have hZs : 0 ≤ Zs := le_max_right _ _; have hE : 0 ≤ E := le_max_right _ _; have hR02 : 2 ≤ R0 := by linarith
  have hZc : ∀ c ∈ S, ∑ j, ‖c.2.1 j‖ ≤ Zs := fun c hc => by
    have h := hZs0 c hc; rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hEsum : ∀ c ∈ S, ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2| ≤ E := fun c hc => by
    have h := hE0 c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _))] at h
    exact h.trans (le_max_left _ _)
  have hEinf : ∀ c ∈ S, |c.1 * c.2.2.2| ≤ E := fun c hc => by
    linarith [hEsum c hc, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (c.1 * c.2.2.1 j)]
  have hSα : ∀ c ∈ S, ∑ j, |c.1 * c.2.2.1 j| ≤ N * E := fun c hc =>
    (Finset.sum_le_sum fun j _ => by
      linarith [Finset.single_le_sum (f := fun j => |c.1 * c.2.2.1 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j),
        hEsum c hc, abs_nonneg (c.1 * c.2.2.2)]).trans_eq (by simp)
  -- Helper: positive slack gives positive exponent
  have hposExp {γ α : ℝ} (hγ0 : 0 < γ) (ht : tst < 2 / γ * (Q γ - max α 0)) :
      0 < γ * (Q γ - max α 0) * tst - γ ^ 2 * tst ^ 2 / 2 := by
    have h1 := mul_lt_mul_of_pos_left ht (by positivity : (0 : ℝ) < γ / 2)
    rw [show γ / 2 * (2 / γ * (Q γ - max α 0)) = Q γ - max α 0 by field_simp] at h1
    rw [show γ * (Q γ - max α 0) * tst - γ ^ 2 * tst ^ 2 / 2 = γ * tst * ((Q γ - max α 0) - γ * tst / 2) by ring]
    exact mul_pos (mul_pos hγ0 htst) (by linarith)
  -- Uniform decay rates at roots and infinity
  have hζr : ∀ k, ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ c ∈ S,
      κ ≤ c.1 * (Q c.1 - max (c.2.2.1 k) 0) * tst - c.1 ^ 2 * tst ^ 2 / 2 := fun k =>
    eventually_le_of_isCompact_of_pos hS (fun c hc => ContinuousAt.continuousWithinAt <| by
      have h := (hadmInf c hc).1.ne'; simp only [Q]; fun_prop (disch := first | exact h | exact pow_ne_zero _ h))
      fun c hc => by
        obtain ⟨hγ0, -, -, -, ht⟩ := (weightedCutoffSlack_pos_iff _).mp (hrootp c hc k)
        exact hposExp hγ0 (lt_min_iff.mp ht).2
  have hζi : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ c ∈ S,
      κ ≤ 2 * tst + c.1 ^ 2 * tst / 2 - c.1 ^ 2 * tst ^ 2 / 2 - max (c.1 * c.2.2.2) 0 * tst :=
    eventually_le_of_isCompact_of_pos hS (by fun_prop) fun c hc => by
      obtain ⟨hγ0, -, -, -, htinf⟩ := hadmInf c hc
      have hQ : c.1 * Q c.1 = 2 + c.1 ^ 2 / 2 := by rw [Q]; field_simp
      rw [mul_max_of_nonneg _ _ hγ0.le, mul_zero]
      linarith [hposExp hγ0 htinf, show c.1 * (Q c.1 - max c.2.2.2 0) * tst =
        (2 + c.1 ^ 2 / 2) * tst - c.1 * max c.2.2.2 0 * tst by rw [mul_sub, hQ]; ring]
  obtain ⟨κ, ⟨hκr, hκi⟩, hκpos⟩ := (((eventually_all.mpr hζr).and hζi).and self_mem_nhdsWithin).exists
  -- Far exterior uniform cutoff bound
  obtain ⟨C0, hC0, hC0b⟩ := weightedCutoff_bound_uniform_compact P X hX Xc hXc _
    (hS.image_of_continuousOn ((continuous_fst.continuousOn).prodMk (continuousOn_const.prodMk continuousOn_const)))
    (by rintro _ ⟨c, hc, rfl⟩
        obtain ⟨hγ0, hγ2, ht0, ht4, -⟩ := hadmInf c hc
        refine (weightedCutoffSlack_pos_iff _).mpr ⟨hγ0, hγ2, by rw [Q]; positivity, ht0, lt_min ht4 ?_⟩
        rw [sub_zero, Q]; have : 4 / c.1 ^ 2 < 2 / c.1 * (2 / c.1 + c.1 / 2) := by
          field_simp; linarith [pow_pos hγ0 2]
        linarith)
    (closedBall 0 0) (isCompact_closedBall _ _) (2 * R0 + 1) (by linarith)
  set K0 : ℝ≥0∞ := ENNReal.ofReal (C0 * (2 * R0 + 1) ^ (4 * tst))
  set Gm : ℝ≥0∞ := ((1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ κ) ^ (1 / max 1 tst)) ^ (max 1 tst))⁻¹
  set Ae : ℝ≥0∞ := ENNReal.ofReal (2 ^ (E * tst) * R0 ^ (4 * tst)) * K0 * Gm
  have hAe : Ae < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (geometric_factor_lt_top hκpos)
  have hfarb (c : _) (hc : c ∈ S) (ρ : ℝ) (hρ : 0 < ρ) (hρR0 : ρ ≤ 1 / R0) (r : ℝ) (hr : 0 ≤ r) :
      ∫⁻ ω, (∫⁻ x in {x : ℂ | 1 / ρ ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ max (c.1 * c.2.2.2) 0)
        ∂regularizedGMC P Xc c.1 r ω) ^ tst ∂P ≤ Ae * ENNReal.ofReal (ρ ^ κ) := by
    obtain ⟨hγ0, hγ2, -, -, -⟩ := hadmInf c hc
    have hρ1 : ρ ≤ 1 := hρR0.trans ((div_le_one (by linarith)).mpr (by linarith))
    have hinvρ : R0 ≤ 1 / ρ := (le_div_iff₀ hρ).mpr (by linarith [(le_div_iff₀ (by linarith : (0 : ℝ) < R0)).mp hρR0])
    have hγsq : c.1 ^ 2 * tst < 4 * tst := mul_lt_mul_of_pos_right (by nlinarith) htst
    have hK0b (r' : ℝ) (hr' : 0 ≤ r') :
        ∫⁻ ω, regularizedGMC P Xc c.1 r' ω (exteriorAnnulus R0 0) ^ tst ∂P ≤ K0 := by
      refine (lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono fun x hx => by
        rw [Metric.mem_ball, dist_zero_right]; have := hx.2; simp at this; linarith) htst.le).trans ?_
      have h := hC0b _ ⟨c, hc, rfl⟩ 0 (mem_closedBall_self le_rfl) (Real.exp (-r')) (2 * R0 + 1)
        (Real.exp_pos _) ((Real.exp_le_one_iff.mpr (by linarith)).trans (by linarith)) le_rfl
      simp only [cutoffWeightedGmcBallMass_zero_charge] at h
      refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) hC0.le))
      have hQ : c.1 * Q c.1 = 2 + c.1 ^ 2 / 2 := by rw [Q]; field_simp
      rw [sub_zero, hQ]; nlinarith
    have hext := cutoff_exterior_power_moment_le P X hX Xc hXc c.1 (hR02.trans hinvρ) (le_max_right _ 0) htst
      (fun r' hr' => exteriorAnnulus_moment_le_far P X hX Xc hXc c.1 hR02 hinvρ hK0b hr') hr
    have hcoeff := farExterior_coeff_le (κ := κ) hρ hρ1 (by linarith)
      (max_le ((le_abs_self _).trans (hEinf c hc)) hE) htst (by nlinarith) (by linarith [hκi c hc])
    have hG := geometric_factor_le hκpos (hκi c hc) le_rfl
    refine hext.trans ?_
    calc _ = ENNReal.ofReal ((2 * (1 / ρ)) ^ (max (c.1 * c.2.2.2) 0 * tst) *
              (1 / ρ / R0) ^ (-(2 * tst + c.1 ^ 2 * tst / 2 - c.1 ^ 2 * tst ^ 2 / 2))) * K0 *
            ((1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * tst + c.1 ^ 2 * tst / 2 -
              c.1 ^ 2 * tst ^ 2 / 2 - max (c.1 * c.2.2.2) 0 * tst)) ^ (1 / max 1 tst)) ^ (max 1 tst))⁻¹ := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _) K0]
      _ ≤ ENNReal.ofReal (2 ^ (E * tst) * R0 ^ (4 * tst) * ρ ^ κ) * K0 * Gm := by gcongr
      _ = Ae * ENNReal.ofReal (ρ ^ κ) := by rw [ENNReal.ofReal_mul (by positivity)]; dsimp [Ae]; ring
  -- Uniform weighted cutoff bounds at roots
  have hCk (k : Fin N) : ∃ C : ℝ, 0 < C ∧ ∀ c ∈ S, ∀ δ R : ℝ, 0 < δ → δ ≤ R → R ≤ 1 →
      (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc c.1 (max (c.2.2.1 k) 0) (c.2.1 k) R δ ω) tst ∂P) ≤
        ENNReal.ofReal (C * Real.rpow R (c.1 * (Q c.1 - max (c.2.2.1 k) 0) * tst - c.1 ^ 2 * tst ^ 2 / 2)) := by
    obtain ⟨C, hC, hCb⟩ := weightedCutoff_bound_uniform_compact P X hX Xc hXc _
      (hS.image_of_continuousOn ((continuous_fst.continuousOn).prodMk
        (((Continuous.max ((continuous_apply k).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
          continuous_const).continuousOn).prodMk continuousOn_const)))
      (by rintro _ ⟨c, hc, rfl⟩; exact hrootp c hc k) (closedBall 0 Zs) (isCompact_closedBall _ _) 1 one_pos
    exact ⟨C, hC, fun c hc δ R hδ hδR hR1 => hCb _ ⟨c, hc, rfl⟩ _ (by
      rw [mem_closedBall, dist_zero_right]
      exact (Finset.single_le_sum (f := fun j => ‖c.2.1 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans (hZc c hc))
      δ R hδ hδR hR1⟩
  choose Ck hCkpos hCkb using hCk
  set CRl := ((2 + 2 * Zs) / ρs) ^ ((N + 1) * E); set CEl := (2 : ℝ) ^ (N * E)
  set A : ℝ≥0∞ := 2 ^ tst * (2 ^ tst * ((N : ℝ≥0∞) ^ tst *
      ∑ k, ENNReal.ofReal CRl ^ tst * ENNReal.ofReal (Ck k)) + ENNReal.ofReal CEl ^ tst * Ae)
  have hfin (x : ℝ≥0∞) (hx : x ≠ ⊤) : x ^ tst < ⊤ := ENNReal.rpow_lt_top_of_nonneg htst.le hx
  refine ⟨min ρs (1 / R0), lt_min hρs (by positivity), A,
    ENNReal.mul_lt_top (hfin _ (by norm_num)) (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (hfin _ (by norm_num)) (ENNReal.mul_lt_top (hfin _ (ENNReal.natCast_ne_top N))
        (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.mul_lt_top (hfin _ ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top)),
       ENNReal.mul_lt_top (hfin _ ENNReal.ofReal_ne_top) hAe⟩),
    κ, hκpos, fun c hc ρ hρ hρ1 => ?_⟩
  obtain ⟨hγ0, hγ2, -, -, -⟩ := hadmInf c hc
  have hρs' : ρ ≤ ρs := hρ1.trans (min_le_left _ _)
  have hρR0 : ρ ≤ 1 / R0 := hρ1.trans (min_le_right _ _)
  have hρ1' : ρ ≤ 1 := hρs'.trans hρs1
  have hinvρ : R0 ≤ 1 / ρ := (le_div_iff₀ hρ).mpr (by linarith [(le_div_iff₀ (by linarith : (0 : ℝ) < R0)).mp hρR0])
  have hM : IsGMCOf P X c.1 (Mfam c.1) := hMfam c.1 ⟨hγ0, hγ2⟩
  set W : Fin N → Ω → ℝ≥0∞ := fun k ω => weightedGmcBallMass c.1 (Mfam c.1 ω) (max (c.2.2.1 k) 0) (c.2.1 k) ρ
  set V : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in {x : ℂ | 1 / ρ ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ max (c.1 * c.2.2.2) 0) ∂Mfam c.1 ω
  have hCRle : ENNReal.ofReal (((2 + 2 * ∑ j, ‖c.2.1 j‖) / ρs) ^
      (∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2|)) ≤ ENNReal.ofReal CRl :=
    ENNReal.ofReal_le_ofReal (real_rpow_le_rpow_of_le_of_le
      ((le_div_iff₀ hρs).mpr (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (c.2.1 j)]))
      (div_le_div_of_nonneg_right (by linarith [hZc c hc]) hρs.le)
      (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)) (by linarith [hSα c hc, hEinf c hc]))
  have hCEle : ENNReal.ofReal ((2 : ℝ) ^ (∑ j, |c.1 * c.2.2.1 j|)) ≤ ENNReal.ofReal CEl :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hSα c hc))
  have hpt : ∀ᵐ ω ∂P, (∫⁻ x in coulombBadRegion c.2.1 ρ, coulombWeight c.1 c.2.2.1 c.2.1 c.2.2.2 x ∂Mfam c.1 ω) ≤
      ∑ k, ENNReal.ofReal CRl * W k ω + 0 * 0 + ENNReal.ofReal CEl * V ω := by
    filter_upwards [ae_all_iff.mpr fun k => gmc_singleton_mass_eq_zero_ae P X hX c.1 hγ0 hγ2 _ hM (c.2.1 k)] with ω hω
    refine (lintegral_coulombBadRegion_le (Mfam c.1 ω) _ (measurable_coulombWeight _ _ _ _) c.2.1 ρ).trans ?_
    rw [mul_zero, add_zero]
    refine add_le_add (Finset.sum_le_sum fun k _ => ?_) ?_
    · rw [show W k ω = _ from rfl, weightedGmcBallMass, ← lintegral_const_mul _
        ((ENNReal.continuous_rpow_const.measurable).comp (ENNReal.measurable_ofReal.comp (measurable_id.sub_const _).norm))]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hω k)),
        ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hxk hx
      refine (coulombWeight_le_root c.1 c.2.2.1 c.2.1 c.2.2.2 k hρs hρs1 (fun j hj => hsep c hc j k hj)
        (Metric.ball_subset_ball hρs' hx) hxk).trans (mul_le_mul' hCRle (ENNReal.rpow_le_rpow_of_exponent_ge
        (ENNReal.ofReal_le_one.mpr (by rw [Metric.mem_ball, dist_eq_norm] at hx; linarith))
        (by linarith [mul_le_mul_of_nonneg_left (le_max_left (c.2.2.1 k) 0) hγ0.le])))
    · rw [show V ω = _ from rfl, ← lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _))]
      refine (setLIntegral_mono' (measurableSet_lt measurable_const measurable_norm) fun x hx => ?_).trans
        (lintegral_mono_set fun _ hx => le_of_lt hx)
      have h1ρ : (1 : ℝ) ≤ 1 / ρ := (le_div_iff₀ hρ).mpr (by linarith)
      refine (coulombWeight_le_exterior c.1 c.2.2.1 c.2.1 c.2.2.2 h1ρ (fun j => by
        linarith [(Finset.single_le_sum (f := fun j => ‖c.2.1 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (hZc c hc)])
        hx).trans (mul_le_mul' hCEle ?_)
      rw [ENNReal.rpow_eq_pow, ENNReal.ofReal_rpow_of_pos (by linarith)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (h1ρ.trans hx.le) (le_max_left _ _))
  refine (lintegral_rpow_le_of_le_pieces _ W (fun _ => 0) V (fun _ => ENNReal.ofReal CRl) 0 (ENNReal.ofReal CEl)
    (fun k => gmc_weighted_mass_aemeasurable P X hX c.1 hγ0 hγ2 _ hM _ _ _) aemeasurable_const
    (gmc_setLIntegral_aemeasurable P X hX c.1 hγ0 hγ2 _ hM _ (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _))
      _ (measurableSet_le measurable_const measurable_norm)) hpt htst).trans ?_
  have hWb (k : Fin N) : ∫⁻ ω, W k ω ^ tst ∂P ≤ ENNReal.ofReal (Ck k) * ENNReal.ofReal (ρ ^ κ) :=
    weightedGmcBallMoment_le_of_cutoff P X hX c.1 hγ0 hγ2 _ hM Xc hXc (max (c.2.2.1 k) 0) (le_max_right _ _)
      (c.2.1 k) ρ hρ tst htst _ fun δ hδ hδρ => (hCkb k c hc δ ρ hδ hδρ hρ1').trans <| by
        rw [← ENNReal.ofReal_mul (hCkpos k).le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hρ hρ1' (hκr k c hc)) (hCkpos k).le)
  have hVb : ∫⁻ ω, V ω ^ tst ∂P ≤ Ae * ENNReal.ofReal (ρ ^ κ) :=
    gmc_exterior_power_moment_le_of_cutoff P X hX c.1 hγ0 hγ2 _ hM Xc hXc (R := 1 / ρ) (le_max_right _ 0) htst _
      (fun r hr => hfarb c hc ρ hρ hρR0 r hr)
  simp only [ENNReal.zero_rpow_of_pos htst, zero_mul, add_zero]
  calc _ ≤ 2 ^ tst * (2 ^ tst * ((N : ℝ≥0∞) ^ tst *
            ∑ k, ENNReal.ofReal CRl ^ tst * (ENNReal.ofReal (Ck k) * ENNReal.ofReal (ρ ^ κ))) +
            ENNReal.ofReal CEl ^ tst * (Ae * ENNReal.ofReal (ρ ^ κ))) := by gcongr with k _; exact hWb k
    _ = A * ENNReal.ofReal (ρ ^ κ) := by
        rw [show ∑ k, ENNReal.ofReal CRl ^ tst * (ENNReal.ofReal (Ck k) * ENNReal.ofReal (ρ ^ κ)) =
          (∑ k, ENNReal.ofReal CRl ^ tst * ENNReal.ofReal (Ck k)) * ENNReal.ofReal (ρ ^ κ) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
        dsimp [A]; ring

end DOZZ.Proofs
