/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.WeightedCutoff.LargeScaleUniform

public section

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory
open scoped _root_.ENNReal _root_.NNReal

/-! # Uniform positive-charge weighted cutoff estimates -/

/-- Compact parameter uniformity for positive charges and orders at least one. The compact
set may contain charges of either sign; the estimate is asserted at its positive charges. -/
theorem cutoffWeightedGmcBallMoment_positive_compact_gamma_chart
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓ2 : Γ ⊆ Set.Ioo 0 2)
    (T : Set (ℝ × ℝ)) (hT : IsCompact T)
    (hTadm : ∀ γ ∈ Γ, ∀ t ∈ T, 1 ≤ t.2 ∧
      t.2 < min (4 / γ ^ 2) (2 / γ * (Q γ - t.1)))
    (q : ℝ) (hq : 1 < q) (hcrit : ∀ γ ∈ Γ, q < 4 / γ ^ 2)
    (hordersBound : ∀ t ∈ T, t.2 ≤ q) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Γ, ∀ t ∈ T, 0 < t.1 →
      ∀ z : ℂ, ∀ R : ℝ, 0 < R → R ≤ 1 / 2 → ‖z‖ + 2 * R ≤ 1 →
      ∀ δ : ℝ, 0 < δ → δ ≤ R →
      (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω ^ t.2 ∂P) ≤
        C * ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  obtain ⟨Aroot, hAroot, hballRoot⟩ := regularizedGMC_openBall_root_bound_compact_gamma_chart
    P X hX Xc hXc Γ hΓ (fun γ hγ => (hΓ2 hγ).1) q hq hcrit
  let U : Set (ℝ × (ℝ × ℝ)) := Γ ×ˢ T
  have hU : IsCompact U := hΓ.prod hT
  have hQcont : ContinuousOn (fun γ : ℝ => Q γ) Γ := by
    apply ContinuousOn.add
    · exact continuousOn_const.div continuousOn_id (fun γ hγ => (hΓ2 hγ).1.ne')
    · fun_prop
  have hQcomp : ContinuousOn (Q ·.1) U :=
    hQcont.comp continuousOn_fst (fun u hu => hu.1)
  let eta : ℝ × (ℝ × ℝ) → ℝ := fun u => weightedCutoffMomentScaleExponent u.1 u.2.1 u.2.2
  have hetaCont : ContinuousOn eta U := by
    dsimp [eta, weightedCutoffMomentScaleExponent]
    fun_prop
  have hetaPos : ∀ u ∈ U, 0 < eta u := by
    intro u hu
    have hadm := hTadm _ hu.1 _ hu.2
    exact weightedGmcMomentExponent_pos_of_sharp_range (hΓ2 hu.1).1
      (lt_of_lt_of_le zero_lt_one hadm.1) hadm.2
  obtain ⟨ε₀, hε₀, hε₀lower⟩ := hU.exists_forall_le' hetaCont hetaPos
  let ε := ε₀ / q
  have hε : 0 < ε := by exact div_pos hε₀ hq0
  let halfRatio := ENNReal.ofReal ((1 / 2) ^ ε)
  have hhalfReal : (1 / 2 : ℝ) ^ ε < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have hhalfRatio : halfRatio < 1 :=
    ENNReal.ofReal_lt_one.mpr (by assumption)
  have hden : 1 - halfRatio ≠ 0 := by
    intro h
    exact (not_le_of_gt hhalfRatio) (tsub_eq_zero_iff_le.mp h)
  let D := ENNReal.ofReal ((8 : ℝ) ^ (4 : ℝ)) +
    ENNReal.ofReal ((16 : ℝ) ^ (4 : ℝ)) * halfRatio * (1 - halfRatio)⁻¹
  have hD : D < ⊤ := by
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hden))⟩
  let B := max 1 (Aroot * D)
  have hB : B < ⊤ := by
    exact max_lt_iff.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top hAroot hD⟩
  have hBone : 1 ≤ B := by exact le_max_left _ _
  let C := B ^ q
  refine ⟨C, (by
    exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hq0.le hB.ne)), ?_⟩
  intro γ hγmem t ht hα z R hR hRhi hchart δ hδ hδR
  have hγ := (hΓ2 hγmem).1
  have hadm := hTadm γ hγmem t ht
  have hp0 := lt_of_lt_of_le zero_lt_one hadm.1
  have hpq' := hordersBound t ht
  have hmargin : ε ≤ weightedCutoffMomentScaleExponent γ t.1 t.2 / t.2 := by
    have hfirst : ε₀ / q ≤ ε₀ / t.2 := by
      apply (div_le_div_iff₀ hq0 hp0).2
      exact mul_le_mul_of_nonneg_left hpq' hε₀.le
    have hsecond := div_le_div_of_nonneg_right (hε₀lower (γ, t) ⟨hγmem, ht⟩) hp0.le
    exact hfirst.trans hsecond
  have hγsqP : γ ^ 2 * t.2 < 4 := by
    have h := (lt_div_iff₀ (sq_pos_of_pos hγ)).mp (lt_of_lt_of_le hadm.2 (min_le_left _ _))
    nlinarith [h]
  have hγsq : γ ^ 2 < 4 := by
    have hle : γ ^ 2 ≤ γ ^ 2 * t.2 := by
      bound
    linarith
  have hβupper :
      (2 * t.2 + γ ^ 2 * t.2 / 2 - γ ^ 2 * t.2 ^ 2 / 2) / t.2 ≤ 4 := by
    conv_lhs => equals 2 + γ ^ 2 / 2 - γ ^ 2 * t.2 / 2 => field_simp
    nlinarith [hγsq]
  have hDterm : ENNReal.ofReal ((1 / 8)⁻¹ ^
        ((2 * t.2 + γ ^ 2 * t.2 / 2 - γ ^ 2 * t.2 ^ 2 / 2) / t.2)) +
      ENNReal.ofReal ((2 / (1 / 8)) ^
        ((2 * t.2 + γ ^ 2 * t.2 / 2 - γ ^ 2 * t.2 ^ 2 / 2) / t.2)) * halfRatio *
        (1 - halfRatio)⁻¹ ≤ D := by
    apply add_le_add (by
      apply ENNReal.ofReal_le_ofReal
      conv_lhs => lhs; norm_num
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hβupper)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by
        apply ENNReal.ofReal_le_ofReal
        have h16 : 2 / (1 / 8 : ℝ) = 16 := by norm_num
        exact h16 ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) hβupper) (by positivity)) (by positivity)
  have hK : cutoffWeightedPositiveScaleRootBoundConstant Aroot γ t.2 ε ≤ B := by
    trans Aroot * D
    · unfold cutoffWeightedPositiveScaleRootBoundConstant
      gcongr
    exact le_max_right _ _
  exact ((cutoffWeightedGmcBallMoment_positive_scale_of_root_bound_ge_one
    P X hX Xc hXc γ t.1 t.2 hγ hα hadm.1 hadm.2
    ε hε hmargin Aroot hAroot
    (fun z R δ hR hRhalf hδ hδR hlocal =>
      hballRoot γ hγmem t.2 hadm.1 hpq' z R δ hR hRhalf hδ hδR hlocal)).2 z R hR hRhi hchart δ hδ hδR).trans
    (mul_le_mul_of_nonneg_right (by
      refine le_trans (ENNReal.rpow_le_rpow hK (le_of_lt hp0)) ?_
      exact ENNReal.rpow_le_rpow_of_exponent_le hBone hpq') (by positivity))

/-! # The compact finite-chart weighted cutoff bound for all positive orders -/

/-! # The weighted cutoff bound at small radii and arbitrary compact centers -/

theorem cutoffWeightedGmcBallMoment_compact_gamma_small_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓ2 : Γ ⊆ Set.Ioo 0 2)
    (T : Set (ℝ × ℝ)) (hT : IsCompact T)
    (hTadm : ∀ γ ∈ Γ, ∀ t ∈ T, 0 < t.2 ∧
      t.2 < min (4 / γ ^ 2) (2 / γ * (Q γ - t.1)))
    (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Γ, ∀ t ∈ T, ∀ z ∈ K, ∀ R δ : ℝ,
      0 < R → R ≤ 1 / 2 → 0 < δ → δ ≤ R →
      (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω ^ t.2 ∂P) ≤
        ENNReal.ofReal (C * R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) := by
  have cutoffWeightedGmcBallMoment_compact_gamma_chart :
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Γ, ∀ t ∈ T, ∀ z : ℂ, ∀ R δ : ℝ,
        0 < R → R ≤ 1 / 2 → ‖z‖ + 2 * R ≤ 1 → 0 < δ → δ ≤ R →
        (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω ^ t.2 ∂P) ≤
          C * ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) := by
    classical
    rcases Set.eq_empty_or_nonempty Γ with hΓe | hΓn
    · refine ⟨0, by simp, ?_⟩
      simp [hΓe]
    rcases Set.eq_empty_or_nonempty T with hTe | hTn
    · refine ⟨0, by simp, ?_⟩
      simp [hTe]
    obtain ⟨q, hq, hqcrit, hqorders⟩ := exists_weighted_cutoff_order_cap Γ hΓ hΓn hΓ2 T hT hTn
      (fun γ hγ t ht => lt_of_lt_of_le (hTadm γ hγ t ht).2 (min_le_left _ _))
    let Ts := T ∩ {t | t.2 ≤ 1}
    let Tp := T ∩ {t | 1 ≤ t.2}
    have hTs : IsCompact Ts := hT.inter_right (isClosed_Iic.preimage continuous_snd)
    have hTp : IsCompact Tp := hT.inter_right (isClosed_Ici.preimage continuous_snd)
    obtain ⟨Cs, hCs, hs⟩ := cutoffWeightedGmcBallMoment_subunit_compact_gamma_parameters_chart
      P X hX Γ hΓ hΓ2 Xc hXc Ts hTs (by
        intro γ hγ t ht
        exact ⟨(hTadm γ hγ t ht.1).1, ht.2, (hTadm γ hγ t ht.1).2⟩)
    obtain ⟨Cp, hCp, hpos⟩ := cutoffWeightedGmcBallMoment_positive_compact_gamma_chart
      P X hX Xc hXc Γ hΓ hΓ2 Tp hTp (by
        intro γ hγ t ht
        exact ⟨ht.2, (hTadm γ hγ t ht.1).2⟩) q hq hqcrit (fun t ht => hqorders t ht.1)
    obtain ⟨Cn, hCn, hnonpos⟩ := cutoffWeightedGmcBallMoment_nonpos_compact_gamma_chart
      P X hX Xc hXc Γ hΓ (fun γ hγ => (hΓ2 hγ).1) Tp hTp (fun t ht => ht.2)
      q hq hqcrit (fun t ht => hqorders t ht.1)
    refine ⟨max Cs (max Cp Cn), max_lt_iff.mpr ⟨hCs, max_lt_iff.mpr ⟨hCp, hCn⟩⟩, ?_⟩
    intro γ hγ t ht z R δ hR hRhalf hchart hδ hδR
    by_cases hp : t.2 ≤ 1
    · exact (hs z R hR hRhalf hchart γ hγ t ⟨ht, hp⟩ δ hδ hδR).trans
        (mul_le_mul_left (le_max_left _ _) _)
    have htp : t ∈ Tp := ⟨ht, (le_of_not_ge hp)⟩
    by_cases hα : 0 < t.1
    · exact (hpos γ hγ t htp hα z R hR hRhalf hchart δ hδ hδR).trans
        (mul_le_mul_left ((le_max_left _ _).trans (le_max_right _ _)) _)
    · exact (hnonpos γ hγ t htp (le_of_not_gt hα) z R hR hRhalf hchart δ hδ hδR).trans
        (mul_le_mul_left ((le_max_right _ _).trans (le_max_right _ _)) _)
  obtain ⟨A, hA, hmove⟩ := cutoffWeightedGmcBallMoment_translate_compact
    P X hX Xc hXc Γ hΓ T hT K hK
  obtain ⟨D, hD, hchart⟩ := cutoffWeightedGmcBallMoment_compact_gamma_chart
  let E : ℝ≥0∞ := ENNReal.ofReal A * D
  have hE : E < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD
  let C := E.toReal + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  intro γ hγ t ht z hz R δ hR hRhalf hδ hδR
  calc
    _ ≤ ENNReal.ofReal A * _ := (hmove γ hγ t ht z hz R δ hR hRhalf hδ hδR)
    _ ≤ ENNReal.ofReal A * (D * _) := mul_le_mul_right (hchart γ hγ t ht 0 R δ hR hRhalf (by simp; linarith) hδ hδR) _
    _ = E * ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) :=
      (mul_assoc _ _ _).symm
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) :=
      mul_le_mul_left (by
        rw [← ENNReal.ofReal_toReal hE.ne]
        apply ENNReal.ofReal_le_ofReal
        linarith) _
    _ = _ := (ENNReal.ofReal_mul hC.le).symm

/-! # Compact bounds for the deterministic weight and scale factors -/

theorem exists_compact_cutoff_weight_bound
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (T : Set (ℝ × ℝ)) (hT : IsCompact T)
    (a b : ℝ) (ha : 0 < a) :
    ∃ W : ℝ, 0 < W ∧ ∀ γ ∈ Γ, ∀ t ∈ T, ∀ s ∈ Set.Icc a b,
      s ^ (-γ * t.1) ≤ W := by
  have hf : ContinuousOn (fun u => u.2.2 ^ (-u.1 * u.2.1.1)) (Γ ×ˢ (T ×ˢ Set.Icc a b)) := by
    apply ContinuousOn.rpow
    · fun_prop
    · fun_prop
    · grind
  obtain ⟨W, hW, hnorm⟩ := ((hΓ.prod (hT.prod isCompact_Icc)).image_of_continuousOn hf).isBounded.exists_pos_norm_le
  refine ⟨W, hW, ?_⟩
  intro γ hγ t ht s hs
  have h := hnorm _ ⟨(γ, t, s), ⟨hγ, ht, hs⟩, rfl⟩
  exact (le_abs_self _).trans (by assumption)

theorem exists_compact_cutoff_scale_bounds
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓpos : ∀ γ ∈ Γ, 0 < γ)
    (T : Set (ℝ × ℝ)) (hT : IsCompact T) (a b : ℝ) (ha : 0 < a) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧
      (∀ γ ∈ Γ, ∀ t ∈ T, a ^ weightedCutoffMomentScaleExponent γ t.1 t.2 ≤ U) ∧
      (∀ γ ∈ Γ, ∀ t ∈ T, ∀ R ∈ Set.Icc a b,
        L ≤ R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) := by
  let S : Set (ℝ × ((ℝ × ℝ) × ℝ)) := Γ ×ˢ (T ×ˢ Set.Icc a b)
  have hS : IsCompact S := hΓ.prod (hT.prod isCompact_Icc)
  have hQ : ContinuousOn (fun γ : ℝ => Q γ) Γ := by
    apply ContinuousOn.add
    · exact continuousOn_const.div continuousOn_id (fun γ hγ => (hΓpos γ hγ).ne')
    · fun_prop
  have hQS : ContinuousOn (Q ·.1) S :=
    hQ.comp continuousOn_fst (fun u hu => hu.1)
  let f : ℝ × ((ℝ × ℝ) × ℝ) → ℝ := fun u =>
    u.2.2 ^ weightedCutoffMomentScaleExponent u.1 u.2.1.1 u.2.1.2
  have hf : ContinuousOn f S := by
    dsimp [f, weightedCutoffMomentScaleExponent]
    apply ContinuousOn.rpow
    · fun_prop
    · fun_prop
    · grind
  obtain ⟨L, hL, hLower⟩ := hS.exists_forall_le' hf (fun u hu =>
    Real.rpow_pos_of_pos (ha.trans_le hu.2.2.1) _)
  let V := Γ ×ˢ T
  have hQV : ContinuousOn (Q ·.1) V :=
    hQ.comp continuousOn_fst (fun u hu => hu.1)
  let g : ℝ × (ℝ × ℝ) → ℝ := fun u => a ^ weightedCutoffMomentScaleExponent u.1 u.2.1 u.2.2
  have hg : ContinuousOn g V := by
    have ha0 := ha.ne'
    dsimp [g, weightedCutoffMomentScaleExponent]
    fun_prop
  obtain ⟨U, hU, hnorm⟩ := ((hΓ.prod hT).image_of_continuousOn hg).isBounded.exists_pos_norm_le
  refine ⟨L, U, hL, hU, ?_, ?_⟩
  · intro γ hγ t ht
    have h := hnorm _ ⟨(γ, t), ⟨hγ, ht⟩, rfl⟩
    exact (le_abs_self _).trans (by assumption)
  · intro γ hγ t ht R hR
    exact hLower (γ, t, R) ⟨hγ, ht, hR⟩

/-! # Uniform fine-cutoff moments on bounded disks -/

theorem regularizedGMC_bounded_ball_moment_compact_gamma_fine
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓpos : ∀ γ ∈ Γ, 0 < γ)
    (q : ℝ) (hq : 1 < q) (hcrit : ∀ γ ∈ Γ, q < 4 / γ ^ 2)
    (B : ℝ) (hB : 0 < B) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ γ ∈ Γ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 →
      (∫⁻ ω, (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball 0 B)) ^ q ∂P) ≤ D := by
  classical
  let K : Set ℂ := Metric.closedBall 0 B
  let U := {w : ℂ // w ∈ K}
  obtain ⟨S, hcover⟩ := (isCompact_closedBall (0 : ℂ) B).elim_finite_subcover
    (fun w : U => Metric.ball (w : ℂ) (1 / 8 : ℝ)) (fun _ => Metric.isOpen_ball)
    (by intro x hx; exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by norm_num)⟩)
  have hSne : S.Nonempty := by
    have hzero : 0 ∈ K := by simp [K]; positivity
    have hc := hcover hzero
    simp only [Set.mem_iUnion] at hc
    obtain ⟨w, hw, _⟩ := hc
    exact ⟨w, hw⟩
  obtain ⟨A, hA, hroot⟩ := regularizedGMC_openBall_root_bound_compact_gamma_small_chart
    P X hX Xc hXc Γ hΓ hΓpos q hq hcrit
  obtain ⟨M, hM, hmove⟩ := cutoffWeightedGmcBallMoment_translate_compact P X hX Xc hXc Γ hΓ
    {(0, q)} isCompact_singleton K (isCompact_closedBall 0 B)
  let H : ℝ≥0∞ := ENNReal.ofReal M * A ^ q
  have hH : H < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith) hA.ne))
  let D := S.card ^ q * S.card * H
  refine ⟨D, ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg
      (by linarith) (ENNReal.natCast_ne_top _))) (by simp)) hH, ?_⟩
  intro γ hγ δ hδ hδsmall
  let μ := regularizedGMC P Xc γ (Real.log (1 / δ))
  let f : U → Ω → ℝ≥0∞ := fun w ω => μ ω (Metric.ball w (1 / 8))
  have heq (z : ℂ) (ω : Ω) : cutoffWeightedGmcBallMass P Xc γ 0 z (1 / 8) δ ω =
      μ ω (Metric.ball z (1 / 8)) := by simp [cutoffWeightedGmcBallMass, μ]
  have hlocal (w : U) : (∫⁻ ω, f w ω ^ q ∂P) ≤ H := by
    have h := hmove γ hγ (0, q) (by simp) _ w.property _ δ
      (by norm_num) (by norm_num) hδ hδsmall
    simp only [heq] at h
    refine h.trans (mul_le_mul_right ?_ _)
    have hr := (hroot γ hγ q hq.le le_rfl 0 _ δ (by norm_num)
      (by norm_num) hδ hδsmall (by norm_num)).1
    exact (ENNReal.rpow_inv_le_iff (by linarith)).mp (by simpa [μ, one_div] using hr)
  have hmass (ω : Ω) : μ ω (Metric.ball 0 B) ≤ ∑ w ∈ S, f w ω := by
    exact le_trans (measure_mono (Metric.ball_subset_closedBall.trans hcover)) (measure_biUnion_finset_le _ _)
  have hmeas (w : U) : AEMeasurable (fun ω => f w ω ^ q) P :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (regularizedGMC_mass_aemeasurable P X hX Xc hXc γ (Real.log (1 / δ))
        (Metric.ball (w : ℂ) (1 / 8)) Metric.isOpen_ball.measurableSet)
  refine le_of_le_of_eq (b := S.card ^ q * ∑ _w ∈ S, H) ?_ ?_
  · trans ∫⁻ ω, S.card ^ q * ∑ w ∈ S, f w ω ^ q ∂P
    · apply lintegral_mono
      intro ω
      exact (ENNReal.rpow_le_rpow (hmass ω) (by linarith)).trans
        (ennreal_finset_sum_rpow_le_card_rpow_sum S hSne _ q (by linarith))
    rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ (fun w hw => hmeas w)),
      lintegral_finsetSum' S (f := fun w ω => (f w ω) ^ q) (fun w hw => hmeas w)]
    bound
  simp [D]; ac_rfl

/-! # Separating a bounded singular core from the outer part of a cutoff mass -/

theorem cutoffWeightedGmcBallMass_le_inner_add_outer
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ)
    (γ α a r₀ W B R δ : ℝ) (z : ℂ)
    (hR : a ≤ R) (hR₀ : R ≤ r₀) (hδ : 0 < δ) (hδR : δ ≤ R)
    (hz : ‖z‖ + R ≤ B)
    (hW : ∀ s ∈ Set.Icc a (2 * r₀), s ^ (-γ * α) ≤ W) (ω : Ω) :
    cutoffWeightedGmcBallMass P Xc γ α z R δ ω ≤
      cutoffWeightedGmcBallMass P Xc γ α z a δ ω +
        ENNReal.ofReal W * regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball 0 B) := by
  have _ := hR
  let μ := regularizedGMC P Xc γ (Real.log (1 / δ)) ω
  let w : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α))
  have hw : Measurable w := by fun_prop
  have hball : Metric.ball z R ⊆ Metric.ball (0 : ℂ) B := by
    intro x hx
    have hx' := hx
    simp [Metric.mem_ball, dist_eq_norm] at hx'
    have hn := norm_add_le (x - z) z
    rw [sub_add_cancel] at hn
    simpa using lt_of_le_of_lt hn (by linarith)
  calc
    _ ≤ ∫⁻ x in Metric.ball z R, (Metric.ball z a).indicator w x + ENNReal.ofReal W ∂μ := by
      apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
      intro x hx
      by_cases hxa : x ∈ Metric.ball z a
      · simp only [Set.indicator_of_mem hxa]
        bound
      · have hx' := hx
        simp [Metric.mem_ball, dist_eq_norm] at hx'
        have hxa' : a ≤ ‖x - z‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hxa
        simp only [Set.indicator_of_notMem hxa, zero_add]
        exact ENNReal.ofReal_le_ofReal (hW _ ⟨by linarith, by linarith⟩)
    _ = (∫⁻ x in Metric.ball z R, (Metric.ball z a).indicator w x ∂μ) +
        ENNReal.ofReal W * μ (Metric.ball z R) := by
      simp
    _ ≤ (∫⁻ x, (Metric.ball z a).indicator w x ∂μ) +
        ENNReal.ofReal W * μ (Metric.ball 0 B) :=
      add_le_add (lintegral_mono' Measure.restrict_le_self le_rfl)
        (mul_le_mul_right (measure_mono hball) _)
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet]; rfl

theorem cutoffWeightedGmcBallMass_le_coarse_weight
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ)
    (γ α a r₀ W B R δ : ℝ) (z : ℂ)
    (hR₀ : R ≤ r₀) (hδa : a ≤ δ) (hδR : δ ≤ R) (hz : ‖z‖ + R ≤ B)
    (hW : ∀ s ∈ Set.Icc a (2 * r₀), s ^ (-γ * α) ≤ W) (ω : Ω) :
    cutoffWeightedGmcBallMass P Xc γ α z R δ ω ≤
      ENNReal.ofReal W * regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball 0 B) := by
  let μ := regularizedGMC P Xc γ (Real.log (1 / δ)) ω
  have hball : Metric.ball z R ⊆ Metric.ball (0 : ℂ) B := by
    intro x hx
    have hx' := hx
    simp [Metric.mem_ball, dist_eq_norm] at hx'
    have hn := norm_add_le (x - z) z
    rw [sub_add_cancel] at hn
    simpa using lt_of_le_of_lt hn (by linarith)
  calc
    _ ≤ ∫⁻ _x in Metric.ball z R, ENNReal.ofReal W ∂μ := by
      apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
      intro x hx
      have hx' := hx
      simp [Metric.mem_ball, dist_eq_norm] at hx'
      exact ENNReal.ofReal_le_ofReal (hW _
        ⟨by linarith [norm_nonneg (x - z)], by linarith⟩)
    _ = ENNReal.ofReal W * μ (Metric.ball z R) := by
      simp
  exact mul_le_mul_right (measure_mono hball) _

theorem ennreal_rpow_add_le_uniform_order_cap (a b : ℝ≥0∞) (p q : ℝ)
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    (a + b) ^ p ≤ 2 ^ q * (a ^ p + b ^ p) := by
  have htwo : (2 : ℝ≥0∞) ^ p ≤ 2 ^ q :=
    ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hpq
  rcases le_total a b with hab | hba
  · have hadd : a + b ≤ 2 * b := by simpa [two_mul, add_comm] using add_le_add_right hab b
    refine le_trans (ENNReal.rpow_le_rpow hadd hp) ?_
    exact ENNReal.mul_rpow_of_nonneg _ _ hp ▸ mul_le_mul' htwo (le_add_of_nonneg_left (by positivity))
  · refine le_trans ?_ (mul_le_mul' htwo (le_add_of_nonneg_right (by positivity)))
    exact le_of_le_of_eq (ENNReal.rpow_le_rpow (by simpa [two_mul, add_comm] using add_le_add_left hba a) hp) (ENNReal.mul_rpow_of_nonneg _ _ hp)

/-! # Uniform bounded-disk moments at coarse physical cutoffs -/

theorem regularizedGMC_bounded_ball_moment_coarse_uniform_gamma
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (q : ℝ) (hq : 1 < q) (B r₀ : ℝ) (hB : 0 ≤ B) (hr₀ : 0 < r₀) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ γ : ℝ, 0 < γ → γ < 2 → ∀ δ : ℝ,
      1 / 8 ≤ δ → δ ≤ r₀ →
      (∫⁻ ω, (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball 0 B)) ^ q ∂P) ≤ D := by
  let V : ℝ := Real.log 8 + 2 * Real.log (1 + B + r₀)
  have hV : 0 ≤ V := by
    have h1 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)
    have h2 := Real.log_nonneg (show 1 ≤ 1 + B + r₀ by linarith)
    positivity
  let D : ℝ≥0∞ := gmcReferenceMeasure (Metric.ball 0 B) ^ q *
    ENNReal.ofReal (Real.exp (4 * (q ^ 2 - q) / 2 * V))
  have htop : gmcReferenceMeasure (Metric.ball 0 B) ≠ ⊤ :=
    ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _))
  refine ⟨D, ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith) htop))
    ENNReal.ofReal_lt_top, ?_⟩
  intro γ hγ hγ2 δ hδa hδr
  have hδ : 0 < δ := by linarith
  let r : ℝ := Real.log (1 / δ)
  have hcut : Real.exp (-r) = δ := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have h := regularizedGMC_moment_upper_of_variance_bound P X hX Xc hXc γ r q V hq.le
    (Metric.ball 0 B) Metric.isOpen_ball.measurableSet (by
      /- A bounded circle radius and a bounded cutoff time give a uniform variance bound.
This also covers physical cutoffs larger than one. -/
      have gmcCircle_variance_le_bounded_radius (B U T r : ℝ) (hB : 0 ≤ B) (hU : 0 ≤ U)
          (hrT : r ≤ T) (hrU : Real.exp (-r) ≤ U) (x : ℂ) (hx : ‖x‖ ≤ B) :
          gaussianVariance P (fun ω => Xc ω x r) ≤ T + 2 * Real.log (1 + B + U) := by
        let _ := circleMeasure_isProbability x r
        have hpin := integrable_log_normPlus_circleMeasure x r
        have hpinUpper : (∫ z, Real.log (normPlus z) ∂circleMeasure x r) ≤ Real.log (1 + B + U) := by
          simpa using integral_mono_ae hpin (integrable_const _) (by
            filter_upwards [ae_norm_sub_center_circleMeasure x r] with z hz
            have hn : ‖z‖ ≤ U + B := by
              trans ‖z - x‖ + ‖x‖
              · refine le_of_eq_of_le ?_ (norm_add_le _ _)
                congr 1; abel
              bound
            apply Real.log_le_log (by dsimp [normPlus]; positivity)
            exact max_le (by linarith) (by linarith))
        rw [gaussianVariance, isCircleAverage_covariance P X hX Xc hXc x x r r]
        change circleSelfEnergy x r ≤ _
        rw [circleSelfEnergy_eq]
        linarith
      intro x hx
      have hx' := le_of_lt (by simpa using hx)
      refine gmcCircle_variance_le_bounded_radius B r₀ _ r
        hB hr₀.le ?_ (by exact hcut ▸ hδr) x hx'
      apply Real.log_le_log (by positivity)
      apply (div_le_iff₀ hδ).mpr
      linarith)
  have hexp : γ ^ 2 * (q ^ 2 - q) / 2 * V ≤ 4 * (q ^ 2 - q) / 2 * V := by
    have hγsq : γ ^ 2 ≤ 4 := by nlinarith
    have hcoef : 0 ≤ (q ^ 2 - q) / 2 * V := mul_nonneg (by nlinarith) hV
    nlinarith [mul_le_mul_of_nonneg_right hγsq hcoef]
  apply h.trans
  bound

/-! # Uniform weighted moments at radii bounded away from zero -/

theorem cutoffWeightedGmcBallMoment_compact_gamma_large_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓ2 : Γ ⊆ Set.Ioo 0 2)
    (T : Set (ℝ × ℝ)) (hT : IsCompact T)
    (hTadm : ∀ γ ∈ Γ, ∀ t ∈ T, 0 < t.2 ∧
      t.2 < min (4 / γ ^ 2) (2 / γ * (Q γ - t.1)))
    (K : Set ℂ) (hK : IsCompact K) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ E : ℝ≥0∞, E < ⊤ ∧ ∀ γ ∈ Γ, ∀ t ∈ T, ∀ z ∈ K, ∀ R δ : ℝ,
      1 / 8 ≤ R → R ≤ r₀ → 0 < δ → δ ≤ R →
      (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω ^ t.2 ∂P) ≤ E := by
  let _ := hX.1
  classical
  rcases Set.eq_empty_or_nonempty Γ with hΓe | hΓn
  · refine ⟨0, by simp, ?_⟩
    simp [hΓe]
  rcases Set.eq_empty_or_nonempty T with hTe | hTn
  · refine ⟨0, by simp, ?_⟩
    simp [hTe]
  obtain ⟨q, hq, hqcrit, hqorders⟩ := exists_weighted_cutoff_order_cap Γ hΓ hΓn hΓ2 T hT hTn
    (fun γ hγ t ht => lt_of_lt_of_le (hTadm γ hγ t ht).2 (min_le_left _ _))
  obtain ⟨B₀, hB₀, hnorm⟩ := hK.isBounded.exists_pos_norm_le
  let B := B₀ + r₀ + 1
  have hB : 0 < B := by positivity
  obtain ⟨Dfine, hDfine, hfine⟩ := regularizedGMC_bounded_ball_moment_compact_gamma_fine
    P X hX Xc hXc Γ hΓ (fun γ hγ => (hΓ2 hγ).1) q hq hqcrit B hB
  obtain ⟨Dcoarse, hDcoarse, hcoarse⟩ := regularizedGMC_bounded_ball_moment_coarse_uniform_gamma
    P X hX Xc hXc q hq B r₀ hB.le hr₀
  obtain ⟨W, hW, hweight⟩ := exists_compact_cutoff_weight_bound Γ hΓ T hT
    (1 / 8) (2 * r₀) (by norm_num)
  obtain ⟨Cs, hCs, hsmall⟩ := cutoffWeightedGmcBallMoment_compact_gamma_small_bound
    P X hX Xc hXc Γ hΓ hΓ2 T hT hTadm K hK
  obtain ⟨L, U, hL, hU, hupper, hlower⟩ := exists_compact_cutoff_scale_bounds
    Γ hΓ (fun γ hγ => (hΓ2 hγ).1) T hT (1 / 8) r₀ (by norm_num)
  let c := ENNReal.ofReal W
  have hcq : c ^ q < ⊤ := lt_top_iff_ne_top.mpr
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
  let Ef := 1 + c ^ q * Dfine
  let Ec := 1 + c ^ q * Dcoarse
  have hEf := ENNReal.add_lt_top.mpr
    ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top hcq hDfine⟩
  have hEc := ENNReal.add_lt_top.mpr
    ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top hcq hDcoarse⟩
  let Ei : ℝ≥0∞ := ENNReal.ofReal (Cs * U)
  let Efg := 2 ^ q * (Ei + Ef)
  have htwo : (2 : ℝ≥0∞) ^ q < ⊤ := lt_top_iff_ne_top.mpr
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
  refine ⟨Efg + Ec, ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top htwo
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hEf⟩), hEc⟩, ?_⟩
  intro γ hγ t ht z hz R δ hRa hR₀ hδ hδR
  have hp0 := (hTadm γ hγ t ht).1
  have hpq := hqorders t ht
  have hzB : ‖z‖ + R ≤ B := by
    have hn := hnorm z hz
    linarith
  let f : Ω → ℝ≥0∞ := fun ω => regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball 0 B)
  have hf := regularizedGMC_mass_aemeasurable P X hX Xc hXc γ
    (Real.log (1 / δ)) (Metric.ball 0 B) Metric.isOpen_ball.measurableSet
  by_cases hδfine : δ ≤ 1 / 8
  · have cutoffWeightedGmcBallMass_aemeasurable :
        AEMeasurable
          (fun ω => cutoffWeightedGmcBallMass P Xc γ t.1 z (1 / 8) δ ω) P := by
      let f : ℂ → ℝ≥0∞ := fun x => (Metric.ball z (1 / 8)).indicator
        (fun x => ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * t.1))) x
      have hf : Measurable f := by
        apply Measurable.indicator
        · fun_prop
        · exact Metric.isOpen_ball.measurableSet
      have hμ : Measurable
          (fun ω => regularizedGMC P Xc γ (Real.log (1 / δ)) ω) :=
        regularizedGMC_measurable P X hX Xc hXc γ (Real.log (1 / δ))
      have hmeas : Measurable
          (fun ω => ∫⁻ x, f x ∂regularizedGMC P Xc γ (Real.log (1 / δ)) ω) :=
        (Measure.measurable_lintegral hf).comp hμ
      apply hmeas.aemeasurable.congr
      filter_upwards [] with ω
      rw [cutoffWeightedGmcBallMass, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
    let a : Ω → ℝ≥0∞ := fun ω => cutoffWeightedGmcBallMass P Xc γ t.1 z (1 / 8) δ ω
    let b : Ω → ℝ≥0∞ := (c * f ·)
    have ha : AEMeasurable (a · ^ t.2) P :=
      ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        (cutoffWeightedGmcBallMass_aemeasurable)
    have houter :=
      lintegral_lower_rpow_const_mul_le P f hf c Dfine t.2 q hp0.le hpq
        (hfine γ hγ δ hδ hδfine)
    have hmass :=
      cutoffWeightedGmcBallMass_le_inner_add_outer P Xc γ t.1 (1 / 8) r₀ W B R δ z
        hRa hR₀ hδ hδR hzB (hweight γ hγ t ht)
    have hmain : (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω ^ t.2 ∂P) ≤ Efg := by
      refine le_trans ?_ (mul_le_mul_right (add_le_add (by
        have h := hsmall γ hγ t ht z hz _ δ (by norm_num) (by norm_num) hδ hδfine
        apply h.trans
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hupper γ hγ t ht) hCs.le)) houter) _)
      rw [← lintegral_add_left' ha, ← lintegral_const_mul' _ _ htwo.ne]
      apply lintegral_mono
      intro ω
      exact (ENNReal.rpow_le_rpow (hmass ω) hp0.le).trans
        (ennreal_rpow_add_le_uniform_order_cap _ _ _ q hp0.le hpq)
    exact hmain.trans (le_add_of_nonneg_right (by positivity))
  · have hδa := le_of_not_ge hδfine
    have hmain := (lintegral_mono (fun ω => ENNReal.rpow_le_rpow (cutoffWeightedGmcBallMass_le_coarse_weight P Xc γ t.1 (1 / 8) r₀ W B R δ z
      hR₀ hδa hδR hzB (hweight γ hγ t ht) ω) hp0.le)).trans (lintegral_lower_rpow_const_mul_le P f hf c Dcoarse t.2 q hp0.le hpq
      (hcoarse γ (hΓ2 hγ).1 (hΓ2 hγ).2 δ hδa (hδR.trans hR₀)))
    exact hmain.trans (le_add_of_nonneg_left (by positivity))

/-! # Weighted cutoff bounds uniform in the coupling

The compact-center location comparison and local scaling prove the small-radius estimate.
At larger radii a fixed singular core is combined with a bounded outer weight. Gaussian
Jensen controls coarse physical cutoffs, including cutoffs larger than one.
-/

theorem equatorGFF_GMC_weighted_cutoff_bound_uniform_gamma
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓ2 : Γ ⊆ Set.Ioo 0 2)
    (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : IsCircleAverage P X Xc)
    (T : Set (ℝ × ℝ)) (hT : IsCompact T)
    (hTadm : ∀ γ ∈ Γ, ∀ t ∈ T, t.1 < Q γ ∧ 0 < t.2 ∧
      t.2 < min (4 / γ ^ 2) (2 / γ * (Q γ - t.1)))
    (K : Set ℂ) (hK : IsCompact K) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Γ, ∀ t ∈ T, ∀ z ∈ K, ∀ δ R : ℝ,
      0 < δ → δ ≤ R → R ≤ r₀ →
      (∫⁻ ω, ENNReal.rpow
        (cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω) t.2 ∂P) ≤
        ENNReal.ofReal (C * Real.rpow R
          (γ * (Q γ - t.1) * t.2 - γ ^ 2 * t.2 ^ 2 / 2)) := by
  have hadm : ∀ γ ∈ Γ, ∀ t ∈ T, 0 < t.2 ∧
      t.2 < min (4 / γ ^ 2) (2 / γ * (Q γ - t.1)) :=
    fun γ hγ t ht => (hTadm γ hγ t ht).2
  obtain ⟨Cs, hCs, hsmall⟩ := cutoffWeightedGmcBallMoment_compact_gamma_small_bound
    P X hX Xc hXc Γ hΓ hΓ2 T hT hadm K hK
  obtain ⟨E, hE, hlarge⟩ := cutoffWeightedGmcBallMoment_compact_gamma_large_uniform
    P X hX Xc hXc Γ hΓ hΓ2 T hT hadm K hK r₀ hr₀
  obtain ⟨L, U, hL, hU, hupper, hlower⟩ := exists_compact_cutoff_scale_bounds
    Γ hΓ (fun γ hγ => (hΓ2 hγ).1) T hT (1 / 8) r₀ (by norm_num)
  let Cl := (E.toReal + 1) / L
  have hCl : 0 < Cl := by positivity
  refine ⟨max Cs Cl, hCs.trans_le (le_max_left _ _), ?_⟩
  intro γ hγ t ht z hz δ R hδ hδR hR₀
  have hR := hδ.trans_le hδR
  by_cases hRsmall : R ≤ 1 / 2
  · apply (hsmall γ hγ t ht z hz R δ hR hRsmall hδ hδR).trans
    bound
  have hRa : 1 / 8 ≤ R := by linarith
  calc
    _ ≤ E := hlarge γ hγ t ht z hz R δ hRa hR₀ hδ hδR
    _ ≤ _ := by
      rw [← ENNReal.ofReal_toReal hE.ne]
      apply ENNReal.ofReal_le_ofReal
      trans E.toReal + 1
      · linarith
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (hlower γ hγ t ht R ⟨hRa, hR₀⟩) hCl.le)
      dsimp [Cl]; field_simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_right Cs Cl) (Real.rpow_nonneg hR.le _))

/-! # Weighted cutoff bounds at a fixed subcritical coupling -/

/-- With strict weighted-moment slack, cutoff weighted masses obey the local scaling bound
uniformly over compact center sets and compact parameter sets. See [KRV, §7.2] and
[KRV, (annulus)]. -/
theorem _root_.DOZZ.equatorGFF_GMC_weighted_cutoff_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : IsCircleAverage P X Xc)
    (T : Set (ℝ × ℝ)) (hT : IsCompact T)
    (hTadm : ∀ t ∈ T, t.1 < Q γ ∧ 0 < t.2 ∧
      t.2 < min (4 / γ ^ 2) (2 / γ * (Q γ - t.1)))
    (K : Set ℂ) (hK : IsCompact K) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ T, ∀ z ∈ K, ∀ δ R : ℝ,
      0 < δ → δ ≤ R → R ≤ r₀ →
      (∫⁻ ω,
        ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω) t.2 ∂P) ≤
        ENNReal.ofReal (C * Real.rpow R
          (γ * (Q γ - t.1) * t.2 - γ ^ 2 * t.2 ^ 2 / 2)) := by
  obtain ⟨C, hC, hbound⟩ := equatorGFF_GMC_weighted_cutoff_bound_uniform_gamma
    P X hX _ isCompact_singleton (by
      intro g hg
      have hg' := Set.mem_singleton_iff.mp hg
      subst g
      exact ⟨hγ, hγ2⟩) Xc hXc T hT (by
      intro g hg
      have hg' := Set.mem_singleton_iff.mp hg
      subst g
      exact hTadm) K hK r₀ hr₀
  refine ⟨C, hC, ?_⟩
  intro t ht z hz δ R hδ hδR hR₀
  bound

end DOZZ.Proofs
