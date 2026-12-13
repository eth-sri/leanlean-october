/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.CoulombCutoffLimit
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Positive moments of the Coulomb mass

Below the bulk threshold and every insertion threshold, including the one at infinity, the
Coulomb mass has a finite moment of every positive order: the root pieces are weighted local
masses, the bulk piece is the mass of a bounded disk, and the exterior piece is a weighted local
mass of the inverted measure, which has the law of the original one. -/

/-- Integrals against an `IsGMCOf` version of a fixed measurable function are a.e. measurable. -/
theorem gmc_lintegral_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    AEMeasurable (fun ω => ∫⁻ x, f x ∂M ω) P := by
  simpa using gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM f hf Set.univ MeasurableSet.univ

/-- Coulomb masses of an `IsGMCOf` version are a.e. measurable. -/
theorem gmc_coulombMass_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {N : ℕ} (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ) :
    AEMeasurable (fun ω => coulombMass γ (M ω) α z αinf) P := by
  exact gmc_lintegral_aemeasurable P X hX γ hγ hγ2 M hM _ (measurable_coulombWeight γ α z αinf)

/-- A constant multiple of a positive power of an a.e. measurable function with finite
expectation has finite expectation. -/
theorem lintegral_const_mul_rpow_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {c : ℝ≥0∞} (hc : c ≠ ⊤) {t : ℝ} (ht : 0 < t)
    (hfin : ∫⁻ ω, f ω ^ t ∂P < ⊤) :
    ∫⁻ ω, (c * f ω) ^ t ∂P < ⊤ := by
  rw [lintegral_congr fun ω => ENNReal.mul_rpow_of_nonneg c _ ht.le,
    lintegral_const_mul'' _ (hf.pow_const t)]
  finiteness

/-- Below the bulk threshold and every insertion threshold, the Coulomb mass has a finite moment
of every positive order. -/
theorem coulombMass_moment_lt_top_of_pos
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {N : ℕ} (z : Fin N → ℂ) (hz : Function.Injective z) (α : Fin N → ℝ) (αinf : ℝ)
    (t : ℝ) (ht : 0 < t) (htb : t < 4 / γ ^ 2) (hti : ∀ k, t < 2 / γ * (Q γ - α k))
    (htinf : t < 2 / γ * (Q γ - αinf)) :
    ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) t ∂P < ⊤ := by
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨δ, hδ, hδ8, hsep⟩ := exists_root_separation z hz
  have hδ1 : δ ≤ 1 := hδ8.trans (by norm_num)
  set Rr : ℝ := 1 + 2 * ∑ j, ‖z j‖ with hRr
  obtain ⟨hRr1, hzRr⟩ := coulomb_exterior_radius_bounds z
  have hRr0 : 0 < Rr := by linarith
  set cR : ℝ≥0∞ := ENNReal.ofReal (((2 + 2 * ∑ j, ‖z j‖) / δ) ^
    (∑ j, |γ * α j| + |γ * αinf|)) with hcR
  set cB : ℝ≥0∞ := ENNReal.ofReal (((1 + Rr + ∑ j, ‖z j‖) / δ) ^
    (∑ j, |γ * α j| + |γ * αinf|)) with hcB
  set cE : ℝ≥0∞ := ENNReal.ofReal (2 ^ (∑ j, |γ * α j|)) with hcE
  set W : Fin N → Ω → ℝ≥0∞ := fun k ω => weightedGmcBallMass γ (M ω) (α k) (z k) δ with hW
  set MB : Ω → ℝ≥0∞ := (M · (Metric.closedBall 0 Rr)) with hMB
  set V : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in {x : ℂ | Rr < ‖x‖},
    ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) ∂M ω with hV
  set L : ℝ≥0∞ := ENNReal.LpAddConst (ENNReal.ofReal t)⁻¹ with hL
  have hLtop : L ≠ ⊤ := (ENNReal.LpAddConst_lt_top _).ne
  set n : ℝ≥0∞ := ((Finset.univ : Finset (Fin N)).card : ℝ≥0∞) with hn
  -- measurability of the pieces
  have hWm : ∀ k, AEMeasurable (W k) P := fun k =>
    gmc_weighted_mass_aemeasurable P X hX γ hγ hγ2 M hM (α k) (z k) δ
  have hMBm : AEMeasurable MB P :=
    gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
      Metric.isClosed_closedBall.measurableSet
  have hg : Measurable fun x : ℂ => ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) :=
    (ENNReal.continuous_rpow_const).measurable.comp
      (ENNReal.measurable_ofReal.comp measurable_norm)
  have hVm : AEMeasurable V P :=
    gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _ hg _
      (measurableSet_lt measurable_const measurable_norm)
  -- finiteness of the piece moments
  have hWfin : ∀ k, ∫⁻ ω, (cR * W k ω) ^ t ∂P < ⊤ := fun k =>
    lintegral_const_mul_rpow_lt_top (hWm k) ENNReal.ofReal_ne_top ht
      (weightedGmcBallMoment_lt_top_of_sharp_range P X hX γ hγ hγ2 M hM (α k) (z k) δ hδ t ht
        (lt_min htb (hti k)))
  have hMBfin : ∫⁻ ω, (cB * MB ω) ^ t ∂P < ⊤ :=
    lintegral_const_mul_rpow_lt_top hMBm ENNReal.ofReal_ne_top ht
      (gmc_bounded_moment_lt_top P X hX γ hγ hγ2 M hM _ Metric.isBounded_closedBall t ht.le htb)
  have hVfin : ∫⁻ ω, (cE * V ω) ^ t ∂P < ⊤ :=
    lintegral_const_mul_rpow_lt_top hVm ENNReal.ofReal_ne_top ht
      (lt_of_le_of_lt (gmc_exterior_moment_le_weighted P X hX γ hγ hγ2 M hM αinf hRr0 t ht.le)
        (weightedGmcBallMoment_lt_top_of_sharp_range P X hX γ hγ hγ2 M hM αinf 0 (1 / Rr)
          (by positivity) t ht (lt_min htb htinf)))
  -- the pointwise bound
  have hatoms : ∀ᵐ ω ∂P, ∀ k, M ω {z k} = 0 :=
    ae_all_iff.mpr fun k => gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (z k)
  -- integrate the bound
  have hsumm : ∀ k ∈ Finset.univ, AEMeasurable (fun ω => (cR * W k ω) ^ t) P := fun k _ =>
    (aemeasurable_const.mul (hWm k)).pow_const t
  have hsumfin : ∫⁻ ω, ∑ k, (cR * W k ω) ^ t ∂P < ⊤ := by
    exact lintegral_finsetSum' _ hsumm ▸ ENNReal.sum_lt_top.mpr fun k _ => hWfin k
  have hS : AEMeasurable (fun ω => ∑ k, (cR * W k ω) ^ t) P :=
    Finset.aemeasurable_fun_sum _ hsumm
  have hA : AEMeasurable (fun ω => n ^ t * ∑ k, (cR * W k ω) ^ t) P :=
    aemeasurable_const.mul hS
  have hAfin : ∫⁻ ω, n ^ t * ∑ k, (cR * W k ω) ^ t ∂P < ⊤ := by
    exact lintegral_const_mul'' _ hS ▸ ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ht.le (ENNReal.natCast_ne_top _))
      hsumfin
  have hABfin : ∫⁻ ω, (n ^ t * ∑ k, (cR * W k ω) ^ t +
      (cB * MB ω) ^ t) ∂P < ⊤ := by
    rw [lintegral_add_left' hA]
    exact ENNReal.add_lt_top.mpr ⟨hAfin, hMBfin⟩
  have hAB : AEMeasurable (fun ω => n ^ t * ∑ k, (cR * W k ω) ^ t +
      (cB * MB ω) ^ t) P := hA.add ((aemeasurable_const.mul hMBm).pow_const t)
  have hLAB : AEMeasurable (fun ω => L * (n ^ t *
      ∑ k, (cR * W k ω) ^ t + (cB * MB ω) ^ t)) P := aemeasurable_const.mul hAB
  have hall : ∫⁻ ω, L * (L * (n ^ t * ∑ k, (cR * W k ω) ^ t +
      (cB * MB ω) ^ t) + (cE * V ω) ^ t) ∂P < ⊤ := by
    have hLABV : AEMeasurable (fun ω => L * (n ^ t * ∑ k, (cR * W k ω) ^ t +
        (cB * MB ω) ^ t) + (cE * V ω) ^ t) P :=
      hLAB.add ((aemeasurable_const.mul hVm).pow_const t)
    rw [lintegral_const_mul'' _ hLABV, lintegral_add_left' hLAB]
    exact ENNReal.mul_lt_top hLtop.lt_top (ENNReal.add_lt_top.mpr ⟨(by
      exact lintegral_const_mul'' _ hAB ▸ ENNReal.mul_lt_top hLtop.lt_top hABfin), hVfin⟩)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hall
  filter_upwards [hatoms] with ω hω
  have hdec := coulombMass_le_pieces _ γ α z αinf hδ hδ1 hsep hω hRr1 hzRr
  refine le_trans (ENNReal.rpow_le_rpow hdec ht.le) ?_
  refine le_trans (ENNReal.rpow_add_le_mul_rpow_add_rpow' _ _ ht.le) ?_
  trans L * (L * ((∑ k, cR * W k ω) ^ t + (cB * MB ω) ^ t) + (cE * V ω) ^ t)
  · gcongr
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow' _ _ ht.le
  gcongr
  exact ennreal_finset_sum_rpow_le_card_rpow_sum_of_pos _ _ ht

/-- A lower integral of an a.e. positive a.e. measurable function against a probability measure
is positive. -/
theorem lintegral_pos_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) (h : ∀ᵐ ω ∂P, 0 < f ω) :
    0 < ∫⁻ ω, f ω ∂P := by
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨ω, hω1, hω2⟩ := (h.and ((lintegral_eq_zero_iff' hf).mp h0)).exists
  exact (ne_of_gt hω1) hω2

/-- The global extended moment on `U_N`. -/
theorem equatorGFF_extendedSeiberg_moment
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) {N : ℕ} (z : Fin N → ℂ) (hz : Function.Injective z)
    (α : Fin N → ℝ) (αinf : ℝ) (hαQ : ∀ k, α k < Q γ) (hαinf : αinf < Q γ)
    (hbulk : (2 * Q γ - (∑ k, α k + αinf)) / γ < 4 / γ ^ 2)
    (hins : ∀ k, (2 * Q γ - (∑ k, α k + αinf)) / γ < 2 / γ * (Q γ - α k))
    (hinsinf : (2 * Q γ - (∑ k, α k + αinf)) / γ < 2 / γ * (Q γ - αinf)) :
    0 < ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf)
        ((2 * Q γ - (∑ k, α k + αinf)) / γ) ∂P ∧
      ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf)
        ((2 * Q γ - (∑ k, α k + αinf)) / γ) ∂P < ⊤ := by
  let _ : IsProbabilityMeasure P := hX.1
  set s : ℝ := (2 * Q γ - (∑ k, α k + αinf)) / γ with hs
  set Z : Ω → ℝ≥0∞ := fun ω => coulombMass γ (M ω) α z αinf with hZ
  have hZm : AEMeasurable Z P := gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM α z αinf
  -- the lower bound by a fixed exterior disk
  set c : ℝ≥0∞ := ENNReal.ofReal (2 ^ (-∑ j, |γ * α j|)) *
    ENNReal.ofReal ((1 + 2 * ∑ j, ‖z j‖ + 2) ^ (-|γ * αinf|)) with hc
  set B : Set ℂ := Metric.ball (1 + 2 * ∑ j, ‖z j‖ + 1 : ℝ) (1 / 8) with hB
  have hc0 : c ≠ 0 := by
    have hsum : 0 ≤ ∑ j, ‖z j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    refine mul_ne_zero ?_ ?_
    · positivity
    · positivity
  have hctop : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  obtain ⟨hRr1, hzRr⟩ := coulomb_exterior_radius_bounds z
  have hlow : ∀ ω, c * M ω B ≤ Z ω := fun ω =>
    coulombMass_ge_exterior_ball _ γ α z αinf hRr1 hzRr
  have hBpos := gmc_ball_mass_pos_ae P X hX γ hγ hγ2 M hM
    (((1 + 2 * ∑ j, ‖z j‖ + 1 : ℝ)) : ℂ) (1 / 8) (by norm_num)
  have hBm : AEMeasurable (M · B) P :=
    gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM B Metric.isOpen_ball.measurableSet
  -- almost surely the Coulomb mass is positive and finite
  have h4 : 0 < 4 / γ ^ 2 := by positivity
  have hinf0 : 0 < 2 / γ * (Q γ - αinf) := mul_pos (by positivity) (sub_pos.mpr hαinf)
  have hk0 : ∀ k, 0 < 2 / γ * (Q γ - α k) := fun k => mul_pos (by positivity) (sub_pos.mpr (hαQ k))
  have e1 : ∀ᶠ t in 𝓝[>] 0, t ∈ Set.Ioo 0 (4 / γ ^ 2) := Ioo_mem_nhdsGT h4
  have e2 : ∀ᶠ t in 𝓝[>] 0, t ∈ Set.Ioo 0 (2 / γ * (Q γ - αinf)) := Ioo_mem_nhdsGT hinf0
  obtain ⟨t, ht⟩ := (e1.and (e2.and (eventually_all.mpr fun k => Ioo_mem_nhdsGT (hk0 k)))).exists
  have htfin := coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM z hz α αinf t ht.1.1
    ht.1.2 (fun k => (ht.2.2 k).2) ht.2.1.2
  have hZfin : ∀ᵐ ω ∂P, Z ω < ⊤ := by
    filter_upwards [ae_lt_top' (hZm.pow_const t) htfin.ne] with ω hω
    by_contra hcon
    rw [not_lt_top_iff.mp hcon, ENNReal.top_rpow_of_pos ht.1.1] at hω
    exact lt_irrefl _ hω
  have hZpos : ∀ᵐ ω ∂P, 0 < Z ω := by
    filter_upwards [hBpos] with ω hω
    exact lt_of_lt_of_le (ENNReal.mul_pos hc0 hω.ne') (hlow ω)
  refine ⟨lintegral_pos_of_ae_pos (hZm.pow_const s) ?_, ?_⟩
  · filter_upwards [hZfin, hZpos] with ω h1 h2
    exact ENNReal.rpow_pos h2 h1.ne
  rcases lt_trichotomy s 0 with hneg | hzero | hpos
  · -- negative Seiberg exponent: the inverse moments of a fixed disk
    refine lt_of_le_of_lt (lintegral_mono fun ω => ennreal_rpow_antitone_of_nonpos (hlow ω) hneg.le) ?_
    rw [lintegral_congr fun ω => ennreal_mul_rpow_of_ne_zero_ne_top c _ hc0 hctop s,
      lintegral_const_mul'' _ (hBm.pow_const s)]
    exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero hc0 hctop).lt_top
      (gmc_ball_moment_lt_top_any_center P X hX γ hγ hγ2 M hM _ _ (by norm_num) le_rfl
        s (by linarith))
  · -- zero Seiberg exponent
    have h1 : ∀ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) s = 1 := fun ω => by
      exact hzero ▸ ENNReal.rpow_zero
    simp only [h1, lintegral_const, measure_univ, mul_one]
    exact ENNReal.one_lt_top
  · -- positive Seiberg exponent
    exact coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM z hz α αinf s hpos hbulk hins
      hinsinf

/-! # Explicit moment bounds for the Coulomb mass

Positive moments of the Coulomb mass are bounded by an explicit combination of the weighted local
moments at the roots, the moment of the mass of a bounded disk, and the weighted local moment of
the inverted measure at the origin, with constants depending only on the root separation, the
exterior radius, the root sizes and the charges. Nonpositive moments are bounded through a fixed
exterior disk. These are the inputs for uniformity over compact parameter sets. -/

/-- A nonnegative power of a sum of two terms is at most `2 ^ t` times the sum of the powers. -/
theorem ennreal_add_rpow_le_two_rpow_mul (a b : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    (a + b) ^ t ≤ 2 ^ t * (a ^ t + b ^ t) := by
  trans (2 * max a b) ^ t
  · exact ENNReal.rpow_le_rpow (by
      rw [two_mul]
      exact add_le_add (le_max_left a b) (le_max_right a b)) ht
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht]
  gcongr
  rcases le_total a b with hab | hab
  · simp [max_eq_right hab]
  · simp [max_eq_left hab]

/-- Positive moments of the Coulomb mass are bounded by explicit multiples of the moments of its
pieces. -/
theorem coulombMass_moment_le_pieces
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {N : ℕ} (z : Fin N → ℂ) (α : Fin N → ℝ) (αinf : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖) {Rr : ℝ} (hRr1 : 1 ≤ Rr)
    (hzRr : ∀ j, 2 * ‖z j‖ ≤ Rr) (t : ℝ) (ht : 0 < t) :
    ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) t ∂P ≤
      2 ^ t * (2 ^ t * ((N : ℝ≥0∞) ^ t *
          ∑ k, ENNReal.ofReal (((2 + 2 * ∑ j, ‖z j‖) / δ) ^
            (∑ j, |γ * α j| + |γ * αinf|)) ^ t * weightedGmcBallMoment P M γ (α k) (z k) δ t +
        ENNReal.ofReal (((1 + Rr + ∑ j, ‖z j‖) / δ) ^ (∑ j, |γ * α j| + |γ * αinf|)) ^ t *
          gmcMassMoment P M (Metric.closedBall 0 Rr) t) +
        ENNReal.ofReal ((2 : ℝ) ^ (∑ j, |γ * α j|)) ^ t *
          weightedGmcBallMoment P M γ αinf 0 (1 / Rr) t) := by
  let _ : IsProbabilityMeasure P := hX.1
  have hRr0 : 0 < Rr := by linarith
  set cR : ℝ≥0∞ := ENNReal.ofReal (((2 + 2 * ∑ j, ‖z j‖) / δ) ^
    (∑ j, |γ * α j| + |γ * αinf|)) with hcR
  set cB : ℝ≥0∞ := ENNReal.ofReal (((1 + Rr + ∑ j, ‖z j‖) / δ) ^
    (∑ j, |γ * α j| + |γ * αinf|)) with hcB
  set cE : ℝ≥0∞ := ENNReal.ofReal (2 ^ (∑ j, |γ * α j|)) with hcE
  set W : Fin N → Ω → ℝ≥0∞ := fun k ω => weightedGmcBallMass γ (M ω) (α k) (z k) δ with hW
  set MB : Ω → ℝ≥0∞ := (M · (Metric.closedBall 0 Rr)) with hMB
  set V : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in {x : ℂ | Rr < ‖x‖},
    ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) ∂M ω with hV
  have hWm : ∀ k, AEMeasurable (W k) P := fun k =>
    gmc_weighted_mass_aemeasurable P X hX γ hγ hγ2 M hM (α k) (z k) δ
  have hMBm : AEMeasurable MB P :=
    gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
      Metric.isClosed_closedBall.measurableSet
  have hg : Measurable fun x : ℂ => ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) :=
    (ENNReal.continuous_rpow_const).measurable.comp
      (ENNReal.measurable_ofReal.comp measurable_norm)
  have hVm : AEMeasurable V P :=
    gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _ hg _
      (measurableSet_lt measurable_const measurable_norm)
  have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ≥0∞) = N := by
    simp
  -- the pointwise bound
  have hatoms : ∀ᵐ ω ∂P, ∀ k, M ω {z k} = 0 :=
    ae_all_iff.mpr fun k => gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (z k)
  have hpt : ∀ᵐ ω ∂P, ENNReal.rpow (coulombMass γ (M ω) α z αinf) t ≤
      2 ^ t * (2 ^ t * (N ^ t * ∑ k, cR ^ t * W k ω ^ t + cB ^ t * MB ω ^ t) +
        cE ^ t * V ω ^ t) := by
    filter_upwards [hatoms] with ω hω
    have hdec := coulombMass_le_pieces _ γ α z αinf hδ hδ1 hsep hω hRr1 hzRr
    trans 2 ^ t * ((∑ k, cR * W k ω + cB * MB ω) ^ t + (cE * V ω) ^ t)
    · exact le_trans (ENNReal.rpow_le_rpow hdec ht.le) (ennreal_add_rpow_le_two_rpow_mul _ _ ht.le)
    trans 2 ^ t * (2 ^ t * ((∑ k, cR * W k ω) ^ t + (cB * MB ω) ^ t) + (cE * V ω) ^ t)
    · gcongr
      exact ennreal_add_rpow_le_two_rpow_mul _ _ ht.le
    refine le_of_le_of_eq (b := 2 ^ t * (2 ^ t * (N ^ t * ∑ k, (cR * W k ω) ^ t + (cB * MB ω) ^ t) +
      (cE * V ω) ^ t)) ?_ ?_
    · gcongr
      exact hcard.symm ▸ ennreal_finset_sum_rpow_le_card_rpow_sum_of_pos _ _ ht
    simp [ENNReal.mul_rpow_of_nonneg _ _ ht.le]
  -- integrate the bound
  have hS : AEMeasurable (fun ω => ∑ k, cR ^ t * W k ω ^ t) P :=
    Finset.aemeasurable_fun_sum _ fun k _ => aemeasurable_const.mul ((hWm k).pow_const t)
  have hA : AEMeasurable (fun ω => N ^ t * ∑ k, cR ^ t * W k ω ^ t) P :=
    aemeasurable_const.mul hS
  have hAB : AEMeasurable (fun ω => N ^ t * ∑ k, cR ^ t * W k ω ^ t +
      cB ^ t * MB ω ^ t) P := hA.add (aemeasurable_const.mul (hMBm.pow_const t))
  have hLAB : AEMeasurable (fun ω => 2 ^ t * (N ^ t * ∑ k, cR ^ t * W k ω ^ t +
      cB ^ t * MB ω ^ t)) P := aemeasurable_const.mul hAB
  have hall : AEMeasurable (fun ω => 2 ^ t * (N ^ t * ∑ k, cR ^ t * W k ω ^ t +
      cB ^ t * MB ω ^ t) + cE ^ t * V ω ^ t) P :=
    hLAB.add (aemeasurable_const.mul (hVm.pow_const t))
  have hWk : ∀ k ∈ Finset.univ,
      AEMeasurable (cR ^ t * W k · ^ t) P := fun k _ =>
    aemeasurable_const.mul ((hWm k).pow_const t)
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul'' _ hall, lintegral_add_left' hLAB, lintegral_const_mul'' _ hAB,
    lintegral_add_left' hA, lintegral_const_mul'' _ hS, lintegral_finsetSum' _ hWk,
    lintegral_const_mul'' _ (hMBm.pow_const t), lintegral_const_mul'' _ (hVm.pow_const t)]
  gcongr with k hk
  · rw [lintegral_const_mul'' _ ((hWm k).pow_const t)]
    rfl
  · rfl
  · exact gmc_exterior_moment_le_weighted P X hX γ hγ hγ2 M hM αinf hRr0 t ht.le

/-- Nonpositive moments of the Coulomb mass, uniformly over exterior radii, charges and orders in
compact ranges. -/
theorem coulombMass_moment_uniform_nonpos
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : ℕ) (Rr : ℝ) (hRr1 : 1 ≤ Rr) (A tmin : ℝ) (htmin : tmin ≤ 0) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (z : Fin N → ℂ) (α : Fin N → ℝ) (αinf t : ℝ),
      (∀ j, 2 * ‖z j‖ ≤ Rr) → (∀ j, |α j| ≤ A) → |αinf| ≤ A → tmin ≤ t → t ≤ 0 →
      ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) t ∂P ≤ K := by
  let _ : IsProbabilityMeasure P := hX.1
  set cmin : ℝ≥0∞ := ENNReal.ofReal (2 ^ (-(N * (γ * A)))) *
    ENNReal.ofReal ((Rr + 2) ^ (-(γ * A))) with hcmin
  set B : Set ℂ := Metric.ball (Rr + 1 : ℝ) (1 / 8) with hB
  have hBm : AEMeasurable (M · B) P :=
    gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM B Metric.isOpen_ball.measurableSet
  have hc0 : cmin ≠ 0 := mul_ne_zero
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)).ne'
  have hctop : cmin ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨cmin ^ tmin * (1 + gmcMassMoment P M B tmin),
    ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero hc0 hctop).lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
        gmc_ball_moment_lt_top_any_center P X hX γ hγ hγ2 M hM _ (1 / 8) (by norm_num) le_rfl
          tmin (lt_of_le_of_lt htmin (by positivity))⟩), ?_⟩
  intro z α αinf t hzRr hαA hαinfA htt ht0
  -- the uniform lower constant
  by_cases hNA : 0 ≤ A
  · have hsum : ∑ j, |γ * α j| ≤ N * (γ * A) := by
      refine le_of_le_of_eq (b := ∑ _j : Fin N, γ * A) ?_ ?_
      · exact Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_pos hγ]
          bound
      simp
    have hinf : |γ * αinf| ≤ γ * A := by
      rw [abs_mul, abs_of_pos hγ]
      exact mul_le_mul_of_nonneg_left hαinfA hγ.le
    have hc1 : cmin ≤ 1 := by
      rw [hcmin, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      refine ENNReal.ofReal_le_one.mpr ?_
      have h1 : (2 : ℝ) ^ (-(N * (γ * A))) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg N) (mul_nonneg hγ.le hNA)))
      exact le_of_le_of_eq (mul_le_mul h1 (Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        (neg_nonpos.mpr (mul_nonneg hγ.le hNA))) (Real.rpow_nonneg (by linarith) _) zero_le_one) (one_mul 1)
    have hlow : ∀ ω, cmin * M ω B ≤ coulombMass γ (M ω) α z αinf := fun ω =>
      (mul_le_mul' (by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
        · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) le_rfl).trans (coulombMass_ge_exterior_ball _ γ α z αinf hRr1 hzRr)
    calc ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) t ∂P
        ≤ ∫⁻ ω, cmin ^ tmin * (1 + M ω B ^ tmin) ∂P := by
          apply lintegral_mono
          intro ω
          refine le_trans (ennreal_rpow_antitone_of_nonpos (hlow ω) ht0) ?_
          rw [ennreal_mul_rpow_of_ne_zero_ne_top _ _ hc0 hctop t]
          refine mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_ge hc1 htt) ?_
          rcases le_total 1 (M ω B) with h1 | h1
          · exact ((ennreal_rpow_antitone_of_nonpos h1 ht0).trans_eq
              (ENNReal.one_rpow t)).trans le_self_add
          · exact (ENNReal.rpow_le_rpow_of_exponent_ge h1 htt).trans le_add_self
      _ = cmin ^ tmin * (1 + gmcMassMoment P M B tmin) := by
          have h1m : AEMeasurable (1 + M · B ^ tmin) P :=
            aemeasurable_const.add (hBm.pow_const tmin)
          have hone : AEMeasurable (fun _ => (1 : ℝ≥0∞)) P := aemeasurable_const
          rw [lintegral_const_mul'' _ h1m, lintegral_add_left' hone, lintegral_const,
            measure_univ, mul_one]
          rfl
  · -- a negative charge bound admits no parameters
    exact absurd ((abs_nonneg _).trans hαinfA) hNA

/-! # Moments of a quantity dominated by root, bulk and exterior pieces

A positive moment of a random variable bounded almost surely by a combination of finitely many
root pieces, a bulk piece and an exterior piece is bounded by the same combination of the moments
of the pieces, with factors `2 ^ t` and `N ^ t`. -/

/-- Positive moments of a quantity dominated by root, bulk and exterior pieces. -/
theorem lintegral_rpow_le_of_le_pieces
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (Y : Ω → ℝ≥0∞) (Xr : Fin N → Ω → ℝ≥0∞) (B V : Ω → ℝ≥0∞) (a : Fin N → ℝ≥0∞) (b e : ℝ≥0∞)
    (hXr : ∀ k, AEMeasurable (Xr k) P) (hB : AEMeasurable B P) (hV : AEMeasurable V P)
    (hY : ∀ᵐ ω ∂P, Y ω ≤ ∑ k, a k * Xr k ω + b * B ω + e * V ω) {t : ℝ} (ht : 0 < t) :
    ∫⁻ ω, Y ω ^ t ∂P ≤
      2 ^ t * (2 ^ t * (N ^ t * ∑ k, a k ^ t * ∫⁻ ω, Xr k ω ^ t ∂P +
        b ^ t * ∫⁻ ω, B ω ^ t ∂P) + e ^ t * ∫⁻ ω, V ω ^ t ∂P) := by
  have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ≥0∞) = N := by
    simp
  have hpt : ∀ᵐ ω ∂P, Y ω ^ t ≤
      2 ^ t * (2 ^ t * (N ^ t * ∑ k, a k ^ t * Xr k ω ^ t + b ^ t * B ω ^ t) +
        e ^ t * V ω ^ t) := by
    filter_upwards [hY] with ω hω
    trans 2 ^ t * ((∑ k, a k * Xr k ω + b * B ω) ^ t + (e * V ω) ^ t)
    · exact le_trans (ENNReal.rpow_le_rpow hω ht.le) (ennreal_add_rpow_le_two_rpow_mul _ _ ht.le)
    trans 2 ^ t * (2 ^ t * ((∑ k, a k * Xr k ω) ^ t + (b * B ω) ^ t) + (e * V ω) ^ t)
    · gcongr
      exact ennreal_add_rpow_le_two_rpow_mul _ _ ht.le
    refine le_of_le_of_eq (b := 2 ^ t * (2 ^ t * (N ^ t * ∑ k, (a k * Xr k ω) ^ t + (b * B ω) ^ t) +
      (e * V ω) ^ t)) ?_ ?_
    · gcongr
      exact hcard.symm ▸ ennreal_finset_sum_rpow_le_card_rpow_sum_of_pos _ _ ht
    simp [ENNReal.mul_rpow_of_nonneg _ _ ht.le]
  have hXk : ∀ k ∈ Finset.univ,
      AEMeasurable (a k ^ t * Xr k · ^ t) P := fun k _ =>
    aemeasurable_const.mul ((hXr k).pow_const t)
  have hS :=
    Finset.aemeasurable_fun_sum _ hXk
  have hA : AEMeasurable (fun ω => N ^ t * ∑ k, a k ^ t * Xr k ω ^ t) P :=
    aemeasurable_const.mul hS
  have hAB : AEMeasurable (fun ω => N ^ t * ∑ k, a k ^ t * Xr k ω ^ t +
      b ^ t * B ω ^ t) P := hA.add (aemeasurable_const.mul (hB.pow_const t))
  have hLAB : AEMeasurable (fun ω => 2 ^ t * (N ^ t * ∑ k, a k ^ t * Xr k ω ^ t +
      b ^ t * B ω ^ t)) P := aemeasurable_const.mul hAB
  have hall : AEMeasurable (fun ω => 2 ^ t * (N ^ t * ∑ k, a k ^ t * Xr k ω ^ t +
      b ^ t * B ω ^ t) + e ^ t * V ω ^ t) P :=
    hLAB.add (aemeasurable_const.mul (hV.pow_const t))
  refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
  rw [lintegral_const_mul'' _ hall, lintegral_add_left' hLAB, lintegral_const_mul'' _ hAB,
    lintegral_add_left' hA, lintegral_const_mul'' _ hS, lintegral_finsetSum' _ hXk,
    lintegral_const_mul'' _ (hB.pow_const t), lintegral_const_mul'' _ (hV.pow_const t)]
  have hk : ∀ k, ∫⁻ ω, a k ^ t * Xr k ω ^ t ∂P = a k ^ t * ∫⁻ ω, Xr k ω ^ t ∂P := fun k =>
    lintegral_const_mul'' _ ((hXr k).pow_const t)
  simp [hk]

/-- A power with exponent in `[0, tm]` is at most the `tm`th power of the larger of the base and
one. -/
theorem ennreal_rpow_le_max_one_rpow (x : ℝ≥0∞) {t tm : ℝ} (ht : 0 ≤ t) (htm : t ≤ tm) :
    x ^ t ≤ max 1 x ^ tm :=
  (ENNReal.rpow_le_rpow (le_max_right 1 x) ht).trans
    (ENNReal.rpow_le_rpow_of_exponent_le (le_max_left 1 x) htm)

/-! # Decomposition of cutoff Coulomb masses into root, bulk and exterior pieces

Given pointwise bounds of a weight near the roots (by the softened singularity), on a bounded set
away from the roots, and far out (by a power), the integral of the weight against the cutoff
chaos is bounded by cutoff weighted masses at the roots, the cutoff mass of a disk, and the
exterior power integral; positive moments are bounded accordingly. -/

/-- Cutoff chaos has no atom at the origin. -/
theorem regularizedGMC_singleton_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (ω : Ω) (x : ℂ) : regularizedGMC P Xc γ r ω {x} = 0 := by
  simp [regularizedGMC]

/-- Every point lies near a root, in the bulk, or in the exterior. -/
theorem weight_le_pieces {N : ℕ} (G : ℂ → ℝ≥0∞) (z : Fin N → ℂ) (ρs R0 : ℝ) (x : ℂ) :
    G x ≤ ∑ k, (Metric.ball (z k) ρs).indicator G x +
      {y : ℂ | ‖y‖ ≤ R0 ∧ ∀ k, ρs ≤ ‖y - z k‖}.indicator G x +
      {y : ℂ | R0 ≤ ‖y‖}.indicator G x := by
  by_cases hE : R0 ≤ ‖x‖
  · simp [Set.indicator_of_mem (show x ∈ {y : ℂ | R0 ≤ ‖y‖} from hE)]
  by_cases hroot : ∃ k, ‖x - z k‖ < ρs
  · obtain ⟨k, hk⟩ := hroot
    refine le_trans ?_ (le_add_right (le_add_right le_rfl))
    exact le_of_eq_of_le (Set.indicator_of_mem (by rwa [Metric.mem_ball, dist_eq_norm]) G).symm (Finset.single_le_sum (f := fun j => (Metric.ball (z j) ρs).indicator G x)
      (fun _ _ => zero_le) (Finset.mem_univ k))
  · push Not at hroot hE
    have hK : x ∈ {y : ℂ | ‖y‖ ≤ R0 ∧ ∀ k, ρs ≤ ‖y - z k‖} := ⟨hE.le, hroot⟩
    rw [Set.indicator_of_mem hK]
    exact le_trans (le_add_left le_rfl) (le_add_right le_rfl)

/-- The integral of a weight with root, bulk and exterior bounds against the cutoff chaos. -/
theorem cutoff_weight_integral_le_pieces
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (γ : ℝ) {N : ℕ}
    (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ) (r : ℝ) (ω : Ω) (G : ℂ → ℝ≥0∞)
    (hG : Measurable G) {ρs R0 CR CB CE : ℝ} (hρs1 : ρs ≤ 1)
    (hroot : ∀ k x, x ∈ Metric.ball (z k) ρs → x ≠ 0 →
      G x ≤ ENNReal.ofReal CR * ENNReal.ofReal ((‖x - z k‖ + Real.exp (-r)) ^ (-γ * α k)))
    (hbulk : ∀ x, ‖x‖ ≤ R0 → (∀ k, ρs ≤ ‖x - z k‖) → x ≠ 0 → G x ≤ ENNReal.ofReal CB)
    (hext : ∀ x, R0 ≤ ‖x‖ →
      G x ≤ ENNReal.ofReal CE * ENNReal.ofReal (‖x‖ ^ max (γ * αinf) 0)) :
    ∫⁻ x, G x ∂regularizedGMC P Xc γ r ω ≤
      ∑ k, ENNReal.ofReal CR *
          cutoffWeightedGmcBallMass P Xc γ (α k) (z k) 1 (Real.exp (-r)) ω +
        ENNReal.ofReal CB * regularizedGMC P Xc γ r ω (Metric.closedBall 0 R0) +
        ENNReal.ofReal CE * ∫⁻ x in {x : ℂ | R0 ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ max (γ * αinf) 0)
          ∂regularizedGMC P Xc γ r ω := by
  set μ : Measure ℂ := regularizedGMC P Xc γ r ω with hμ
  have hne : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]
    simpa using regularizedGMC_singleton_eq_zero P Xc γ r ω 0
  set K : Set ℂ := {y : ℂ | ‖y‖ ≤ R0 ∧ ∀ k, ρs ≤ ‖y - z k‖} with hK
  set E : Set ℂ := {y : ℂ | R0 ≤ ‖y‖} with hE
  have hKm : MeasurableSet K := measurableSet_coulombBulk z ρs R0
  have hEm : MeasurableSet E := measurableSet_le measurable_const measurable_norm
  have hBm : ∀ k, MeasurableSet (Metric.ball (z k) ρs) := fun k => Metric.isOpen_ball.measurableSet
  have hS : Measurable fun x => ∑ k, (Metric.ball (z k) ρs).indicator G x :=
    Finset.measurable_fun_sum _ fun k _ => hG.indicator (hBm k)
  have hSK : Measurable fun x => ∑ k, (Metric.ball (z k) ρs).indicator G x + K.indicator G x :=
    hS.add (hG.indicator hKm)
  have hpow : Measurable fun x : ℂ => ENNReal.ofReal (‖x‖ ^ max (γ * αinf) 0) :=
    ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)
  calc ∫⁻ x, G x ∂μ
      ≤ ∫⁻ x, ((∑ k, (Metric.ball (z k) ρs).indicator G x + K.indicator G x) +
          E.indicator G x) ∂μ := lintegral_mono (weight_le_pieces G z ρs R0)
    _ = ∑ k, ∫⁻ x in Metric.ball (z k) ρs, G x ∂μ + ∫⁻ x in K, G x ∂μ + ∫⁻ x in E, G x ∂μ := by
        simp [lintegral_add_left hSK, lintegral_add_left hS,
          lintegral_finsetSum _ fun k _ => hG.indicator (hBm k), lintegral_indicator hKm,
          lintegral_indicator hEm, lintegral_indicator (hBm _)]
    _ ≤ _ := by
        gcongr with k hk
        · -- root pieces
          rw [cutoffWeightedGmcBallMass]
          conv_rhs => rhs; lhs; lhs; arg 4; simp
          refine le_of_le_of_eq ?_ (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (((measurable_id.sub_const _).norm.add_const _).pow_const _)))
          refine le_trans ?_ (lintegral_mono_set (Metric.ball_subset_ball hρs1))
          refine setLIntegral_mono_ae' (hBm k) ?_
          filter_upwards [hne] with x hx0 hx
          exact hroot k x hx hx0
        · -- the bulk piece
          trans ENNReal.ofReal CB * μ K
          · rw [← setLIntegral_const _ _]
            refine setLIntegral_mono_ae' hKm ?_
            filter_upwards [hne] with x hx0 hx
            exact hbulk x hx.1 hx.2 hx0
          gcongr
          intro x hx
          simpa using hx.1
        · -- the exterior piece
          rw [← lintegral_const_mul _ hpow]
          exact setLIntegral_mono' hEm hext

/-! # Weighted local moments at the chart center are controlled at every center

Truncating the singular weight at height `N` gives bounded weights, for which the location
transfer of small-disk moments holds with a constant independent of `N`. Monotone convergence in
`N` then bounds the weighted local moment at the chart center `0` by a constant times the weighted
local moment at any other center, for positive subcritical orders.
-/

/-- The singular weight `‖y‖^{-γα}` truncated at height `N`, as an extended real. -/
def insertionTruncWeightE (γ α : ℝ) (N : ℕ) (y : ℂ) : ℝ≥0∞ :=
  min (N : ℝ≥0∞) (ENNReal.rpow (ENNReal.ofReal ‖y‖) (-γ * α))

/-- The singular weight `‖y‖^{-γα}` truncated at height `N`. -/
def insertionTruncWeight (γ α : ℝ) (N : ℕ) (y : ℂ) : ℝ≥0 :=
  (insertionTruncWeightE γ α N y).toNNReal

theorem insertionTruncWeightE_le (γ α : ℝ) (N : ℕ) (y : ℂ) :
    insertionTruncWeightE γ α N y ≤ N :=
  min_le_left _ _

theorem coe_insertionTruncWeight (γ α : ℝ) (N : ℕ) (y : ℂ) :
    insertionTruncWeight γ α N y = insertionTruncWeightE γ α N y :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N)
    (insertionTruncWeightE_le γ α N y))

theorem insertionTruncWeight_le (γ α : ℝ) (N : ℕ) (y : ℂ) :
    insertionTruncWeight γ α N y ≤ N := by
  rw [← ENNReal.coe_le_coe, coe_insertionTruncWeight, ENNReal.coe_natCast]
  exact insertionTruncWeightE_le γ α N y

theorem measurable_insertionTruncWeightE (γ α : ℝ) (N : ℕ) :
    Measurable (insertionTruncWeightE γ α N) :=
  measurable_const.min ((ENNReal.continuous_rpow_const).measurable.comp
    (ENNReal.measurable_ofReal.comp measurable_norm))

theorem measurable_insertionTruncWeight (γ α : ℝ) (N : ℕ) :
    Measurable (insertionTruncWeight γ α N) :=
  ENNReal.measurable_toNNReal.comp (measurable_insertionTruncWeightE γ α N)

theorem insertionTruncWeightE_le_weight (γ α : ℝ) (N : ℕ) (y : ℂ) :
    insertionTruncWeightE γ α N y ≤ ENNReal.rpow (ENNReal.ofReal ‖y‖) (-γ * α) :=
  min_le_right _ _

theorem insertionTruncWeightE_mono (γ α : ℝ) (y : ℂ) :
    Monotone (insertionTruncWeightE γ α · y) := fun _ _ h =>
  min_le_min_right _ (Nat.cast_le.mpr h)

theorem insertionTruncWeightE_tendsto (γ α : ℝ) (y : ℂ) :
    Tendsto (fun N : ℕ => insertionTruncWeightE γ α N y) atTop
      (𝓝 (ENNReal.rpow (ENNReal.ofReal ‖y‖) (-γ * α))) := by
  have h := ENNReal.tendsto_nat_nhds_top.min
    (tendsto_const_nhds (x := ENNReal.rpow (ENNReal.ofReal ‖y‖) (-γ * α)))
  rwa [min_eq_right le_top] at h

/-- Truncated weighted masses increase to the weighted local mass. -/
theorem insertionTrunc_mass_tendsto (γ α : ℝ) (μ : Measure ℂ) (z : ℂ) (ρ : ℝ) :
    Tendsto (fun N => ∫⁻ x in Metric.ball z ρ, insertionTruncWeight γ α N (x - z)
        ∂μ) atTop (𝓝 (weightedGmcBallMass γ μ α z ρ)) := by
  simp only [coe_insertionTruncWeight]
  exact lintegral_tendsto_of_tendsto_of_monotone
    (fun N => ((measurable_insertionTruncWeightE γ α N).comp
      (measurable_id.sub_const z)).aemeasurable)
    (Eventually.of_forall fun x => insertionTruncWeightE_mono γ α _)
    (Eventually.of_forall fun x => insertionTruncWeightE_tendsto γ α _)

end DOZZ.Proofs

section

/-! # Location transfer of weighted local moments between two centers

The truncated-weight argument of `weightedGmcBallMoment_center_le_transfer` works between any two
centers of small disks inside a common disk about the origin: the weighted local moment at one
center is bounded by the explicit transfer constant times the weighted local moment at the other. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Weighted local moments at the chart center, uniformly over compact parameter ranges

On disks of radius at most one the weighted mass is monotone in the charge, and a positive power
is controlled by one plus any larger power, so the moment at a given charge and order is at most
one plus the moment at a larger charge and order. A finite grid of charges, with spacing
proportional to the slack below the two thresholds, then reduces a bound uniform over a compact
charge range and over orders with that slack to finitely many finite moments. -/

/-- On a disk of radius at most one the weighted mass increases with the charge. -/
theorem weightedGmcBallMass_mono_charge (μ : Measure ℂ) {γ : ℝ} (hγ : 0 ≤ γ) (z : ℂ) {ρ : ℝ}
    (hρ1 : ρ ≤ 1) {α α' : ℝ} (hαα' : α ≤ α') :
    weightedGmcBallMass γ μ α z ρ ≤ weightedGmcBallMass γ μ α' z ρ := by
  apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  exact ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.mpr (hx.le.trans hρ1)) (by
    have := mul_le_mul_of_nonneg_left hαα' hγ
    linarith)

/-- A positive power is at most one plus any larger power. The name carries the prefix because
`DOZZ.Proofs.ennreal_rpow_le_one_add_rpow` is already declared in
`DOZZ/Brownian/Reflection/MassBlocks.lean`, with the weaker hypothesis `0 ≤ t`. -/
theorem weightedGrid_ennreal_rpow_le_one_add_rpow (x : ℝ≥0∞) {t t' : ℝ} (ht : 0 < t)
    (htt' : t ≤ t') : x ^ t ≤ 1 + x ^ t' := by
  rcases le_or_gt x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx ht.le).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx.le htt').trans le_add_self

/-- The moment at a smaller charge and order is at most one plus the moment at a larger charge
and order. -/
theorem weightedGrid_moment_le_one_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : Ω → Measure ℂ) {γ : ℝ} (hγ : 0 ≤ γ) (z : ℂ) {ρ : ℝ}
    (hρ1 : ρ ≤ 1) {α α' t t' : ℝ} (hαα' : α ≤ α') (ht : 0 < t) (htt' : t ≤ t') :
    weightedGmcBallMoment P M γ α z ρ t ≤ 1 + weightedGmcBallMoment P M γ α' z ρ t' := by
  unfold weightedGmcBallMoment
  refine le_of_le_of_eq (b := ∫⁻ ω, (1 + ENNReal.rpow (weightedGmcBallMass γ (M ω) α' z ρ) t') ∂P) ?_ ?_
  · refine lintegral_mono fun ω => ?_
    exact (ENNReal.rpow_le_rpow (weightedGmcBallMass_mono_charge _ hγ z hρ1 hαα')
      ht.le).trans (weightedGrid_ennreal_rpow_le_one_add_rpow _ ht htt')
  simp

/-- The order kept at charge `b` below both thresholds, after reserving half of the slack `g`. -/
def weightedGrid_order (γ g b : ℝ) : ℝ :=
  min (4 / γ ^ 2) (2 / γ * (Q γ - b)) - g / 2

/-- Rounding up to the grid of mesh `h` moves a real number up by less than `h`. -/
theorem weightedGrid_ceil_mul_bounds {h : ℝ} (hh : 0 < h) (α : ℝ) :
    α ≤ (⌈α / h⌉) * h ∧ (⌈α / h⌉) * h < α + h := by
  constructor
  · exact le_of_eq_of_le (div_mul_cancel₀ α hh.ne').symm (mul_le_mul_of_nonneg_right (Int.le_ceil _) hh.le)
  · refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right (Int.ceil_lt_add_one _) hh) ?_
    grind

/-- The grid index of a charge of absolute value at most `A` lies in a fixed finite range. -/
theorem weightedGrid_ceil_mem_Icc {h A α : ℝ} {n₀ : ℕ} (hh : 0 < h) (hn₀ : A / h + 1 ≤ n₀)
    (hα : |α| ≤ A) : ⌈α / h⌉ ∈ Finset.Icc (-(n₀ : ℤ)) n₀ := by
  obtain ⟨hαl, hαu⟩ := abs_le.mp hα
  have hu := div_le_div_of_nonneg_right hαu hh.le
  have hl := div_le_div_of_nonneg_right hαl hh.le
  rw [neg_div] at hl
  have h1 : α / h ≤ (⌈α / h⌉) := Int.le_ceil _
  have h2 : (⌈α / h⌉) < α / h + 1 := Int.ceil_lt_add_one _
  rw [Finset.mem_Icc]
  constructor
  · have : -n₀ ≤ (⌈α / h⌉ : ℝ) := by linarith
    exact_mod_cast this
  · have : (⌈α / h⌉ : ℝ) ≤ n₀ := by linarith
    exact_mod_cast this

/-- The grid summand: the center moment at charge `b` and the kept order when that order is
positive, and zero otherwise. -/
def weightedGrid_term {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) (γ ρ g b : ℝ) : ℝ≥0∞ :=
  if 0 < weightedGrid_order γ g b then
    weightedGmcBallMoment P M γ b 0 ρ (weightedGrid_order γ g b) else 0

/-- A center moment is at most one plus the grid summand at any charge within `g * γ / 8` above
it. -/
theorem weightedGrid_moment_le_term {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : Ω → Measure ℂ) {γ : ℝ} (hγ : 0 < γ) {ρ : ℝ} (hρ1 : ρ ≤ 1)
    {g : ℝ} (hg : 0 < g) {α a' t : ℝ} (hαa : α ≤ a') (ha' : a' < α + g * γ / 8) (ht : 0 < t)
    (hbulk : t + g ≤ 4 / γ ^ 2) (hins : t + g ≤ 2 / γ * (Q γ - α)) :
    weightedGmcBallMoment P M γ α 0 ρ t ≤ 1 + weightedGrid_term P M γ ρ g a' := by
  /- An order with slack `g` below both thresholds at the charge `α` stays below the kept order at
every charge `a'` less than `g * γ / 8` above `α`. -/
  have hto : t ≤ weightedGrid_order γ g a' := by
    unfold weightedGrid_order
    have hγ0 := hγ.ne'
    have h2γ : 0 < 2 / γ := by positivity
    have hstep : 2 / γ * (Q γ - α) ≤ 2 / γ * (Q γ - a') + g / 4 := by
      have h1 : 2 / γ * (Q γ - α) ≤ 2 / γ * (Q γ - a' + g * γ / 8) :=
        mul_le_mul_of_nonneg_left (by linarith) h2γ.le
      have h2 : 2 / γ * (Q γ - a' + g * γ / 8) = 2 / γ * (Q γ - a') + g / 4 := by
        field_simp
        ring
      linarith
    have hmin : t + g / 2 ≤ min (4 / γ ^ 2) (2 / γ * (Q γ - a')) :=
      le_min (by linarith) (by linarith)
    linarith
  unfold weightedGrid_term
  exact ite_eq_left (ht.trans_le hto) ▸ weightedGrid_moment_le_one_add P M hγ.le 0 hρ1 hαa ht hto

/-- Uniform bound for weighted local moments at the chart center over charges `|α| ≤ A` and
positive orders with a fixed slack `g` below both thresholds. -/
theorem weightedGmcBallMoment_uniform_center
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (A g : ℝ) (hg : 0 < g) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ α t : ℝ, |α| ≤ A → 0 < t → t + g ≤ 4 / γ ^ 2 →
      t + g ≤ 2 / γ * (Q γ - α) → weightedGmcBallMoment P M γ α 0 ρ t ≤ K := by
  let _ : IsProbabilityMeasure P := hX.1
  have hh : 0 < g * γ / 8 := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (A / (g * γ / 8) + 1)
  refine ⟨1 + ∑ n ∈ Finset.Icc (-(n₀ : ℤ)) n₀, weightedGrid_term P M γ ρ g ((n : ℝ) * (g * γ / 8)),
    ?_, ?_⟩
  · have weightedGrid_term_lt_top (b : ℝ) : weightedGrid_term P M γ ρ g b < ⊤ := by
      unfold weightedGrid_term
      split_ifs with h
      · exact weightedGmcBallMoment_lt_top_of_sharp_range P X hX γ hγ hγ2 M hM b 0 ρ hρ _ h
          (by
              unfold weightedGrid_order
              linarith)
      · exact ENNReal.zero_lt_top
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.sum_lt_top.mpr fun n _ =>
      weightedGrid_term_lt_top _⟩
  · intro α t hα ht hbulk hins
    obtain ⟨h1, h2⟩ := weightedGrid_ceil_mul_bounds hh α
    exact le_trans (weightedGrid_moment_le_term P M hγ hρ1 hg h1 h2 ht hbulk hins) (add_le_add le_rfl (Finset.single_le_sum
      (f := fun n : ℤ => weightedGrid_term P M γ ρ g ((n : ℝ) * (g * γ / 8)))
      (fun _ _ => zero_le) (weightedGrid_ceil_mem_Icc hh hn₀ hα)))

/-! # Divergence of weighted moments at the insertion threshold, at the chart center

At the center `0` of the logarithmic chart the weighted local moment obeys the exact scaling law
`gmc_weighted_ball_moment_scale`. If the scaling exponent is nonpositive, the moment on the
half-radius disk dominates the moment on the full disk, whereas the monotonicity of the weighted
mass in the radius gives the reverse inequality. The two are compatible only if the moment is
infinite: a small disk inside the annulus `{R / 2 < |x| < R}` has almost surely positive mass, and
the weight there is bounded below, so the weighted mass of the full disk almost surely exceeds
that of the half-radius disk. -/

/-- Points of the disk of radius `R / 4` about `3R / 4` lie in the annulus `R / 2 < |x| < R`. -/
theorem centerInsertion_annulus_norm_bounds {R : ℝ} (hR : 0 < R) {x : ℂ}
    (hx : x ∈ Metric.ball (((3 * R / 4 : ℝ)) : ℂ) (R / 4)) :
    R / 2 < ‖x‖ ∧ ‖x‖ < R := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hc : ‖(((3 * R / 4 : ℝ)) : ℂ)‖ = 3 * R / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : ‖x‖ ≤ ‖x - (((3 * R / 4 : ℝ)) : ℂ)‖ + ‖(((3 * R / 4 : ℝ)) : ℂ)‖ := by
    simpa using norm_add_le (x - (((3 * R / 4 : ℝ)) : ℂ)) (((3 * R / 4 : ℝ)) : ℂ)
  have h2 : ‖(((3 * R / 4 : ℝ)) : ℂ)‖ ≤ ‖x - (((3 * R / 4 : ℝ)) : ℂ)‖ + ‖x‖ := by
    have := norm_sub_le x (x - (((3 * R / 4 : ℝ)) : ℂ))
    rw [sub_sub_cancel] at this
    linarith
  grind

/-- The weighted mass of the half-radius disk plus the weighted mass of a disk inside the annulus,
the latter against the lower bound `R ^ (-γα)` of the weight, is at most the weighted mass of the
full disk. -/
theorem centerInsertion_mass_add_le (μ : Measure ℂ) (γ α : ℝ) (hγα : 0 < γ * α) {R : ℝ}
    (hR : 0 < R) :
    weightedGmcBallMass γ μ α 0 ((1 / 2) * R) +
        ENNReal.rpow (ENNReal.ofReal R) (-γ * α) *
          μ (Metric.ball (3 * R / 4 : ℝ) (R / 4)) ≤
      weightedGmcBallMass γ μ α 0 R := by
  set B : Set ℂ := Metric.ball (3 * R / 4 : ℝ) (R / 4) with hB
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  unfold weightedGmcBallMass
  trans ∫⁻ x in Metric.ball 0 ((1 / 2) * R) ∪ B,
    ENNReal.rpow (ENNReal.ofReal ‖x - 0‖) (-γ * α) ∂μ
  · refine le_of_le_of_eq ?_ (lintegral_union hBm (by
      rw [Set.disjoint_left]
      intro x hx hxB
      rw [Metric.mem_ball, dist_zero_right] at hx
      have := (centerInsertion_annulus_norm_bounds hR hxB).1
      linarith)).symm
    gcongr
    calc ENNReal.rpow (ENNReal.ofReal R) (-γ * α) * μ B
        = ∫⁻ _x in B, ENNReal.rpow (ENNReal.ofReal R) (-γ * α) ∂μ :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in B, ENNReal.rpow (ENNReal.ofReal ‖x - 0‖) (-γ * α) ∂μ := by
          apply setLIntegral_mono' hBm
          intro x hx
          rw [sub_zero]
          exact ennreal_rpow_antitone_of_nonpos
            (ENNReal.ofReal_le_ofReal (centerInsertion_annulus_norm_bounds hR hx).2.le) (by
              simpa using neg_nonpos.mpr hγα.le)
  exact lintegral_mono_set (by
    refine Set.union_subset (Metric.ball_subset_ball (by linarith)) ?_
    intro x hx
    simpa using (centerInsertion_annulus_norm_bounds hR hx).2)

/-- The weighted mass about the center is monotone in the radius. -/
theorem centerInsertion_mass_mono (μ : Measure ℂ) (γ α : ℝ) {r s : ℝ} (h : r ≤ s) :
    weightedGmcBallMass γ μ α 0 r ≤ weightedGmcBallMass γ μ α 0 s :=
  lintegral_mono_set (Metric.ball_subset_ball h)

/-! # The sharp weighted local moment range

For `α < Q`, the weighted local moment of positive order `p` is finite exactly when `p` lies below
both the bulk threshold `4/γ²` and the insertion threshold `2(Q-α)/γ`. Sufficiency is the dyadic
shell bound; at and above `4/γ²` an off-center subdisk already diverges; between the insertion and
bulk thresholds the moment at the chart center diverges by exact scaling, and the truncated-weight
location transfer carries the divergence to every center. -/

/-- Below the bulk threshold and at or above the insertion threshold, weighted local moments
diverge at every center and radius. -/
theorem weightedGmcBallMoment_eq_top_of_insertion
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α : ℝ) (hα : 0 < α) (p : ℝ) (hp : 0 < p) (hp4 : p < 4 / γ ^ 2)
    (he : (2 - γ * α) * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 ≤ 0)
    (z : ℂ) (r : ℝ) (hr : 0 < r) :
    weightedGmcBallMoment P M γ α z r p = ⊤ := by
  set ρ : ℝ := min r (1 / 8) with hρdef
  have hρ : 0 < ρ := lt_min hr (by norm_num)
  have hρ8 : ρ ≤ 1 / 8 := min_le_right _ _
  /- At and below the insertion threshold the weighted moment about the chart center diverges. -/
  have h0 : weightedGmcBallMoment P M γ α 0 ρ p = ⊤ := by
    let _ : IsProbabilityMeasure P := hX.1
    by_contra hne
    have hI : weightedGmcBallMoment P M γ α 0 ρ p < ⊤ := lt_top_iff_ne_top.mpr hne
    -- scaling by `1 / 2` with a nonpositive exponent can only increase the moment
    have hscale := gmc_weighted_ball_moment_scale P X hX γ M hM α (c := 1 / 2) (R := ρ)
      (by norm_num) (by norm_num) hρ (by linarith) p
    have hge : weightedGmcBallMoment P M γ α 0 ρ p ≤
        weightedGmcBallMoment P M γ α 0 ((1 / 2) * ρ) p := by
      rw [hscale]
      refine le_of_eq_of_le (one_mul _).symm ?_
      gcongr; exact ENNReal.one_le_ofReal.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) he)
    -- monotonicity in the radius gives the reverse inequality
    have hle : weightedGmcBallMoment P M γ α 0 ((1 / 2) * ρ) p ≤
        weightedGmcBallMoment P M γ α 0 ρ p :=
      lintegral_mono fun ω => ENNReal.rpow_le_rpow
        (centerInsertion_mass_mono _ γ α (by linarith)) hp.le
    have hIhalf : weightedGmcBallMoment P M γ α 0 ((1 / 2) * ρ) p < ⊤ := lt_of_le_of_lt hle hI
    -- the half-radius mass is almost surely finite
    have hWhalf := gmc_weighted_mass_aemeasurable P X hX γ hγ hγ2 M hM α 0 ((1 / 2) * ρ)
    have hWfull := gmc_weighted_mass_aemeasurable P X hX γ hγ hγ2 M hM α 0 ρ
    have hfin : ∀ᵐ ω ∂P, weightedGmcBallMass γ (M ω) α 0 ((1 / 2) * ρ) < ⊤ := by
      filter_upwards [ae_lt_top' (hWhalf.pow_const p) hIhalf.ne] with ω hω
      by_contra hcon
      rw [not_lt_top_iff.mp hcon, ENNReal.top_rpow_of_pos hp] at hω
      exact lt_irrefl _ hω
    -- the annulus ball has almost surely positive mass
    have hpos := gmc_ball_mass_pos_ae P X hX γ hγ hγ2 M hM (((3 * ρ / 4 : ℝ)) : ℂ) (ρ / 4)
      (by positivity)
    have hc0 : 0 < ENNReal.rpow (ENNReal.ofReal ρ) (-γ * α) :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hρ) ENNReal.ofReal_ne_top
    have hlt : ∀ᵐ ω ∂P, weightedGmcBallMass γ (M ω) α 0 ((1 / 2) * ρ) ^ p <
        weightedGmcBallMass γ (M ω) α 0 ρ ^ p := by
      filter_upwards [hfin, hpos] with ω hω1 hω2
      exact ENNReal.rpow_lt_rpow (lt_of_lt_of_le
        (ENNReal.lt_add_right hω1.ne (mul_ne_zero hc0.ne' hω2.ne'))
        (centerInsertion_mass_add_le _ γ α (mul_pos hγ hα) hρ)) hp
    have hstrict : weightedGmcBallMoment P M γ α 0 ((1 / 2) * ρ) p <
        weightedGmcBallMoment P M γ α 0 ρ p :=
      lintegral_strict_mono (NeZero.ne P) (hWfull.pow_const p) hIhalf.ne hlt
    grind
  /- The weighted local moment at the chart center is bounded by an explicit constant times the
weighted local moment at any other center, for small disks and positive subcritical orders. -/
  have htr :
      weightedGmcBallMoment P M γ α 0 ρ p ≤
        ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + (‖z‖ + ρ)))) / 2 *
            |p ^ 2 - p|)) * ENNReal.ofReal ((1 + (‖z‖ + ρ)) ^ 4) ^ |p| *
          weightedGmcBallMoment P M γ α z ρ p := by
    set T : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 +
        2 * Real.log (1 + (‖z‖ + ρ)))) / 2 * |p ^ 2 - p|)) *
        ENNReal.ofReal ((1 + (‖z‖ + ρ)) ^ 4) ^ |p| with hT
    -- the bounded-weight transfer, uniformly in the truncation height
    -- monotone convergence in the truncation height
    have hmono : ∀ᵐ ω ∂P, Monotone fun N => (∫⁻ x in Metric.ball 0 ρ,
        insertionTruncWeight γ α N (x - 0) ∂M ω) ^ p := by
      refine Eventually.of_forall fun ω m n hmn => ENNReal.rpow_le_rpow ?_ hp.le
      apply lintegral_mono
      intro x
      simp only [coe_insertionTruncWeight]
      exact insertionTruncWeightE_mono γ α (x - 0) hmn
    have hconv := lintegral_tendsto_of_tendsto_of_monotone (fun N =>
      (gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _
        (measurable_coe_nnreal_ennreal.comp ((measurable_insertionTruncWeight γ α N).comp
          (measurable_id.sub_const 0))) _ Metric.isOpen_ball.measurableSet).pow_const p) hmono (Eventually.of_forall fun ω =>
      ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
        (insertionTrunc_mass_tendsto γ α (M ω) 0 ρ))
    apply le_of_tendsto' hconv
    intro N
    refine (gmc_weighted_ball_moment_transfer P X hX γ hγ hγ2 M hM 0 z ρ (‖z‖ + ρ) hρ hρ8
      (by positivity) (by simp) le_rfl (insertionTruncWeight γ α N)
      (measurable_insertionTruncWeight γ α N) (N : ℝ≥0) (insertionTruncWeight_le γ α N) p hp
      hp4).trans (mul_le_mul' le_rfl ?_)
    apply lintegral_mono
    intro ω
    refine ENNReal.rpow_le_rpow ?_ hp.le
    apply lintegral_mono
    intro x
    simp only [coe_insertionTruncWeight]
    exact insertionTruncWeightE_le_weight γ α N _
  rw [h0] at htr
  have hzρ : weightedGmcBallMoment P M γ α z ρ p = ⊤ := by
    by_contra hne
    exact absurd htr (not_le.mpr (ENNReal.mul_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (abs_nonneg p) ENNReal.ofReal_ne_top)).lt_top (lt_top_iff_ne_top.mpr hne)))
  apply top_unique
  exact hzρ.symm ▸ lintegral_mono fun ω => ENNReal.rpow_le_rpow
    (lintegral_mono_set (Metric.ball_subset_ball (min_le_left _ _))) hp.le

/-- Sharp one-root weighted local moment threshold. -/
theorem equatorGFF_GMC_weighted_local_moment_range
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (α : ℝ) (hα : α < Q γ)
    (p : ℝ) (hp : 0 < p) (z : ℂ) (r : ℝ) (hr : 0 < r) :
    (weightedGmcBallMoment P M γ α z r p < ⊤) ↔
      p < min (4 / γ ^ 2) (2 / γ * (Q γ - α)) := by
  -- the charge bound `α < Q` only makes the insertion range nonempty
  have _ := hα
  constructor
  · intro hfin
    by_contra hnot
    rw [lt_min_iff, not_and_or, not_lt, not_lt] at hnot
    by_cases hp4 : p < 4 / γ ^ 2
    · have weightedInsertion_exponent_nonpos :
          0 < α ∧ (2 - γ * α) * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 ≤ 0 := by
        have h1 : Q γ - α ≤ γ * p / 2 := by
          have h := mul_le_mul_of_nonneg_left (hnot.resolve_left (not_le.mpr hp4)) (by positivity : (0 : ℝ) ≤ γ / 2)
          conv at h => lhs; equals Q γ - α => field_simp
          linarith
        have h2 : γ * p / 2 < 2 / γ := by
          have h := mul_lt_mul_of_pos_left hp4 (by positivity : (0 : ℝ) < γ / 2)
          have hr : γ / 2 * (4 / γ ^ 2) = 2 / γ := by
            field_simp
            ring
          rw [hr] at h
          linarith
        have hQ2 : Q γ - 2 / γ = γ / 2 := by
          rw [Q]
          ring
        refine ⟨by linarith, ?_⟩
        have hexp : (2 - γ * α) * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 =
            γ * p * ((Q γ - α) - γ * p / 2) := by
          conv_lhs => lhs; lhs; lhs; equals γ * Q γ - γ ^ 2 / 2 - γ * α =>
            rw [show γ * Q γ = 2 + γ ^ 2 / 2 by
              rw [Q]
              field_simp]; ring
          ring
        exact hexp ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      obtain ⟨hα0, he⟩ := weightedInsertion_exponent_nonpos
      rw [weightedGmcBallMoment_eq_top_of_insertion P X hX γ hγ hγ2 M hM α hα0 p hp hp4 he z r
        hr] at hfin
      exact lt_irrefl _ hfin
    · conv at hfin => lhs; equals ⊤ =>
        have hp0 := lt_of_lt_of_le (by positivity) (not_lt.mp hp4)
        set c : ℝ≥0∞ := min (ENNReal.rpow (ENNReal.ofReal (r / 4)) (-γ * α))
          (ENNReal.rpow (ENNReal.ofReal (3 * r / 4)) (-γ * α)) with hc
        apply top_unique
        calc ⊤ = c ^ p * gmcMassMoment P M (Metric.ball (z + ((r / 2 : ℝ) : ℂ)) (r / 4)) p := by
              rw [gmc_ball_moment_eq_top_of_critical_le P X hX γ hγ hγ2 M hM
                (z + ((r / 2 : ℝ) : ℂ)) (r / 4) (by positivity) p (not_lt.mp hp4), ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (by
                refine (lt_min ?_ ?_).ne'
                · exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
                · exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top)) (by
                exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_ne_zero
                  (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top) (min_le_left _ _))).ne']
          _ = ∫⁻ ω, (c * M ω (Metric.ball (z + (r / 2 : ℝ)) (r / 4))) ^ p ∂P := by
              rw [lintegral_congr (fun ω => ENNReal.mul_rpow_of_nonneg c
                _ hp0.le),
                lintegral_const_mul'' _ ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
                  Metric.isOpen_ball.measurableSet).pow_const _)]
              rfl
        apply lintegral_mono
        intro ω
        exact ENNReal.rpow_le_rpow (weightedGmcBallMass_ge_offcenter _ γ α z hr) hp0.le
      exact lt_irrefl _ hfin
  · intro hrange
    exact weightedGmcBallMoment_lt_top_of_sharp_range P X hX γ hγ hγ2 M hM α z r hr p hp hrange

end DOZZ.Proofs
