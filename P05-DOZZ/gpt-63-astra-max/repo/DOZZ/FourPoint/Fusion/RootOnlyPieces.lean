/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Fusion.RootedKernelBound

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Finiteness of the limiting rooted mass -/

/-- Subcritical Coulomb insertions have almost surely finite mass. -/
theorem fusion_coulombMass_finite_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {N : ℕ} (α : Fin N → ℝ) (z : Fin N → ℂ) (hz : Function.Injective z)
    (αinf : ℝ) (hα : ∀ j, α j < Q γ) (hαinf : αinf < Q γ) :
    ∀ᵐ ω ∂P, coulombMass γ (M ω) α z αinf < ⊤ := by
  have h4 : 0 < 4 / γ ^ 2 := by positivity
  have hi : 0 < 2 / γ * (Q γ - αinf) := mul_pos (by positivity) (sub_pos.mpr hαinf)
  have hj : ∀ j, 0 < 2 / γ * (Q γ - α j) := fun j =>
    mul_pos (by positivity) (sub_pos.mpr (hα j))
  have e1 : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioo 0 (4 / γ ^ 2) :=
    Ioo_mem_nhdsGT h4
  have e2 : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioo 0 (2 / γ * (Q γ - αinf)) :=
    Ioo_mem_nhdsGT hi
  obtain ⟨t, ht⟩ := (e1.and (e2.and (eventually_all.mpr fun j => Ioo_mem_nhdsGT (hj j)))).exists
  have hfin := coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM z hz α αinf t ht.1.1
    ht.1.2 (fun j => (ht.2.2 j).2) ht.2.1.2
  have hm := gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM α z αinf
  filter_upwards [ae_lt_top' (hm.pow_const t) hfin.ne] with ω hω
  by_contra h
  rw [not_lt_top_iff.mp h, ENNReal.top_rpow_of_pos ht.1.1] at hω
  exact lt_irrefl _ hω

/-- The real limiting rooted kernel is integrable almost surely, as required by exterior DCT. -/
theorem fusion_limitingRootedKernel_finite_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    ∀ᵐ ω ∂P, (∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x *
      Real.exp (γ ^ 2 * gffKernel 0 x)) ∂M ω) < ⊤ := by
  /- The limiting rooted mass in either fusion regime is almost surely finite. -/
  have fusion_rootedMass_finite_ae : ∀ᵐ ω ∂P, gammaHalfRootedMass γ α₁ α₂ α₃ M ω < ⊤ := by
    filter_upwards [fusion_gammaHalfRootedMass_eq_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃,
      fusion_coulombMass_finite_ae P X hX γ hγ hγ2 M hM ![α₁ + γ / 2, α₂] ![0, 1]
        (by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all) α₃ (by
          intro j
          fin_cases j
          · change α₁ + _ < _
            unfold Q
            linarith
          · exact hα₂) hα₃] with ω he hf
    exact he ▸ hf
  have hd : Measurable (fun x => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel 0 x))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_pointRootPotential.comp
        (measurable_const.prodMk measurable_id))).exp
  have hk : Measurable (fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x)) :=
    ENNReal.measurable_ofReal.comp ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
      (f := fun x => (0, x)) (measurable_const.prodMk measurable_id))
  filter_upwards [fusion_rootedMass_finite_ae,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hf h0 h1
  have hr0 : gmcRootedMeasure γ 0 (M ω) {0} = 0 := withDensity_absolutelyContinuous _ _ h0
  have hr1 : gmcRootedMeasure γ 0 (M ω) {1} = 0 := withDensity_absolutelyContinuous _ _ h1
  rw [gammaHalfRootedMass,
    fusion_gammaHalfMass_kernel γ α₁ α₂ α₃ 0 _ hr0 hr0 hr1,
    gmcRootedMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hk] at hf
  have he : (∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x *
      Real.exp (γ ^ 2 * gffKernel 0 x)) ∂M ω) =
      ∫⁻ x, (ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel 0 x)) *
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x)) ∂M ω := by
    apply lintegral_congr
    intro x
    rw [mul_comm, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact he ▸ hf

/-! # Domination away from the colliding roots -/

/-- The rooting density as a product of distance powers away from the diagonal. -/
theorem fusion_rootDensity_formula (γ : ℝ) (u x : ℂ) (hxu : x ≠ u) :
    Real.exp (γ ^ 2 * gffKernel u x) =
      normPlus u ^ (γ ^ 2) * normPlus x ^ (γ ^ 2) * ‖x - u‖ ^ (-γ ^ 2) := by
  have hu : 0 < normPlus u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxu)),
    ← Real.exp_add, ← Real.exp_add, gffKernel, norm_sub_rev]
  congr 1
  ring

/-- The distance powers are bounded by the fused zero-root power away from a collision. -/
theorem fusion_exterior_power_bound (a b c k : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hk : 0 ≤ k) (hca : c ≤ 2 * a) (hab : a / 2 ≤ b) :
    c ^ k * b ^ (-(2 * k)) ≤ 2 ^ (3 * k) * a ^ (-k) := by
  calc
    _ ≤ (2 * a) ^ k * (a / 2) ^ (-(2 * k)) :=
      mul_le_mul (Real.rpow_le_rpow hc hca hk) (Real.rpow_le_rpow_of_nonpos (by positivity) hab (by linarith)) (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg (by positivity) _)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha.le,
        Real.div_rpow ha.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      trans 2 ^ (k + 2 * k) * a ^ (k + -(2 * k))
      · rw [Real.rpow_add ha, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        ring
      ring

/-- Moving rooted kernels are dominated by the limiting kernel outside a fixed disk. -/
theorem fusion_rootedKernel_exterior_bound (γ α₁ α₂ α₃ : ℝ) (z u x : ℂ)
    (hx : x ≠ 0) (hz : ‖z‖ ≤ ‖x‖) (hu : ‖u‖ ≤ ‖x‖ / 2) (hu1 : ‖u‖ ≤ 1) :
    gammaHalfKernel γ α₁ α₂ α₃ z x * Real.exp (γ ^ 2 * gffKernel u x) ≤
      2 ^ (3 * (γ ^ 2 / 2)) *
        (gammaHalfKernel γ α₁ α₂ α₃ 0 x * Real.exp (γ ^ 2 * gffKernel 0 x)) := by
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : ‖x‖ / 2 ≤ ‖x - u‖ := by
    have h := norm_sub_norm_le x u
    linarith
  have hxu : x ≠ u := by
    intro he
    rw [he] at hu
    have hu0 : 0 < ‖u‖ := by simpa [he] using ha
    linarith
  have hc : ‖x - z‖ ≤ 2 * ‖x‖ := by
    have h := norm_sub_le x z
    linarith
  have hm := fusion_exterior_power_bound _ _ _ (γ ^ 2 / 2)
    ha (norm_pos_iff.mpr (sub_ne_zero.mpr hxu)) (norm_nonneg _) (by positivity) hc hb
  have hp : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpx : normPlus u = 1 := max_eq_left hu1
  rw [fusion_rootDensity_formula γ u x hxu, hpx, Real.one_rpow, one_mul,
    fusion_rootDensity_formula γ 0 x hx]
  simp only [normPlus, norm_zero, max_eq_left zero_le_one, Real.one_rpow, one_mul,
    gammaHalfKernel, sub_zero]
  conv at hm => lhs; rhs; rhs; ring
  have hf : 0 ≤ normPlus x ^ (γ * (α₁ + α₂ + α₃ - γ / 2)) * normPlus x ^ (γ ^ 2) /
      (‖x‖ ^ (γ * α₁) * ‖x - 1‖ ^ (γ * α₂)) := by positivity
  have h := mul_le_mul_of_nonneg_right hm hf
  conv at h => rhs; lhs; rhs; equals ‖x‖ ^ (γ ^ 2 / 2) * ‖x‖ ^ (-γ ^ 2) =>
    symm
    rw [← Real.rpow_add ha]
    congr 1
    ring
  unfold normPlus at h
  convert h using 1 <;> ring

/-- Outside a fixed disk, the moving rooted mass converges for every measure whose limiting
rooted kernel is integrable. -/
theorem fusion_rootedKernel_exterior_tendsto (moving : Bool) (γ α₁ α₂ α₃ : ℝ) (y : ℂ) (μ : Measure ℂ)
    (δ : ℝ) (hδ : 0 < δ)
    (hfin : (∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x *
      Real.exp (γ ^ 2 * gffKernel 0 x)) ∂μ) < ⊤) :
    Tendsto (fun z => ∫⁻ x in {x : ℂ | δ ≤ ‖x‖},
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ (fusionInsertion moving z) x *
          Real.exp (γ ^ 2 * gffKernel (y * z) x)) ∂μ) (nhds 0)
      (nhds (∫⁻ x in {x : ℂ | δ ≤ ‖x‖},
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x *
          Real.exp (γ ^ 2 * gffKernel 0 x)) ∂μ)) := by
  let F : ℂ → ℂ → ℝ≥0∞ := fun z x => ENNReal.ofReal
    (gammaHalfKernel γ α₁ α₂ α₃ (fusionInsertion moving z) x * Real.exp (γ ^ 2 * gffKernel (y * z) x))
  let C := ENNReal.ofReal (2 ^ (3 * (γ ^ 2 / 2)))
  have hm : ∀ z, Measurable (F z) := by
    intro z
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.mul
    · exact (fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp (f := fun x => (fusionInsertion moving z, x))
        (measurable_const.prodMk measurable_id)
    · exact (measurable_const.mul (measurable_pointRootPotential.comp
        (measurable_const.prodMk measurable_id))).exp
  have hzlim : Tendsto (fun z : ℂ => ‖z‖) (nhds 0) (nhds 0) := by
    simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto
  have hulim : Tendsto (‖y * ·‖) (nhds 0) (nhds 0) := by
    have hc : Continuous (‖y * ·‖) := by fun_prop
    simpa only [mul_zero, norm_zero] using (hc.continuousAt (x := 0)).tendsto
  apply tendsto_lintegral_filter_of_dominated_convergence (C * F 0 ·)
  · exact Eventually.of_forall hm
  · filter_upwards [((hzlim.eventually_lt_const hδ).and
    ((hulim.eventually_lt_const (half_pos hδ)).and (hulim.eventually_lt_const zero_lt_one)))] with z hz
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_norm)] with x hx
    have h := ENNReal.ofReal_le_ofReal (fusion_rootedKernel_exterior_bound γ α₁ α₂ α₃ (fusionInsertion moving z) _ x
      (norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hδ hx))) ((norm_fusionInsertion_le moving z).trans (hz.1.le.trans hx)) (by linarith) hz.2.2.le)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)] at h
    simpa [F, C] using h
  · simp only [lintegral_const_mul _ (hm 0), C, F]
    simpa using (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hfin)).ne
  · filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_norm)] with x hx
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (fusion_rootedKernel_tendsto moving γ α₁ α₂ α₃ y x (norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hδ hx))))

/-! # Vanishing small-ball errors for the moving rooted mass -/

/-- The small-ball error of the moving rooted kernel has a uniformly vanishing positive moment. -/
theorem fusion_rootedKernel_smallBall_moment (moving : Bool) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (hα : γ / 2 ≤ α₁) (hp : 0 < p) (hp1 : p ≤ 1)
    (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - (α₁ + γ / 2))))
    (y : ℂ) (hy : y ≠ 0) :
    let ξ := γ * (Q γ - (α₁ + γ / 2)) * p - γ ^ 2 * p ^ 2 / 2
    0 < ξ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 16 →
      ∀ z : ℂ, ‖y * z‖ ≤ δ →
      (∫⁻ ω, (∫⁻ x in Metric.ball 0 δ,
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ (fusionInsertion moving z) x *
          Real.exp (γ ^ 2 * gffKernel (y * z) x)) ∂M ω) ^ p ∂P) ≤
        C * ENNReal.ofReal (δ ^ ξ) := by
  obtain ⟨hξ, D, hD, hbound⟩ := fusion_weightedMoment_small_uniform
    P X hX γ hγ hγ2 M hM _ p hp hpRange
  let ξ := γ * (Q γ - (α₁ + γ / 2)) * p - γ ^ 2 * p ^ 2 / 2
  let A := ENNReal.ofReal
    (2 ^ |γ * α₂| * (1 + 2 / ‖y‖) ^ (γ ^ 2 / 2))
  refine ⟨hξ, A ^ p * (D + D * ENNReal.ofReal (2 ^ ξ)), ?_, ?_⟩
  · exact ENNReal.mul_lt_top
      (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top).lt_top
      (ENNReal.add_lt_top.mpr ⟨hD, ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top⟩)
  · intro δ hδ hδ16 z hz
    have hw0 := gmc_weighted_mass_aemeasurable P X hX γ hγ hγ2 M hM (α₁ + γ / 2) 0 δ
    have hwu := gmc_weighted_mass_aemeasurable P X hX γ hγ hγ2 M hM
      (α₁ + γ / 2) (y * z) (2 * δ)
    have hae : ∀ᵐ ω ∂P, (∫⁻ x in Metric.ball 0 δ,
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ (fusionInsertion moving z) x *
          Real.exp (γ ^ 2 * gffKernel (y * z) x)) ∂M ω) ^ p ≤
        A ^ p * (weightedGmcBallMass γ (M ω) (α₁ + γ / 2) 0 δ ^ p +
          weightedGmcBallMass γ (M ω) (α₁ + γ / 2) (y * z) (2 * δ) ^ p) := by
      filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (y * z)] with ω h0 hu
      have h := ENNReal.rpow_le_rpow
        (fusion_rootedKernel_smallBall_le moving γ α₁ α₂ α₃ hγ hα y z hy _ h0 hu δ hδ
          (by linarith) hz) hp.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le] at h
      exact h.trans (mul_le_mul' le_rfl (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1))
    refine le_trans (lintegral_mono_ae hae) ?_
    refine le_of_le_of_eq (b := A ^ p * (D * ENNReal.ofReal (δ ^ ξ) + D * ENNReal.ofReal ((2 * δ) ^ ξ))) ?_ ?_
    · refine le_of_eq_of_le ?_ (mul_le_mul' le_rfl (add_le_add (hbound 0 (by simp) δ hδ (by linarith)) (hbound _ (by linarith) _ (by positivity) (by linarith))))
      have hm : AEMeasurable (fun ω =>
          weightedGmcBallMass γ (M ω) (α₁ + γ / 2) 0 δ ^ p +
          weightedGmcBallMass γ (M ω) (α₁ + γ / 2) (y * z) (2 * δ) ^ p) P :=
        (hw0.pow_const p).add (hwu.pow_const p)
      rw [lintegral_const_mul'' _ hm,
        lintegral_add_left' (hw0.pow_const p)]
      rfl
    rw [Real.mul_rpow (by norm_num) hδ.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]; ring

/-! # The moving mass after rooting at `y*z` -/

/-- The real density in the scaled one-rooted fusion integrals. -/
def fusionPairKernel (moving : Bool) (γ α₁ α₂ α₃ : ℝ) (y z x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ (fusionInsertion moving z) x * Real.exp (γ ^ 2 * gffKernel (y * z) x))

/-- The moving rooted mass, including both colliding insertion points. -/
def fusionPairMass (moving : Bool) (γ α₁ α₂ α₃ : ℝ) (y z : ℂ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x, fusionPairKernel moving γ α₁ α₂ α₃ y z x ∂μ

/-- The part of the moving mass in the disk about zero. -/
def fusionPairBadMass (moving : Bool) (γ α₁ α₂ α₃ : ℝ) (y z : ℂ) (δ : ℝ)
    (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x in Metric.ball (0 : ℂ) δ, fusionPairKernel moving γ α₁ α₂ α₃ y z x ∂μ

/-- The part of the moving mass outside the disk about zero. -/
def fusionPairGoodMass (moving : Bool) (γ α₁ α₂ α₃ : ℝ) (y z : ℂ) (δ : ℝ)
    (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x in {x : ℂ | δ ≤ ‖x‖}, fusionPairKernel moving γ α₁ α₂ α₃ y z x ∂μ

theorem fusionPairKernel_measurable (moving : Bool) (γ α₁ α₂ α₃ : ℝ) (y z : ℂ) :
    Measurable (fusionPairKernel moving γ α₁ α₂ α₃ y z) := by
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.mul
  · exact (fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp (f := fun x => (fusionInsertion moving z, x))
      (measurable_const.prodMk measurable_id)
  · exact (measurable_const.mul (measurable_pointRootPotential.comp
      (measurable_const.prodMk measurable_id))).exp

theorem fusionPairMass_split (moving : Bool) (γ α₁ α₂ α₃ : ℝ) (y z : ℂ) (δ : ℝ) (μ : Measure ℂ) :
    fusionPairMass moving γ α₁ α₂ α₃ y z μ =
      fusionPairBadMass moving γ α₁ α₂ α₃ y z δ μ + fusionPairGoodMass moving γ α₁ α₂ α₃ y z δ μ := by
  exact (lintegral_add_compl _ Metric.isOpen_ball.measurableSet).symm.trans
    (by rw [show (Metric.ball 0 δ)ᶜ = {x : ℂ | δ ≤ ‖x‖} by
          ext x
          simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq, not_lt]]; rfl)

/-- The real kernel mass is the Coulomb mass under the rooted measure. -/
theorem fusionPairMass_eq_rooted (moving : Bool) (γ α₁ α₂ α₃ : ℝ) (y z : ℂ) (μ : Measure ℂ)
    (hz : μ {fusionInsertion moving z} = 0) (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    fusionPairMass moving γ α₁ α₂ α₃ y z μ =
      coulombMass γ (gmcRootedMeasure γ (y * z) μ) ![-γ / 2, α₁, α₂] ![fusionInsertion moving z, 0, 1] α₃ := by
  have hrz : gmcRootedMeasure γ (y * z) μ {fusionInsertion moving z} = 0 := withDensity_absolutelyContinuous _ _ hz
  have hr0 : gmcRootedMeasure γ (y * z) μ {0} = 0 := withDensity_absolutelyContinuous _ _ h0
  have hr1 : gmcRootedMeasure γ (y * z) μ {1} = 0 := withDensity_absolutelyContinuous _ _ h1
  rw [fusion_gammaHalfMass_kernel γ α₁ α₂ α₃ (fusionInsertion moving z) _ hrz hr0 hr1, gmcRootedMeasure]
  have hd : Measurable (fun x => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel (y * z) x))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_pointRootPotential.comp
      (measurable_const.prodMk measurable_id))).exp
  have hk : Measurable (fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ (fusionInsertion moving z) x)) :=
    ENNReal.measurable_ofReal.comp ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
      (f := fun x => (fusionInsertion moving z, x)) (measurable_const.prodMk measurable_id))
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hk]
  apply lintegral_congr
  intro x
  dsimp [fusionPairKernel]
  rw [mul_comm, ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem fusionPairMass_eq_rooted_ae (moving : Bool) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (y z : ℂ) :
    ∀ᵐ ω ∂P, fusionPairMass moving γ α₁ α₂ α₃ y z (M ω) =
      coulombMass γ (gmcRootedMeasure γ (y * z) (M ω)) ![-γ / 2, α₁, α₂] ![fusionInsertion moving z, 0, 1] α₃ := by
  filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (fusionInsertion moving z),
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hz h0 h1
  exact fusionPairMass_eq_rooted moving γ α₁ α₂ α₃ y z _ hz h0 h1

theorem fusionPairMass_aemeasurable (moving : Bool) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (y z : ℂ) :
    AEMeasurable (fun ω => fusionPairMass moving γ α₁ α₂ α₃ y z (M ω)) P :=
  gmc_lintegral_aemeasurable P X hX γ hγ hγ2 M hM _ (fusionPairKernel_measurable moving _ _ _ _ _ _)

/-! # Measurability and finiteness of the moving-mass pieces -/

theorem fusionPairBadMass_aemeasurable (moving : Bool) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (y z : ℂ) (δ : ℝ) :
    AEMeasurable (fun ω => fusionPairBadMass moving γ α₁ α₂ α₃ y z δ (M ω)) P :=
  gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _
    (fusionPairKernel_measurable moving _ _ _ _ _ _) _ Metric.isOpen_ball.measurableSet

/-- Exterior domination holds before taking expectations. -/
theorem fusionPairGoodMass_le (moving : Bool) (γ α₁ α₂ α₃ : ℝ) (y z : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hz : ‖z‖ ≤ δ) (hu : ‖y * z‖ ≤ δ / 2) (hu1 : ‖y * z‖ ≤ 1) (μ : Measure ℂ) :
    fusionPairGoodMass moving γ α₁ α₂ α₃ y z δ μ ≤
      ENNReal.ofReal (2 ^ (3 * (γ ^ 2 / 2))) *
        fusionPairGoodMass moving γ α₁ α₂ α₃ y 0 δ μ := by
  unfold fusionPairGoodMass
  rw [← lintegral_const_mul _ (fusionPairKernel_measurable moving γ α₁ α₂ α₃ y 0)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_norm)] with x hx
  have h := ENNReal.ofReal_le_ofReal
    (fusion_rootedKernel_exterior_bound γ α₁ α₂ α₃ (fusionInsertion moving z) _ x (norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hδ hx))) ((norm_fusionInsertion_le moving z).trans (hz.trans hx))
      (by linarith) hu1)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)] at h
  simpa [fusionPairKernel, fusionInsertion_zero, mul_zero] using h

/-- A finite positive moment implies almost-sure finiteness of an extended mass. -/
theorem fusion_mass_finite_of_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {p : ℝ} (hp : 0 < p)
    (hfin : (∫⁻ ω, f ω ^ p ∂P) < ⊤) : ∀ᵐ ω ∂P, f ω ≠ ⊤ := by
  filter_upwards [ae_lt_top' (hf.pow_const p) hfin.ne] with ω hω
  intro he
  rw [he, ENNReal.top_rpow_of_pos hp] at hω
  exact lt_irrefl _ hω

/-! # Convergence in probability of the moving rooted mass -/

/-- Moving rooted masses converge in probability along every sequence approaching zero. -/
theorem fusionPairMass_tendstoInMeasure_seq (moving : Bool) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (hα : γ / 2 ≤ α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - (α₁ + γ / 2))))
    (y : ℂ) (hy : y ≠ 0) (z : ℕ → ℂ) (hz : Tendsto z atTop (nhds 0)) :
    TendstoInMeasure P (fun n ω => (fusionPairMass moving γ α₁ α₂ α₃ y (z n) (M ω)).toReal)
      atTop (fun ω => (fusionPairMass moving γ α₁ α₂ α₃ y 0 (M ω)).toReal) := by
  let _ : IsProbabilityMeasure P := hX.1
  let ξ := γ * (Q γ - (α₁ + γ / 2)) * p - γ ^ 2 * p ^ 2 / 2
  obtain ⟨hξ, Cy, hCy, hmy⟩ := fusion_rootedKernel_smallBall_moment moving
    P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p hα hp hp1 hpRange y hy
  obtain ⟨_, C0, hC0, hm0⟩ := fusion_rootedKernel_smallBall_moment moving
    P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p hα hp hp1 hpRange 1 (by norm_num)
  have hf0 : ∀ᵐ ω ∂P, fusionPairMass moving γ α₁ α₂ α₃ y 0 (M ω) < ⊤ := by
    simpa only [fusionPairMass, fusionPairKernel, fusionInsertion_zero, mul_zero] using
      fusion_limitingRootedKernel_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃
  apply tendstoInMeasure_of_ne_top
  intro ε hε hεtop
  let e := ε.toReal
  have he := ENNReal.toReal_pos hε.ne' hεtop
  let a := ENNReal.ofReal (e / 3)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hap : a ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) hat).ne'
  have hsmall : Tendsto (fun δ => (Cy + C0) * ENNReal.ofReal (δ ^ ξ) / a ^ p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hr : Tendsto (fun δ : ℝ => δ ^ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h : Tendsto (· ^ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ ξ)) :=
        (Real.continuousAt_rpow_const 0 ξ (Or.inr hξ.le)).tendsto.mono_left nhdsWithin_le_nhds
      rw [Real.zero_rpow (show ξ ≠ 0 from hξ.ne')] at h
      exact h
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
    have h' := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.add_ne_top.mpr ⟨hCy.ne, hC0.ne⟩))
    simpa only [ENNReal.ofReal_zero, mul_zero, zero_mul, div_eq_mul_inv, Function.comp_def] using ENNReal.Tendsto.mul_const h' (Or.inr (ENNReal.inv_ne_top.mpr hap))
  apply ENNReal.tendsto_atTop_zero.mpr
  intro η hη
  by_cases hηtop : η = ⊤
  · exact ⟨0, fun _ _ => by exact hηtop ▸ le_top⟩
  let u := η.toReal
  have hu := ENNReal.toReal_pos hη.ne' hηtop
  obtain ⟨δ, hδsmall, hδpos, hδ16⟩ := ((hsmall.eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hu))).and
    (Ioo_mem_nhdsGT (show 0 < 1 / 16 by norm_num))).exists
  let B : ℂ → Ω → ℝ≥0∞ := fun w ω => fusionPairBadMass moving γ α₁ α₂ α₃ y w δ (M ω)
  let G : ℂ → Ω → ℝ≥0∞ := fun w ω => fusionPairGoodMass moving γ α₁ α₂ α₃ y w δ (M ω)
  have hB0 : ∫⁻ ω, B 0 ω ^ p ∂P ≤ C0 * ENNReal.ofReal (δ ^ ξ) := by
    simpa only [B, fusionPairBadMass, fusionPairKernel, fusionInsertion_zero, mul_zero] using
      hm0 δ hδpos hδ16.le 0 (by simp; exact hδpos.le)
  have hB0fin :=
    fusion_mass_finite_of_moment (fusionPairBadMass_aemeasurable moving P X hX γ hγ hγ2 M hM
      α₁ α₂ α₃ y 0 δ) hp (lt_of_le_of_lt hB0 (ENNReal.mul_lt_top hC0 ENNReal.ofReal_lt_top))
  have hG0fin : ∀ᵐ ω ∂P, G 0 ω ≠ ⊤ := by
    filter_upwards [hf0] with ω hω
    exact (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hω).ne
  have hga : ∀ᵐ ω ∂P, Tendsto (fun n => (G (z n) ω).toReal) atTop (nhds (G 0 ω).toReal) := by
    /- The exterior part of the moving rooted GMC mass converges almost surely. -/
    have fusion_movingRoot_exterior_real_tendsto_ae :
        ∀ᵐ ω ∂P, Tendsto (fun z =>
          (∫⁻ x in {x : ℂ | δ ≤ ‖x‖}, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ (fusionInsertion moving z) x *
            Real.exp (γ ^ 2 * gffKernel (y * z) x)) ∂M ω).toReal) (nhds 0)
          (nhds (∫⁻ x in {x : ℂ | δ ≤ ‖x‖}, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x *
            Real.exp (γ ^ 2 * gffKernel 0 x)) ∂M ω).toReal) := by
      filter_upwards [fusion_limitingRootedKernel_finite_ae P X hX γ hγ hγ2 M hM
        α₁ α₂ α₃ hα₁ hα₂ hα₃] with ω hω
      exact (ENNReal.tendsto_toReal (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hω).ne).comp
        (fusion_rootedKernel_exterior_tendsto moving γ α₁ α₂ α₃ y _ δ hδpos hω)
    filter_upwards [fusion_movingRoot_exterior_real_tendsto_ae] with ω hω
    simpa only [G, fusionPairGoodMass, fusionPairKernel, fusionInsertion_zero, mul_zero, Function.comp_def] using hω.comp hz
  have hgm : ∀ n, AEStronglyMeasurable (fun ω => (G (z n) ω).toReal) P := fun n =>
    (ENNReal.measurable_toReal.comp_aemeasurable (gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _
      (fusionPairKernel_measurable moving _ _ _ _ _ _) _
      (measurableSet_le measurable_const measurable_norm))).aestronglyMeasurable
  have hge : ∀ᶠ n in atTop,
      P {ω | a ≤ ENNReal.ofReal |(G (z n) ω).toReal - (G 0 ω).toReal|} ≤ ENNReal.ofReal (u / 2) := by
    simpa only [edist_dist, Real.dist_eq] using
      ((tendstoInMeasure_of_tendsto_ae hgm hga a (ENNReal.ofReal_pos.mpr (by positivity))).eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hu))).mono fun _ h => h.le
  have hzn : Tendsto (‖z ·‖) atTop (nhds 0) := by
    simpa [norm_zero, Function.comp_def] using continuous_norm.continuousAt.tendsto.comp hz
  have hyn : Tendsto (‖y * z ·‖) atTop (nhds 0) := by
    have hc : Continuous (‖y * ·‖) := by fun_prop
    simpa only [mul_zero, norm_zero, Function.comp_def] using (hc.continuousAt).tendsto.comp hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hge.and ((hzn.eventually_lt_const hδpos).and
    ((hyn.eventually_lt_const (half_pos hδpos)).and (hyn.eventually_lt_const zero_lt_one))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hgoodprob, hznδ, hynδ, hyn1⟩ := hN n hn
  have hBn :=
    hmy δ hδpos hδ16.le _ (by linarith)
  have hBnm := fusionPairBadMass_aemeasurable moving P X hX γ hγ hγ2 M hM α₁ α₂ α₃ y (z n) δ
  have hB0m := fusionPairBadMass_aemeasurable moving P X hX γ hγ hγ2 M hM α₁ α₂ α₃ y 0 δ
  have hsplit := fusion_probability_split_bound P
    (fun ω => fusionPairMass moving γ α₁ α₂ α₃ y (z n) (M ω))
    (fun ω => fusionPairMass moving γ α₁ α₂ α₃ y 0 (M ω)) (B (z n)) (B 0) (G (z n)) (G 0)
    (Eventually.of_forall fun ω => fusionPairMass_split moving _ _ _ _ _ _ _ _)
    (Eventually.of_forall fun ω => fusionPairMass_split moving _ _ _ _ _ _ _ _)
    (fusion_mass_finite_of_moment (fusionPairBadMass_aemeasurable moving P X hX γ hγ hγ2 M hM
      α₁ α₂ α₃ y (z n) δ) hp (lt_of_le_of_lt hBn (ENNReal.mul_lt_top hCy ENNReal.ofReal_lt_top))) hB0fin (by
      filter_upwards [hG0fin] with ω hω
      exact (lt_of_le_of_lt (fusionPairGoodMass_le moving γ α₁ α₂ α₃ y _ δ hδpos hznδ.le
        hynδ.le hyn1.le _) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω.lt_top)).ne) hG0fin he (by rw [ENNReal.ofReal_toReal hεtop])
  calc
    _ ≤ P {ω | a ≤ B (z n) ω} + P {ω | a ≤ B 0 ω} +
        P {ω | a ≤ ENNReal.ofReal |(G (z n) ω).toReal - (G 0 ω).toReal|} := hsplit
    _ ≤ (Cy * ENNReal.ofReal (δ ^ ξ) / a ^ p + C0 * ENNReal.ofReal (δ ^ ξ) / a ^ p) +
        ENNReal.ofReal (u / 2) := add_le_add (add_le_add ((meas_ge_le_lintegral_rpow_div hBnm ha0 hat hp).trans
          (ENNReal.div_le_div_right hBn _)) ((meas_ge_le_lintegral_rpow_div hB0m ha0 hat hp).trans
          (ENNReal.div_le_div_right hB0 _))) hgoodprob
    _ = ((Cy + C0) * ENNReal.ofReal (δ ^ ξ) / a ^ p) + ENNReal.ofReal (u / 2) := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ ENNReal.ofReal (u / 2) + ENNReal.ofReal (u / 2) := add_le_add hδsmall.le le_rfl
  rw [← ENNReal.ofReal_add (half_pos hu).le (half_pos hu).le, add_halves, ENNReal.ofReal_toReal hηtop]

/-! # Convergence of the inverse moments of the moving rooted mass -/

/-- All inverse orders are uniformly bounded, including a larger order for Vitali. -/
theorem fusionPairMass_inverse_moment_uniform (moving : Bool) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) (hs : s ≤ 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y z : ℂ, ‖z‖ ≤ 1 →
      (∫⁻ ω, fusionPairMass moving γ α₁ α₂ α₃ y z (M ω) ^ s ∂P) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := fusion_rootedMass_inverse_moment_uniform P X hX γ hγ hγ2 M hM
    ![-γ / 2, α₁, α₂] α₃ s hs
  refine ⟨C, hC, ?_⟩
  intro y z hz
  rw [show (∫⁻ ω, fusionPairMass moving γ α₁ α₂ α₃ y z (M ω) ^ s ∂P) =
    ∫⁻ ω, coulombMass γ (gmcRootedMeasure γ (y * z) (M ω))
      ![-γ / 2, α₁, α₂] ![fusionInsertion moving z, 0, 1] α₃ ^ s ∂P by
    apply lintegral_congr_ae
    filter_upwards [fusionPairMass_eq_rooted_ae moving P X hX γ hγ hγ2 M hM α₁ α₂ α₃ y z]
      with ω hω
    rw [hω]]
  apply hbound
  intro j
  fin_cases j
  · exact (norm_fusionInsertion_le moving z).trans hz
  · norm_num
  · norm_num

/-- Vitali gives inverse-moment expectation convergence along every sequence approaching zero. -/
theorem fusionMovingMass_inverse_expectation_seq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (hα : γ / 2 ≤ α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - (α₁ + γ / 2))))
    (y : ℂ) (hy : y ≠ 0) (z : ℕ → ℂ) (hz : Tendsto z atTop (nhds 0))
    (s : ℝ) (hs : s < 0) :
    Tendsto (fun n => ∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ y (z n) (M ω) ^ s ∂P)
      atTop (nhds (∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ y 0 (M ω) ^ s ∂P)) := by
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨C, hC, hbound⟩ := fusionPairMass_inverse_moment_uniform true P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ (2 * s) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (by
    have h := continuous_norm.continuousAt.tendsto.comp hz
    simp [Function.comp_def, norm_zero] at h
    exact (h.eventually_lt_const zero_lt_one).mono fun _ h => h.le)
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => fusionPairMass true γ α₁ α₂ α₃ y (z (n + N)) (M ω)
  let g : Ω → ℝ≥0∞ := fun ω => fusionPairMass true γ α₁ α₂ α₃ y 0 (M ω)
  have hf : ∀ n, AEMeasurable (f n) P := fun n =>
    fusionPairMass_aemeasurable true P X hX γ hγ hγ2 M hM α₁ α₂ α₃ y (z (n + N))
  have hfb : ∀ n, ∫⁻ ω, f n ω ^ (2 * s) ∂P ≤ C := fun n =>
    hbound y _ (hN _ (Nat.le_add_left N n))
  have hgp :=
    momentConv_ae_rpow_ne_top_of_neg P g (fusionPairMass_aemeasurable true P X hX γ hγ hγ2 M hM α₁ α₂ α₃ y 0) hs (by linarith) hC.ne (hbound y 0 (by simp))
  have hlim := momentConv_tendsto_of_rpow_ne_top P f g hf (by
    simpa only [g, fusionPairMass, fusionPairKernel, fusionInsertion_zero, mul_zero] using
      (fusion_limitingRootedKernel_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃).mono
        fun _ h => h.ne) (fusionPairMass_tendstoInMeasure_seq true P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p
    hα hα₁ hα₂ hα₃ hp hp1 hpRange y hy (fun n => z (n + N))
    (hz.comp (tendsto_add_atTop_nat N))) hs.ne (by rw [mul_div_cancel_right₀ _ hs.ne]; norm_num) hC.ne hfb (fun n =>
    momentConv_ae_rpow_ne_top_of_neg P (f n) (hf n) hs (by linarith) hC.ne (hfb n)) hgp
  exact (tendsto_add_atTop_iff_nat N).mp hlim

end DOZZ.Proofs
