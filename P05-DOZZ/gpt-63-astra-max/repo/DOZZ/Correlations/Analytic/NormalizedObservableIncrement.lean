/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Correlations.Analytic.NormalizedVertexHolomorphy
public import DOZZ.GMC.SharpMoments.CutoffUIBound
public import Mathlib.Algebra.Order.Chebyshev

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal

/-! Small positive moments of shrinking insertion disks from a strict charge gap. -/

/-- Increasing the insertion charge by a positive gap gives a deterministic small-radius factor.
Only the root singleton is removed; no first moment is assumed. -/
theorem weighted_mass_charge_gap (μ : Measure ℂ) (γ a δ : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ) (z : ℂ) (hroot : μ {z} = 0)
    (ρ R : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R) :
    weightedGmcBallMass γ μ a z ρ ≤ ENNReal.ofReal (ρ ^ (γ * δ)) *
      weightedGmcBallMass γ μ (a + δ) z R := by
  have hne : ∀ᵐ x ∂μ, x ≠ z := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using hroot
  have hm : Measurable (ENNReal.ofReal ‖· - z‖ ^ (-γ * (a + δ))) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.sub_const z).norm).pow_const _
  unfold weightedGmcBallMass
  trans ENNReal.ofReal (ρ ^ (γ * δ)) *
    ∫⁻ x in Metric.ball z ρ, ENNReal.ofReal ‖x - z‖ ^ (-γ * (a + δ)) ∂μ
  · rw [← lintegral_const_mul _ hm]
    apply setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet
    filter_upwards [hne] with x hx hball
    have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    rw [ENNReal.rpow_eq_pow, ENNReal.ofReal_rpow_of_pos hd,
      ENNReal.ofReal_rpow_of_pos hd, ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = ‖x - z‖ ^ (γ * δ) * ‖x - z‖ ^ (-γ * (a + δ)) := by
        rw [← Real.rpow_add hd]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hd.le (show ‖x - z‖ < ρ by simpa [Metric.mem_ball, dist_eq_norm] using hball).le (mul_pos hγ hδ).le) (Real.rpow_nonneg hd.le _)
  have hmono : (∫⁻ x in Metric.ball z ρ, ENNReal.ofReal ‖x - z‖ ^ (-γ * (a + δ)) ∂μ) ≤
      ∫⁻ x in Metric.ball z R, ENNReal.ofReal ‖x - z‖ ^ (-γ * (a + δ)) ∂μ :=
    lintegral_mono_set (Metric.ball_subset_ball hρR)
  bound

/-- A single larger-charge moment gives uniform polynomial decay for all smaller charges. -/
theorem weighted_small_ball_moment_decay
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (a δ : ℝ) (hδ : 0 < δ) (ha : a + δ < Q γ)
    (z : ℂ) (R : ℝ) (hR : 0 < R) (m : ℝ) (hm : 0 < m)
    (hms : m < min (4 / γ ^ 2) (2 / γ * (Q γ - (a + δ)))) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ α ≤ a, ∀ ρ : ℝ, 0 < ρ → ρ ≤ min R 1 →
      weightedGmcBallMoment P M γ α z ρ m ≤ ENNReal.ofReal (ρ ^ (γ * δ * m)) * C := by
  let C := weightedGmcBallMoment P M γ (a + δ) z R m
  refine ⟨C, (equatorGFF_GMC_weighted_local_moment_range
    P X hX γ hγ hγ2 M hM (a + δ) ha m hm z R hR).mpr hms, fun α hα ρ hρ hρR => ?_⟩
  unfold weightedGmcBallMoment
  refine le_of_le_of_eq (b := ∫⁻ ω, (ENNReal.ofReal (ρ ^ (γ * δ)) * weightedGmcBallMass γ (M ω) (a + δ) z R) ^ m ∂P) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [(gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z)] with ω hω
    apply ENNReal.rpow_le_rpow _ hm.le
    exact (weightedGmcBallMass_mono_charge _ hγ.le z
      (hρR.trans (min_le_right _ _)) hα).trans
      (weighted_mass_charge_gap _ γ a δ hγ hδ z hω ρ R hρ
        (hρR.trans (min_le_left _ _)))
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hm.le]
  rw [lintegral_const_mul'' _ ((gmc_weighted_mass_aemeasurable P X hX γ hγ hγ2 M hM _ z R).pow_const m), ENNReal.ofReal_rpow_of_pos
    (Real.rpow_pos_of_pos hρ _), ← Real.rpow_mul hρ.le]
  rfl

/-! Uniform small moments of the actual Coulomb mass near a finite insertion. -/

/-- Localize the separated-root bound to any smaller disk while keeping its constant at the
fixed separation scale. -/
theorem coulomb_shrinking_root_piece_le
    {N : ℕ} (μ : Measure ℂ) (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf : ℝ) (k : Fin N) {δ ρ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρδ : ρ ≤ δ)
    (hsep : ∀ j, j ≠ k → 2 * δ ≤ ‖z j - z k‖) (hatom : μ {z k} = 0) :
    (∫⁻ x in Metric.ball (z k) ρ, coulombWeight γ α z αinf x ∂μ) ≤
      ENNReal.ofReal (((2 + 2 * ∑ j, ‖z j‖) / δ) ^ (∑ j, |γ * α j| + |γ * αinf|)) *
        weightedGmcBallMass γ μ (α k) (z k) ρ := by
  have hB : MeasurableSet (Metric.ball (z k) ρ) := Metric.isOpen_ball.measurableSet
  have hw : Measurable (ENNReal.ofReal ‖· - z k‖ ^ (-γ * α k)) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.sub_const _).norm).pow_const _
  unfold weightedGmcBallMass
  simp only [ENNReal.rpow_eq_pow, ← lintegral_const_mul _ hw]
  apply lintegral_mono_ae
  filter_upwards [(ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hatom)), ae_restrict_mem hB] with x hxk hx
  exact coulombWeight_le_root γ α z αinf k hδ hδ1 hsep
    (Metric.ball_subset_ball hρδ hx) hxk

/-- Uniform decay near one root for bounded charge vectors with a strict upper charge gap.
The power of the radius is positive even when the first moment is infinite. -/
theorem coulomb_insertion_moment_decay
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z : Fin N → ℂ) (k : Fin N) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ j, j ≠ k → 2 * δ ≤ ‖z j - z k‖)
    (A a gap m : ℝ) (hgap : 0 < gap) (ha : a + gap < Q γ) (hm : 0 < m)
    (hms : m < min (4 / γ ^ 2) (2 / γ * (Q γ - (a + gap)))) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (α : Fin N → ℝ) (αinf : ℝ),
      (∀ i, |α i| ≤ A) → |αinf| ≤ A → α k ≤ a → ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
      (∫⁻ ω, (∫⁻ x in Metric.ball (z k) ρ, coulombWeight γ α z αinf x ∂M ω) ^ m ∂P) ≤
        ENNReal.ofReal (ρ ^ (γ * gap * m)) * C := by
  obtain ⟨C, hC, hdec⟩ := weighted_small_ball_moment_decay
    P X hX γ hγ hγ2 M hM a gap hgap ha (z k) δ hδ m hm hms
  let L := (2 + 2 * ∑ j, ‖z j‖) / δ
  have hL : 1 ≤ L := by
    apply (le_div_iff₀ hδ).mpr
    have hs : 0 ≤ ∑ j, ‖z j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
    linarith
  let B := ENNReal.ofReal (L ^ ((N + 1) * (γ * A)))
  refine ⟨B ^ m * C, ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hm.le ENNReal.ofReal_ne_top) hC, ?_⟩
  intro α αinf hα hi hk ρ hρ hρδ
  calc
    _ ≤ ∫⁻ ω, (B * weightedGmcBallMass γ (M ω) (α k) (z k) ρ) ^ m ∂P := by
      apply lintegral_mono_ae
      filter_upwards [(gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (z k))] with ω hω
      apply ENNReal.rpow_le_rpow _ hm.le
      refine (coulomb_shrinking_root_piece_le _ γ α z αinf k hδ hδ1 hρδ hsep hω).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hL ?_)) _)
      have hs : ∑ j, |γ * α j| ≤ N * (γ * A) := by
        calc
          _ ≤ ∑ j : Fin N, γ * A := Finset.sum_le_sum (fun j _ => by
            rw [abs_mul, abs_of_pos hγ]
            bound)
          _ = _ := by simp
      have hinf : |γ * αinf| ≤ γ * A := by
        rw [abs_mul, abs_of_pos hγ]
        exact mul_le_mul_of_nonneg_left hi hγ.le
      linarith
    _ = B ^ m * weightedGmcBallMoment P M γ (α k) (z k) ρ m := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hm.le]
      exact lintegral_const_mul'' _ ((gmc_weighted_mass_aemeasurable P X hX γ hγ hγ2 M hM _ _ ρ).pow_const m)
    _ ≤ B ^ m * (ENNReal.ofReal (ρ ^ (γ * gap * m)) * C) :=
      mul_le_mul_right (hdec _ hk ρ hρ (le_min hρδ (hρδ.trans hδ1))) _
  apply le_of_eq
  ring

/-! The insertion at infinity has the same small-moment decay after inversion. -/

/-! Almost sure positivity and finiteness needed for varying real exponents. -/

/-- Subcritical individual charges give a positive finite Coulomb mass almost surely, independently
of the sign of the Seiberg exponent. -/
theorem coulomb_mass_pos_finite_ae
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z : Fin N → ℂ) (hz : Function.Injective z) (α : Fin N → ℝ) (αinf : ℝ)
    (ha : ∀ k, α k < Q γ) (hi : αinf < Q γ) :
    ∀ᵐ ω ∂P, coulombMass γ (M ω) α z αinf ≠ 0 ∧
      coulombMass γ (M ω) α z αinf ≠ ⊤ := by
  let := hX.1
  have h4 : 0 < 4 / γ ^ 2 := by positivity
  have hi0 : 0 < 2 / γ * (Q γ - αinf) := mul_pos (by positivity) (sub_pos.mpr hi)
  have hk0 : ∀ k, 0 < 2 / γ * (Q γ - α k) :=
    fun k => mul_pos (by positivity) (sub_pos.mpr (ha k))
  have e1 : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 (4 / γ ^ 2) := Ioo_mem_nhdsGT h4
  have e2 : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 (2 / γ * (Q γ - αinf)) := Ioo_mem_nhdsGT hi0
  obtain ⟨t, ht⟩ := (e1.and (e2.and (eventually_all.mpr fun k => Ioo_mem_nhdsGT (hk0 k)))).exists
  have hm := gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM α z αinf
  have hfin := coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM z hz α αinf t
    ht.1.1 ht.1.2 (fun k => (ht.2.2 k).2) ht.2.1.2
  obtain ⟨hR, hzR⟩ := coulomb_exterior_radius_bounds z
  let c : ℝ≥0∞ := ENNReal.ofReal (2 ^ (-∑ j, |γ * α j|)) *
    ENNReal.ofReal ((1 + 2 * ∑ j, ‖z j‖ + 2) ^ (-|γ * αinf|))
  have hc : c ≠ 0 := by
    have hs : 0 ≤ ∑ j, ‖z j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    exact mul_ne_zero
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)).ne'
  have hpos := gmc_ball_mass_pos_ae P X hX γ hγ hγ2 M hM
    (((1 + 2 * ∑ j, ‖z j‖ + 1 : ℝ)) : ℂ) (1 / 8) (by norm_num)
  filter_upwards [ae_lt_top' (hm.pow_const t) hfin.ne, hpos] with ω hf hp
  constructor
  · exact (lt_of_lt_of_le (ENNReal.mul_pos hc hp.ne')
      (coulombMass_ge_exterior_ball _ γ α z αinf hR hzR)).ne'
  · intro htop
    rw [htop, ENNReal.top_rpow_of_pos ht.1.1] at hf
    exact lt_irrefl _ hf

end DOZZ.Proofs

section

/-! Open-set bounds for the mass excluded by the retained cutoff. -/

open MeasureTheory _root_.Set
open scoped _root_.ENNReal
namespace DOZZ.Proofs

/-- Doubling the excluded disk radii avoids any assumption on masses of circle boundaries. -/
theorem retained_complement_cover {N : ℕ} (z : Fin N → ℂ) (r : ℝ) :
    (retainedRegion z r)ᶜ ⊆
      (⋃ i, Metric.ball (z i) (2 * Real.exp (-r))) ∪
        {x : ℂ | Real.exp r / 2 < ‖x‖} := by
  intro x hx
  by_cases hout : ‖x‖ < Real.exp r
  · have hi : ∃ i, ‖x - z i‖ ≤ Real.exp (-r) := by
      by_contra h
      push Not at h
      exact hx ⟨hout, h⟩
    obtain ⟨i, hi⟩ := hi
    apply Or.inl
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [Real.exp_pos (-r)]
  · apply Or.inr
    have he := Real.exp_pos r
    exact lt_of_lt_of_le (by linarith) (le_of_not_gt hout)

/-- The excluded Coulomb mass is dominated by finitely many open insertion disks and one
open exterior region. -/
theorem retained_complement_mass_le {N : ℕ} (μ : Measure ℂ)
    (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) :
    (∫⁻ x in (retainedRegion z r)ᶜ, coulombWeight γ α z αinf x ∂μ) ≤
      (∑ i, ∫⁻ x in Metric.ball (z i) (2 * Real.exp (-r)), coulombWeight γ α z αinf x ∂μ) +
        ∫⁻ x in {x : ℂ | Real.exp r / 2 < ‖x‖}, coulombWeight γ α z αinf x ∂μ := by
  let ν := μ.withDensity (coulombWeight γ α z αinf)
  have he (O : Set ℂ) (hO : MeasurableSet O) :
      ν O = ∫⁻ x in O, coulombWeight γ α z αinf x ∂μ :=
    withDensity_apply _ hO
  rw [← he _ (retainedRegion_isOpen z r).measurableSet.compl]
  trans ν (⋃ i, Metric.ball (z i) (2 * Real.exp (-r))) +
    ν {x : ℂ | Real.exp r / 2 < ‖x‖}
  · exact le_trans (measure_mono (retained_complement_cover z r)) (measure_union_le _ _)
  refine le_of_le_of_eq (b := (∑ i, ν (Metric.ball (z i) (2 * Real.exp (-r)))) +
    ν {x : ℂ | Real.exp r / 2 < ‖x‖}) ?_ ?_
  · exact add_le_add (measure_iUnion_fintype_le ν _) le_rfl
  rw [he _ (isOpen_lt continuous_const continuous_norm).measurableSet]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact he _ Metric.isOpen_ball.measurableSet

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal

/-! Uniform decay of the full omitted Coulomb mass. -/

/-- Finite-root decay and inversion give one uniform small-moment bound for the complete
complement of the retained region. The charge bound stays strictly below `Q`. -/
theorem retained_complement_moment_decay
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z : Fin N → ℂ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ k j, j ≠ k → 2 * δ ≤ ‖z j - z k‖)
    (A a gap m : ℝ) (hgap : 0 < gap) (ha : a + gap < Q γ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hms : m < min (4 / γ ^ 2) (2 / γ * (Q γ - (a + gap)))) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (α : Fin N → ℝ) (αinf : ℝ),
      (∀ i, |α i| ≤ A) → |αinf| ≤ A → (∀ i, α i ≤ a) → αinf ≤ a →
      ∀ r : ℝ, 2 * Real.exp (-r) ≤ δ → 1 ≤ Real.exp r / 2 →
      (∀ i, 2 * ‖z i‖ ≤ Real.exp r / 2) →
      (∫⁻ ω, (∫⁻ x in (retainedRegion z r)ᶜ,
        coulombWeight γ α z αinf x ∂M ω) ^ m ∂P) ≤
        ENNReal.ofReal ((2 * Real.exp (-r)) ^ (γ * gap * m)) * K := by
  classical
  /- Uniform polynomial decay of the Coulomb mass outside a growing disk. The inversion law
`DOZZ.equatorGFF_GMC_inversion_law` transfers the exterior power integral to a shrinking weighted
disk. -/
  have coulomb_exterior_moment_decay :
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (α : Fin N → ℝ) (αinf : ℝ),
        (∀ i, |α i| ≤ A) → αinf ≤ a → ∀ R : ℝ, 1 ≤ R →
        (∀ i, 2 * ‖z i‖ ≤ R) →
        (∫⁻ ω, (∫⁻ x in {x : ℂ | R < ‖x‖}, coulombWeight γ α z αinf x ∂M ω) ^ m ∂P) ≤
          ENNReal.ofReal ((1 / R) ^ (γ * gap * m)) * C := by
    obtain ⟨C, hC, hdec⟩ := weighted_small_ball_moment_decay
      P X hX γ hγ hγ2 M hM a gap hgap ha 0 1 (by norm_num) m hm hms
    let B := ENNReal.ofReal (2 ^ (N * (γ * A)))
    refine ⟨B ^ m * C, ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hm.le ENNReal.ofReal_ne_top) hC, ?_⟩
    intro α αinf hα hi R hR hz
    let W (ω : Ω) := ∫⁻ x in {x : ℂ | R < ‖x‖},
      ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) ∂M ω
    have hg : Measurable (fun x : ℂ => ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf)) :=
      ENNReal.continuous_rpow_const.measurable.comp
        (ENNReal.measurable_ofReal.comp measurable_norm)
    have hE : MeasurableSet {x : ℂ | R < ‖x‖} :=
      measurableSet_lt measurable_const measurable_norm
    have hpt (ω : Ω) :
        (∫⁻ x in {x : ℂ | R < ‖x‖}, coulombWeight γ α z αinf x ∂M ω) ≤ B * W ω := by
      rw [← lintegral_const_mul _ hg]
      apply setLIntegral_mono' hE
      intro x hx
      refine (coulombWeight_le_exterior γ α z αinf hR hz hx).trans (mul_le_mul_left ?_ _)
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      calc
        _ ≤ ∑ j : Fin N, γ * A := Finset.sum_le_sum (fun j _ => by
          rw [abs_mul, abs_of_pos hγ]
          bound)
        _ = _ := by simp
    trans B ^ m * ∫⁻ ω, W ω ^ m ∂P
    · refine le_of_le_of_eq (lintegral_mono (fun ω => ENNReal.rpow_le_rpow (hpt ω) hm.le)) ?_
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hm.le]
      exact lintegral_const_mul'' _ ((gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _ hg _ hE).pow_const m)
    trans B ^ m * weightedGmcBallMoment P M γ αinf 0 (1 / R) m
    · exact mul_le_mul_right (gmc_exterior_moment_le_weighted P X hX γ hγ hγ2 M hM αinf (lt_of_lt_of_le zero_lt_one hR) m hm.le) _
    refine le_of_le_of_eq (b := B ^ m * (ENNReal.ofReal ((1 / R) ^ (γ * gap * m)) * C)) ?_ ?_
    · bound
    ring
  have hroot (k : Fin N) := coulomb_insertion_moment_decay
    P X hX γ hγ hγ2 M hM z k δ hδ hδ1 (hsep k) A a gap m hgap ha hm hms
  choose C hC hroot using hroot
  obtain ⟨D, hD, hext⟩ := coulomb_exterior_moment_decay
  refine ⟨(∑ i, C i) + D, ENNReal.add_lt_top.mpr
    ⟨ENNReal.sum_lt_top.mpr (fun i _ => hC i), hD⟩, ?_⟩
  intro α αinf hα hinf hαup hinfup r hsmall hlarge hz
  have hi := hext α αinf hα hinfup _ hlarge hz
  conv at hi => rhs; lhs; rhs; lhs; equals 2 * Real.exp (-r) =>
    rw [Real.exp_neg]
    field_simp
  refine le_of_le_of_eq (b := (∑ i, ENNReal.ofReal ((2 * Real.exp (-r)) ^ (γ * gap * m)) * C i) +
    ENNReal.ofReal ((2 * Real.exp (-r)) ^ (γ * gap * m)) * D) ?_ ?_
  · have retained_complement_moment_le :
        (∫⁻ ω, (∫⁻ x in (retainedRegion z r)ᶜ,
          coulombWeight γ α z αinf x ∂M ω) ^ m ∂P) ≤
          (∑ i, ∫⁻ ω, (∫⁻ x in Metric.ball (z i) (2 * Real.exp (-r)),
            coulombWeight γ α z αinf x ∂M ω) ^ m ∂P) +
          ∫⁻ ω, (∫⁻ x in {x : ℂ | Real.exp r / 2 < ‖x‖},
            coulombWeight γ α z αinf x ∂M ω) ^ m ∂P := by
      classical
      let F (i : Fin N) (ω : Ω) := ∫⁻ x in Metric.ball (z i) (2 * Real.exp (-r)),
        coulombWeight γ α z αinf x ∂M ω
      let E (ω : Ω) := ∫⁻ x in {x : ℂ | Real.exp r / 2 < ‖x‖},
        coulombWeight γ α z αinf x ∂M ω
      have hF (i : Fin N) : AEMeasurable (F i · ^ m) P :=
        (gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _
          (measurable_coulombWeight γ α z αinf) _ Metric.isOpen_ball.measurableSet).pow_const m
      rw [← lintegral_finsetSum' Finset.univ (fun i _ => hF i), ← lintegral_add_right' _ ((gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _
        (measurable_coulombWeight γ α z αinf) _
        (isOpen_lt continuous_const continuous_norm).measurableSet).pow_const m)]
      apply lintegral_mono
      intro ω
      apply (ENNReal.rpow_le_rpow
        (retained_complement_mass_le _ γ α z αinf r) hm.le).trans
      apply (ENNReal.rpow_add_le_add_rpow _ _ hm.le hm1).trans
      apply add_le_add _ le_rfl
      simpa only [tsum_fintype] using
        (ennreal_rpow_tsum_le_tsum_rpow (F · ω) hm hm1)
    exact le_trans (retained_complement_moment_le) (add_le_add (Finset.sum_le_sum (fun i _ =>
      hroot i α αinf hα hinf (hαup i) _ (mul_pos (by norm_num) (Real.exp_pos _)) hsmall)) hi)
  rw [← Finset.mul_sum, mul_add]

/-! Exact additive mass increments on nested measurable retained sets. -/

/-- Finite full mass makes the nested mass decomposition valid after taking real values. -/
theorem nested_weighted_mass_real (μ : Measure ℂ) (w : ℂ → ℝ≥0∞)
    (O₀ O₁ : Set ℂ) (h₀ : MeasurableSet O₀) (h₁ : MeasurableSet O₁) (hsub : O₀ ⊆ O₁)
    (hfin : (∫⁻ x, w x ∂μ) ≠ ⊤) :
    (∫⁻ x in O₀, w x ∂μ).toReal + (∫⁻ x in O₁ \ O₀, w x ∂μ).toReal =
        (∫⁻ x in O₁, w x ∂μ).toReal ∧
      (∫⁻ x in O₁, w x ∂μ).toReal ≤ (∫⁻ x, w x ∂μ).toReal := by
  constructor
  · rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral O₀ w)) (ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ w))]
    congr 1
    have he := measure_inter_add_sdiff (μ := μ.withDensity w) O₁ h₀
    rw [Set.inter_eq_right.mpr hsub,
      withDensity_apply _ h₀, withDensity_apply _ (h₁.diff h₀), withDensity_apply _ h₁] at he
    exact he
  · exact ENNReal.toReal_mono hfin (setLIntegral_le_lintegral O₁ w)

/-! The geometric requirements for the analytic cutoff hold eventually. -/

/-- Shrinking insertion disks, growing exterior radii, and the fixed lower disk are compatible
for every sufficiently large natural cutoff. -/
theorem retained_cutoff_geometry_eventually {N : ℕ} (z : Fin N → ℂ)
    (δ R : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      2 * Real.exp (-n) ≤ δ ∧ 1 ≤ Real.exp n / 2 ∧
        (∀ i, 2 * ‖z i‖ ≤ Real.exp n / 2) ∧ R + 2 ≤ Real.exp n := by
  have he : Tendsto (fun n : ℕ => Real.exp n) atTop atTop :=
    Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  have hneg : Tendsto (fun n : ℕ => 2 * Real.exp (-n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 2
  have hsmall : ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-n) ≤ δ :=
    (hneg.eventually_lt_const hδ).mono (fun _ h => h.le)
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.exp n / 2 := by
    filter_upwards [he.eventually_ge_atTop 2] with n hn
    linarith
  have hroot : ∀ᶠ n : ℕ in atTop, ∀ i, 2 * ‖z i‖ ≤ Real.exp n / 2 := by
    rw [eventually_all]
    intro i
    filter_upwards [he.eventually_ge_atTop (4 * ‖z i‖)] with n hn
    linarith
  exact hsmall.and (hlarge.and (hroot.and (he.eventually_ge_atTop _)))

/-! Exponential cutoff-time decay of the omitted-mass small moment. -/

/-- A power of the doubled cutoff radius has the exact exponential rate. -/
theorem scaled_exp_radius_power (r k : ℝ) :
    (2 * Real.exp (-r)) ^ k = 2 ^ k * Real.exp (-k * r) := by
  rw [Real.mul_rpow (by norm_num) (Real.exp_nonneg _), ← Real.exp_mul]
  congr 1
  ring_nf

/-! Choosing the shrinking threshold and absorbing the imaginary Gaussian growth. -/

/-- On a sufficiently thin imaginary neighborhood, the deterministic Gaussian growth loses
at most half of the positive spatial cutoff decay rate. -/
theorem imaginary_decay_absorption (K E d κ r : ℝ)
    (hK : 0 ≤ K)
    (hthin : E * d ≤ κ / 2) (hr : 0 ≤ r) :
    Real.exp (E * (r + 2) * d) * (K * Real.exp (-κ * r)) ≤
      (K * Real.exp κ) * Real.exp (-(κ / 2) * r) := by
  calc
    _ = K * Real.exp (E * (r + 2) * d - κ * r) := by
      rw [Real.exp_sub]
      conv_lhs => rhs; rhs; rhs; ring
      rw [Real.exp_neg]
      ring_nf
    _ ≤ K * Real.exp (κ - κ / 2 * r) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_right hthin (show 0 ≤ r + 2 by linarith)
      nlinarith)) hK
    _ = _ := by
      rw [Real.exp_sub]
      conv_rhs => rhs; rhs; equals -(κ / 2 * r) => ring
      rw [Real.exp_neg]
      ring_nf

/-! The exponential threshold arithmetic in the ENNReal moment estimates. -/

/-- The ENNReal threshold bound converts to the same exponential estimate as the real one.
The constants may vanish. -/
theorem threshold_ennreal_bound (D B C rate τ m h r : ℝ)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hC : 0 ≤ C) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    ENNReal.ofReal (Real.exp (-τ * r)) * ENNReal.ofReal D +
      ENNReal.ofReal B *
        ((ENNReal.ofReal (Real.exp (-rate * r)) * ENNReal.ofReal C) /
          ENNReal.ofReal (Real.exp (-τ * r)) ^ m) ^ h ≤
      ENNReal.ofReal ((D + B * C ^ h) * Real.exp (-min τ ((rate - τ * m) * h) * r)) := by
  /- Both threshold terms decay at the smaller of their two positive rates. -/
  have threshold_exponential_bound :
      Real.exp (-τ * r) * D +
        B * (C * Real.exp (-rate * r) / Real.exp (-τ * r) ^ m) ^ h ≤
        (D + B * C ^ h) * Real.exp (-(min τ ((rate - τ * m) * h)) * r) := by
    conv_lhs => rhs; rhs; equals C ^ h * Real.exp (-((rate - τ * m) * h) * r) =>
      rw [show C * Real.exp (-rate * r) / Real.exp (-τ * r) ^ m =
        C * Real.exp (-(rate - τ * m) * r) by
        rw [← Real.exp_mul, mul_div_assoc, ← Real.exp_sub]
        congr 1
        ring_nf,
        Real.mul_rpow hC (Real.exp_nonneg _), ← Real.exp_mul]
      congr 1
      ring_nf
    calc
      _ ≤ Real.exp (-(min τ ((rate - τ * m) * h)) * r) * D +
          B * (C ^ h * Real.exp (-(min τ ((rate - τ * m) * h)) * r)) :=
        add_le_add (mul_le_mul_of_nonneg_right (by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_right (min_le_left τ ((rate - τ * m) * h)) hr
          linarith) hD)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by
            apply Real.exp_le_exp.mpr
            have := mul_le_mul_of_nonneg_right (min_le_right τ ((rate - τ * m) * h)) hr
            linarith) (Real.rpow_nonneg hC _)) hB)
      _ = _ := by ring
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _),
    ENNReal.ofReal_rpow_of_nonneg
      (div_nonneg (mul_nonneg (Real.exp_nonneg _) hC) (Real.rpow_nonneg (Real.exp_nonneg _) _)) hh,
    ← ENNReal.ofReal_mul hB,
    ← ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg _) hD)
      (mul_nonneg hB (Real.rpow_nonneg
        (div_nonneg (mul_nonneg (Real.exp_nonneg _) hC) (Real.rpow_nonneg (Real.exp_nonneg _) _)) _))]
  apply ENNReal.ofReal_le_ofReal
  simpa [mul_comm] using threshold_exponential_bound

/-! A concrete shrinking threshold yields a positive geometric rate. -/

/-- Any positive annular moment decay rate, finite envelopes, and strict Hölder exponent yield
an exponentially decaying threshold bound. The chosen threshold is `exp(-rate*r/(2*m))`. -/
theorem threshold_finite_constants (D B C : ℝ≥0∞)
    (hD : D ≠ ⊤) (hB : B ≠ ⊤) (hC : C ≠ ⊤)
    (rate m q : ℝ) (hrate : 0 < rate) (hm : 0 < m) (hq : 1 < q) :
    ∃ K κ : ℝ, 0 ≤ K ∧ 0 < κ ∧ ∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal (Real.exp (-(rate / (2 * m)) * r)) * D +
        B * ((ENNReal.ofReal (Real.exp (-rate * r)) * C) /
          ENNReal.ofReal (Real.exp (-(rate / (2 * m)) * r)) ^ m) ^
            (1 / (q / (q - 1))) ≤ ENNReal.ofReal (K * Real.exp (-κ * r)) := by
  let τ := rate / (2 * m)
  let h := 1 / (q / (q - 1))
  have hτ : 0 < τ := div_pos hrate (mul_pos (by norm_num) hm)
  refine ⟨(D.toReal + B.toReal * C.toReal ^ h), min τ ((rate - τ * m) * h), add_nonneg ENNReal.toReal_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)), lt_min hτ (by rw [show rate - τ * m = rate / 2 by
                                                                                                   dsimp only [τ]
                                                                                                   field_simp
                                                                                                   ring]; positivity), fun r hr => ?_⟩
  have hb := threshold_ennreal_bound D.toReal B.toReal C.toReal rate τ m h r
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg (one_div_pos.mpr (div_pos (by linarith) (by linarith))).le hr
  simpa only [ENNReal.ofReal_toReal hD, ENNReal.ofReal_toReal hB,
    ENNReal.ofReal_toReal hC] using hb

/-! Measurable complex mass increments and their real vertex tilt. -/

/-- Complex powers of measurable nonnegative real masses are measurable, including at zero. -/
theorem measurable_cpow_nonnegative
    {A : Type*} [MeasurableSpace A] (f : A → ℝ) (hf : Measurable f)
    (hn : ∀ a, 0 ≤ f a) (p : ℂ) : Measurable (fun a => (f a : ℂ) ^ p) := by
  fun_prop

/-- The norm of a difference of complex chaos-mass powers is a measurable functional of the
measure, so the GMC tilt `DOZZ.equatorGFF_GMC_tilt` can be used after taking absolute values. -/
theorem measurable_complex_mass_difference
    (O₁ O₀ : Set ℂ) (h₁ : MeasurableSet O₁) (h₀ : MeasurableSet O₀) (p : ℂ) :
    Measurable (fun μ : Measure ℂ => ENNReal.ofReal
      ‖(μ O₁).toReal ^ p - ((μ O₀).toReal : ℂ) ^ p‖) := by
  have hm (O : Set ℂ) (hO : MeasurableSet O) :=
    measurable_cpow_nonnegative _
      (ENNReal.measurable_toReal.comp (Measure.measurable_coe hO))
      (fun _ => ENNReal.toReal_nonneg) p
  fun_prop

/-- Mixed real circle vertices tilt every measurable chaos functional. -/
theorem mixed_vertex_tilt_functional
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (a : Fin N → ℝ) (z : Fin N → ℂ) (r : Fin N → ℝ)
    (H : Measure ℂ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ i, a i * Xc ω (z i) (r i)) -
      gaussianVariance P (fun ω' => ∑ i, a i * Xc ω' (z i) (r i)) / 2)) * H (M ω) ∂P) =
      ∫⁻ ω, H ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp
        (γ * ∑ i, a i * ∫ v, gffKernel x v ∂circleMeasure (z i) (r i))))) ∂P := by
  let L : Ω → ℝ := fun ω => ∑ i, a i * Xc ω (z i) (r i)
  obtain ⟨c, hc, hcov⟩ := mixed_circle_covariance_uniform P X hX Xc hXc a z r
  simpa only [L, hc] using equatorGFF_GMC_tilt P X hX γ hγ hγ2 M hM Xc hXc L (circle_vertices_gaussianL2Limit P X hX Xc hXc a z r) c hcov
    (fun _ μ => H μ) (hH.comp measurable_snd)

/-! Real charge margins persist on positive complex polydiscs. -/

/-- Strict real scalar margins give a complex polydisc on which all uniform-envelope bounds
hold simultaneously. -/
theorem complex_charge_budget_neighborhood {N : ℕ} (γ : ℝ) (α : Fin N → ℝ)
    (A a lo hi b : ℝ) (hA : ∀ i, |α i| < A) (ha : ∀ i, α i < a)
    (hlo : lo < (2 * Q γ - ∑ i, α i) / γ - 1)
    (hhi : (2 * Q γ - ∑ i, α i) / γ < hi)
    (hb : |(2 * Q γ - ∑ i, α i) / γ| < b) :
    ∃ R : Fin N → ℝ, (∀ i, 0 < R i) ∧
      ∀ β ∈ complexPolydisc (fun i => (α i : ℂ)) R,
        (∀ i, |(β i).re| ≤ A) ∧ (∀ i, (β i).re ≤ a) ∧
          lo ≤ (complexMomentPower γ β).re - 1 ∧
          (complexMomentPower γ β).re ≤ hi ∧ ‖complexMomentPower γ β‖ ≤ b := by
  let U : Set (Fin N → ℂ) := {β |
    (∀ i, |(β i).re| < A) ∧ (∀ i, (β i).re < a) ∧
      lo < (complexMomentPower γ β).re - 1 ∧
      (complexMomentPower γ β).re < hi ∧ ‖complexMomentPower γ β‖ < b}
  have hre (i : Fin N) : Continuous (fun β : Fin N → ℂ => (β i).re) :=
    Complex.continuous_re.comp (continuous_apply i)
  /- The complex zero-mode power is a continuous affine function of all charges. -/
  have hp : Continuous (complexMomentPower (N := N) γ) := by
    unfold complexMomentPower
    fun_prop
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro β hβ
    exact (eventually_all.mpr (fun i => (hre i).abs.continuousAt.eventually_lt_const (hβ.1 i))).and ((eventually_all.mpr (fun i => (hre i).continuousAt.eventually_lt_const (hβ.2.1 i))).and ((continuousAt_const.eventually_lt
      (show ContinuousAt (fun v => (complexMomentPower γ v).re - 1) β from
        by fun_prop) hβ.2.2.1).and (((Complex.continuous_re.comp hp).continuousAt.eventually_lt_const hβ.2.2.2.1).and (hp.norm.continuousAt.eventually_lt_const hβ.2.2.2.2))))
  obtain ⟨R, hR, _, hsub⟩ := exists_closed_polydisc_subset_open U hU _ (by
    change _ ∧ (∀ i, (α i : ℂ).re < a) ∧ _
    simp only [Complex.ofReal_re, complexMomentPower_ofReal, Complex.norm_real,
      Real.norm_eq_abs]
    exact ⟨hA, ha, hlo, hhi, hb⟩)
  refine ⟨R, hR, fun β hβ => ?_⟩
  grind

/-- A real-centered polydisc contains a smaller positive polydisc with arbitrarily small
squared imaginary-charge size. -/
theorem polydisc_thin_imaginary {N : ℕ} (α R : Fin N → ℝ)
    (hR : ∀ i, 0 < R i) (d : ℝ) (hd : 0 < d) :
    ∃ S : Fin N → ℝ, (∀ i, 0 < S i) ∧
      complexPolydisc (fun i => α i) S ⊆ complexPolydisc (fun i => α i) R ∧
        ∀ β ∈ complexPolydisc (fun i => α i) S, (∑ i, (β i).im ^ 2) ≤ d := by
  let U := complexPolydisc (fun i => α i) R ∩ {β | (∑ i, (β i).im ^ 2) < d}
  obtain ⟨S, hS, _, hsub⟩ := exists_closed_polydisc_subset_open U ((isOpen_complexPolydisc _ R).inter
    (isOpen_lt (continuous_finsetSum _ (fun i _ => (Complex.continuous_im.comp (continuous_apply i)).pow 2)) continuous_const)) _ ⟨mem_complexPolydisc_center _ R hR, by simpa using hd⟩
  grind

/-! Taking absolute values before the real tilt in the complex cutoff increment. -/

/-- Scaling both nonnegative masses scales their complex-power difference by the real power
of the scale. This includes zero masses and exponent zero. -/
theorem cpow_scaled_difference_norm (c x y : ℝ) (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (p : ℂ) :
    ‖((c * x : ℝ) : ℂ) ^ p - ((c * y : ℝ) : ℂ) ^ p‖ =
      c ^ p.re * ‖(x : ℂ) ^ p - (y : ℂ) ^ p‖ := by
  rw [Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hc.le hx p, Complex.mul_cpow_ofReal_nonneg hc.le hy p,
    ← mul_sub, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hc]

/-- The norm integral of the actual complex increment is exactly a deterministic imaginary
Wick factor times the norm integral of the retained Coulomb mass-power increment. -/
theorem normalized_vertex_increment_tilt_norm
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (β : Fin (N + 1) → ℂ) (z : Fin N → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (O₁ O₀ : Set ℂ) (h₁ : MeasurableSet O₁) (h₀ : MeasurableSet O₀)
    (hO₁ : O₁ ⊆ retainedRegion z r) (hO₀ : O₀ ⊆ retainedRegion z r) :
    let a := fun i => (β i).re
    let L := fun ω => ∑ i, a i * Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)
    let p := complexMomentPower γ β
    let A := γ * ∑ i, a i.castSucc * equatorCircleMean (z i) r
    (∫⁻ ω, ENNReal.ofReal ‖Complex.exp (normalizedVertexPolynomial P Xc γ z r β +
      ∑ i, β i * (Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i) : ℂ)) *
        (((M ω O₁).toReal : ℂ) ^ p - ((M ω O₀).toReal : ℂ) ^ p)‖ ∂P) =
      ENNReal.ofReal (Real.exp ((normalizedVertexPolynomial P Xc γ z r β).re +
        gaussianVariance P L / 2 + A * p.re)) *
        ∫⁻ ω, ENNReal.ofReal
          ‖((∫⁻ x in O₁, coulombWeight γ (a ·.castSucc) z (a (Fin.last N)) x ∂M ω).toReal : ℂ) ^ p -
            ((∫⁻ x in O₀, coulombWeight γ (a ·.castSucc) z (a (Fin.last N)) x ∂M ω).toReal : ℂ) ^ p‖ ∂P := by
  dsimp only
  let a := fun i => (β i).re
  let L (ω : Ω) := ∑ i, a i * Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)
  let p := complexMomentPower γ β
  let A := γ * ∑ i, a i.castSucc * equatorCircleMean (z i) r
  let D := (normalizedVertexPolynomial P Xc γ z r β).re + gaussianVariance P L / 2
  let H (μ : Measure ℂ) := ENNReal.ofReal ‖((μ O₁).toReal : ℂ) ^ p - (μ O₀).toReal ^ p‖
  have he (ω : Ω) :
      ENNReal.ofReal ‖Complex.exp (normalizedVertexPolynomial P Xc γ z r β +
        ∑ i, β i * (Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i) : ℂ)) *
          (((M ω O₁).toReal : ℂ) ^ p - ((M ω O₀).toReal : ℂ) ^ p)‖ =
      ENNReal.ofReal (Real.exp D) *
        (ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) * H (M ω)) := by
    rw [norm_mul, Complex.norm_exp]
    conv_lhs => rhs; lhs; rhs; equals D + (L ω - gaussianVariance P L / 2) =>
      dsimp only [D, L, a]
      simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rw [Real.exp_add, ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact mul_assoc _ _ _
  conv_lhs =>
    arg 2
    ext ω
    rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mixed_vertex_tilt_functional P X hX γ hγ hγ2 M hM Xc hXc a
      (mixedVertexCenters z) (mixedVertexTimes N r) H (measurable_complex_mass_difference O₁ O₀ h₁ h₀ p)]
  have hs (μ : Measure ℂ) :
      H (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * ∑ i, a i *
        ∫ v, gffKernel x v ∂circleMeasure (mixedVertexCenters z i)
          (mixedVertexTimes N r i))))) =
      ENNReal.ofReal (Real.exp (A * p.re)) * ENNReal.ofReal
        ‖((∫⁻ x in O₁, coulombWeight γ (a ·.castSucc) z (a (Fin.last N)) x ∂μ).toReal : ℂ) ^ p -
          (∫⁻ x in O₀, coulombWeight γ (a ·.castSucc) z (a (Fin.last N)) x ∂μ).toReal ^ p‖ := by
    simp only [H, mixed_tilted_retained_measure_eq μ γ a z r hr O₁ h₁ hO₁,
      mixed_tilted_retained_measure_eq μ γ a z r hr O₀ h₀ hO₀, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    rw [cpow_scaled_difference_norm _ _ _ (Real.exp_pos A)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg p, ← Real.exp_mul,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  simp_rw [hs]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]

/-! The exact fixed-region cutoff identity, extended from real to complex charges. -/

/-- Moving all vertex circles while retaining the old spatial region leaves the normalized
observable unchanged on every real-centered polydisc in the bulk half-space. -/
theorem normalized_vertex_fixed_region_eqOn
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (z : Fin N → ℂ) (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s)
    (O : Set ℂ) (ho : IsOpen O) (hb : Bornology.IsBounded O) (hn : O.Nonempty)
    (hO : O ⊆ retainedRegion z r)
    (a R : Fin (N + 1) → ℝ) (hR : ∀ i, 0 < R i)
    (hbulk : ∀ β ∈ complexPolydisc (fun i => a i) R,
      (complexMomentPower γ β).re < 4 / γ ^ 2) :
    Set.EqOn (normalizedVertexMoment P Xc M O γ z s)
      (normalizedVertexMoment P Xc M O γ z r)
      (complexPolydisc (fun i => (a i : ℂ)) R) := by
  apply eqOn_polydisc_of_real_box a R hR _ _ ((normalized_vertex_moment_holomorphic P X hX γ hγ hγ2 M hM Xc hXc
    O ho hb hn z s).2.mono hbulk) ((normalized_vertex_moment_holomorphic P X hX γ hγ hγ2 M hM Xc hXc
    O ho hb hn z r).2.mono hbulk)
  intro β _
  rw [normalized_vertex_moment_ofReal P X hX γ hγ hγ2 M hM Xc hXc β z s
      (hr.trans hrs) O ho hb hn (hO.trans (retainedRegion_mono z hrs)),
    normalized_vertex_moment_ofReal P X hX γ hγ hγ2 M hM Xc hXc β z r hr O ho hb hn hO]

/-! The analytic observable increment is controlled by the actual retained mass increment. -/

/-! Identification of the canonical analytic cutoff limit on real charges. -/

/-- The actual complex cutoff observable converges on every strictly admissible real vector
to the exact full Coulomb expectation. -/
theorem normalized_vertex_real_limit
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (z : Fin N → ℂ) (hz : Function.Injective z) (α : Fin (N + 1) → ℝ)
    (hp : (2 * Q γ - ∑ i, α i) / γ < 4 / γ ^ 2)
    (hpi : ∀ i, (2 * Q γ - ∑ j, α j) / γ < 2 / γ * (Q γ - α i)) :
    Tendsto (fun n : ℕ => normalizedVertexMoment P Xc M
      (retainedRegion z (n : ℝ)) γ z (n : ℝ) (fun i => (α i : ℂ))) atTop
      (𝓝 ((∫⁻ ω, coulombMass γ (M ω) (α ·.castSucc) z (α (Fin.last N)) ^
        ((2 * Q γ - ∑ i, α i) / γ) ∂P).toReal : ℂ)) := by
  /- The literal full Coulomb moment is finite throughout the strict moment range, for either
sign of the exponent. -/
  have coulomb_moment_finite (α : Fin N → ℝ) (z : Fin N → ℂ) (hz : Function.Injective z)
      (αinf p : ℝ) (hpbulk : p < 4 / γ ^ 2) (hproot : ∀ i, p < 2 / γ * (Q γ - α i))
      (hpinf : p < 2 / γ * (Q γ - αinf)) : (∫⁻ ω, coulombMass γ (M ω) α z αinf ^ p ∂P) < ⊤ := by
    by_cases hp : 0 < p
    · exact coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM z hz α αinf p hp hpbulk hproot hpinf
    · obtain ⟨hR, hzR⟩ := coulomb_exterior_radius_bounds z
      simpa [Measure.restrict_univ, ← coulombMass_eq_lintegral_coulombWeight] using retained_coulomb_mass_nonpos_moment_finite P X hX γ hγ hγ2 M hM α z αinf
        Set.univ _ hR hzR (Set.subset_univ _) p (le_of_not_gt hp)
  let p := (2 * Q γ - ∑ i, α i) / γ
  have hreal := (Complex.continuous_ofReal.tendsto _).comp
    ((ENNReal.continuousAt_toReal (coulomb_moment_finite
      (fun i => α i.castSucc) z hz (α (Fin.last N)) p hp
      (fun i => hpi i.castSucc) (hpi (Fin.last N))).ne).tendsto.comp (retained_coulomb_moment_tendsto P X hX γ hγ hγ2 M hM
      (fun i => α i.castSucc) z hz (α (Fin.last N)) p hp
      (fun i => hpi i.castSucc) (hpi (Fin.last N))))
  apply hreal.congr'
  obtain ⟨hR, hzR⟩ := coulomb_exterior_radius_bounds z
  filter_upwards [retained_cutoff_geometry_eventually z 1
    _ (by norm_num)] with n hn
  exact (normalized_vertex_moment_ofReal P X hX γ hγ hγ2 M hM Xc hc α z (n : ℝ)
    (Nat.cast_nonneg _) (retainedRegion z (n : ℝ)) (retainedRegion_isOpen z _)
      (retainedRegion_isBounded z _) ((Metric.nonempty_ball.mpr (by norm_num : (0 : ℝ) < 1 / 8)).mono (exterior_ball_subset_retainedRegion z _ hR hzR _
        (Nat.cast_nonneg _) hn.2.2.2)) Set.Subset.rfl).symm

/-! The deterministic factor in the complex tilt depends only on imaginary charges. -/

/-- The real part of joint Wick normalization is the difference of the real and imaginary
coordinate variances. -/
theorem jointVertexPolynomial_re
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (z : Fin N → ℂ) (r : Fin N → ℝ)
    (hm : ∀ i, MemLp (Xc · (z i) (r i)) 2 P) (β : Fin N → ℂ) :
    (jointVertexPolynomial P Xc z r β).re =
      -gaussianVariance P (fun ω => ∑ i, (β i).re * Xc ω (z i) (r i)) / 2 +
        gaussianVariance P (fun ω => ∑ i, (β i).im * Xc ω (z i) (r i)) / 2 := by
  rw [vertex_variance_expansion P _ hm _,
    vertex_variance_expansion P _ hm (fun i => (β i).im)]
  unfold jointVertexPolynomial
  simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-! A diagonal variance bound for the imaginary Wick factor. -/

/-- A finite linear combination's variance is bounded using only the individual second moments.
The coordinates need not be independent. -/
theorem vertex_variance_le_card_sum
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (L : I → Ω → ℝ) (hm : ∀ i, MemLp (L i) 2 P) (a : I → ℝ) :
    gaussianVariance P (fun ω => ∑ i, a i * L i ω) ≤
      Fintype.card I * ∑ i, a i ^ 2 * gaussianVariance P (L i) := by
  classical
  let Z (i : I) (ω : Ω) := a i * L i ω
  have hZ (i : I) := (hm i).const_mul (a i)
  have hs :=
    memLp_finsetSum Finset.univ (fun i _ => hZ i)
  have hi (i : I) : Integrable (Z i · ^ 2) P := by
    simpa [sq, Pi.mul_def] using (hZ i).integrable_mul (hZ i)
  have hsi : Integrable (fun ω => (∑ i, Z i ω) ^ 2) P := by
    simpa [sq, Pi.mul_def] using hs.integrable_mul hs
  have hsum :=
    integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hb := integral_mono_ae hsi (hsum.const_mul (Fintype.card I : ℝ))
    (Filter.Eventually.of_forall (fun ω => by
      simpa only [Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ))))
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hi i)] at hb
  have he (i : I) : (∫ ω, Z i ω ^ 2 ∂P) = a i ^ 2 * gaussianVariance P (L i) := by
    unfold gaussianVariance gaussianCovariance
    conv_lhs => arg 2; equals (fun ω => a i ^ 2 * (L i ω * L i ω)) =>
      funext ω
      dsimp only [Z]
      ring
    rw [integral_const_mul]
  simp_rw [he] at hb
  simpa [gaussianVariance, gaussianCovariance, Z, sq] using hb

/-- The actual circle coordinate's raw second moment includes both regular equator pins. -/
theorem circle_raw_variance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (r : ℝ) :
    gaussianVariance P (fun ω => Xc ω z r) = r + 2 * equatorCircleMean z r := by
  obtain ⟨_, hm⟩ := circleAverage_isGaussianProcess P X Xc hX hc
  conv_lhs => equals ProbabilityTheory.covariance (fun ω => Xc ω z r) (fun ω => Xc ω z r) P =>
    simp only [gaussianVariance, gaussianCovariance, ProbabilityTheory.covariance,
      hm, sub_zero]
  rw [circle_covariance_concentric P X Xc hX hc, min_self]
  ring

/-- The joint imaginary vertex variance grows at most linearly in the cutoff time, uniformly
in the imaginary charge vector. -/
theorem mixed_vertex_variance_growth
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (z : Fin N → ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 0 ≤ r → ∀ a : Fin (N + 1) → ℝ,
      gaussianVariance P (fun ω => ∑ i, a i *
        Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)) ≤
        C * (r + 1) * ∑ i, a i ^ 2 := by
  classical
  let B : ℝ := 1 + ∑ i, (Real.log (normPlus (z i)) + 1)
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => by
      linarith [CirclePotential.log_normPlus_nonneg (z i)]))
  have hpin (i : Fin N) (r : ℝ) (hr : 0 ≤ r) : equatorCircleMean (z i) r ≤ B := by
    have he := equator_circle_mean_abs_le (z i) r
    have he1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
    have hi :=
      Finset.single_le_sum (f := fun j => Real.log (normPlus (z j)) + 1) (fun j _ => by linarith [CirclePotential.log_normPlus_nonneg (z j)])
        (Finset.mem_univ i)
    have ha := le_abs_self (equatorCircleMean (z i) r - Real.log (normPlus (z i)))
    linarith
  refine ⟨(N + 1 : ℕ) * (1 + 2 * B), by positivity, ?_⟩
  intro r hr a
  have hdiag (i : Fin (N + 1)) :
      gaussianVariance P (fun ω => Xc ω (mixedVertexCenters z i)
        (mixedVertexTimes N r i)) ≤ (1 + 2 * B) * (r + 1) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [mixedVertexCenters, mixedVertexTimes, Fin.snoc_last,
        circle_raw_variance P X Xc hX hc, outward_equator_mean r hr]
      nlinarith
    · simp [mixedVertexCenters, mixedVertexTimes, Fin.snoc_castSucc,
        circle_raw_variance P X Xc hX hc]
      have hi := hpin j r hr
      nlinarith
  have hv := vertex_variance_le_card_sum P
    (fun i ω => Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i))
    (fun i => hc.2.1 _ _) a
  calc
    _ ≤ (N + 1 : ℕ) * ∑ i, a i ^ 2 *
        gaussianVariance P (fun ω => Xc ω (mixedVertexCenters z i)
          (mixedVertexTimes N r i)) := by simpa using hv
    _ ≤ (N + 1 : ℕ) * ∑ i, a i ^ 2 * ((1 + 2 * B) * (r + 1)) := by
      bound
    _ = _ := by rw [← Finset.sum_mul]; ring

/-! The imaginary equator pin is a bounded quadratic form. -/

/-- A bounded pin vector gives a quadratic bound in all imaginary charges, including the
outward vertex. -/
theorem imaginary_pin_le {N : ℕ} (b : Fin (N + 1) → ℝ) (A : Fin N → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hA : ∀ i, |A i| ≤ B) :
    -(∑ i, b i) * (∑ i, b i.castSucc * A i) ≤
      B * (N + 1 : ℕ) * ∑ i, b i ^ 2 := by
  classical
  let S := ∑ i, |b i|
  have hpin : |∑ i, b i.castSucc * A i| ≤ S * B := by
    calc
      _ ≤ ∑ i, |b i.castSucc * A i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |b i.castSucc| * B := Finset.sum_le_sum (fun i _ => by
        rw [abs_mul]
        bound)
      _ = (∑ i : Fin N, |b i.castSucc|) * B := (Finset.sum_mul ..).symm
    exact mul_le_mul_of_nonneg_right (by
      simp only [S, Fin.sum_univ_castSucc]
      exact le_add_of_nonneg_right (abs_nonneg _)) hB
  refine le_trans (le_abs_self _) ?_
  trans B * S ^ 2
  · simp
    refine le_of_le_of_eq (mul_le_mul (Finset.abs_sum_le_sum_abs _ _) hpin (abs_nonneg _) (Finset.sum_nonneg (fun i _ => abs_nonneg _))) ?_
    ring
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (by
    simpa only [S, Finset.card_univ, Fintype.card_fin, sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |b i|))) hB) ?_
  ring

end DOZZ.Proofs
