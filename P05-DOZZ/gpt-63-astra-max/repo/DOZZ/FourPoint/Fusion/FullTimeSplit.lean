/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Fusion.DifferenceExteriorExpectation

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Jointly measurable unrooted spatial expectations -/

/-- The literal signed spatial expectation is measurable in the moving point. The singular
values at the deterministic insertions disappear using the atomlessness theorem
`gmc_singleton_mass_eq_zero_ae`. -/
theorem fusion_gammaHalf_spatial_expectation_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) (H : ℂ × ℂ → ℂ) (hH : Measurable H) :
    Measurable (fun z => ∫ ω,
      ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s).toReal : ℂ) *
        (∫ x, H (z, x) ∂M ω) ∂P) := by
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨N, hN, hfN, he⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  let I := fun q : ℂ × Ω => ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ q.1 x) ∂N q.2
  have hIm : Measurable I := by
    apply measurable_lintegral_finite_family _
      (hN.comp measurable_snd) (hfN ·.2)
      (fun q => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ q.1.1 q.2))
    simpa only [Function.comp_def] using ENNReal.measurable_ofReal.comp
      ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have heq : (fun z => ∫ ω,
      (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s).toReal *
        (∫ x, H (z, x) ∂M ω) ∂P) =
      (fun z => ∫ ω, (I (z, ω) ^ s).toReal *
        (∫ x, H (z, x) ∂N ω) ∂P) := by
    funext z
    apply integral_congr_ae
    filter_upwards [he, gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hω hωz hω0 hω1
    rw [fusion_gammaHalfMass_kernel γ α₁ α₂ α₃ z _ hωz hω0 hω1, hω]
  exact heq ▸ (((Complex.measurable_ofReal.comp (hIm.pow_const s).ennreal_toReal).mul (by
    apply fusion_measurable_integral_finite_family _
      (hN.comp measurable_snd) (hfN ·.2)
      (fun q => H (q.1.1, q.2))
    simpa only [Function.comp_def] using hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable.integral_prod_right').measurable

/-! # Restricted signed spatial expectations -/

def fusionPureSpatial {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (B : Set ℂ) (z : ℂ) : ℂ :=
  ∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
    (∫ x in B, (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (x - z) ^ 2 ∂M ω) ∂P
def fusionMixedSpatial {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (B : Set ℂ) (z : ℂ) : ℂ :=
  ∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
    (∫ x in B, (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂M ω) ∂P
/-- Restricting the spatial kernel to a fixed measurable region preserves parameter measurability. -/
theorem fusionPureSpatial_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (B : Set ℂ) (hB : MeasurableSet B) :
    Measurable (fusionPureSpatial P M γ α₁ α₂ α₃ p B) := by
  let H := fun q : ℂ × ℂ => B.indicator
    (fun x => (gammaHalfKernel γ α₁ α₂ α₃ q.1 x : ℂ) / (x - q.1) ^ 2) q.2
  unfold fusionPureSpatial
  simpa [H, integral_indicator hB] using fusion_gammaHalf_spatial_expectation_measurable P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ _ H (((Complex.measurable_ofReal.comp (fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃)).div
      ((measurable_snd.sub measurable_fst).pow_const 2)).indicator (hB.preimage measurable_snd))
/-- Restricting the spatial kernel to a fixed measurable region preserves parameter measurability. -/
theorem fusionMixedSpatial_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (B : Set ℂ) (hB : MeasurableSet B) :
    Measurable (fusionMixedSpatial P M γ α₁ α₂ α₃ p B) := by
  let H := fun q : ℂ × ℂ => B.indicator
    (fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ q.1 x : ℂ) / (‖x - q.1‖ ^ 2 : ℝ)) q.2
  unfold fusionMixedSpatial
  simpa [H, integral_indicator hB] using fusion_gammaHalf_spatial_expectation_measurable P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ _ H (((Complex.measurable_ofReal.comp (fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃)).div
      (Complex.measurable_ofReal.comp ((measurable_snd.sub measurable_fst).norm.pow_const 2))).indicator (hB.preimage measurable_snd))

/-! # Normalization of the rooted fusion coefficient -/

/-- Gamma recurrence converts the rooted Taylor coefficient to the KRV coefficient. -/
theorem fusion_shifted_normalization (γ μ p A E : ℝ) (hμ : 0 < μ) (hp : p ≠ 0) :
    (2 * μ ^ (-p) / γ * Real.Gamma p) * (-p * (A * E)) =
      (-μ * A) * (2 * μ ^ (-(p + 1)) / γ * Real.Gamma (p + 1) * E) := by
  rw [Real.Gamma_add_one hp]
  have hm : μ * μ ^ (-(p + 1)) = μ ^ (-p) := by
    conv_lhs => lhs; rw [← Real.rpow_one μ]
    rw [← Real.rpow_add hμ]
    congr 1
    ring
  grind

/-- The normalization in the four-point moment gives exactly the shifted structure constant. -/
theorem fusion_normalized_rootedCoefficient {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (μ α₁ α₂ α₃ : ℝ) (hμ : 0 < μ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) :
    let p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
    (2 * μ ^ (-p) / γ * Real.Gamma p) *
        (-p * gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p) =
      (-μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re) *
        structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ := by
  /- The coefficient in the one-rooted formula is the shifted rho moment. -/
  have fusion_rootedCoefficient_moment (α₁ α₂ α₃ p : ℝ) :
      gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p =
        (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re *
          (∫⁻ ω, rho γ (M ω) (α₁ + γ / 2) α₂ α₃ ^ (-p - 1) ∂P).toReal := by
    unfold gammaHalfRootedCoefficient
    congr 2
    apply lintegral_congr_ae
    filter_upwards [fusion_gammaHalfRootedMass_eq_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃,
      gmc_rho_eq_coulombMass_ae P X hX γ hγ hγ2 M hM (α₁ + γ / 2) α₂ α₃]
      with ω hroot hrho
    rw [hroot, hrho]
    rfl
  simp only [fusion_rootedCoefficient_moment]
  unfold structureConstant
  rw [show sExp γ (α₁ + γ / 2) α₂ α₃ =
      (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1 by
      unfold sExp
      field_simp
      ring]
  have he : -((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1) =
      -(α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ - 1 := by ring
  simpa only [he, neg_div] using
    fusion_shifted_normalization γ μ
      ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ)
      (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re
      (∫⁻ ω, rho γ (M ω) (α₁ + γ / 2) α₂ α₃ ^
        (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ) - 1) ∂P).toReal hμ (div_pos (by linarith) hγ).ne'

/-! # Splitting the literal signed spatial expectation -/

/-- The full pure spatial expectation is the sum of its local and exterior expectations.
The integrability needed for this signed split follows from rooting and the mass bound. -/
theorem fusion_pureSpatial_expectation_split {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hβ : γ ^ 2 / 2 < γ * α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p)
    (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    let I := fun ω => (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal
    let f := fun x => gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2
    (∫ ω, I ω * (∫ x, f x ∂M ω) ∂P) =
      (∫ ω, I ω * (∫ x in Metric.ball (0 : ℂ) (1 / 2), f x ∂M ω) ∂P) +
      (∫ ω, I ω * (∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ, f x ∂M ω) ∂P) := by
  intro I f
  let B := Metric.ball (0 : ℂ) (1 / 2)
  have hm := fusion_gammaHalfMass_pos_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ z hz hz4
  obtain ⟨hfLocal, hiLocal, _, _⟩ := fusion_rooted_coulomb_complex_integral P X hX γ hγ hγ2 M hM
    ![-γ / 2, α₁, α₂] ![z, 0, 1] (by
      intro j
      fin_cases j
      · change ‖z‖ ≤ 1; linarith
      · simp
      · simp) α₃ (-p - 1) (by linarith)
    (hm.mono fun _ h => h.2.lt_top) (B.indicator f) (((Complex.measurable_ofReal.comp
      ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
        (measurable_const.prodMk measurable_id))).div ((measurable_id.sub_const z).pow_const 2)).indicator Metric.isOpen_ball.measurableSet) (fusion_localSecondKernel_integrable γ α₁ α₂ α₃ (by positivity) hβ (by
          have h := (lt_div_iff₀ hγ).mp hα₁
          nlinarith) z hz)
  obtain ⟨C, _, hb⟩ := fusion_exteriorR1_expectation_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ p hp
  have heq : (fun ω => I ω * (∫ x, f x ∂M ω)) =ᵐ[P]
      (fun ω => I ω * (∫ x in B, f x ∂M ω) + I ω * (∫ x in Bᶜ, f x ∂M ω)) := by
    filter_upwards [hfLocal, hm,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hωL hω hωz hω0 hω1
    have hR := fusion_exteriorSecondKernel_integrable γ α₁ α₂ α₃ z hz4 _ ((fusion_gammaHalfMass_kernel γ α₁ α₂ α₃ z (M ω) hωz hω0 hω1).symm ▸ hω.2.lt_top)
    rw [← integral_add_compl (show MeasurableSet B from Metric.isOpen_ball.measurableSet) (by
      have h := ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp hωL).union hR
      simpa only [Set.union_compl_self, integrableOn_univ] using h), mul_add]
  exact integral_congr_ae heq ▸ integral_add (by
    simpa [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] using hiLocal) (hb z hz hz4).1

/-! # Splitting the literal signed spatial expectation -/

/-- The full pure spatial expectation is the sum of its local and exterior expectations.
The integrability needed for this signed split follows from rooting and the mass bound. -/
theorem fusion_mixedSpatial_expectation_split {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hβ : γ ^ 2 / 2 < γ * α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p)
    (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    let I := fun ω => (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal
    let f := fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ)
    (∫ ω, I ω * (∫ x, f x ∂M ω) ∂P) =
      (∫ ω, I ω * (∫ x in Metric.ball (0 : ℂ) (1 / 2), f x ∂M ω) ∂P) +
      (∫ ω, I ω * (∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ, f x ∂M ω) ∂P) := by
  intro I f
  let B := Metric.ball (0 : ℂ) (1 / 2)
  have hfi' : Integrable (B.indicator f) gmcReferenceMeasure := by
    have he : (fun x : ℂ => (‖B.indicator
        (fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (x - z) ^ 2) x‖ : ℂ)) =
        B.indicator f := by
      funext x
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx, fusion_secondKernel_norm, f, Complex.ofReal_div]
      · simp [Set.indicator_of_notMem hx, norm_zero, Complex.ofReal_zero]
    exact he ▸ (fusion_localSecondKernel_integrable γ α₁ α₂ α₃ (by positivity) hβ (by
      have h := (lt_div_iff₀ hγ).mp hα₁
      nlinarith) z hz).norm.ofReal
  have hm := fusion_gammaHalfMass_pos_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ z hz hz4
  obtain ⟨hfLocal, hiLocal, _, _⟩ := fusion_rooted_coulomb_complex_integral P X hX γ hγ hγ2 M hM
    ![-γ / 2, α₁, α₂] ![z, 0, 1] (by
      intro j
      fin_cases j
      · change ‖z‖ ≤ 1; linarith
      · simp
      · simp) α₃ (-p - 1) (by linarith)
    (hm.mono fun _ h => h.2.lt_top) (B.indicator f) (((Complex.measurable_ofReal.comp
      ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
        (measurable_const.prodMk measurable_id))).div (Complex.measurable_ofReal.comp ((measurable_id.sub_const z).norm.pow_const 2))).indicator Metric.isOpen_ball.measurableSet) hfi'
  obtain ⟨C, _, hb⟩ := fusion_exteriorR2_expectation_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ p hp
  have heq : (fun ω => I ω * (∫ x, f x ∂M ω)) =ᵐ[P]
      (fun ω => I ω * (∫ x in B, f x ∂M ω) + I ω * (∫ x in Bᶜ, f x ∂M ω)) := by
    filter_upwards [hfLocal, hm,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hωL hω hωz hω0 hω1
    /- The mixed exterior kernel is the complex cast of the norm of the pure kernel. -/
    have hR :
        IntegrableOn (fun x => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ))
          (Metric.ball 0 (1 / 2))ᶜ (M ω) := by
      have h : IntegrableOn (fun x => (‖gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2‖ : ℂ))
          (Metric.ball 0 (1 / 2))ᶜ (M ω) :=
        (fusion_exteriorSecondKernel_integrable γ α₁ α₂ α₃ z hz4 (M ω) ((fusion_gammaHalfMass_kernel γ α₁ α₂ α₃ z (M ω) hωz hω0 hω1).symm ▸ hω.2.lt_top)).norm.ofReal
      simpa only [fusion_secondKernel_norm, Complex.ofReal_div] using h
    rw [← integral_add_compl (show MeasurableSet B from Metric.isOpen_ball.measurableSet) (by
      have h := ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp hωL).union hR
      simpa only [Set.union_compl_self, integrableOn_univ] using h), mul_add]
  exact integral_congr_ae heq ▸ integral_add (by
    simpa [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] using hiLocal) (hb z hz hz4).1

/-! # The signed local KRV coefficient limit -/

/-- Spatial and time dominated convergence yields the normalized local mass difference. -/
theorem fusion_localDifference_normalized_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 + 1 / γ < α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p) :
    Tendsto (fun z => (∫ t in Icc 0 1,
      ∫ ω, (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal *
        (∫ x in Metric.ball 0 (1 / 2), fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂M ω) ∂P) /
      ‖z‖ ^ (γ * (Q γ - α₁))) (nhdsWithin 0 {0}ᶜ)
      (nhds (gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p)) := by
  obtain ⟨hk, hβ, hβ2, _, _⟩ := fusion_difference_parameters γ α₁ hγ hlo hα₁
  let K := planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) 1
  have hc := fusionInterpolatedTimeIntegral_tendsto P X hX γ hγ hγ2 M hM α₁ α₂ α₃
    (by grind)
    hα₁ hα₂ hα₃ (-p - 1) (by linarith) (fun y => (K y : ℂ))
    (Complex.measurable_ofReal.comp ((((measurable_id.sub_const 1).norm.pow_const _).sub
        (measurable_id.norm.pow_const _)).div (measurable_id.norm.pow_const _))) ((planar_difference_integral _ _ hk hβ hβ2 1).1.ofReal)
  conv at hc => arg 3; rhs; lhs; equals planarGaussConstant (γ ^ 2 / 2) (γ * α₁) =>
    simpa only [norm_one, Real.one_rpow, Complex.ofReal_one, one_mul] using
      (planar_difference_integral _ _ hk hβ hβ2 1).2
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hc
  have he : (∫⁻ ω, fusionPairMass true γ α₁ α₂ α₃ 1 0 (M ω) ^ (-p - 1) ∂P) =
      ∫⁻ ω, gammaHalfRootedMass γ α₁ α₂ α₃ M ω ^ (-p - 1) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [fusionPairMass_eq_rooted_ae true P X hX γ hγ hγ2 M hM α₁ α₂ α₃ 1 0] with ω h
    simp only [mul_zero] at h
    rw [h]
    rfl
  simp only [Function.comp_def, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, he] at hr
  apply (hr.mono_left nhdsWithin_le_nhds).congr'
  have hz4 : ∀ᶠ z : ℂ in nhdsWithin 0 {0}ᶜ, ‖z‖ ≤ 1 / 4 :=
    (((continuous_norm.tendsto 0).eventually_lt_const (by simp)).filter_mono
      nhdsWithin_le_nhds).mono fun _ h => h.le
  filter_upwards [hz4, self_mem_nhdsWithin] with z hz4 hz
  have hz0 := hz
  conv_rhs => arg 1; equals ‖z‖ ^ (γ * (Q γ - α₁)) * ∫ t in Icc (0 : ℝ) 1,
    ∫ y : ℂ, K y * fusionInterpolatedFactor P M γ α₁ α₂ α₃ (-p - 1) t y z =>
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact fusion_localDifference_rooting_scaled P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hlo hα₁ hα₂ hα₃ p hp t ht z hz0 hz4
  rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _).ne']

/-! # Summing the three local Taylor contributions -/

/-- The pure contribution, its conjugate, and the mixed contribution sum to `-p A`. -/
theorem fusionLocalOneRooted_normalized_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 < α₁) (hsq : 2 < γ ^ 2) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p) :
    Tendsto (fun z : ℂ =>
      (fusionLocalR1 P M γ α₁ α₂ α₃ p z + fusionLocalR2 P M γ α₁ α₂ α₃ p z +
        star (fusionLocalR1 P M γ α₁ α₂ α₃ p z)) / (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ))
      (nhdsWithin 0 {0}ᶜ) (nhds ((-p * gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p : ℝ) : ℂ)) := by
  /- The local `r₁` coefficient is the exact rooted coefficient `gammaHalfRootedCoefficient`
times the planar ratio. -/
  have h1 :
      Filter.Tendsto (fun z : ℂ => fusionLocalR1 P M γ α₁ α₂ α₃ p z /
        (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ)) (nhdsWithin 0 {0}ᶜ)
        (nhds (((-p / 4 * (γ ^ 2 / 2 - γ * α₁) / (γ ^ 2 / 2 - γ * α₁ + 1) *
          gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p : ℝ) : ℂ))) := by
    obtain ⟨hk, hβ, hβ2, hβlin, _, _⟩ := fusion_taylor_parameters γ α₁ hγ hlo hsq hα₁
    have h := fusionLocalR1_normalized_tendsto P X hX γ hγ hγ2 M hM α₁ α₂ α₃
      hlo hsq hα₁ hα₂ hα₃ p hp
    have hW := (planar_wirtinger_integral _ _ hk hβ hβ2 1 (by norm_num)).2
    simp only [norm_one, Real.one_rpow, one_pow, div_one, Complex.ofReal_one, mul_one] at hW
    rw [show γ ^ 2 / 2 / 2 = γ ^ 2 / 4 by ring] at hW
    have he : 2 + γ ^ 2 / 2 - γ * α₁ = γ ^ 2 / 2 - γ * α₁ + 2 := by ring
    rw [he] at hW
    rw [fusion_pure_coefficient p _ _
      _
      (by linarith) _ _ hW, fusion_planarGauss_real _ _ hk hβ hβ2 hβlin,
      fusion_local_inverse_coefficient_eq P X hX γ hγ hγ2 M hM α₁ α₂ α₃ (-p - 1)] at h
    simpa [gammaHalfRootedCoefficient, ENNReal.rpow_eq_pow, Complex.ofReal_mul, mul_assoc] using h
  have h := (h1.add (fusionLocalR2_coefficient_tendsto P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hlo hsq hα₁ hα₂ hα₃ p hp)).add h1.star
  have hreal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
  simp only [star_div₀, hreal, ← add_div] at h
  have he : -1 < γ ^ 2 / 2 - γ * α₁ := by
    linarith only [(fusion_taylor_parameters γ α₁ hγ hlo hsq hα₁).2.2.2.1]
  have halg (p e A : ℝ) (he : -1 < e) :
      (-p / 4 * e / (e + 1) * A) + (-p / 2 * (e + 2) / (e + 1) * A) +
        (-p / 4 * e / (e + 1) * A) = -p * A := by
    field_simp [show e + 1 ≠ 0 by linarith]
    ring
  have hc := congrArg Complex.ofReal (halg p (γ ^ 2 / 2 - γ * α₁)
    (gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p) he)
  simp only [Complex.ofReal_add] at hc
  rw [hc] at h
  exact h

/-! # Splitting the literal full Taylor contributions -/

/-- The full `r₁` term splits into the local term `fusionLocalR1` and a bounded exterior time
integral. -/
theorem fusionRootedR1_split {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 < α₁) (hsq : 2 < γ ^ 2) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p)
    (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    gammaHalfRootedR1 P M γ α₁ α₂ α₃ p z = fusionLocalR1 P M γ α₁ α₂ α₃ p z +
      ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) * z ^ 2 *
        (∫ t in Icc (0 : ℝ) 1, (1 - t : ℝ) *
          fusionPureSpatial P M γ α₁ α₂ α₃ p (Metric.ball (0 : ℂ) (1 / 2))ᶜ ((t : ℂ) * z)) := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let F := fusionPureSpatial P M γ α₁ α₂ α₃ p univ
  let L := fusionPureSpatial P M γ α₁ α₂ α₃ p B
  let E := fusionPureSpatial P M γ α₁ α₂ α₃ p Bᶜ
  obtain ⟨CL, _, hbL⟩ := fusion_localR1_expectation_bound P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ hlo hα₁ hα₂ hα₃ p hp
  obtain ⟨CE, _, hbE⟩ := fusion_exteriorR1_expectation_bound P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ hα₁ hα₂ hα₃ p hp
  have hsplit : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1), F (t * z) = L (t * z) + E (t * z) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume 0)] with t ht ht0
    simpa only [F, L, E, fusionPureSpatial, Measure.restrict_univ] using
      fusion_pureSpatial_expectation_split P X hX γ hγ hγ2 M hM α₁ α₂ α₃
        (by nlinarith [mul_lt_mul_of_pos_left hlo hγ]) hα₁ hα₂ hα₃ p hp _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz) (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz4)
  have hc := congrArg (fun q => ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) * z ^ 2) * q) (fusion_time_split F L E z (fusion_time_integrable_of_power_bound L (fusionPureSpatial_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p B Metric.isOpen_ball.measurableSet) CL (γ ^ 2 / 2 - γ * α₁) (1 / 4)
    (by
      have hd := fusion_taylor_parameters γ α₁ hγ hlo hsq hα₁
      linarith only [hd.2.2.2.1]) hbL z hz hz4) (fusion_time_integrable_of_power_bound E (fusionPureSpatial_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p Bᶜ Metric.isOpen_ball.measurableSet.compl) CE 0 (1 / 4) (by norm_num)
    (fun w hw hw4 => by simpa [E, B, fusionPureSpatial, Real.rpow_zero, mul_one] using (hbE w hw hw4).2) z hz hz4) hsplit)
  simpa only [gammaHalfRootedR1, fusionLocalR1, F, L, E, B, fusionPureSpatial,
    Measure.restrict_univ, ENNReal.rpow_eq_pow, Complex.ofReal_pow, mul_add] using hc

/-- The full `r₂` term splits into the local term `fusionLocalR2` and a bounded exterior time
integral. -/
theorem fusionRootedR2_split {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 < α₁) (hsq : 2 < γ ^ 2) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p)
    (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    gammaHalfRootedR2 P M γ α₁ α₂ α₃ p z = fusionLocalR2 P M γ α₁ α₂ α₃ p z +
      ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * z * star z *
        (∫ t in Icc (0 : ℝ) 1, (1 - t : ℝ) *
          fusionMixedSpatial P M γ α₁ α₂ α₃ p (Metric.ball (0 : ℂ) (1 / 2))ᶜ ((t : ℂ) * z)) := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let F := fusionMixedSpatial P M γ α₁ α₂ α₃ p univ
  let L := fusionMixedSpatial P M γ α₁ α₂ α₃ p B
  let E := fusionMixedSpatial P M γ α₁ α₂ α₃ p Bᶜ
  obtain ⟨CL, _, hbL⟩ := fusion_localR2_expectation_bound P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ hlo hα₁ hα₂ hα₃ p hp
  obtain ⟨CE, _, hbE⟩ := fusion_exteriorR2_expectation_bound P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ hα₁ hα₂ hα₃ p hp
  have hsplit : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1), F (t * z) = L (t * z) + E (t * z) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume 0)] with t ht ht0
    simpa only [F, L, E, fusionMixedSpatial, Measure.restrict_univ] using
      fusion_mixedSpatial_expectation_split P X hX γ hγ hγ2 M hM α₁ α₂ α₃
        (by nlinarith [mul_lt_mul_of_pos_left hlo hγ]) hα₁ hα₂ hα₃ p hp _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz) (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz4)
  have h := fusion_time_split F L E z (fusion_time_integrable_of_power_bound L (fusionMixedSpatial_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p B Metric.isOpen_ball.measurableSet) CL (γ ^ 2 / 2 - γ * α₁) (1 / 4)
    (by
      have hd := fusion_taylor_parameters γ α₁ hγ hlo hsq hα₁
      linarith only [hd.2.2.2.1]) hbL z hz hz4) (fusion_time_integrable_of_power_bound E (fusionMixedSpatial_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p Bᶜ Metric.isOpen_ball.measurableSet.compl) CE 0 (1 / 4) (by norm_num)
    (fun w hw hw4 => by simpa [E, B, fusionMixedSpatial, Real.rpow_zero, mul_one] using (hbE w hw hw4).2) z hz hz4) hsplit
  simpa only [gammaHalfRootedR2, fusionLocalR2, F, L, E, B, fusionMixedSpatial,
    Measure.restrict_univ, ENNReal.rpow_eq_pow, Complex.ofReal_pow, mul_add] using congrArg ((((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * z * star z) * ·) h

/-! # The full signed one-rooted Taylor limit -/

/-! # The signed local and exterior split -/

/-! # Signed time integrability and the full KRV split -/

/-- The full signed time integral splits into its local and exterior parts. -/
theorem fusion_difference_time_split {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 + 1 / γ < α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p)
    (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    let I := fun t ω => (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal
    let f := fusionDifferenceKernel γ α₁ α₂ α₃ z
    (∫ t in Icc 0 1, ∫ ω, I t ω * (∫ x, f x ∂M ω) ∂P) =
      (∫ t in Icc 0 1, ∫ ω, I t ω * (∫ x in Metric.ball 0 (1 / 2), f x ∂M ω) ∂P) +
      (∫ t in Icc 0 1, ∫ ω, I t ω * (∫ x in (Metric.ball 0 (1 / 2))ᶜ, f x ∂M ω) ∂P) := by
  /- The local signed expectation has an integrable time majorant after scaling. -/
  have fusion_localDifference_time_integrable :
      IntegrableOn (fun t => ∫ ω,
        (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal *
          (∫ x in Metric.ball 0 (1 / 2), fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂M ω) ∂P) (Icc 0 1) volume := by
    obtain ⟨hk, hβ, hβ2, _, _⟩ := fusion_difference_parameters γ α₁ hγ hlo hα₁
    obtain ⟨B, _, hb⟩ := fusionInterpolatedFactor_uniform_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ (-p - 1) (by linarith)
    have hf : Measurable (fusionDifferenceKernel γ α₁ α₂ α₃ z) := by
      have hm : Measurable (fun x : ℂ => (z, x)) := measurable_const.prodMk measurable_id
      simpa only [Function.comp_def] using (fusionDifferenceKernel_measurable γ α₁ α₂ α₃).comp hm
    have hm := fusion_segment_time_expectation_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ (-p - 1) z
      ((Metric.ball (0 : ℂ) (1 / 2)).indicator (fusionDifferenceKernel γ α₁ α₂ α₃ z))
      (hf.indicator Metric.isOpen_ball.measurableSet)
    simp only [integral_indicator Metric.isOpen_ball.measurableSet] at hm
    apply (integrable_const (‖z‖ ^ (γ * (Q γ - α₁)) * (∫ y : ℂ, ‖planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) 1 y‖ * B))).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [fusion_localDifference_rooting_scaled P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hlo hα₁ hα₂ hα₃ p hp t ht z hz hz4,
      norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg z) _)
    apply norm_integral_le_of_norm_le ((planar_difference_integral _ _ hk hβ hβ2 1).1.norm.mul_const B)
    exact ae_of_all _ fun y => by
      rw [norm_mul, Real.norm_eq_abs]
      bound
  intro I f
  have hf : Measurable f := by
    have hm : Measurable (fun x : ℂ => (z, x)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (fusionDifferenceKernel_measurable γ α₁ α₂ α₃).comp hm
  have hm := fusion_segment_time_expectation_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ (-p - 1) z
    ((Metric.ball (0 : ℂ) (1 / 2))ᶜ.indicator f) (hf.indicator Metric.isOpen_ball.measurableSet.compl)
  simp only [integral_indicator Metric.isOpen_ball.measurableSet.compl] at hm
  obtain ⟨C, _, hb⟩ := fusion_difference_exterior_expectation_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ p hp
  refine Eq.trans ?_ (integral_add (fusion_localDifference_time_integrable) (by
    apply (integrable_const (C * ‖z‖)).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hb t ht z hz hz4).2))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  /- Local rooting and the exterior mass majorant justify splitting the signed expectation. -/
  change let I := fun ω => (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal
    let f := fusionDifferenceKernel γ α₁ α₂ α₃ z
    (∫ ω, I ω * (∫ x, f x ∂M ω) ∂P) =
      (∫ ω, I ω * (∫ x in Metric.ball (0 : ℂ) (1 / 2), f x ∂M ω) ∂P) +
      (∫ ω, I ω * (∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ, f x ∂M ω) ∂P)
  intro I f
  let B := Metric.ball (0 : ℂ) (1 / 2)
  have hf : Measurable f := by
    have hm : Measurable (fun x : ℂ => (z, x)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (fusionDifferenceKernel_measurable γ α₁ α₂ α₃).comp hm
  obtain ⟨hk, hβ, hβ2, _, _⟩ := fusion_difference_parameters γ α₁ hγ hlo hα₁
  have hl := (fusion_segment_rooting P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ t ht
    (-p - 1) (by linarith) z hz hz4 (B.indicator f) (hf.indicator Metric.isOpen_ball.measurableSet) (fusion_difference_local_integrable γ α₁ α₂ α₃ hk hβ hβ2 z hz)).1
  simp only [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] at hl
  obtain ⟨C, _, hb⟩ := fusion_difference_exterior_expectation_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ p hp
  have he : (fun ω => I ω * (∫ x, f x ∂M ω)) =ᵐ[P]
      (fun ω => I ω * (∫ x in B, f x ∂M ω) + I ω * (∫ x in Bᶜ, f x ∂M ω)) := by
    filter_upwards [fusion_gammaHalfMass_pos_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ z hz hz4,
      fusion_zeroMass_pos_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hbω haω hωz hω0 hω1
    rw [← integral_add_compl (show MeasurableSet B from Metric.isOpen_ball.measurableSet) (fusion_difference_mass_integral γ α₁ α₂ α₃ z _ hωz hω0 hω1 hbω.2 haω.2).1, mul_add]
  rw [integral_congr_ae he, integral_add hl (hb t ht z hz hz4).1]

/-! # The complete signed KRV inverse-moment limit -/

/-- Local scaling and the negligible exterior error give the full inverse-expectation coefficient. -/
theorem fusion_massDifference_normalized_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 + 1 / γ < α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p) :
    Tendsto (fun z =>
      ((∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p) ∂P).toReal -
        (∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ ^ (-p) ∂P).toReal) /
          ‖z‖ ^ (γ * (Q γ - α₁))) (nhdsWithin 0 {0}ᶜ)
      (nhds (-p * gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p)) := by
  /- The uniform first-order exterior bound is negligible at every exponent below one. -/
  have fusion_exteriorDifference_normalized_tendsto (κ : ℝ) (hκ : κ < 1) :
      Tendsto (fun z => (∫ t in Icc 0 1, ∫ ω,
        (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal *
          (∫ x in (Metric.ball 0 (1 / 2))ᶜ, fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂M ω) ∂P) /
        ‖z‖ ^ κ) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    let E := fun z => ∫ t in Icc 0 1, ∫ ω,
      (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal *
        (∫ x in (Metric.ball 0 (1 / 2))ᶜ, fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂M ω) ∂P
    obtain ⟨C, _, hb⟩ := fusion_difference_exterior_expectation_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ p hp
    have hE : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 → ‖E z‖ ≤ C * ‖z‖ := by
      intro z hz hz4
      simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
        sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] using norm_integral_le_of_norm_le (integrable_const (μ := volume.restrict (Icc (0 : ℝ) 1)) _)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            exact (hb t ht z hz hz4).2)
    have ho : IsComplexLittleOAtZero κ (fun z => E z) := by
      apply power_bound_littleO _ κ (1 - κ) C (1 / 4) (by linarith) (by norm_num)
      intro z hz hz4
      simpa only [Complex.norm_real, Real.norm_eq_abs, Real.rpow_one,
        show κ + (1 - κ) = 1 by ring] using hE z hz hz4
    simpa only [Function.comp_def, ← Complex.ofReal_div, Complex.ofReal_re, Complex.zero_re] using Complex.continuous_re.continuousAt.tendsto.comp (fusion_normalized_tendsto_of_littleO κ _ ho)
  obtain ⟨_, _, _, _, hκ⟩ := fusion_difference_parameters γ α₁ hγ hlo hα₁
  have hl := fusion_localDifference_normalized_tendsto P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hlo hα₁ hα₂ hα₃ p hp
  have h := (tendsto_const_nhds (x := -p)).mul (hl.add (fusion_exteriorDifference_normalized_tendsto _ hκ))
  simp only [add_zero] at h
  apply h.congr'
  have hz4 : ∀ᶠ z : ℂ in nhdsWithin 0 {0}ᶜ, ‖z‖ ≤ 1 / 4 :=
    (((continuous_norm.tendsto 0).eventually_lt_const (by simp)).filter_mono
      nhdsWithin_le_nhds).mono fun _ h => h.le
  filter_upwards [hz4, self_mem_nhdsWithin] with z hz4 hz
  have hz0 := hz
  rw [fusion_mass_expectation_interpolation P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ p hp z hz0 hz4,
    fusion_difference_time_split P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hlo hα₁ hα₂ hα₃ p hp z hz0 hz4]
  ring

/-! # The restricted gamma-half KRV fusion asymptotic -/

/-! # The one-rooted Taylor asymptotic -/

/-- The one-rooted contribution has the exact planar coefficient and an `o(|z|^(γ(Q - α₁)))`
remainder [KRV, Lemma 9.2]. -/
theorem gammaHalf_oneRooted_Taylor_asymptotic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ ^ 2 < 4) (hα₁ : γ / 2 < α₁)
    (hγsq : 2 < γ ^ 2)
    (hα₁₂ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    let p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
    let κ := γ * (Q γ - α₁)
    ∃ r : ℂ → ℂ,
      (∀ z, gammaHalfOneRootedTerm P M γ α₁ α₂ α₃ p z =
        (-(p * gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p) : ℂ) *
          (‖z‖ ^ κ : ℝ) + r z) ∧ IsComplexLittleOAtZero κ r := by
  intro p κ
  let F := gammaHalfOneRootedTerm P M γ α₁ α₂ α₃ p
  let C : ℂ := -(p * gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p)
  refine ⟨fun z => F z - C * (‖z‖ ^ κ : ℝ), ?_, ?_⟩
  · intro z
    ring
  · have fusionFullOneRooted_normalized_tendsto :
        Tendsto (fun z : ℂ => gammaHalfOneRootedTerm P M γ α₁ α₂ α₃ p z /
          (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ)) (nhdsWithin 0 {0}ᶜ)
          (nhds ((-p * gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p : ℝ) : ℂ)) := by
      have hγ2 : γ < 2 := by nlinarith
      let κ := γ * (Q γ - α₁)
      let E1 := fusionPureSpatial P M γ α₁ α₂ α₃ p (Metric.ball (0 : ℂ) (1 / 2))ᶜ
      let E2 := fusionMixedSpatial P M γ α₁ α₂ α₃ p (Metric.ball (0 : ℂ) (1 / 2))ᶜ
      let R1 := fun z : ℂ => ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) * z ^ 2 *
        (∫ t in Icc (0 : ℝ) 1, (1 - t : ℝ) * E1 ((t : ℂ) * z))
      let R2 := fun z : ℂ => ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * z * star z *
        (∫ t in Icc (0 : ℝ) 1, (1 - t : ℝ) * E2 ((t : ℂ) * z))
      have hκ := (fusion_taylor_parameters γ α₁ hγ hα₁ hγsq hα₁₂).2.2.2.2.2
      obtain ⟨C1, hC1, hb1⟩ := fusion_exteriorR1_expectation_bound P X hX γ hγ hγ2 M hM
        α₁ α₂ α₃ hα₁₂ hα₂ hα₃ p (div_pos (by linarith) hγ).le
      obtain ⟨C2, hC2, hb2⟩ := fusion_exteriorR2_expectation_bound P X hX γ hγ hγ2 M hM
        α₁ α₂ α₃ hα₁₂ hα₂ hα₃ p (div_pos (by linarith) hγ).le
      have h1 := fusion_normalized_tendsto_of_littleO κ R1 (fusion_quadratic_time_error E1 _ κ C1 hC1.le hκ
        (fun z hz hz4 => (hb1 z hz hz4).2))
      have h := (((fusionLocalOneRooted_normalized_tendsto P X hX γ hγ hγ2 M hM
        α₁ α₂ α₃ hα₁ hγsq hα₁₂ hα₂ hα₃ p (div_pos (by linarith) hγ).le).add h1).add (fusion_normalized_tendsto_of_littleO κ R2 (fusion_mixed_quadratic_time_error E2 _ κ C2 hC2.le hκ
          (fun z hz hz4 => (hb2 z hz hz4).2)))).add h1.star
      simp only [add_zero, star_zero] at h
      apply h.congr'
      have hz4 : ∀ᶠ z : ℂ in nhdsWithin 0 {0}ᶜ, ‖z‖ ≤ 1 / 4 := by
        have h : ∀ᶠ z : ℂ in nhds 0, ‖z‖ < 1 / 4 :=
          (continuous_norm.tendsto 0).eventually_lt_const (by simp)
        exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
      filter_upwards [hz4, self_mem_nhdsWithin] with z hz4 hz
      have hz0 := hz
      have hs1 := fusionRootedR1_split P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hγsq hα₁₂ hα₂ hα₃ p (div_pos (by linarith) hγ).le z hz0 hz4
      have hs2 := fusionRootedR2_split P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hγsq hα₁₂ hα₂ hα₃ p (div_pos (by linarith) hγ).le z hz0 hz4
      change _ = _ + R1 z at hs1
      change _ = _ + R2 z at hs2
      have hreal (r : ℝ) : star (r : ℂ) = r := by simp
      simp only [κ, gammaHalfOneRootedTerm, gammaHalfRootedR3, hs1, hs2, star_add, star_div₀,
        hreal]
      ring
    apply fusion_littleO_of_normalized_tendsto κ F C
    simpa only [F, C, κ, neg_mul, Complex.ofReal_neg, Complex.ofReal_mul] using
      fusionFullOneRooted_normalized_tendsto

end DOZZ.Proofs
