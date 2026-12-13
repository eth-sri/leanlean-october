/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FiniteChaosSmoothKahane
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation

public section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Distributions ENNReal NNReal

/-! Multiblock negative powers for continuum field chaos. -/

/-- A finite weighted sum of continuum chaos masses is one chaos mass with the weights summed
pointwise. -/
theorem fieldChaosMass_weighted_sum
    {Ω S κ : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype κ]
    (P : Measure Ω) (Φ : Ω → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : Measure S) (h : κ → S → ℝ≥0) (hh : ∀ k, Measurable (h k))
    (t : κ → ℝ) (γ : ℝ) (ω : Ω) :
    DOZZ.fieldChaosMass P Φ ν
        (fun x => ∑ k, Real.toNNReal (t k) * h k x) γ ω =
      ∑ k, ENNReal.ofReal (t k) * DOZZ.fieldChaosMass P Φ ν (h k) γ ω := by
  classical
  let wick : S → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp
    (γ * Φ ω x - γ ^ 2 / 2 * ∫ ω', Φ ω' x ^ 2 ∂P))
  let hsum : S → ℝ≥0 := fun x => ∑ k, Real.toNNReal (t k) * h k x
  have hvar : Measurable (fun x => ∫ ω', Φ ω' x ^ 2 ∂P) := by
    simpa [DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two] using
      centeredGaussianField_variance_measurable P Φ hΦ
  have hsection : Measurable (fun x => Φ ω x) := by
    exact hΦ.1.comp (measurable_const.prodMk measurable_id)
  have hwick : Measurable wick := by
    fun_prop
  have hkernel (x : S) :
      ENNReal.ofNNReal (hsum x) * wick x =
        ∑ k, ENNReal.ofReal (t k) *
          (ENNReal.ofNNReal (h k x) * wick x) := by
    simp only [hsum, wick, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]
    ring
  have hweightWickMeas (k : κ) : Measurable
      (fun x => ENNReal.ofNNReal (h k x) * wick x) := by
    have hmeas : Measurable
        (fun x => ENNReal.ofReal ((h k x : ℝ≥0) : ℝ) * wick x) :=
      (ENNReal.measurable_ofReal.comp
        (NNReal.continuous_coe.measurable.comp (hh k))).mul hwick
    simpa only [ENNReal.ofReal_coe_nnreal] using hmeas
  have htermMeas (k : κ) : Measurable
      (fun x => ENNReal.ofReal (t k) *
        (ENNReal.ofNNReal (h k x) * wick x)) := by
    fun_prop
  trans ∫⁻ x, ∑ k, ENNReal.ofReal (t k) *
    (ENNReal.ofNNReal (h k x) * wick x) ∂ν
  · apply lintegral_congr_ae
    exact ae_of_all ν hkernel
  trans ∑ k, ∫⁻ x, ENNReal.ofReal (t k) *
    (ENNReal.ofNNReal (h k x) * wick x) ∂ν
  · apply lintegral_finsetSum' Finset.univ
    intro k hk
    exact (htermMeas k).aemeasurable
  apply Finset.sum_congr rfl
  intro k hk
  unfold DOZZ.fieldChaosMass
  rw [lintegral_const_mul'' _ (hweightWickMeas k).aemeasurable]

/-- The sum of several block masses has the single-field Laplace comparison whenever the
individual blocks do. -/
theorem kahane_field_multi_block_laplace
    {ΩX ΩY S κ : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [MeasurableSpace S] [Fintype κ] [Nonempty S]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField PX Φ)
    (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0)
    (h : κ → S → ℝ≥0) (hh : ∀ k, Measurable (h k))
    (hhb : ∀ k, ∃ c : ℝ≥0, ∀ x, h k x ≤ c)
    (γ : ℝ) (t : κ → ℝ) (ht : ∀ k, 0 ≤ t k)
    (hposX : ∀ k, 0 < ∫ x, (h k x : ℝ) ∂(ν.normalize : Measure S))
    (hposY : ∀ k, 0 < ∫ x, (h k x : ℝ) ∂(ν.normalize : Measure S))
    (hcov : ∀ᵐ xy ∂(ν : Measure S).prod ν,
      DOZZ.gaussianCovariance PX (fun ω => Φ ω xy.1) (fun ω => Φ ω xy.2) ≤
        DOZZ.gaussianCovariance PY (fun ω => Ψ ω xy.1) (fun ω => Ψ ω xy.2))
    (hdiag : ∀ᵐ x ∂(ν : Measure S),
      DOZZ.gaussianVariance PX (fun ω => Φ ω x) ≤
        DOZZ.gaussianVariance PY (fun ω => Ψ ω x)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-∑ k, t k *
      (DOZZ.fieldChaosMass PX Φ (ν : Measure S) (h k) γ ω).toReal)) ∂PX ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-∑ k, t k *
        (DOZZ.fieldChaosMass PY Ψ (ν : Measure S) (h k) γ ω).toReal)) ∂PY := by
  classical
  let hsum : S → ℝ≥0 := fun x => ∑ k, Real.toNNReal (t k) * h k x
  have hmassX ω :=
    fieldChaosMass_weighted_sum PX Φ hΦ (ν : Measure S) h hh t γ ω
  have hmassY ω :=
    fieldChaosMass_weighted_sum PY Ψ hΨ (ν : Measure S) h hh t γ ω
  have hmassFiniteX (k : κ) : ∀ᵐ ω ∂PX,
      DOZZ.fieldChaosMass PX Φ (ν : Measure S) (h k) γ ω ≠ ∞ := by
    filter_upwards [(fieldChaosMass_eq_ofReal_modified_toReal_ae
      PX Φ hΦ ν hν (h k) (hh k) (hhb k) γ (hposX k))] with ω hω
    exact hω ▸ ENNReal.ofReal_ne_top
  have hmassFiniteY (k : κ) : ∀ᵐ ω ∂PY,
      DOZZ.fieldChaosMass PY Ψ (ν : Measure S) (h k) γ ω ≠ ∞ := by
    filter_upwards [(fieldChaosMass_eq_ofReal_modified_toReal_ae
      PY Ψ hΨ ν hν (h k) (hh k) (hhb k) γ (hposY k))] with ω hω
    exact hω ▸ ENNReal.ofReal_ne_top
  have hmassXtoReal : ∀ᵐ ω ∂PX,
      (DOZZ.fieldChaosMass PX Φ (ν : Measure S) hsum γ ω).toReal =
        ∑ k, t k * (DOZZ.fieldChaosMass PX Φ (ν : Measure S) (h k) γ ω).toReal := by
    filter_upwards [ae_all_iff.2 hmassFiniteX] with ω hω
    rw [hmassX, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ht k)]
    · intro k hk
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hω k)
  have hmassYtoReal : ∀ᵐ ω ∂PY,
      (DOZZ.fieldChaosMass PY Ψ (ν : Measure S) hsum γ ω).toReal =
        ∑ k, t k * (DOZZ.fieldChaosMass PY Ψ (ν : Measure S) (h k) γ ω).toReal := by
    filter_upwards [ae_all_iff.2 hmassFiniteY] with ω hω
    rw [hmassY, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ht k)]
    · intro k hk
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hω k)
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp
          (-(DOZZ.fieldChaosMass PX Φ (ν : Measure S) hsum γ ω).toReal)) ∂PX := by
            apply lintegral_congr_ae
            filter_upwards [hmassXtoReal] with ω hω
            rw [hω]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp
          (-(DOZZ.fieldChaosMass PY Ψ (ν : Measure S) hsum γ ω).toReal)) ∂PY := by
            simpa using kahane_field_laplace_of_nonzero_finite_measure_eq
              PX PY Φ Ψ hΦ hΨ ν hν hsum (by
                apply Finset.measurable_fun_sum Finset.univ
                intro k hk
                exact measurable_const.mul (hh k)) (by
                classical
                choose c hc using hhb
                refine ⟨∑ k, Real.toNNReal (t k) * c k, ?_⟩
                intro x
                bound) γ 1 (by norm_num)
              hcov hdiag
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hmassYtoReal] with ω hω
  rw [hω]

/-- The continuum multiblock negative-power comparison follows by taking the Mellin transform of
the joint Laplace comparison for positive linear combinations of block masses. -/
theorem kahane_field_multi_negative_power
    {ΩX ΩY S κ : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [MeasurableSpace S] [Fintype κ]
    (PX : Measure ΩX) (PY : Measure ΩY) (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField PX Φ) (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
    (ν : Measure S) [IsFiniteMeasure ν] (h : κ → S → ℝ≥0)
    (hh : ∀ k, Measurable (h k))
    (hhb : ∀ k, ∃ c : ℝ≥0, ∀ x, h k x ≤ c)
    (γ : ℝ) (q : κ → ℝ) (hq : ∀ k, 0 ≤ q k)
    (hcov : ∀ᵐ xy ∂ν.prod ν,
      ∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂PX ≤ ∫ ω, Ψ ω xy.1 * Ψ ω xy.2 ∂PY)
    (hdiag : ∀ᵐ x ∂ν,
      ∫ ω, Φ ω x ^ 2 ∂PX ≤ ∫ ω, Ψ ω x ^ 2 ∂PY) :
    ∫⁻ ω, ∏ k, ENNReal.rpow (DOZZ.fieldChaosMass PX Φ ν (h k) γ ω) (-q k) ∂PX ≤
      ∫⁻ ω, ∏ k, ENNReal.rpow (DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω) (-q k) ∂PY := by
  classical
  let p : κ → Prop := (0 < q ·)
  let K := {k : κ // p k}
  let zX : ΩX → κ → ℝ≥0∞ := fun ω k =>
    ENNReal.rpow (DOZZ.fieldChaosMass PX Φ ν (h k) γ ω) (-q k)
  let zY : ΩY → κ → ℝ≥0∞ := fun ω k =>
    ENNReal.rpow (DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω) (-q k)
  have hPXprob : IsProbabilityMeasure PX := (hΦ.2 0 Fin.elim0).1
  have hPYprob : IsProbabilityMeasure PY := (hΨ.2 0 Fin.elim0).1
  change ∫⁻ ω, ∏ k, zX ω k ∂PX ≤ ∫⁻ ω, ∏ k, zY ω k ∂PY
  by_cases hνzero : ν = 0
  · by_cases hK : Nonempty K
    · obtain ⟨k₀⟩ := hK
      have hmassX (ω : ΩX) (k : κ) :
          DOZZ.fieldChaosMass PX Φ ν (h k) γ ω = 0 := by
        simp [DOZZ.fieldChaosMass, hνzero]
      have hmassY (ω : ΩY) (k : κ) :
          DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω = 0 := by
        simp [DOZZ.fieldChaosMass, hνzero]
      have hprodX (ω : ΩX) : ∏ k, zX ω k = ∞ := by
        change (∏ k, ENNReal.rpow
          (DOZZ.fieldChaosMass PX Φ ν (h k) γ ω) (-q k)) = ∞
        apply WithTop.prod_eq_top (Finset.mem_univ k₀.val)
        · change _ = ∞
          rw [hmassX ω k₀.val]
          exact ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr k₀.property)
        · intro k hk
          by_cases hk0 : q k = 0
          · change ENNReal.rpow
              (DOZZ.fieldChaosMass PX Φ ν (h k) γ ω) (-q k) ≠ 0
            rw [hk0]
            simp
          · have hkpos : 0 < q k := lt_of_le_of_ne (hq k) (Ne.symm hk0)
            change ENNReal.rpow (DOZZ.fieldChaosMass PX Φ ν (h k) γ ω) (-q k) ≠ 0
            rw [hmassX ω k]
            have hpow : ENNReal.rpow 0 (-q k) = ∞ :=
              ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hkpos)
            rw [hpow]
            exact ENNReal.top_ne_zero
      have hprodY (ω : ΩY) : ∏ k, zY ω k = ∞ := by
        change (∏ k, ENNReal.rpow
          (DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω) (-q k)) = ∞
        apply WithTop.prod_eq_top (Finset.mem_univ k₀.val)
        · change _ = ∞
          rw [hmassY ω k₀.val]
          exact ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr k₀.property)
        · intro k hk
          by_cases hk0 : q k = 0
          · change ENNReal.rpow
              (DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω) (-q k) ≠ 0
            rw [hk0]
            simp
          · have hkpos : 0 < q k := lt_of_le_of_ne (hq k) (Ne.symm hk0)
            change ENNReal.rpow (DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω) (-q k) ≠ 0
            rw [hmassY ω k]
            have hpow : ENNReal.rpow 0 (-q k) = ∞ :=
              ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hkpos)
            rw [hpow]
            exact ENNReal.top_ne_zero
      have hIX : ∫⁻ ω, ∏ k, zX ω k ∂PX = ∞ := by
        trans ∫⁻ _ω : ΩX, (∞) ∂PX
        · apply lintegral_congr_ae
          exact ae_of_all PX hprodX
        simp
      have hIY : ∫⁻ ω, ∏ k, zY ω k ∂PY = ∞ := by
        trans ∫⁻ _ω : ΩY, (∞) ∂PY
        · apply lintegral_congr_ae
          exact ae_of_all PY hprodY
        simp
      rw [hIX, hIY]
    · have hqzero (k : κ) : q k = 0 := by
        by_contra hne
        have hkpos : 0 < q k := lt_of_le_of_ne (hq k) (Ne.symm hne)
        exact hK ⟨k, hkpos⟩
      simp [zX, zY, hqzero, hPXprob.measure_univ, hPYprob.measure_univ]
  · let νf : FiniteMeasure S := ⟨ν, inferInstance⟩
    have hνf : νf ≠ 0 := by
      intro hzero
      apply hνzero
      have hcoerce := congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) hzero
      simpa [νf] using hcoerce
    have hνeq : νf = ν := rfl
    let : Nonempty S := by
      have hUniv : ν Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hνzero
      obtain ⟨x, _⟩ := nonempty_of_measure_ne_zero hUniv
      exact ⟨x⟩
    let ρ : Measure S := νf.normalize
    let α : κ → ℝ := fun k => ∫ x, h k x ∂ρ
    have hαnonneg (k : κ) : 0 ≤ α k := by
      dsimp [α, ρ]
      exact integral_nonneg_of_ae (ae_of_all _ fun x => NNReal.coe_nonneg _)
    have hcov' : ∀ᵐ xy ∂(νf : Measure S).prod νf,
        DOZZ.gaussianCovariance PX (fun ω => Φ ω xy.1) (fun ω => Φ ω xy.2) ≤
          DOZZ.gaussianCovariance PY (fun ω => Ψ ω xy.1) (fun ω => Ψ ω xy.2) := by
      filter_upwards [hcov] with xy hxy
      simpa [DOZZ.gaussianCovariance] using hxy
    have hdiag' : ∀ᵐ x ∂(νf : Measure S),
        DOZZ.gaussianVariance PX (fun ω => Φ ω x) ≤
          DOZZ.gaussianVariance PY (fun ω => Ψ ω x) := by
      filter_upwards [hdiag] with x hx
      simpa [DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two] using hx
    by_cases hK : Nonempty K
    · obtain ⟨kdefault⟩ := hK
      let zKX : ΩX → K → ℝ≥0∞ := fun ω k =>
        ENNReal.rpow (DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω) (-q k.val)
      let zKY : ΩY → K → ℝ≥0∞ := fun ω k =>
        ENNReal.rpow (DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω) (-q k.val)
      have hzXinactive (ω : ΩX) (k : {k : κ // ¬ p k}) : zX ω k.val = 1 := by
        have hq0 : q k.val = 0 := le_antisymm (le_of_not_gt k.property) (hq k.val)
        simp [zX, hq0]
      have hzYinactive (ω : ΩY) (k : {k : κ // ¬ p k}) : zY ω k.val = 1 := by
        simp [zY, le_antisymm (le_of_not_gt k.property) (hq k.val)]
      have hprodX (ω : ΩX) : ∏ k, zX ω k = ∏ k : K, zKX ω k := by
        refine Eq.trans (Fintype.prod_subtype_mul_prod_subtype p _).symm ?_
        simp [hzXinactive]
        rfl
      have hprodY (ω : ΩY) : ∏ k, zY ω k = ∏ k : K, zKY ω k := by
        refine Eq.trans (Fintype.prod_subtype_mul_prod_subtype p _).symm ?_
        simp [hzYinactive]
        rfl
      by_cases hweights : ∀ k : K, 0 < α k.val
      · let MX : ΩX → K → ℝ≥0∞ := fun ω k =>
          DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω
        let MY : ΩY → K → ℝ≥0∞ := fun ω k =>
          DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω
        let mX : ΩX → K → ℝ := fun ω k =>
          if (MX ω k).toReal = 0 then 1 else (MX ω k).toReal
        let mY : ΩY → K → ℝ := fun ω k =>
          if (MY ω k).toReal = 0 then 1 else (MY ω k).toReal
        have hmXpos (ω : ΩX) (k : K) : 0 < mX ω k := by
          dsimp [mX]
          split_ifs with hz
          · norm_num
          · positivity
        have hmYpos (ω : ΩY) (k : K) : 0 < mY ω k := by
          dsimp [mY]
          split_ifs with hz
          · norm_num
          · positivity
        have hmassEqX (k : K) : ∀ᵐ ω ∂PX, MX ω k = ENNReal.ofReal (mX ω k) := by
          exact fieldChaosMass_eq_ofReal_modified_toReal_ae PX Φ hΦ νf hνf
            _ (hh k.val) (hhb k.val) γ (by exact hweights k)
        have hmassEqY (k : K) : ∀ᵐ ω ∂PY, MY ω k = ENNReal.ofReal (mY ω k) := by
          exact fieldChaosMass_eq_ofReal_modified_toReal_ae PY Ψ hΨ νf hνf
            _ (hh k.val) (hhb k.val) γ (by exact hweights k)
        have htoRealX (k : K) : ∀ᵐ ω ∂PX, (MX ω k).toReal = mX ω k := by
          filter_upwards [hmassEqX k] with ω hω
          rw [hω, ENNReal.toReal_ofReal (le_of_lt (hmXpos ω k))]
        have htoRealY (k : K) : ∀ᵐ ω ∂PY, (MY ω k).toReal = mY ω k := by
          filter_upwards [hmassEqY k] with ω hω
          rw [hω, ENNReal.toReal_ofReal (le_of_lt (hmYpos ω k))]
        let nuPos : Measure ℝ := volume.restrict (Ioi 0)
        let νK : K → Measure ℝ := fun _ => nuPos
        let T := Measure.pi νK
        let c : K → ℝ≥0∞ := fun k => ENNReal.ofReal (1 / Real.Gamma (q k.val))
        let C : ℝ≥0∞ := ∏ k : K, c k
        let fX : ΩX → (K → ℝ) → ℝ≥0∞ := fun ω t =>
          ∏ k : K, ENNReal.ofReal
            (t k ^ (q k.val - 1) * Real.exp (-(mX ω k * t k)))
        let fY : ΩY → (K → ℝ) → ℝ≥0∞ := fun ω t =>
          ∏ k : K, ENNReal.ofReal
            (t k ^ (q k.val - 1) * Real.exp (-(mY ω k * t k)))
        have hmXmass (k : K) := by
          exact centeredGaussianField_fieldChaosMass_measurable PX Φ hΦ νf
            _ (hh k.val) γ
        have hmYmass (k : K) := by
          exact centeredGaussianField_fieldChaosMass_measurable PY Ψ hΨ νf
            _ (hh k.val) γ
        have hmX (k : K) : Measurable (fun ω => mX ω k) := by
          apply Measurable.ite
            (measurableSet_eq_fun (hmXmass k).ennreal_toReal measurable_const)
          · exact measurable_const
          · fun_prop
        have hmY (k : K) : Measurable (fun ω => mY ω k) := by
          apply Measurable.ite
            (measurableSet_eq_fun (hmYmass k).ennreal_toReal measurable_const)
          · exact measurable_const
          · fun_prop
        have hmXprod : AEMeasurable (Function.uncurry fX) (PX.prod T) := by
          apply Finset.aemeasurable_fun_prod Finset.univ
          intro k hk
          have hm : AEMeasurable (fun z : ΩX × (K → ℝ) => mX z.1 k) (PX.prod T) :=
            (hmX k).aemeasurable.comp_fst
          have ht : Measurable (fun z : ΩX × (K → ℝ) => z.2 k) :=
            (measurable_pi_apply k).comp measurable_snd
          have harg := (hm.mul ht.aemeasurable).neg
          have hpow : Measurable
              (fun z : ΩX × (K → ℝ) => z.2 k ^ (q k.val - 1)) := by fun_prop
          have hreal :=
            hpow.aemeasurable.mul (Real.measurable_exp.comp_aemeasurable harg)
          exact hreal.ennreal_ofReal
        have hmYprod : AEMeasurable (Function.uncurry fY) (PY.prod T) := by
          apply Finset.aemeasurable_fun_prod Finset.univ
          intro k hk
          have hm : AEMeasurable (fun z : ΩY × (K → ℝ) => mY z.1 k) (PY.prod T) :=
            (hmY k).aemeasurable.comp_fst
          have ht : Measurable (fun z : ΩY × (K → ℝ) => z.2 k) :=
            (measurable_pi_apply k).comp measurable_snd
          have harg := (hm.mul ht.aemeasurable).neg
          have hpow : Measurable
              (fun z : ΩY × (K → ℝ) => z.2 k ^ (q k.val - 1)) := by fun_prop
          exact (hpow.aemeasurable.mul (Real.measurable_exp.comp_aemeasurable harg)).ennreal_ofReal
        have hIX :=
          hmXprod.lintegral_prod_right
        have hIY :=
          hmYprod.lintegral_prod_right
        have hscalarX (ω : ΩX) (k : K) :
            ENNReal.rpow (ENNReal.ofReal (mX ω k)) (-q k.val) =
              c k * ∫⁻ t in Ioi 0,
                ENNReal.ofReal (t ^ (q k.val - 1) *
                  Real.exp (-(mX ω k * t))) ∂volume := by
          change ENNReal.ofReal (mX ω k) ^ (-q k.val) = _
          rw [ENNReal.ofReal_rpow_of_pos (hmXpos ω k)]
          simpa [c] using ofReal_rpow_neg_eq_mellin_lintegral
            (hmXpos ω k) k.property
        have hscalarY (ω : ΩY) (k : K) :
            ENNReal.rpow (ENNReal.ofReal (mY ω k)) (-q k.val) =
              c k * ∫⁻ t in Ioi 0,
                ENNReal.ofReal (t ^ (q k.val - 1) *
                  Real.exp (-(mY ω k * t))) ∂volume := by
          change ENNReal.ofReal (mY ω k) ^ (-q k.val) = _
          rw [ENNReal.ofReal_rpow_of_pos (hmYpos ω k)]
          simpa [c] using ofReal_rpow_neg_eq_mellin_lintegral
            (hmYpos ω k) k.property
        have hpiX (ω : ΩX) : ∫⁻ t, fX ω t ∂T =
            ∏ k : K, ∫⁻ s in Ioi (0 : ℝ),
              ENNReal.ofReal (s ^ (q k.val - 1) *
                Real.exp (-(mX ω k * s))) ∂volume := by
          have h := lintegral_pi_prod νK
            (fun k s => ENNReal.ofReal (s ^ (q k.val - 1) *
              Real.exp (-(mX ω k * s))))
            (fun k => by infer_instance) (fun k => by fun_prop)
          simpa [T, nuPos, νK, fX] using h
        have hpiY (ω : ΩY) : ∫⁻ t, fY ω t ∂T =
            ∏ k : K, ∫⁻ s in Ioi (0 : ℝ),
              ENNReal.ofReal (s ^ (q k.val - 1) *
                Real.exp (-(mY ω k * s))) ∂volume := by
          have h := lintegral_pi_prod νK
            (fun k s => ENNReal.ofReal (s ^ (q k.val - 1) *
              Real.exp (-(mY ω k * s))))
            (fun k => by infer_instance) (fun k => by fun_prop)
          simpa [T, nuPos, νK, fY] using h
        have hpointX : ∀ᵐ ω ∂PX,
            (∏ k : K, ENNReal.rpow (MX ω k) (-q k.val)) =
              C * ∫⁻ t, fX ω t ∂T := by
          filter_upwards [ae_all_iff.2 hmassEqX] with ω hω
          trans C * ∏ k : K, ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (q k.val - 1) *
              Real.exp (-(mX ω k * t))) ∂volume
          · trans ∏ k : K, c k * ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (q k.val - 1) *
                Real.exp (-(mX ω k * t))) ∂volume
            · apply Finset.prod_congr rfl
              intro k hk
              rw [hω k]
              exact hscalarX ω k
            simp [C, Finset.prod_mul_distrib]
          rw [← hpiX ω]
        have hpointY : ∀ᵐ ω ∂PY,
            (∏ k : K, ENNReal.rpow (MY ω k) (-q k.val)) =
              C * ∫⁻ t, fY ω t ∂T := by
          filter_upwards [ae_all_iff.2 hmassEqY] with ω hω
          trans C * ∏ k : K, ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (q k.val - 1) *
              Real.exp (-(mY ω k * t))) ∂volume
          · trans ∏ k : K, c k * ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (q k.val - 1) *
                Real.exp (-(mY ω k * t))) ∂volume
            · apply Finset.prod_congr rfl
              intro k hk
              rw [hω k]
              exact hscalarY ω k
            simp [C, Finset.prod_mul_distrib]
          rw [← hpiY ω]
        have hcoordPos (k : K) : ∀ᵐ t ∂T, 0 < t k := by
          rw [ae_iff]
          have hnull : nuPos (Iic 0) = 0 := by
            rw [Measure.restrict_apply measurableSet_Iic]
            rw [Set.inter_comm, Ioi_inter_Iic]
            simp
          simpa [Function.eval, Set.preimage, Set.mem_Iic] using
            (Measure.pi_eval_preimage_null νK hnull)
        have hcoordsPos : ∀ᵐ t ∂T, ∀ k : K, 0 < t k := ae_all_iff.2 hcoordPos
        have hinner (t : K → ℝ) (ht : ∀ k : K, 0 < t k) :
            ∫⁻ ω, fX ω t ∂PX ≤ ∫⁻ ω, fY ω t ∂PY := by
          have hLap := kahane_field_multi_block_laplace PX PY Φ Ψ hΦ hΨ νf hνf
            (fun k x => h k.val x) (fun k => hh k.val) (fun k => hhb k.val)
            γ t (fun k => (ht k).le)
            (fun k => by exact hweights k)
            (fun k => by exact hweights k) hcov' hdiag'
          have hsumX : ∀ᵐ ω ∂PX,
              ∑ k : K, t k * (MX ω k).toReal = ∑ k : K, t k * mX ω k := by
            filter_upwards [ae_all_iff.2 htoRealX] with ω hω
            apply Finset.sum_congr rfl
            intro k hk
            rw [hω k]
          have hsumY : ∀ᵐ ω ∂PY,
              ∑ k : K, t k * (MY ω k).toReal = ∑ k : K, t k * mY ω k := by
            filter_upwards [ae_all_iff.2 htoRealY] with ω hω
            apply Finset.sum_congr rfl
            intro k hk
            rw [hω k]
          have hLapM :
              ∫⁻ ω, ENNReal.ofReal (Real.exp (-∑ k : K, t k * mX ω k)) ∂PX ≤
                ∫⁻ ω, ENNReal.ofReal (Real.exp (-∑ k : K, t k * mY ω k)) ∂PY := by
            calc
              _ = ∫⁻ ω, ENNReal.ofReal (Real.exp
                    (-∑ k : K, t k * (MX ω k).toReal)) ∂PX := by
                    apply lintegral_congr_ae
                    filter_upwards [hsumX] with ω hω
                    rw [hω]
              _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp
                    (-∑ k : K, t k * (MY ω k).toReal)) ∂PY := by
                    assumption
            apply le_of_eq
            apply lintegral_congr_ae
            filter_upwards [hsumY] with ω hω
            rw [hω]
          have hkernelX (ω : ΩX) : fX ω t =
              ENNReal.ofReal (∏ k : K, t k ^ (q k.val - 1)) *
                ENNReal.ofReal (Real.exp (-∑ k : K, t k * mX ω k)) := by
            have hExp : (∏ k : K, Real.exp (-(mX ω k * t k))) =
                Real.exp (-∑ k : K, t k * mX ω k) := by
              rw [← Real.exp_sum]
              congr 1
              trans -(∑ k : K, mX ω k * t k)
              · simp
              congr 1
              apply Finset.sum_congr rfl
              intro k hk
              ring
            rw [← hExp, ENNReal.ofReal_prod_of_nonneg
              (fun k hk => Real.exp_nonneg _), ENNReal.ofReal_prod_of_nonneg
              (fun k hk => Real.rpow_nonneg (le_of_lt (ht k)) _)]
            refine Eq.trans ?_ Finset.prod_mul_distrib
            apply Finset.prod_congr rfl
            intro k hk
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt (ht k)) _)]
          have hkernelY (ω : ΩY) : fY ω t =
              ENNReal.ofReal (∏ k : K, t k ^ (q k.val - 1)) *
                ENNReal.ofReal (Real.exp (-∑ k : K, t k * mY ω k)) := by
            conv_rhs => rhs; rhs; equals (∏ k : K, Real.exp (-(mY ω k * t k))) =>
              symm
              rw [← Real.exp_sum]
              congr 1
              trans -(∑ k : K, mY ω k * t k)
              · simp
              congr 1
              apply Finset.sum_congr rfl
              intro k hk
              ring
            rw [ENNReal.ofReal_prod_of_nonneg
              (fun k hk => Real.exp_nonneg _), ENNReal.ofReal_prod_of_nonneg
              (fun k hk => Real.rpow_nonneg (le_of_lt (ht k)) _)]
            refine Eq.trans ?_ Finset.prod_mul_distrib
            apply Finset.prod_congr rfl
            intro k hk
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt (ht k)) _)]
          conv_lhs => rhs; equals fun ω =>
            ENNReal.ofReal (∏ k : K, t k ^ (q k.val - 1)) *
              ENNReal.ofReal (Real.exp (-∑ k : K, t k * mX ω k)) =>
            funext ω
            exact hkernelX ω
          conv_rhs => rhs; equals fun ω =>
            ENNReal.ofReal (∏ k : K, t k ^ (q k.val - 1)) *
              ENNReal.ofReal (Real.exp (-∑ k : K, t k * mY ω k)) =>
            funext ω
            exact hkernelY ω
          have hcoeff : ENNReal.ofReal (∏ k : K, t k ^ (q k.val - 1)) ≠ ∞ :=
            ENNReal.ofReal_ne_top
          rw [lintegral_const_mul' _ _ hcoeff, lintegral_const_mul' _ _ hcoeff]
          gcongr
        have houter :
            ∫⁻ t, ∫⁻ ω, fX ω t ∂PX ∂T ≤
              ∫⁻ t, ∫⁻ ω, fY ω t ∂PY ∂T := by
          apply lintegral_mono_ae
          filter_upwards [hcoordsPos] with t ht
          exact hinner t ht
        have hMomentX :
            ∫⁻ ω, ∏ k : K, ENNReal.rpow (MX ω k) (-q k.val) ∂PX =
              C * ∫⁻ t, ∫⁻ ω, fX ω t ∂PX ∂T := by
          trans C * ∫⁻ ω, ∫⁻ t, fX ω t ∂T ∂PX
          · refine Eq.trans ?_ (lintegral_const_mul'' C hIX)
            apply lintegral_congr_ae
            exact hpointX
          congr 1
          exact lintegral_lintegral_swap hmXprod
        have hMomentY :
            ∫⁻ ω, ∏ k : K, ENNReal.rpow (MY ω k) (-q k.val) ∂PY =
              C * ∫⁻ t, ∫⁻ ω, fY ω t ∂PY ∂T := by
          trans C * ∫⁻ ω, ∫⁻ t, fY ω t ∂T ∂PY
          · refine Eq.trans ?_ (lintegral_const_mul'' C hIY)
            apply lintegral_congr_ae
            exact hpointY
          congr 1
          exact lintegral_lintegral_swap hmYprod
        have hactive :
            ∫⁻ ω, ∏ k : K, zKX ω k ∂PX ≤ ∫⁻ ω, ∏ k : K, zKY ω k ∂PY := by
          refine le_of_eq_of_le hMomentX ?_
          refine le_of_le_of_eq ?_ hMomentY.symm
          gcongr
        refine le_of_eq_of_le (b := ∫⁻ ω, ∏ k : K, zKX ω k ∂PX) ?_ ?_
        · apply lintegral_congr_ae
          exact ae_of_all _ hprodX
        refine le_of_le_of_eq hactive ?_
        apply lintegral_congr_ae
        exact ae_of_all _ fun ω => (hprodY ω).symm
      · obtain ⟨kbad, hkbad⟩ := not_forall.mp hweights
        have hzeroWeight : α kbad.val = 0 := le_antisymm (not_lt.mp hkbad) (hαnonneg kbad.val)
        have hzeroX (ω : ΩX) :
            DOZZ.fieldChaosMass PX Φ ν (h kbad.val) γ ω = 0 := by
          have hz := centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral
            PX Φ νf (h kbad.val) (hh kbad.val) (hhb kbad.val) γ
            (by assumption)
          simpa [νf] using hz ω
        have hzeroY (ω : ΩY) :
            DOZZ.fieldChaosMass PY Ψ ν (h kbad.val) γ ω = 0 := by
          have hz := centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral
            PY Ψ νf (h kbad.val) (hh kbad.val) (hhb kbad.val) γ
            (by assumption)
          simpa [νf] using hz ω
        have hfactorTopX (ω : ΩX) : zKX ω kbad = ∞ := by
          unfold zKX
          rw [hzeroX ω]
          exact ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr kbad.property)
        have hfactorTopY (ω : ΩY) : zKY ω kbad = ∞ := by
          unfold zKY
          rw [hzeroY ω]
          exact ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr kbad.property)
        have hfactorNeZeroX (k : K) : ∀ᵐ ω ∂PX, zKX ω k ≠ 0 := by
          by_cases hα0 : α k.val = 0
          · have hzero : ∀ ω, DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω = 0 :=
              by
                have hz := centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral
                  PX Φ νf (h k.val) (hh k.val) (hhb k.val) γ
                  (by assumption)
                intro ω
                simpa only [hνeq] using hz ω
            filter_upwards with ω
            unfold zKX
            rw [hzero ω]
            have hrpow : ENNReal.rpow 0 (-q k.val) = ∞ :=
              ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr k.property)
            rw [hrpow]
            exact ENNReal.top_ne_zero
          · have hαpos : 0 < α k.val := lt_of_le_of_ne (hαnonneg k.val) (Ne.symm hα0)
            have hpos := centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral
              PX Φ hΦ νf hνf (h k.val) (hh k.val) (hhb k.val) γ
              (by assumption)
            have hfinite := fieldChaosMass_eq_ofReal_modified_toReal_ae
              PX Φ hΦ νf hνf (h k.val) (hh k.val) (hhb k.val) γ
              (by assumption)
            filter_upwards [hpos, hfinite] with ω hpω hfω
            have hpω' : 0 < DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω := by
              assumption
            have hneTop : DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω ≠ ∞ := by
              rw [show DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω =
                  ENNReal.ofReal
                    (if (DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω).toReal = 0 then 1 else
                      (DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω).toReal) by
                assumption]
              exact ENNReal.ofReal_ne_top
            exact (ENNReal.rpow_pos hpω' hneTop).ne'
        have hfactorNeZeroY (k : K) : ∀ᵐ ω ∂PY, zKY ω k ≠ 0 := by
          by_cases hα0 : α k.val = 0
          · have hzero : ∀ ω, DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω = 0 :=
              by
                intro ω
                simpa only [hνeq] using centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral
                  PY Ψ νf _ (hh k.val) (hhb k.val) γ
                  (by assumption) ω
            filter_upwards with ω
            unfold zKY
            rw [hzero ω]
            have hrpow : ENNReal.rpow 0 (-q k.val) = ∞ :=
              ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr k.property)
            rw [hrpow]
            exact ENNReal.top_ne_zero
          · have hαpos := lt_of_le_of_ne (hαnonneg k.val) (Ne.symm hα0)
            have hpos := centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral
              PY Ψ hΨ νf hνf (h k.val) (hh k.val) (hhb k.val) γ
              (by assumption)
            have hfinite := fieldChaosMass_eq_ofReal_modified_toReal_ae
              PY Ψ hΨ νf hνf (h k.val) (hh k.val) (hhb k.val) γ
              (by assumption)
            filter_upwards [hpos, hfinite] with ω hpω hfω
            have hpω' : 0 < DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω := by
              assumption
            have hneTop : DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω ≠ ∞ := by
              convert ENNReal.ofReal_ne_top using 1
              assumption
            exact (ENNReal.rpow_pos hpω' hneTop).ne'
        have hprodTopX : ∀ᵐ ω ∂PX, ∏ k : K, zKX ω k = ∞ := by
          filter_upwards [ae_all_iff.2 hfactorNeZeroX] with ω hω
          exact WithTop.prod_eq_top (Finset.mem_univ kbad) (hfactorTopX ω)
            (fun k hk => hω k)
        have hprodTopY : ∀ᵐ ω ∂PY, ∏ k : K, zKY ω k = ∞ := by
          filter_upwards [ae_all_iff.2 hfactorNeZeroY] with ω hω
          exact WithTop.prod_eq_top (Finset.mem_univ kbad) (hfactorTopY ω)
            (fun k hk => hω k)
        have hIX : ∫⁻ ω, ∏ k, zX ω k ∂PX = ∞ := by
          trans ∫⁻ _ω : ΩX, (∞) ∂PX
          · apply lintegral_congr_ae
            filter_upwards [hprodTopX] with ω hω
            rw [hprodX, hω]
          simp
        have hIY : ∫⁻ ω, ∏ k, zY ω k ∂PY = ∞ := by
          trans ∫⁻ _ω : ΩY, (∞) ∂PY
          · apply lintegral_congr_ae
            filter_upwards [hprodTopY] with ω hω
            rw [hprodY, hω]
          simp
        rw [hIX, hIY]
    · have hqzero (k : κ) : q k = 0 := by
        by_contra hne
        exact hK ⟨k, lt_of_le_of_ne (hq k) (Ne.symm hne)⟩
      simp [zX, zY, hqzero, hPXprob.measure_univ, hPYprob.measure_univ]

/-! Positive subunit Kahane comparison for continuum field chaos. -/

/-- Kahane's comparison for concave powers `0 < p < 1` of continuum field chaos. -/
theorem kahane_field_power_concave
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [MeasurableSpace S]
    (PX : Measure ΩX) (PY : Measure ΩY) (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField PX Φ) (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
    (ν : Measure S) [IsFiniteMeasure ν] (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ p : ℝ) (hp : 0 < p ∧ p < 1)
    (hcov : ∀ᵐ q ∂ν.prod ν,
      ∫ ω, Φ ω q.1 * Φ ω q.2 ∂PX ≤ ∫ ω, Ψ ω q.1 * Ψ ω q.2 ∂PY)
    (hdiag : ∀ᵐ x ∂ν,
      ∫ ω, Φ ω x ^ 2 ∂PX ≤ ∫ ω, Ψ ω x ^ 2 ∂PY) :
    ∫⁻ ω, DOZZ.fieldChaosMass PX Φ ν h γ ω ^ p ∂PX ≥
      ∫⁻ ω, DOZZ.fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY := by
  classical
  have hPXzero := hΦ.2 0 (fun i : Fin 0 => Fin.elim0 i)
  have hPYzero := hΨ.2 0 Fin.elim0
  let : IsProbabilityMeasure PX := hPXzero.1
  let : IsProbabilityMeasure PY := hPYzero.1
  by_cases hνzero : ν = 0
  · have hmassX (ω : ΩX) : DOZZ.fieldChaosMass PX Φ ν h γ ω = 0 := by
      simp [DOZZ.fieldChaosMass, hνzero]
    have hmassY (ω : ΩY) : DOZZ.fieldChaosMass PY Ψ ν h γ ω = 0 := by
      simp [DOZZ.fieldChaosMass, hνzero]
    simp [hmassX, hmassY, ENNReal.zero_rpow_of_pos hp.1,
      hPXzero.1.measure_univ, hPYzero.1.measure_univ]
  let νf : FiniteMeasure S := ⟨ν, inferInstance⟩
  have hνf : νf ≠ 0 := by
    intro hzero
    apply hνzero
    simpa [νf] using congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) hzero
  let : Nonempty S := by
    obtain ⟨x, _⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.mpr hνzero)
    exact ⟨x⟩
  let ρ : Measure S := νf.normalize
  have hρprob : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  let : IsProbabilityMeasure ρ := hρprob
  by_cases hαzero : (∫ x, (h x : ℝ) ∂ρ) = 0
  · simp [show ν = (νf : Measure S) by rfl, centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral
      PX Φ νf h hh hhb γ (by assumption), centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral
        PY Ψ νf h hh hhb γ (by assumption),
      ENNReal.zero_rpow_of_pos hp.1, hPXzero.1.measure_univ,
      hPYzero.1.measure_univ]
  have hαpos := lt_of_le_of_ne (integral_nonneg_of_ae (ae_of_all _ fun x => NNReal.coe_nonneg _)) (Ne.symm hαzero)
  have hdiag' : ∀ᵐ x ∂(νf : Measure S),
      DOZZ.gaussianVariance PX (fun ω => Φ ω x) ≤
        DOZZ.gaussianVariance PY (fun ω => Ψ ω x) := by
    filter_upwards [hdiag] with x hx
    simpa [DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two] using hx
  let MX : ΩX → ℝ≥0∞ := fun ω => DOZZ.fieldChaosMass PX Φ ν h γ ω
  let MY : ΩY → ℝ≥0∞ := fun ω => DOZZ.fieldChaosMass PY Ψ ν h γ ω
  let mX : ΩX → ℝ := fun ω => if (MX ω).toReal = 0 then 1 else (MX ω).toReal
  let mY : ΩY → ℝ := fun ω => if (MY ω).toReal = 0 then 1 else (MY ω).toReal
  have hmassMeasX := centeredGaussianField_fieldChaosMass_measurable PX Φ hΦ ν h hh γ
  have hmassMeasY := centeredGaussianField_fieldChaosMass_measurable PY Ψ hΨ ν h hh γ
  have hmXMeas : Measurable mX := by
    apply Measurable.ite
      (measurableSet_eq_fun hmassMeasX.ennreal_toReal measurable_const)
    · exact measurable_const
    · exact hmassMeasX.ennreal_toReal
  have hmYMeas : Measurable mY := by
    apply Measurable.ite
      (measurableSet_eq_fun hmassMeasY.ennreal_toReal measurable_const)
    · exact measurable_const
    · exact hmassMeasY.ennreal_toReal
  have hmX : ∀ ω, 0 < mX ω := by
    intro ω
    dsimp [mX]
    split_ifs with hz
    · norm_num
    · positivity
  have hmY : ∀ ω, 0 < mY ω := by
    intro ω
    dsimp [mY]
    split_ifs with hz
    · norm_num
    · positivity
  have hmX0 : ∀ ω, 0 ≤ mX ω := fun ω => (hmX ω).le
  have hmY0 : ∀ ω, 0 ≤ mY ω := fun ω => (hmY ω).le
  have hmassEqX : ∀ᵐ ω ∂PX, MX ω = ENNReal.ofReal (mX ω) := fieldChaosMass_eq_ofReal_modified_toReal_ae
      PX Φ hΦ νf hνf h hh hhb γ (by assumption)
  have hmassEqY : ∀ᵐ ω ∂PY, MY ω = ENNReal.ofReal (mY ω) := by
    exact fieldChaosMass_eq_ofReal_modified_toReal_ae
      PY Ψ hΨ νf hνf h hh hhb γ (by assumption)
  have htoRealEqX : ∀ᵐ ω ∂PX, (MX ω).toReal = mX ω := by
    filter_upwards [hmassEqX] with ω hω
    rw [hω, ENNReal.toReal_ofReal (le_of_lt (hmX ω))]
  have htoRealEqY : ∀ᵐ ω ∂PY, (MY ω).toReal = mY ω := by
    filter_upwards [hmassEqY] with ω hω
    rw [hω, ENNReal.toReal_ofReal (le_of_lt (hmY ω))]
  have hLap (s : ℝ) (hs : 0 ≤ s) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(s * mX ω))) ∂PX ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-(s * mY ω))) ∂PY := by
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-(s * (MX ω).toReal))) ∂PX := by
        apply lintegral_congr_ae
        filter_upwards [htoRealEqX] with ω hω
        rw [hω]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(s * (MY ω).toReal))) ∂PY := by
        simpa [νf, MX, MY] using
          kahane_field_laplace_of_nonzero_finite_measure_eq
            PX PY Φ Ψ hΦ hΨ νf hνf h hh hhb γ s hs (by
              filter_upwards [hcov] with xy hxy
              simpa [DOZZ.gaussianCovariance] using hxy) hdiag'
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [htoRealEqY] with ω hω
    rw [hω]
  let c := (∫ t in Ioi 0, Real.rpowIntegrand₀₁ p t 1 ∂volume)⁻¹
  have hcpos := inv_pos.mpr (Real.integral_rpowIntegrand₀₁_one_pos ⟨hp.1, hp.2⟩)
  let νt := volume.restrict (Ioi (0 : ℝ))
  let fX : ΩX → ℝ → ℝ≥0∞ := fun ω t =>
    ENNReal.ofReal (Real.rpowIntegrand₀₁ p t (mX ω))
  let fY : ΩY → ℝ → ℝ≥0∞ := fun ω t =>
    ENNReal.ofReal (Real.rpowIntegrand₀₁ p t (mY ω))
  have hfX : AEMeasurable (Function.uncurry fX) (PX.prod νt) := by
    have hkernel : Measurable (fun z : ℝ × ℝ =>
        Real.rpowIntegrand₀₁ p z.1 z.2) := by
      unfold Real.rpowIntegrand₀₁
      fun_prop
    exact (hkernel.comp_aemeasurable (measurable_snd.aemeasurable.prodMk hmXMeas.aemeasurable.comp_fst)).ennreal_ofReal
  have hpointX (ω : ΩX) :
      ENNReal.rpow (ENNReal.ofReal (mX ω)) p =
        ENNReal.ofReal c * ∫⁻ t, fX ω t ∂νt := by
    change ENNReal.ofReal (mX ω) ^ p = _
    rw [ENNReal.ofReal_rpow_of_pos (hmX ω)]
    have hkernelNonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (Real.rpowIntegrand₀₁ p · (mX ω)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpowIntegrand₀₁_nonneg hp.1 (le_of_lt ht) (hmX0 ω)
    have hkernelL := ofReal_integral_eq_lintegral_ofReal (Real.integrableOn_rpowIntegrand₀₁_Ioi ⟨hp.1, hp.2⟩ (hmX0 ω)) hkernelNonneg
    conv_lhs => rhs; equals c *
      ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ p t (mX ω) ∂volume =>
      simpa [c] using Real.rpow_eq_const_mul_integral
        ⟨hp.1, hp.2⟩ (hmX0 ω)
    rw [ENNReal.ofReal_mul hcpos.le, hkernelL]
  have hpointY (ω : ΩY) :
      ENNReal.rpow (ENNReal.ofReal (mY ω)) p =
        ENNReal.ofReal c * ∫⁻ t, fY ω t ∂νt := by
    change ENNReal.ofReal (mY ω) ^ p = _
    rw [ENNReal.ofReal_rpow_of_pos (hmY ω)]
    conv_lhs => rhs; equals c *
      ∫ t in Ioi 0, Real.rpowIntegrand₀₁ p t (mY ω) ∂volume =>
      simpa [c] using Real.rpow_eq_const_mul_integral
        ⟨hp.1, hp.2⟩ (hmY0 ω)
    rw [ENNReal.ofReal_mul hcpos.le, ofReal_integral_eq_lintegral_ofReal (Real.integrableOn_rpowIntegrand₀₁_Ioi ⟨hp.1, hp.2⟩ (hmY0 ω)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpowIntegrand₀₁_nonneg hp.1 (le_of_lt ht) (hmY0 ω))]
  have hRepY :
      ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (mY ω)) p ∂PY =
        ENNReal.ofReal c *
          ∫⁻ t in Ioi 0, ∫⁻ ω, fY ω t ∂PY ∂volume := by
    trans ENNReal.ofReal c * ∫⁻ ω, ∫⁻ t, fY ω t ∂νt ∂PY
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      exact ae_of_all PY hpointY
    congr 1
    apply lintegral_lintegral_swap
    have hkernel : Measurable (fun z : ℝ × ℝ =>
        Real.rpowIntegrand₀₁ p z.1 z.2) := by
      unfold Real.rpowIntegrand₀₁
      fun_prop
    exact (hkernel.comp_aemeasurable (measurable_snd.aemeasurable.prodMk hmYMeas.aemeasurable.comp_fst)).ennreal_ofReal
  have hkernelOrder (t : ℝ) (ht : 0 < t) :
      ∫⁻ ω, fY ω t ∂PY ≤ ∫⁻ ω, fX ω t ∂PX := by
    have hkernelEqX (ω : ΩX) : Real.rpowIntegrand₀₁ p t (mX ω) =
        t ^ (p - 1) * (mX ω / (t + mX ω)) := by
      rw [Real.rpowIntegrand₀₁_eq_pow_div ⟨hp.1, hp.2⟩ ht.le (hmX0 ω)]
      ring
    have hkernelEqY (ω : ΩY) : Real.rpowIntegrand₀₁ p t (mY ω) =
        t ^ (p - 1) * (mY ω / (t + mY ω)) := by
      rw [Real.rpowIntegrand₀₁_eq_pow_div ⟨hp.1, hp.2⟩ ht.le (hmY0 ω)]
      ring
    have hkerIntX : Integrable (fun ω => Real.rpowIntegrand₀₁ p t (mX ω)) PX := by
      conv_lhs => equals fun ω => t ^ (p - 1) * (mX ω / (t + mX ω)) =>
        funext ω
        exact hkernelEqX ω
      exact ((resolvent_fraction_integrable PX mX hmXMeas.aemeasurable hmX0 t ht).const_mul (t ^ (p - 1))).congr
        (Filter.Eventually.of_forall fun ω => by ring)
    have hkerIntY : Integrable (fun ω => Real.rpowIntegrand₀₁ p t (mY ω)) PY := by
      conv_lhs => equals fun ω => t ^ (p - 1) * (mY ω / (t + mY ω)) =>
        funext ω
        exact hkernelEqY ω
      exact ((resolvent_fraction_integrable PY mY hmYMeas.aemeasurable hmY0 t ht).const_mul (t ^ (p - 1))).congr
        (Filter.Eventually.of_forall fun ω => by ring)
    have hkerReal :
        ∫ ω, Real.rpowIntegrand₀₁ p t (mY ω) ∂PY ≤
          ∫ ω, Real.rpowIntegrand₀₁ p t (mX ω) ∂PX := by
      conv_rhs => arg 2; equals fun ω => t ^ (p - 1) * (mX ω / (t + mX ω)) =>
        funext ω
        exact hkernelEqX ω
      conv_lhs => rhs; equals fun ω => t ^ (p - 1) * (mY ω / (t + mY ω)) =>
        funext ω
        exact hkernelEqY ω
      rw [integral_const_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (laplace_order_fraction_expectation PX PY mX mY
        hmXMeas.aemeasurable hmYMeas.aemeasurable hmX0 hmY0 hLap t ht) (Real.rpow_nonneg (le_of_lt ht) _)
    have hlinX := ofReal_integral_eq_lintegral_ofReal hkerIntX
      (Filter.Eventually.of_forall (fun ω => Real.rpowIntegrand₀₁_nonneg hp.1 ht.le (hmX0 ω)))
    have hlinY := ofReal_integral_eq_lintegral_ofReal hkerIntY
      (Filter.Eventually.of_forall (fun ω => Real.rpowIntegrand₀₁_nonneg hp.1 ht.le (hmY0 ω)))
    rw [← hlinY, ← hlinX]
    exact ENNReal.ofReal_le_ofReal hkerReal
  have hmassPowerX :
      ∫⁻ ω, MX ω ^ p ∂PX = ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (mX ω)) p ∂PX := by
    apply lintegral_congr_ae
    filter_upwards [hmassEqX] with ω hω
    rw [hω]
    rfl
  have hmassPowerY :
      ∫⁻ ω, MY ω ^ p ∂PY = ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (mY ω)) p ∂PY := by
    apply lintegral_congr_ae
    filter_upwards [hmassEqY] with ω hω
    rw [hω]
    rfl
  calc
    _ = ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (mX ω)) p ∂PX := hmassPowerX
    _ = ENNReal.ofReal c *
          ∫⁻ t in Ioi 0, ∫⁻ ω, fX ω t ∂PX ∂volume := by
            trans ENNReal.ofReal c * ∫⁻ ω, ∫⁻ t, fX ω t ∂νt ∂PX
            · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              apply lintegral_congr_ae
              exact ae_of_all PX hpointX
            congr 1
            exact lintegral_lintegral_swap hfX
    _ ≥ ENNReal.ofReal c *
          ∫⁻ t in Ioi 0, ∫⁻ ω, fY ω t ∂PY ∂volume :=
        mul_le_mul_of_nonneg_left (by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hkernelOrder t ht) (by positivity)
    _ = ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (mY ω)) p ∂PY := hRepY.symm
    _ = _ := hmassPowerY.symm

/-! Adding a common independent Gaussian scalar to a measurable Gaussian field. -/

/-- A common independent Gaussian scalar preserves jointly measurable Gaussian fields. -/
theorem independent_common_scalar_add_isCenteredGaussianField
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ) (c : ℝ) :
    DOZZ.IsCenteredGaussianField (P.prod (gaussianReal 0 1))
      (fun ω x => Φ ω.1 x + c * ω.2) := by
  constructor
  · exact (hΦ.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).add (measurable_const.mul (measurable_snd.comp measurable_fst))
  · intro n x
    exact independent_common_scalar_add_isCenteredJointlyGaussian
      P _ (hΦ.2 n x) c

/-- The common scalar adds its variance to every field covariance. -/
theorem gaussianCovariance_field_independent_common_scalar_add
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (c : ℝ) (x y : S) :
    DOZZ.gaussianCovariance (P.prod (gaussianReal 0 1))
      (fun ω => Φ ω.1 x + c * ω.2) (fun ω => Φ ω.1 y + c * ω.2) =
        DOZZ.gaussianCovariance P (fun ω => Φ ω x) (fun ω => Φ ω y) + c ^ 2 := by
  let xy : Fin 2 → S := fun i => if i = 0 then x else y
  simpa [xy] using gaussianCovariance_independent_common_scalar_add
    P _ (hΦ.2 2 xy) c 0 1

/-- The common Gaussian scalar multiplies the continuum mass by one Wick exponential. -/
theorem fieldChaosMass_independent_common_scalar_factor
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : Measure S) (h : S → ℝ≥0) (γ c : ℝ) (ω : Ω) (z : ℝ) :
    DOZZ.fieldChaosMass (P.prod (gaussianReal 0 1))
        (fun ω x => Φ ω.1 x + c * ω.2) ν h γ (ω, z) =
      ENNReal.ofReal (Real.exp (γ * c * z - γ ^ 2 / 2 * c ^ 2)) *
        DOZZ.fieldChaosMass P Φ ν h γ ω := by
  have hvar (x : S) :
      (∫ u : Ω × ℝ, (Φ u.1 x + c * u.2) ^ 2 ∂P.prod (gaussianReal 0 1)) =
        (∫ u, Φ u x ^ 2 ∂P) + c ^ 2 := by
    simpa [DOZZ.gaussianCovariance, pow_two] using
      gaussianCovariance_field_independent_common_scalar_add P Φ hΦ c x x
  unfold DOZZ.fieldChaosMass
  have hpoint (x : S) :
      (h x : ℝ≥0∞) * ENNReal.ofReal (Real.exp (γ * (Φ ω x + c * z) - γ ^ 2 / 2 *
        ∫ u : Ω × ℝ, (Φ u.1 x + c * u.2) ^ 2 ∂P.prod (gaussianReal 0 1))) =
      ENNReal.ofReal (Real.exp (γ * c * z - γ ^ 2 / 2 * c ^ 2)) *
        (h x * ENNReal.ofReal (Real.exp
          (γ * Φ ω x - γ ^ 2 / 2 * ∫ u, Φ u x ^ 2 ∂P))) := by
    rw [hvar]
    conv_lhs => arg 2; arg 1; arg 1; equals (γ * c * z - γ ^ 2 / 2 * c ^ 2) +
      (γ * Φ ω x - γ ^ 2 / 2 * ∫ u, Φ u x ^ 2 ∂P) =>
      ring
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ac_rfl
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  exact ae_of_all _ hpoint

/-- The common Gaussian scalar contributes the usual exponential factor to every field moment. -/
theorem fieldChaosMoment_independent_common_scalar_factor
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : Measure S) [IsFiniteMeasure ν] (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ b : ℝ≥0, ∀ x, h x ≤ b) (γ c p : ℝ) :
    (∫⁻ ω, DOZZ.fieldChaosMass (P.prod (gaussianReal 0 1))
        (fun ω x => Φ ω.1 x + c * ω.2) ν h γ ω ^ p ∂P.prod (gaussianReal 0 1)) =
      ENNReal.ofReal (Real.exp (γ ^ 2 * c ^ 2 / 2 * (p ^ 2 - p))) *
        ∫⁻ ω, DOZZ.fieldChaosMass P Φ ν h γ ω ^ p ∂P := by
  classical
  let : IsProbabilityMeasure P := (hΦ.2 0 Fin.elim0).1
  let Q : Measure ℝ := gaussianReal 0 1
  let M : Ω → ℝ≥0∞ := fun ω => DOZZ.fieldChaosMass P Φ ν h γ ω
  let G : ℝ → ℝ := fun z => Real.exp (γ * c * z - γ ^ 2 / 2 * c ^ 2)
  let F : Ω → ℝ≥0∞ := (M · ^ p)
  let H : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (G z) ^ p
  have hFmeas : AEMeasurable F P :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (centeredGaussianField_fieldChaosMass_measurable P Φ hΦ ν h hh γ).aemeasurable
  have hmassFinite : ∀ᵐ ω ∂P, M ω ≠ ∞ := by
    by_cases hνzero : ν = 0
    · simp [M, DOZZ.fieldChaosMass, hνzero]
    · let : Nonempty S := by
        obtain ⟨x, _⟩ := nonempty_of_measure_ne_zero
          (Measure.measure_univ_ne_zero.mpr hνzero)
        exact ⟨x⟩
      exact centeredGaussianField_fieldChaosMass_ne_top_ae P Φ hΦ
        ⟨ν, inferInstance⟩ h hh hhb γ
  have hGmeas : Measurable G := by
    fun_prop
  have hGpositive (z : ℝ) : 0 < G z := Real.exp_pos _
  have hGpow (z : ℝ) : G z ^ p =
      Real.exp ((p * γ * c) * z - p * (γ ^ 2 / 2 * c ^ 2)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hGmean : (∫ z, G z ^ p ∂Q) =
      Real.exp (γ ^ 2 * c ^ 2 / 2 * (p ^ 2 - p)) := by
    trans Real.exp (-(p * (γ ^ 2 / 2 * c ^ 2))) *
      ∫ z, Real.exp ((p * γ * c) * z) ∂Q
    · calc
        _ = ∫ z, Real.exp (-(p * (γ ^ 2 / 2 * c ^ 2))) *
              Real.exp ((p * γ * c) * z) ∂Q := by
                congr 1
                funext z
                rw [hGpow, ← Real.exp_add]
                congr 1
                ring
        _ = _ := integral_const_mul _ _
    conv_lhs => arg 2; equals Real.exp ((p * γ * c) ^ 2 / 2) =>
      trans mgf id Q (p * γ * c)
      · exact rfl
      rw [mgf_id_gaussianReal]
      simp
    rw [← Real.exp_add]
    congr 1
    ring
  have hHintegral : (∫⁻ z, H z ∂Q) =
      ENNReal.ofReal (Real.exp (γ ^ 2 * c ^ 2 / 2 * (p ^ 2 - p))) := by
    conv_lhs => arg 2; equals fun z => ENNReal.ofReal (G z ^ p) =>
      funext z
      dsimp [H]
      exact ENNReal.ofReal_rpow_of_pos (hGpositive z)
    rw [← ofReal_integral_eq_lintegral_ofReal (by
      have hrepr : (G · ^ p) = fun z =>
          Real.exp (-(p * (γ ^ 2 / 2 * c ^ 2))) * Real.exp ((p * γ * c) * z) := by
        funext z
        rw [hGpow, ← Real.exp_add]
        congr 1
        ring
      exact hrepr ▸ (integrable_exp_mul_gaussianReal _).const_mul _) (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (le_of_lt (hGpositive z)) p), hGmean]
  have hfactor : ∀ᵐ u ∂P.prod Q,
      DOZZ.fieldChaosMass (P.prod Q) (fun ω x => Φ ω.1 x + c * ω.2) ν h γ u ^ p =
        F u.1 * H u.2 := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hmassFinite] with u hu
    rw [fieldChaosMass_independent_common_scalar_factor P Φ hΦ ν h γ c u.1 u.2]
    rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hu]
    exact mul_comm _ _
  rw [lintegral_congr_ae hfactor, lintegral_prod_mul hFmeas (by fun_prop), hHintegral]; ac_rfl

/-! The common Gaussian scalar constant trick for concave continuum moments. -/

/-- Continuum constant trick for concave powers `0 < p < 1`. -/
theorem kahane_field_constant_trick_concave
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [MeasurableSpace S]
    (PX : Measure ΩX) (PY : Measure ΩY) (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : IsCenteredGaussianField PX Φ) (hΨ : IsCenteredGaussianField PY Ψ)
    (ν : Measure S) [IsFiniteMeasure ν] (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ C p : ℝ) (hC : 0 ≤ C)
    (hp : 0 < p ∧ p < 1)
    (hcov : ∀ᵐ q ∂ν.prod ν,
      |(∫ ω, Φ ω q.1 * Φ ω q.2 ∂PX) -
        (∫ ω, Ψ ω q.1 * Ψ ω q.2 ∂PY)| ≤ C)
    (hdiag : ∀ᵐ x ∂ν,
      |(∫ ω, Φ ω x ^ 2 ∂PX) - (∫ ω, Ψ ω x ^ 2 ∂PY)| ≤ C) :
    ENNReal.ofReal (Real.exp (-(γ ^ 2 * C / 2 * (p - p ^ 2)))) *
        (∫⁻ ω, fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY) ≤
          ∫⁻ ω, fieldChaosMass PX Φ ν h γ ω ^ p ∂PX ∧
      (∫⁻ ω, fieldChaosMass PX Φ ν h γ ω ^ p ∂PX) ≤
        ENNReal.ofReal (Real.exp (γ ^ 2 * C / 2 * (p - p ^ 2))) *
          (∫⁻ ω, fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY) := by
  classical
  let c := Real.sqrt C
  let A := γ ^ 2 * C / 2 * (p - p ^ 2)
  let K := ENNReal.ofReal (Real.exp A)
  let L := ENNReal.ofReal (Real.exp (-A))
  let Φc : ΩX × ℝ → S → ℝ := fun ω x => Φ ω.1 x + c * ω.2
  let Ψc : ΩY × ℝ → S → ℝ := fun ω x => Ψ ω.1 x + c * ω.2
  have hc : c ^ 2 = C := Real.sq_sqrt hC
  have hΦc := independent_common_scalar_add_isCenteredGaussianField PX Φ hΦ c
  have hΨc := independent_common_scalar_add_isCenteredGaussianField PY Ψ hΨ c
  have hcovΦc (x y : S) :
      (∫ ω : ΩX × ℝ, Φc ω x * Φc ω y ∂PX.prod (gaussianReal 0 1)) =
        (∫ ω, Φ ω x * Φ ω y ∂PX) + C := by
    simpa [DOZZ.gaussianCovariance, Φc, hc] using
      gaussianCovariance_field_independent_common_scalar_add PX Φ hΦ c x y
  have hcovΨc (x y : S) :
      (∫ ω : ΩY × ℝ, Ψc ω x * Ψc ω y ∂PY.prod (gaussianReal 0 1)) =
        (∫ ω, Ψ ω x * Ψ ω y ∂PY) + C := by
    simpa [DOZZ.gaussianCovariance, Ψc, hc] using
      gaussianCovariance_field_independent_common_scalar_add PY Ψ hΨ c x y
  have hcovXYc : ∀ᵐ xy ∂ν.prod ν,
      (∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂PX) ≤
        ∫ ω, Ψc ω xy.1 * Ψc ω xy.2 ∂PY.prod (gaussianReal 0 1) := by
    filter_upwards [hcov] with xy hxy
    rw [hcovΨc]
    linarith [(abs_le.mp hxy).2]
  have hXY := kahane_field_power_concave PX (PY.prod (gaussianReal 0 1)) Φ Ψc hΦ hΨc
    ν h hh hhb γ p hp hcovXYc (by
      filter_upwards [hdiag] with x hx
      simp only [pow_two] at hx ⊢
      rw [hcovΨc]
      linarith [(abs_le.mp hx).2])
  have hYX := kahane_field_power_concave PY (PX.prod (gaussianReal 0 1)) Ψ Φc hΨ hΦc
    ν h hh hhb γ p hp (by
      filter_upwards [hcov] with xy hxy
      rw [hcovΦc]
      linarith [(abs_le.mp hxy).1]) (by
      filter_upwards [hdiag] with x hx
      simp only [pow_two] at hx ⊢
      rw [hcovΦc]
      linarith [(abs_le.mp hx).1])
  conv at hXY => rhs; equals L * ∫⁻ ω, fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY =>
    have h := fieldChaosMoment_independent_common_scalar_factor PY Ψ hΨ ν h hh hhb γ c p
    have hA : γ ^ 2 * c ^ 2 / 2 * (p ^ 2 - p) = -A := by simp [A, hc]; ring
    simpa only [hA] using h
  conv at hYX => rhs; equals L * ∫⁻ ω, fieldChaosMass PX Φ ν h γ ω ^ p ∂PX =>
    have h := fieldChaosMoment_independent_common_scalar_factor PX Φ hΦ ν h hh hhb γ c p
    have hA : γ ^ 2 * c ^ 2 / 2 * (p ^ 2 - p) = -A := by simp [A, hc]; ring
    simpa only [hA] using h
  constructor
  · exact hXY
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hYX (by positivity))
    rw [← mul_assoc, show K * L = 1 by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      simp]; simp

end DOZZ.Proofs
