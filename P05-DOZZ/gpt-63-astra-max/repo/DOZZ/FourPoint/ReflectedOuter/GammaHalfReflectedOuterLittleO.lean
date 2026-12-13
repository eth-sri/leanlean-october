/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Reflected.FirstOrderFreezing

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal

/-! # Rooting inside the deleted disk retains a supercritical freezing annulus -/

/-- A root closer to zero than the integration point adds a full first charge, up to a
constant independent of either point. The strict separation excludes the totalized diagonal. -/
theorem reflected_rootDensity_charge_lower (γ : ℝ) (u x : ℂ) (hx : 0 < ‖x‖)
    (hu : ‖u‖ < ‖x‖) :
    ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)) *
      ENNReal.ofReal ((normPlus x / ‖x‖) ^ (γ * γ)) ≤
        ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x)) := by
  have hd : 0 < ‖u - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro he
    rw [he] at hu
    exact lt_irrefl _ hu))
  have hp : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hn : ‖u - x‖ ≤ 2 * ‖x‖ := (norm_sub_le u x).trans (by linarith)
  have hl := Real.log_le_log hd hn
  rw [Real.log_mul (by norm_num) hx.ne'] at hl
  have hpu : 0 ≤ Real.log (normPlus u) := Real.log_nonneg (le_max_left _ _)
  have hg : Real.log (normPlus x) - Real.log ‖x‖ - Real.log 2 ≤ gffKernel u x := by
    unfold gffKernel
    linarith only [hl, hpu]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_def_of_pos (div_pos hp hx), Real.log_div hp.ne' hx.ne', ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- The retained rooted zero mass bounds the local annular mass at charge `α₁+γ/2`. -/
theorem reflected_retainedZero_rooted_freezing_lower (γ α₁ α₂ α₃ r : ℝ)
    (μ : Measure ℂ) (u : ℂ) (hr : 0 < r) (hu : ‖u‖ ≤ r) :
    ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2) *
      ((1 / 2) ^ (γ ^ 2 / 2) * 2 ^ (-|γ * α₂|))) *
      freezingAnnulusMassLocal γ (α₁ + γ / 2) μ 0 r (1 / 2) ≤
        reflectedRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u μ) := by
  let E : Set ℂ := {x | r < ‖x‖ ∧ ‖x‖ < 1 / 2}
  let D : Set ℂ := {x | r ≤ ‖x‖}
  let d : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x))
  let c : ℝ := Real.exp (-γ ^ 2 * Real.log 2) *
    ((1 / 2) ^ (γ ^ 2 / 2) * 2 ^ (-|γ * α₂|))
  have hE : MeasurableSet E := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hD : MeasurableSet D := (isClosed_le continuous_const continuous_norm).measurableSet
  have hd : Measurable d := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_pointRootPotential.comp
      (measurable_const.prodMk measurable_id))).exp
  have hpoint (x : ℂ) (hx : x ∈ E) :
      ENNReal.ofReal c * ENNReal.ofReal (‖x‖ ^ (-(γ * (α₁ + γ / 2)))) ≤
        d x * coulombWeight γ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ x := by
    have hn : 0 < ‖x‖ := hr.trans hx.1
    have hx0 : x ≠ 0 := norm_pos_iff.mp hn
    have hx1 : x ≠ 1 := by
      intro he
      have hh := hx.2
      rw [he, norm_one] at hh
      norm_num at hh
    have hbase := reflected_outer_annular_kernel_lower γ (α₁ + γ) α₂ α₃ 0 x hn hx.2
      (by simp only [norm_zero]; positivity)
    rw [show α₁ + γ - γ / 2 = α₁ + γ / 2 by ring] at hbase
    calc
      _ = ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)) *
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ (γ ^ 2 / 2) * (2 : ℝ) ^ (-|γ * α₂|)) *
            ENNReal.ofReal (‖x‖ ^ (-(γ * (α₁ + γ / 2))))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ ≤ ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)) *
          coulombWeight γ ![-γ / 2, α₁ + γ, α₂] ![0, 0, 1] α₃ x := mul_le_mul' le_rfl (by
            rw [gammaHalfKernel_coulombWeight γ _ α₂ α₃ 0 x hx0 hx0 hx1,
              ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal hbase)
      _ = (ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)) *
          ENNReal.ofReal ((normPlus x / ‖x‖) ^ (γ * γ))) *
            coulombWeight γ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ x := by
        rw [mul_assoc, reflected_coulombWeight_charge_shift γ γ α₁ α₂ α₃ 0 x hx0]
      _ ≤ _ := mul_le_mul' (reflected_rootDensity_charge_lower γ u x hn (hu.trans_lt hx.1)) le_rfl
  conv_lhs => rhs; equals ∫⁻ x in E, ENNReal.ofReal (‖x‖ ^ (-(γ * (α₁ + γ / 2)))) ∂μ =>
    simp [freezingAnnulusMassLocal, sub_zero, E]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (setLIntegral_mono' hE hpoint) ?_
  refine le_of_le_of_eq (lintegral_mono' (Measure.restrict_mono (fun _ hx => hx.1.le) le_rfl) (fun _ => le_rfl)) ?_
  unfold reflectedRetainedZeroMass gmcRootedMeasure
  rw [restrict_withDensity hD, coulombMass_eq_lintegral_coulombWeight,
    lintegral_withDensity_eq_lintegral_mul _ hd (measurable_coulombWeight _ _ _ _)]
  rfl

/-! # Uniform rooted inverse moments at the freezing rate -/

/-! # The deleted-disk error at the reflected freezing power -/

/-- Near zero the unperturbed kernel has radial power `κ-2`. -/
theorem reflected_zero_kernel_local_upper (γ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ)
    (x : ℂ) (hx : ‖x‖ < 1 / 2) :
    gammaHalfKernel γ α₁ α₂ α₃ 0 x ≤
      (2 : ℝ) ^ |γ * α₂| * ‖x‖ ^ (γ * (Q γ - α₁) - 2) := by
  by_cases hx0 : x = 0
  · subst x
    have hk : γ ^ 2 / 2 ≠ 0 := (div_pos (sq_pos_of_pos hγ) (by norm_num)).ne'
    simp only [gammaHalfKernel, sub_zero, norm_zero, Real.zero_rpow hk, zero_mul, zero_div]
    positivity
  have hn := norm_pos_iff.mpr hx0
  have hd1 : (2 : ℝ)⁻¹ ≤ ‖x - 1‖ := by
    have hh := norm_sub_norm_le 1 x
    rw [norm_one, norm_sub_rev] at hh
    norm_num at hh ⊢
    linarith only [hh, hx]
  have hd := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2⁻¹) hd1
  rw [reflected_zero_kernel_weight γ α₁ α₂ α₃ x hx0 (sub_ne_zero.mp (norm_pos_iff.mp hd))]
  unfold normPlus
  rw [max_eq_left (by linarith : ‖x‖ ≤ 1), Real.one_rpow, div_eq_mul_inv, one_mul, mul_inv,
    ← Real.rpow_neg hn.le, ← Real.rpow_neg hd.le]
  conv_lhs => lhs; rhs; equals γ * (Q γ - α₁) - 2 =>
    unfold Q
    field_simp
    ring
  have hb := coulombWeight_rpow_le (L := 2) (by norm_num) hd1 (by
    have hh := norm_sub_le x 1
    rw [norm_one] at hh
    linarith only [hh, hx]) (-γ * α₂)
  refine (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn.le _)).trans_eq (mul_comm _ _)
  grind

/-- Rooting and the local freezing estimate give the full deleted-disk power `κ+δ`. -/
theorem reflected_deleted_disk_weight_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hα₁ : α₁ < Q γ)
    (hreflect : Q γ - α₁ < γ / 2) (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ r : ℝ, 0 < r → r < ε₀ →
      (∫⁻ ω, (∫⁻ x in Metric.ball 0 r,
          ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂M ω) *
        reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^
          (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1)) ∂P) ≤
      ENNReal.ofReal (C * r ^
        (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2)) := by
  /- Uniformly for roots inside the deleted disk, the inverse moment of the actual retained
zero mass has the local freezing power. No restriction on `ξ` enters this estimate. -/
  have reflected_retainedZero_rooted_inverse_freezing :
      ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ r : ℝ, 0 < r → r < ε₀ →
        ∀ u : ℂ, ‖u‖ ≤ r →
          (∫⁻ ω, (reflectedRetainedZeroMass γ α₁ α₂ α₃ r
            (gmcRootedMeasure γ u (M ω))) ^
              (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1)) ∂P) ≤
            ENNReal.ofReal (C * r ^ ((α₁ + γ / 2 - Q γ) ^ 2 / 2)) := by
    let q := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1
    let c := Real.exp (-γ ^ 2 * Real.log 2) *
      ((1 / 2) ^ (γ ^ 2 / 2) * (2 : ℝ) ^ (-|γ * α₂|))
    have hc : 0 < c := by positivity
    obtain ⟨C, ε₀, hC, hε₀, hb⟩ := reflected_freezing_local_input
      P X M γ α₁ α₂ α₃ hγ hγ₂ hα₁ hreflect hs hX hM
    refine ⟨c ^ (-q) * C, ε₀, mul_pos (Real.rpow_pos_of_pos hc _) hC, hε₀, ?_⟩
    intro r hr hr₀ u hu
    have hlow (ω : Ω) := reflected_retainedZero_rooted_freezing_lower γ α₁ α₂ α₃ r (M ω) u hr hu
    have hpoint (ω : Ω) :
        reflectedRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u (M ω)) ^ (-q) ≤
          ENNReal.ofReal (c ^ (-q)) * freezingAnnulusMassLocal γ (α₁ + γ / 2) (M ω) 0 r (1 / 2) ^ (-q) := by
      have h := ennreal_rpow_antitone_of_nonpos (hlow ω) (neg_nonpos.mpr (reflected_freezing_margins γ α₁ α₂ α₃ hγ hα₁ hreflect hs).2.1.le)
      rw [ennreal_mul_rpow_of_ne_zero_ne_top _ _ (ENNReal.ofReal_pos.mpr hc).ne'
        ENNReal.ofReal_ne_top, ENNReal.ofReal_rpow_of_pos hc] at h
      exact h
    refine le_trans (lintegral_mono hpoint) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_of_le_of_eq (mul_le_mul' le_rfl (hb r hr hr₀)) ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hc _).le]
    congr 1
    ring
  let q : ℝ := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1
  let κ : ℝ := γ * (Q γ - α₁)
  let δ : ℝ := (α₁ + γ / 2 - Q γ) ^ 2 / 2
  let w : ℝ := 2 ^ |γ * α₂|
  have hκ : 0 < κ := mul_pos hγ (sub_pos.mpr hα₁)
  have hw : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨Cr, εr, hCr, hεr, hb⟩ := reflected_retainedZero_rooted_inverse_freezing
  obtain ⟨Cd, hCd, hdb⟩ := planar_radial_ball_bound (κ - 2) (by linarith)
  refine ⟨Cr * w * Cd, min εr (1 / 2), by positivity, lt_min hεr (by norm_num), ?_⟩
  intro r hr hr₀
  have hrr : r < εr := (lt_min_iff.mp hr₀).1
  have hrh : r < 1 / 2 := (lt_min_iff.mp hr₀).2
  let B : Set ℂ := Metric.ball 0 r
  let f : ℂ → ℝ≥0∞ := B.indicator (fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x))
  let G : Measure ℂ → ℝ≥0∞ := fun μ => reflectedRetainedZeroMass γ α₁ α₂ α₃ r μ ^ (-q)
  have hB : MeasurableSet B := measurableSet_ball
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp
    (reflected_gammaHalfKernel_measurable γ α₁ α₂ α₃ 0)).indicator hB
  have hG : Measurable G := (reflected_retainedZero_measure_measurable γ α₁ α₂ α₃ r).pow_const _
  have hft : ∀ x, f x ≠ ⊤ := by
    intro x
    by_cases hx : x ∈ B
    · simp only [f, indicator_of_mem hx]; exact ENNReal.ofReal_ne_top
    · simp [f, indicator_of_notMem hx, ne_eq, ENNReal.zero_ne_top, not_false_eq_true]
  have hsp : (∫⁻ x, f x ∂gmcReferenceMeasure) ≤ ENNReal.ofReal (w * (Cd * r ^ κ)) := by
    rw [lintegral_indicator hB, gmcReferenceMeasure_restrict_unit_chart B hB (by
      intro x hx
      have hh : ‖x‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
      linarith)]
    trans ∫⁻ x in B, ENNReal.ofReal w * ENNReal.ofReal (‖x‖ ^ (κ - 2))
    · apply setLIntegral_mono' hB
      intro x hx
      rw [← ENNReal.ofReal_mul hw.le]
      apply ENNReal.ofReal_le_ofReal
      apply reflected_zero_kernel_local_upper γ α₁ α₂ α₃ hγ
      have hh : ‖x‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
      exact hh.trans hrh
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_of_le_of_eq ?_ (ENNReal.ofReal_mul hw.le).symm
    apply mul_le_mul' le_rfl
    simpa using hdb 0 r hr
  refine le_of_eq_of_le (b := ∫⁻ x, f x * (∫⁻ ω, G (gmcRootedMeasure γ x (M ω)) ∂P) ∂gmcReferenceMeasure) ?_ ?_
  · simpa only [f, lintegral_indicator hB] using
      rooted_weight_identity P X hX γ hγ hγ₂ M hM f hf hft G hG
  trans ∫⁻ x, f x * ENNReal.ofReal (Cr * r ^ δ) ∂gmcReferenceMeasure
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ B
    · apply mul_le_mul' le_rfl
      apply hb r hr hrr x
      exact (show ‖x‖ < r by simpa [B, Metric.mem_ball, dist_zero_right] using hx).le
    · simp [f, indicator_of_notMem hx, zero_mul]
  rw [lintegral_mul_const _ hf, mul_comm]
  refine le_of_le_of_eq (mul_le_mul' le_rfl hsp) ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Cr * r ^ δ)]
  have he : r ^ δ * r ^ κ = r ^ (κ + δ) := by rw [← Real.rpow_add hr, add_comm]
  grind

/-! # The deleted-disk bound for the literal inverse moment -/

/-! # The moving inverse-moment error at the relative cutoff scale -/

/-- The moving error is bounded by `‖z‖/r` times a uniform inverse moment, at the literal
outer radius `r=‖z‖^(1-ξ)`. The estimate does not impose any upper bound on `ξ`. -/
theorem reflected_outer_moving_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hp : 0 < p)
    (hα₁ : α₁ - γ / 2 < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (ξ : ℝ),
      0 < ‖z‖ ^ (1 - ξ) → ‖z‖ ^ (1 - ξ) ≤ 1 → ‖z‖ ≤ 1 →
      ‖z‖ ≤ ‖z‖ ^ (1 - ξ) / 2 →
      |gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ -
        (∫⁻ ω, (reflectedRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) (M ω)) ^ (-p) ∂P).toReal| ≤
          C * (‖z‖ / ‖z‖ ^ (1 - ξ)) := by
  obtain ⟨Cs, hCs, hsb⟩ := reflected_retainedZero_inverse_moment_uniform
    P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ p hp.le
  obtain ⟨Ct, _, htb⟩ := reflected_outerMass_inverse_moment_uniform
    P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ p hp.le
  let A := p * (1 / 4) ^ (-(p + 1))
  have hA : 0 < A := by positivity
  refine ⟨A * 4 * Cs, by positivity, ?_⟩
  intro z ξ hr hr₁ hz₁ hz
  let r := ‖z‖ ^ (1 - ξ)
  let d := 4 * (‖z‖ / r)
  let S : Ω → ℝ≥0∞ := fun ω => reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω)
  let T : Ω → ℝ≥0∞ := fun ω => gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ
  let R := (ENNReal.ofReal (A * d) * S · ^ (-p))
  have hd : 0 ≤ d := by positivity
  have hm := gmc_measure_aemeasurable_of_isGMCOf P X hX γ hγ hγ₂ M hM
  have hRb : (∫⁻ ω, R ω ∂P) ≤ ENNReal.ofReal ((A * 4 * Cs) * (‖z‖ / r)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_of_le_of_eq (mul_le_mul' le_rfl (hsb r hr₁)) ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hA.le hd)]; grind
  have hcomp : ∀ᵐ ω ∂P,
      T ω ^ (-p) ≤ S ω ^ (-p) + R ω ∧ S ω ^ (-p) ≤ T ω ^ (-p) + R ω := by
    filter_upwards [reflected_retainedZero_ae_positive_finite P X hX γ hγ hγ₂ M hM
      α₁ α₂ α₃ r hr₁ hα₁ hα₂ hα₃,
      gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
      gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1] with ω hpf h0 h1
    obtain ⟨hl, hu, hv⟩ := reflected_outerMass_relative_comparison
      γ α₁ α₂ α₃ ξ hγ hγ₂ z _ hr hz h0 h1
    exact reflected_ennreal_inverse_relative_comparison p d hp hd _ _
      hpf.1.ne' (ne_top_of_le_ne_top hpf.2.ne
        (reflected_retainedZero_le_full γ α₁ α₂ α₃ r _)) hl hu hv
  have hh := reflected_lintegral_toReal_difference_bound P (T · ^ (-p))
    (S · ^ (-p)) R (((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable hm).pow_const _) (((reflected_retainedZero_measure_measurable γ α₁ α₂ α₃ r).comp_aemeasurable hm).pow_const _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htb z ξ hz₁ hr₁)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsb r hr₁)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRb)
    (hcomp.mono fun _ h => h.1) (hcomp.mono fun _ h => h.2)
  refine le_trans hh ?_
  simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (A * 4 * Cs) * (‖z‖ / r))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hRb

/-! # The reflected outer correction on the full buffer range

Rooting the deleted disk gives `r^(κ+δ)`, and relative kernel perturbation on the retained region
gives `‖z‖/r = ‖z‖^ξ`, with `r = ‖z‖^(1-ξ)`. The inequalities `hfreeze` and `hslack` make both
rates little-o of `‖z‖^κ`. No estimate requires `ξ < 1/2`.
-/

/-- The literal outer inverse moment has the reflected little-o rate. -/
theorem _root_.DOZZ.gammaHalf_reflected_outer_littleO {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ ξ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hξ : 0 < ξ) (hξ₂ : ξ < 1)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃)
    (hα₁ : α₁ < Q γ) (hreflect : Q γ - α₁ < γ / 2)
    (hslack : γ * (Q γ - α₁) < ξ)
    (hfreeze : γ * (Q γ - α₁) <
      (1 - ξ) * (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2))
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    IsComplexLittleOAtZero (γ * (Q γ - α₁))
      (fun z : ℂ =>
        ((gammaHalfOuterMoment P M γ α₁ α₂ α₃
            ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ) z ξ -
          gammaHalfMoment P M γ α₁ α₂ α₃
            ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ) 0 : ℝ) : ℂ)) := by
  /- The inverse moment of the retained zero mass differs from the full zero moment by the
freezing power `κ+δ`, uniformly as the retained radius tends to zero. -/
  have reflected_retainedZero_deleted_moment_bound :
      ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ r : ℝ, 0 < r → r < ε₀ →
        |(∫⁻ ω, (reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω)) ^
            (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ)) ∂P).toReal -
          gammaHalfMoment P M γ α₁ α₂ α₃
            ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ) 0| ≤
          C * r ^ (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2) := by
    let p : ℝ := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
    let e : ℝ := γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2
    have hp : 0 < p := div_pos (by linarith) hγ
    obtain ⟨Cd, εd, hCd, hεd, hdb⟩ := reflected_deleted_disk_weight_bound
      P X M γ α₁ α₂ α₃ hγ hγ₂ hα₁ hreflect hs hX hM
    obtain ⟨Cs, _, hsb⟩ := reflected_retainedZero_inverse_moment_uniform
      P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ p hp.le
    refine ⟨p * Cd, min εd 1, mul_pos hp hCd, lt_min hεd zero_lt_one, ?_⟩
    intro r hr hr₀
    have hrd := (lt_min_iff.mp hr₀).1
    have hr₁ := (lt_min_iff.mp hr₀).2.le
    let S : Ω → ℝ≥0∞ := fun ω => reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω)
    let F : Ω → ℝ≥0∞ := fun ω => coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃
    let I : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in Metric.ball 0 r,
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂M ω
    let R : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal p * (I ω * S ω ^ (-(p + 1)))
    have hSm :=
      (reflected_retainedZero_measure_measurable γ α₁ α₂ α₃ r).comp_aemeasurable (gmc_measure_aemeasurable_of_isGMCOf P X hX γ hγ hγ₂ M hM)
    have hSt := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsb r hr₁)
    have hRb : (∫⁻ ω, R ω ∂P) ≤ ENNReal.ofReal ((p * Cd) * r ^ e) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_of_le_of_eq (mul_le_mul' le_rfl (hdb r hr hrd)) ?_
      rw [← ENNReal.ofReal_mul hp.le]; congr 1; ring
    have hRt := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRb
    have hSF : ∀ᵐ ω ∂P, S ω ^ (-p) ≤ F ω ^ (-p) + R ω := by
      filter_upwards [reflected_retainedZero_ae_positive_finite P X hX γ hγ hγ₂ M hM
        α₁ α₂ α₃ r hr₁ (by linarith) hα₂ hα₃,
        gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
        gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1] with ω hpf h0 h1
      have he : F ω = S ω + I ω := reflected_retainedZero_split γ α₁ α₂ α₃ r _ h0 h1
      have hsfin := ne_top_of_le_ne_top hpf.2.ne
        (reflected_retainedZero_le_full γ α₁ α₂ α₃ r _)
      have hifin : I ω ≠ ⊤ := ne_top_of_le_ne_top hpf.2.ne (le_add_self.trans_eq he.symm)
      rw [he]
      simpa only [R, mul_assoc] using reflected_ennreal_inverse_add_bound p hp _ _
        hpf.1.ne' hsfin hifin
    have hFS : ∀ᵐ ω ∂P, F ω ^ (-p) ≤ S ω ^ (-p) + R ω := Filter.Eventually.of_forall fun ω =>
      (ennreal_rpow_antitone_of_nonpos (reflected_retainedZero_le_full γ α₁ α₂ α₃ r _)
        (neg_nonpos.mpr hp.le)).trans le_self_add
    have hh := reflected_lintegral_toReal_difference_bound P (fun ω => S ω ^ (-p))
      (fun ω => F ω ^ (-p)) R (hSm.pow_const _) ((gmc_coulombMass_aemeasurable P X hX γ hγ hγ₂ M hM _ _ _).pow_const _) hSt (ne_top_of_le_ne_top hSt (lintegral_mono fun ω => ennreal_rpow_antitone_of_nonpos
        (reflected_retainedZero_le_full γ α₁ α₂ α₃ r _) (neg_nonpos.mpr hp.le))) hRt hSF hFS
    refine le_trans hh ?_
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (p * Cd) * r ^ e)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hRb
  obtain ⟨Cd, εd, _, hεd, hdb⟩ := reflected_retainedZero_deleted_moment_bound
  obtain ⟨Cm, _, hmb⟩ := reflected_outer_moving_moment_bound
    P X M γ α₁ α₂ α₃ ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ) hγ hγ₂ (div_pos (by linarith) hγ) (by linarith) hα₂ hα₃ hX hM
  apply reflected_outer_rate_littleO _ ξ _ Cm Cd _ hslack hfreeze
  filter_upwards [reflected_outer_cutoff_geometry ξ εd hξ hξ₂ hεd,
    self_mem_nhdsWithin] with z hz hz0
  obtain ⟨hr, hr₁, hz₁, hsep, hrε⟩ := hz
  have hmov := hmb z ξ hr hr₁ hz₁ hsep
  conv at hmov => rhs; rhs; equals ‖z‖ ^ ξ =>
    have hh := Real.rpow_sub (norm_pos_iff.mpr hz0) 1 (1 - ξ)
    rw [Real.rpow_one, show (1 : ℝ) - (1 - ξ) = ξ by ring] at hh
    exact hh.symm
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact le_trans (abs_sub_le _ _ _) (add_le_add hmov (hdb _ hr hrε))

end DOZZ.Proofs
