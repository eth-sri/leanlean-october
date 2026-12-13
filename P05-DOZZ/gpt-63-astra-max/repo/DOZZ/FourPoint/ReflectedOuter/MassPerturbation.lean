/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Dual.MassComparison
public import DOZZ.FourPoint.Reflected.DecorrelationError

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal

/-! # The zero kernel with an independent retained radius -/

/-- The literal half-charge mass at zero, retaining points outside a supplied radius. -/
def reflectedRetainedZeroMass (γ α₁ α₂ α₃ r : ℝ) (μ : Measure ℂ) : ℝ≥0∞ :=
  coulombMass γ (μ.restrict {x : ℂ | r ≤ ‖x‖}) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃

/-- The retained zero mass is a measurable functional of the supplied measure. -/
theorem reflected_retainedZero_measure_measurable (γ α₁ α₂ α₃ r : ℝ) :
    Measurable (reflectedRetainedZeroMass γ α₁ α₂ α₃ r) := by
  have hD : MeasurableSet {x : ℂ | r ≤ ‖x‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  convert Measure.measurable_lintegral ((measurable_coulombWeight γ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃).indicator hD) using 1
  funext μ
  rw [lintegral_indicator hD]
  rfl

/-- A fixed disk is retained at every radius at most one. -/
theorem reflected_retainedZero_fixed_disk_lower (γ α₁ α₂ α₃ r : ℝ) (μ : Measure ℂ)
    (hr : r ≤ 1) :
    ENNReal.ofReal (2 ^ (-∑ i : Fin 3, |γ * (![-γ / 2, α₁, α₂]) i|) *
      4 ^ (-|γ * α₃|)) * μ (Metric.ball (3 : ℂ) (1 / 8)) ≤
      reflectedRetainedZeroMass γ α₁ α₂ α₃ r μ := by
  let D : Set ℂ := {x | r ≤ ‖x‖}
  have hy : ∀ i : Fin 3, ‖(![0, 0, 1] : Fin 3 → ℂ) i‖ ≤ 1 := by
    intro i
    fin_cases i <;> simp
  have h := coulombMass_fixed_disk_lower γ (μ.restrict D)
    (![-γ / 2, α₁, α₂] : Fin 3 → ℝ) _ α₃ hy
  rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr (by
    intro x hx
    have hdist : ‖x - 3‖ < 1 / 8 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hh := norm_sub_norm_le (3 : ℂ) x
    conv at hh => lhs; lhs; norm_num
    rw [norm_sub_rev] at hh
    exact hr.trans (by linarith))] at h
  exact h

/-- Uniform inverse moments of the literal retained mass, at every nonnegative inverse order. -/
theorem reflected_retainedZero_inverse_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ q : ℝ) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, r ≤ 1 →
      (∫⁻ ω, reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-q) ∂P) ≤
        ENNReal.ofReal C := by
  let w := (2 : ℝ) ^ (-∑ i : Fin 3, |γ * (![-γ / 2, α₁, α₂]) i|) *
    (4 : ℝ) ^ (-|γ * α₃|)
  have hw : 0 < w := by positivity
  obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ₂ M hM
    (-q) (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) {3} isCompact_singleton
  let C := w ^ (-q) * (Cb * (1 / 8) ^ (γ * Q γ * (-q) - γ ^ 2 * (-q) ^ 2 / 2))
  refine ⟨C, (by positivity), ?_⟩
  intro r hr
  have hb (ω : Ω) : reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-q) ≤
      ENNReal.ofReal (w ^ (-q)) * M ω (Metric.ball 3 (1 / 8)) ^ (-q) := by
    have hanti : reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-q) ≤
        (ENNReal.ofReal w * M ω (Metric.ball 3 (1 / 8))) ^ (-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (reflected_retainedZero_fixed_disk_lower γ α₁ α₂ α₃ r _ hr) hq)
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
      let _ := hM.1 ω
      exact measure_ne_top _ _),
      ENNReal.ofReal_rpow_of_pos hw] at hanti
  refine le_trans (lintegral_mono hb) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_of_le_of_eq ?_ (ENNReal.ofReal_mul (Real.rpow_pos_of_pos hw _).le).symm
  exact mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2

/-! # Positivity, finiteness, and the literal deleted-disk splitting -/

/-- The retained zero mass equals its real-kernel integral when the fixed roots have no atoms. -/
theorem reflected_retainedZero_kernel_integral (γ α₁ α₂ α₃ r : ℝ) (μ : Measure ℂ)
    (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    reflectedRetainedZeroMass γ α₁ α₂ α₃ r μ =
      ∫⁻ x in {x : ℂ | r ≤ ‖x‖}, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂μ := by
  have h0r : (μ.restrict ({x | r ≤ ‖x‖})) {0} = 0 := by
    apply le_zero_iff.mp
    simpa using (measure_mono inter_subset_left).trans_eq h0
  exact (gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ 0 _ h0r h0r (by
    apply le_zero_iff.mp
    simpa using (measure_mono inter_subset_left).trans_eq h1)).symm

/-- The retained zero mass is bounded by the full zero mass without any atom hypothesis. -/
theorem reflected_retainedZero_le_full (γ α₁ α₂ α₃ r : ℝ) (μ : Measure ℂ) :
    reflectedRetainedZeroMass γ α₁ α₂ α₃ r μ ≤
      coulombMass γ μ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ :=
  lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

/-- The full zero mass splits into the retained mass and exactly the deleted open disk. -/
theorem reflected_retainedZero_split (γ α₁ α₂ α₃ r : ℝ) (μ : Measure ℂ)
    (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    coulombMass γ μ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ =
      reflectedRetainedZeroMass γ α₁ α₂ α₃ r μ +
        ∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂μ := by
  rw [← gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ 0 μ h0 h0 h1,
    reflected_retainedZero_kernel_integral γ α₁ α₂ α₃ r μ h0 h1]
  exact (lintegral_add_compl _ (isClosed_le continuous_const continuous_norm).measurableSet).symm.trans (by rw [show {x : ℂ | r ≤ ‖x‖}ᶜ = Metric.ball 0 r by
                                                                                                              ext x
                                                                                                              simp only [mem_compl_iff, mem_ofPred_eq, not_le, Metric.mem_ball, dist_zero_right]])

/-- The retained zero mass of a supplied GMC is almost surely strictly positive and finite. -/
theorem reflected_retainedZero_ae_positive_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ r : ℝ) (hr : r ≤ 1)
    (hα₁ : α₁ - γ / 2 < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    ∀ᵐ ω ∂P, 0 < reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ∧
      coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ < ⊤ := by
  filter_upwards [gmc_ball_mass_pos_ae P X hX γ hγ hγ₂ M hM 3 (1 / 8) (by norm_num),
    gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
    gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1,
    reflected_rho_ae_finite P X hX γ hγ hγ₂ M hM (α₁ - γ / 2) α₂ α₃ hα₁ hα₂ hα₃]
      with ω hb h0 h1 hf
  refine ⟨(ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hb.ne').trans_le (reflected_retainedZero_fixed_disk_lower γ α₁ α₂ α₃ r _ hr), ?_⟩
  rw [← gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ 0 _ h0 h0 h1,
    reflected_zero_kernel_integral_eq_rho γ α₁ α₂ α₃ (M ω) h0 h1]
  exact hf

/-! # Inverse-power differences and finite nonnegative expectations -/

/-- Two almost-sure additive comparisons bound the difference of finite expectations. -/
theorem reflected_lintegral_toReal_difference_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F G R : Ω → ℝ≥0∞)
    (hFm : AEMeasurable F P) (hGm : AEMeasurable G P)
    (hF : (∫⁻ ω, F ω ∂P) ≠ ⊤) (hG : (∫⁻ ω, G ω ∂P) ≠ ⊤)
    (hR : (∫⁻ ω, R ω ∂P) ≠ ⊤)
    (hFG : ∀ᵐ ω ∂P, F ω ≤ G ω + R ω)
    (hGF : ∀ᵐ ω ∂P, G ω ≤ F ω + R ω) :
    |(∫⁻ ω, F ω ∂P).toReal - (∫⁻ ω, G ω ∂P).toReal| ≤
      (∫⁻ ω, R ω ∂P).toReal := by
  have h1 := lintegral_mono_ae hFG
  have h2 := lintegral_mono_ae hGF
  rw [lintegral_add_left' hGm] at h1
  rw [lintegral_add_left' hFm] at h2
  have hr1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hG, hR⟩) h1
  have hr2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF, hR⟩) h2
  rw [ENNReal.toReal_add hG hR] at hr1
  rw [ENNReal.toReal_add hF hR] at hr2
  grind

/-- Adding a nonnegative mass has a first-order inverse-power error controlled by the
retained mass, including the literal ENNReal totalizations. -/
theorem reflected_ennreal_inverse_add_bound (p : ℝ) (hp : 0 < p) (S I : ℝ≥0∞)
    (hS : S ≠ 0) (hSt : S ≠ ⊤) (hIt : I ≠ ⊤) :
    S ^ (-p) ≤ (S + I) ^ (-p) + ENNReal.ofReal p * I * S ^ (-(p + 1)) := by
  have hs := ENNReal.toReal_pos hS hSt
  have ht : S + I ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hSt, hIt⟩
  have hsz : S + I ≠ 0 := ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hS) le_self_add)
  apply (ENNReal.toReal_le_toReal (ENNReal.rpow_ne_top_of_ne_zero hS hSt) (ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_ne_zero hsz ht,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIt)
      (ENNReal.rpow_ne_top_of_ne_zero hS hSt)⟩)).mp
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_ne_zero hsz ht)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIt)
      (ENNReal.rpow_ne_top_of_ne_zero hS hSt)),
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_add hSt hIt, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow]
  have hh := dual_negative_power_lipschitz p S.toReal S.toReal (S.toReal + I.toReal)
    hp hs le_rfl (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  rw [show -p - 1 = -(p + 1) by ring,
    show S.toReal - (S.toReal + I.toReal) = -I.toReal by ring,
    abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] at hh
  grind

/-- A relative mass error, with a common quarter-mass lower bound, gives a relative
inverse-power error. -/
theorem reflected_real_inverse_relative_bound (p d S T : ℝ) (hp : 0 < p)
    (hS : 0 < S) (hT : S / 4 ≤ T) (hd : |T - S| ≤ d * S) :
    |T ^ (-p) - S ^ (-p)| ≤ (p * (1 / 4) ^ (-(p + 1)) * d) * S ^ (-p) := by
  have hh := dual_negative_power_lipschitz p _ T S hp (by positivity) hT (by linarith)
  have he : (S / 4) ^ (-p - 1) * S = (1 / 4) ^ (-(p + 1)) * S ^ (-p) := by
    rw [show S / 4 = (1 / 4) * S by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) hS.le]
    have hpw : S ^ (-p - 1) * S = S ^ (-p) := by
      calc
        _ = S ^ (-p - 1) * S ^ (1 : ℝ) := by simp
        _ = S ^ (-p - 1 + 1) := (Real.rpow_add hS _ _).symm
      ring
    rw [mul_assoc, hpw]
    ring
  refine le_of_le_of_eq (hh.trans (mul_le_mul_of_nonneg_left hd (by positivity))) ?_
  grind

/-! # Relative inverse-power comparison for positive finite ENNReal masses -/

/-- The quarter-mass bound and relative mass perturbation pass to two additive inverse-power
bounds. This lemma is applied only where the supplied masses are finite and positive. -/
theorem reflected_ennreal_inverse_relative_comparison (p d : ℝ) (hp : 0 < p) (hd : 0 ≤ d)
    (S T : ℝ≥0∞) (hS : S ≠ 0) (hSt : S ≠ ⊤)
    (hl : ENNReal.ofReal (1 / 4) * S ≤ T)
    (hu : T ≤ S + ENNReal.ofReal d * S) (hv : S ≤ T + ENNReal.ofReal d * S) :
    T ^ (-p) ≤ S ^ (-p) +
      ENNReal.ofReal (p * (1 / 4) ^ (-(p + 1)) * d) * S ^ (-p) ∧
    S ^ (-p) ≤ T ^ (-p) +
      ENNReal.ofReal (p * (1 / 4 : ℝ) ^ (-(p + 1)) * d) * S ^ (-p) := by
  let L : ℝ := p * (1 / 4 : ℝ) ^ (-(p + 1)) * d
  have hL : 0 ≤ L := by positivity
  have hT : T ≠ 0 := ne_zero_of_lt ((ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hS).trans_le hl)
  have hTt := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hSt, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt⟩) hu
  have herr : |T.toReal - S.toReal| ≤ d * S.toReal := by
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hSt, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt⟩) hu
    have hs' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hTt, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt⟩) hv
    rw [ENNReal.toReal_add hSt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hd] at ht
    rw [ENNReal.toReal_add hTt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hd] at hs'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hh := reflected_real_inverse_relative_bound p d S.toReal T.toReal hp (ENNReal.toReal_pos hS hSt) (by
    have hh := ENNReal.toReal_mono hTt hl
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hh
    linarith only [hh]) herr
  have hSp := ENNReal.rpow_ne_top_of_ne_zero hS hSt (y := -p)
  have hTp := ENNReal.rpow_ne_top_of_ne_zero hT hTt (y := -p)
  have hRp : ENNReal.ofReal L * S ^ (-p) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSp
  refine ⟨?_, ?_⟩
  · apply (ENNReal.toReal_le_toReal hTp (ENNReal.add_ne_top.mpr ⟨hSp, hRp⟩)).mp
    rw [ENNReal.toReal_add hSp hRp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
    grind
  · apply (ENNReal.toReal_le_toReal hSp (ENNReal.add_ne_top.mpr ⟨hTp, hRp⟩)).mp
    rw [ENNReal.toReal_add hTp hRp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
    grind

/-! # Relative kernel perturbation on the retained region -/

/-- Powers between zero and two are uniformly Lipschitz on the interval `[1/2,2]`. -/
theorem reflected_rpow_near_one (b t : ℝ) (hb : 0 ≤ b) (hb₂ : b ≤ 2)
    (ht : 1 / 2 ≤ t) (ht₂ : t ≤ 2) : |t ^ b - 1| ≤ 4 * |t - 1| := by
  have hd : ∀ s ∈ Icc (1 / 2) 2,
      HasDerivAt (· ^ b) (b * s ^ (b - 1)) s := by
    intro s hs
    exact Real.hasDerivAt_rpow_const (Or.inl (by linarith only [hs.1]))
  have hh : ∀ s ∈ Icc (1 / 2 : ℝ) 2, ‖deriv (· ^ b) s‖ ≤ 4 := by
    intro s hs
    have hsp : 0 < s := by linarith only [hs.1]
    have he : |b - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [(hd s hs).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb,
      abs_of_pos (Real.rpow_pos_of_pos hsp _)]
    nlinarith only [hb, hb₂, (by
      have hbound := coulombWeight_rpow_le (L := 2) (by norm_num)
        (by norm_num; exact hs.1) hs.2 (b - 1)
      exact hbound.trans (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num) he))]
  simpa using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hd s hs).differentiableAt) hh (convex_Icc _ 2)
    (show 1 ∈ Icc (1 / 2) 2 by norm_num) (show t ∈ Icc (1 / 2) 2 from ⟨ht, ht₂⟩)

/-- The perturbed kernel factors through the ratio of its two distances. -/
theorem reflected_kernel_distance_ratio (γ α₁ α₂ α₃ : ℝ) (z x : ℂ) (hx : 0 < ‖x‖) :
    gammaHalfKernel γ α₁ α₂ α₃ z x =
      (‖x - z‖ / ‖x‖) ^ (γ ^ 2 / 2) * gammaHalfKernel γ α₁ α₂ α₃ 0 x := by
  unfold gammaHalfKernel
  rw [sub_zero, Real.div_rpow (norm_nonneg _) hx.le]
  field_simp

/-- On a separated retained region, moving the root gives a relative first-order error. -/
theorem reflected_kernel_relative_difference (γ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ)
    (hγ₂ : γ < 2) (z x : ℂ) (hx : 0 < ‖x‖) (hz : ‖z‖ ≤ ‖x‖ / 2) :
    |gammaHalfKernel γ α₁ α₂ α₃ z x - gammaHalfKernel γ α₁ α₂ α₃ 0 x| ≤
      (4 * (‖z‖ / ‖x‖)) * gammaHalfKernel γ α₁ α₂ α₃ 0 x := by
  let b := γ ^ 2 / 2
  let t := ‖x - z‖ / ‖x‖
  have hK : 0 ≤ gammaHalfKernel γ α₁ α₂ α₃ 0 x := by unfold gammaHalfKernel normPlus; positivity
  rw [reflected_kernel_distance_ratio γ α₁ α₂ α₃ z x hx]
  conv_lhs => arg 1; equals (t ^ b - 1) * gammaHalfKernel γ α₁ α₂ α₃ 0 x => ring
  rw [abs_mul, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_right
    ((reflected_rpow_near_one b t (by positivity) (by dsimp only [b]; nlinarith only [hγ, hγ₂]) (by
      apply (le_div_iff₀ hx).mpr
      have hh := norm_sub_norm_le x z
      linarith only [hh, hz, hx]) (by
      apply (div_le_iff₀ hx).mpr
      linarith only [(norm_sub_le x z), hz, hx])).trans (mul_le_mul_of_nonneg_left (by
      have hn := abs_norm_sub_norm_le (x - z) x
      rw [sub_sub_cancel_left, norm_neg] at hn
      rw [div_sub_one hx.ne', abs_div, abs_of_pos hx]
      exact div_le_div_of_nonneg_right hn hx.le) (by norm_num))) hK

/-! # Relative comparison of the actual retained masses -/

/-- The literal moving and zero masses have two additive comparisons and a common quarter
lower bound. The radius is exactly the outer cutoff. -/
theorem reflected_outerMass_relative_comparison (γ α₁ α₂ α₃ ξ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (z : ℂ) (μ : Measure ℂ)
    (hr : 0 < ‖z‖ ^ (1 - ξ)) (hz : ‖z‖ ≤ ‖z‖ ^ (1 - ξ) / 2)
    (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    ENNReal.ofReal (1 / 4) * reflectedRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ ≤
        gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ ∧
    gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ ≤
      reflectedRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ +
        ENNReal.ofReal (4 * (‖z‖ / ‖z‖ ^ (1 - ξ))) *
          reflectedRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ ∧
    reflectedRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ ≤
      gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ +
        ENNReal.ofReal (4 * (‖z‖ / ‖z‖ ^ (1 - ξ))) *
          reflectedRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ := by
  let r : ℝ := ‖z‖ ^ (1 - ξ)
  let d : ℝ := 4 * (‖z‖ / r)
  let D : Set ℂ := {x | r ≤ ‖x‖}
  let K : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)
  let K₀ : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x)
  have hd : 0 ≤ d := by positivity
  have hD : MeasurableSet D := (isClosed_le continuous_const continuous_norm).measurableSet
  have hK : Measurable K := ENNReal.measurable_ofReal.comp (reflected_gammaHalfKernel_measurable γ α₁ α₂ α₃ z)
  have hK₀ : Measurable K₀ := ENNReal.measurable_ofReal.comp (reflected_gammaHalfKernel_measurable γ α₁ α₂ α₃ 0)
  rw [reflected_retainedZero_kernel_integral γ α₁ α₂ α₃ r μ h0 h1,
    reflected_outerMass_eq_kernel_integral γ α₁ α₂ α₃ ξ z μ h0 h1 (by linarith)]
  have hp (x : ℂ) (hx : x ∈ D) :
      ENNReal.ofReal (1 / 4) * K₀ x ≤ K x ∧
        K x ≤ K₀ x + ENNReal.ofReal d * K₀ x ∧
          K₀ x ≤ K x + ENNReal.ofReal d * K₀ x := by
    have hn := hr.trans_le hx
    have hsep : ‖z‖ ≤ ‖x‖ / 2 := hz.trans (div_le_div_of_nonneg_right hx (by norm_num))
    have hbase : 0 ≤ gammaHalfKernel γ α₁ α₂ α₃ 0 x := by unfold gammaHalfKernel normPlus; positivity
    have hmove : 0 ≤ gammaHalfKernel γ α₁ α₂ α₃ z x := by unfold gammaHalfKernel normPlus; positivity
    have herr : |gammaHalfKernel γ α₁ α₂ α₃ z x - gammaHalfKernel γ α₁ α₂ α₃ 0 x| ≤
        d * gammaHalfKernel γ α₁ α₂ α₃ 0 x := by
      apply (reflected_kernel_relative_difference γ α₁ α₂ α₃ hγ hγ₂ z x hn hsep).trans
      apply mul_le_mul_of_nonneg_right _ hbase
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_left (norm_nonneg _) hr hx
    /- The moving retained kernel stays above one quarter of the zero kernel. -/
    have hl : gammaHalfKernel γ α₁ α₂ α₃ 0 x / 4 ≤ gammaHalfKernel γ α₁ α₂ α₃ z x := by
      have hl : (1 / 4) ≤ (‖x - z‖ / ‖x‖) ^ (γ ^ 2 / 2) := by
        calc
          _ = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (1 / 2 : ℝ) ^ (γ ^ 2 / 2) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by nlinarith)
        exact Real.rpow_le_rpow (by norm_num) (by
          apply (le_div_iff₀ hn).mpr
          linarith only [(norm_sub_norm_le x z), hsep, hn]) (by positivity)
      rw [reflected_kernel_distance_ratio γ α₁ α₂ α₃ z x hn]
      simpa only [div_eq_mul_inv, mul_comm, one_mul] using mul_le_mul_of_nonneg_right hl
        (show 0 ≤ gammaHalfKernel γ α₁ α₂ α₃ 0 x by unfold gammaHalfKernel normPlus; positivity)
    have hu := le_abs_self (gammaHalfKernel γ α₁ α₂ α₃ z x - gammaHalfKernel γ α₁ α₂ α₃ 0 x)
    have hv := neg_le_abs (gammaHalfKernel γ α₁ α₂ α₃ z x - gammaHalfKernel γ α₁ α₂ α₃ 0 x)
    dsimp only [K, K₀]
    refine ⟨?_, ?_, ?_⟩
    · rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      bound
    · rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add hbase (mul_nonneg hd hbase)]
      bound
    · rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add hmove (mul_nonneg hd hbase)]
      bound
  refine ⟨?_, ?_, ?_⟩
  · exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm ▸ setLIntegral_mono' hD fun x hx => (hp x hx).1
  · refine le_of_le_of_eq (setLIntegral_mono' hD fun x hx => (hp x hx).2.1) ?_
    rw [lintegral_add_left hK₀, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine le_of_le_of_eq (setLIntegral_mono' hD fun x hx => (hp x hx).2.2) ?_
    rw [lintegral_add_left hK, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-! # Punctured cutoff geometry and the two reflected outer rates -/

/-- Every cutoff exponent in `(0,1)` eventually separates the moving root from its retained
region, while making that radius arbitrarily small. -/
theorem reflected_outer_cutoff_geometry (ξ ε : ℝ) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hε : 0 < ε) :
    ∀ᶠ z : ℂ in nhdsWithin (0 : ℂ) {z | z ≠ 0},
      0 < ‖z‖ ^ (1 - ξ) ∧ ‖z‖ ^ (1 - ξ) ≤ 1 ∧ ‖z‖ ≤ 1 ∧
        ‖z‖ ≤ ‖z‖ ^ (1 - ξ) / 2 ∧ ‖z‖ ^ (1 - ξ) < ε := by
  let l := nhdsWithin (0 : ℂ) {z : ℂ | z ≠ 0}
  have hn : Tendsto (‖·‖) l (nhds 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hr : Tendsto (‖·‖ ^ (1 - ξ)) l (nhds 0) := by
    have hh := ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 - ξ)).tendsto 0).comp hn
    simpa only [Function.comp_def, Real.zero_rpow (by linarith : 1 - ξ ≠ 0)] using hh
  have hs : Tendsto (‖·‖ ^ ξ) l (nhds 0) := by
    have hh := ((Real.continuous_rpow_const hξ.le).tendsto 0).comp hn
    simpa only [Function.comp_def, Real.zero_rpow hξ.ne'] using hh
  filter_upwards [hr.eventually (gt_mem_nhds hε), hr.eventually (gt_mem_nhds zero_lt_one),
    hn.eventually (gt_mem_nhds zero_lt_one), hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    self_mem_nhdsWithin] with z hzε hzr hz₁ hzsep hz0
  have hz := norm_pos_iff.mpr hz0
  have he : ‖z‖ ^ (1 - ξ) * ‖z‖ ^ ξ = ‖z‖ := by
    rw [← Real.rpow_add hz, sub_add_cancel, Real.rpow_one]
  refine ⟨Real.rpow_pos_of_pos hz _, hzr.le, hz₁.le, ?_, hzε⟩
  have hh := mul_le_mul_of_nonneg_left hzsep.le (Real.rpow_nonneg hz.le (1 - ξ))
  linarith

/-- Dividing the two explicit rates by the target power leaves two strictly positive powers. -/
theorem reflected_outer_rate_littleO (κ ξ e C₁ C₂ : ℝ) (f : ℂ → ℂ)
    (hslack : κ < ξ) (hfreeze : κ < (1 - ξ) * e)
    (hb : ∀ᶠ z : ℂ in nhdsWithin 0 {z | z ≠ 0},
      ‖f z‖ ≤ C₁ * ‖z‖ ^ ξ + C₂ * (‖z‖ ^ (1 - ξ)) ^ e) :
    IsComplexLittleOAtZero κ f := by
  let l := nhdsWithin 0 {z : ℂ | z ≠ 0}
  have ht (a : ℝ) (ha : 0 < a) : Tendsto (‖·‖ ^ a) l (nhds 0) := by
    simpa only [Function.comp_def, Real.zero_rpow ha.ne'] using ((Real.continuous_rpow_const ha.le).tendsto 0).comp (by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa only [mul_zero, zero_add] using
      ((ht _ (sub_pos.mpr hslack)).const_mul C₁).add
        ((ht _ (sub_pos.mpr hfreeze)).const_mul C₂))
    (Filter.Eventually.of_forall (fun z => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)))
  filter_upwards [hb, self_mem_nhdsWithin] with z hz hz0
  have hnz := norm_pos_iff.mpr hz0
  refine le_of_le_of_eq (div_le_div_of_nonneg_right hz (Real.rpow_nonneg hnz.le _)) ?_
  rw [add_div, mul_div_assoc, mul_div_assoc, ← Real.rpow_sub hnz,
    ← Real.rpow_mul hnz.le, ← Real.rpow_sub hnz]

end DOZZ.Proofs
