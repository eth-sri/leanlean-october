/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.RootedIdentity
public import DOZZ.GMC.SharpMoments.CutoffUIBound
public import Mathlib.Analysis.Complex.Isometry

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Bounds for two colliding rooted singularities -/

/-- Two rooted singularities with the degenerate numerator are bounded by the two fused
singularities whenever the numerator is controlled by the larger distance. -/
theorem fusion_mixed_power_bound (a b c L k β : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hL : 0 < L) (hk : 0 ≤ k) (hβ : k ≤ β)
    (hcb : c ≤ L * max a b) :
    c ^ k / (a ^ β * b ^ (2 * k)) ≤
      L ^ k * (a ^ (-(β + k)) + b ^ (-(β + k))) := by
  have hak : 0 < a ^ k := Real.rpow_pos_of_pos ha _
  have hbk : 0 < b ^ k := Real.rpow_pos_of_pos hb _
  have haβ : 0 < a ^ β := Real.rpow_pos_of_pos ha _
  have hbβ : 0 < b ^ β := Real.rpow_pos_of_pos hb _
  have hLk : 0 ≤ L ^ k := Real.rpow_nonneg hL.le _
  rcases le_total a b with hab | hba
  · have hc' := Real.rpow_le_rpow hc (by simpa [max_eq_right hab] using hcb) hk
    rw [Real.mul_rpow hL.le hb.le] at hc'
    have hs : b ^ k / (a ^ β * b ^ (2 * k)) ≤ a ^ (-(β + k)) := by
      rw [show 2 * k = k + k by ring, Real.rpow_add hb, Real.rpow_neg ha.le, Real.rpow_add ha]
      apply (div_le_iff₀ (mul_pos haβ (mul_pos hbk hbk))).mpr
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ (mul_pos haβ hak)).mpr
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hab hk) (mul_nonneg haβ.le hbk.le)
    refine le_trans (div_le_div_of_nonneg_right hc' (by positivity)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb.le _)) hLk)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hs hLk)
    ring
  · have hs : a ^ k / (a ^ β * b ^ (2 * k)) ≤ b ^ (-(β + k)) := by
      rw [Real.rpow_neg hb.le]
      conv_rhs => rhs; equals b ^ (β - k) * b ^ (2 * k) =>
        rw [← Real.rpow_add hb]
        congr 1
        ring
      apply (div_le_iff₀ (mul_pos haβ (Real.rpow_pos_of_pos hb _))).mpr
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos hb _))).mpr
      rw [show a ^ β = a ^ k * a ^ (β - k) by
        rw [← Real.rpow_add ha]
        congr 1
        ring]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb.le hba (sub_nonneg.mpr hβ)) (Real.rpow_nonneg hb.le _)) hak.le
    calc
      _ ≤ (L ^ k * a ^ k) / (a ^ β * b ^ (2 * k)) :=
        div_le_div_of_nonneg_right (by
          rw [← Real.mul_rpow hL.le ha.le]
          exact Real.rpow_le_rpow hc (by simpa [max_eq_left hba] using hcb) hk) (by positivity)
      _ = L ^ k * (a ^ k / (a ^ β * b ^ (2 * k))) := by ring
      _ ≤ L ^ k * b ^ (-(β + k)) := mul_le_mul_of_nonneg_left hs hLk
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha.le _)) hLk

/-- Both endpoints of the fusion interpolation have a root at `y * z`. The degenerate
insertion is at `z` in the moving endpoint and at the origin in the other one. -/
abbrev fusionInsertion (moving : Bool) (z : ℂ) : ℂ := if moving then z else 0

@[simp] theorem fusionInsertion_zero (moving : Bool) : fusionInsertion moving 0 = 0 := by
  simp [fusionInsertion]

theorem norm_fusionInsertion_le (moving : Bool) (z : ℂ) : ‖fusionInsertion moving z‖ ≤ ‖z‖ := by
  cases moving <;> simp [fusionInsertion]

/-- When the root moves as `y*z`, the numerator is bounded by the larger root distance. -/
theorem fusion_movingRoot_distance_bound (moving : Bool) (y z x : ℂ) (hy : y ≠ 0) :
    ‖x - fusionInsertion moving z‖ ≤ (1 + 2 / ‖y‖) * max ‖x‖ ‖x - y * z‖ := by
  have ha : ‖x‖ ≤ max ‖x‖ ‖x - y * z‖ := le_max_left _ _
  have hb : ‖x - y * z‖ ≤ max ‖x‖ ‖x - y * z‖ := le_max_right _ _
  have hu : ‖y * z‖ ≤ ‖x‖ + ‖x - y * z‖ := by
    have h := norm_sub_le x (x - y * z)
    simpa only [sub_sub_cancel] using h
  rw [norm_mul] at hu
  have hz : ‖z‖ ≤ 2 / ‖y‖ * max ‖x‖ ‖x - y * z‖ := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (norm_pos_iff.mpr hy)).mpr
    nlinarith only [hu, ha, hb]
  linarith [norm_sub_le x (fusionInsertion moving z), norm_fusionInsertion_le moving z]

/-! # Signed integrals against measurable families of finite measures -/

/-- Real signed integration is measurable for a finite family even without a common mass bound. -/
theorem fusion_measurable_real_integral_finite_family
    {U E : Type*} [MeasurableSpace U] [MeasurableSpace E]
    (μ : U → Measure E) (hμ : Measurable μ) (hfinite : ∀ u, IsFiniteMeasure (μ u))
    (f : U × E → ℝ) (hf : Measurable f) :
    Measurable (fun u => ∫ x, f (u, x) ∂μ u) := by
  let J := fun u => ∫⁻ x, ENNReal.ofReal |f (u, x)| ∂μ u
  have heq : (fun u => ∫ x, f (u, x) ∂μ u) =
      fun u => if J u < ⊤ then ((fun u => ∫⁻ x, ENNReal.ofReal (f (u, x)) ∂μ u) u).toReal - ((fun u => ∫⁻ x, ENNReal.ofReal (-f (u, x)) ∂μ u) u).toReal else 0 := by
    funext u
    by_cases hJfin : J u < ⊤
    · exact ite_eq_left hJfin ▸ integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        ⟨(hf.comp measurable_prodMk_left).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr hJfin⟩
    · rw [ite_eq_right hJfin]
      apply integral_undef
      intro hi
      exact hJfin ((hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral)
  exact heq ▸ Measurable.ite (measurableSet_lt (measurable_lintegral_finite_family μ hμ hfinite _
    (ENNReal.measurable_ofReal.comp hf.norm)) measurable_const)
    ((measurable_lintegral_finite_family μ hμ hfinite _
      (ENNReal.measurable_ofReal.comp hf)).ennreal_toReal.sub (measurable_lintegral_finite_family μ hμ hfinite _
      (ENNReal.measurable_ofReal.comp hf.neg)).ennreal_toReal) measurable_const

/-- Complex integration is measurable by its real and imaginary parts on the integrable locus. -/
theorem fusion_measurable_integral_finite_family
    {U E : Type*} [MeasurableSpace U] [MeasurableSpace E]
    (μ : U → Measure E) (hμ : Measurable μ) (hfinite : ∀ u, IsFiniteMeasure (μ u))
    (f : U × E → ℂ) (hf : Measurable f) :
    Measurable (fun u => ∫ x, f (u, x) ∂μ u) := by
  let J := fun u => ∫⁻ x, ENNReal.ofReal ‖f (u, x)‖ ∂μ u
  conv => rhs; equals fun u => if J u < ⊤ then
    ∫ x, (f (u, x)).re ∂μ u + (∫ x, (f (u, x)).im ∂μ u : ℝ) * Complex.I else 0 =>
    funext u
    by_cases hJfin : J u < ⊤
    · exact ite_eq_left hJfin ▸ (integral_re_add_im ⟨(hf.comp measurable_prodMk_left).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr hJfin⟩).symm
    · rw [ite_eq_right hJfin]
      apply integral_undef
      intro hi
      exact hJfin ((hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral)
  exact Measurable.ite (measurableSet_lt (measurable_lintegral_finite_family μ hμ hfinite _
    (ENNReal.measurable_ofReal.comp hf.norm)) measurable_const)
    ((Complex.measurable_ofReal.comp (fusion_measurable_real_integral_finite_family μ hμ hfinite _ (Complex.measurable_re.comp hf))).add ((Complex.measurable_ofReal.comp (fusion_measurable_real_integral_finite_family μ hμ hfinite _ (Complex.measurable_im.comp hf))).mul_const Complex.I))
    measurable_const

/-! # Passing from a normalized complex limit to the little-o convention `IsComplexLittleOAtZero` -/

/-- A normalized complex limit gives the literal norm little-o remainder. -/
theorem fusion_littleO_of_normalized_tendsto (κ : ℝ) (F : ℂ → ℂ) (C : ℂ)
    (h : Tendsto (fun z => F z / (‖z‖ ^ κ : ℝ)) (nhdsWithin 0 {0}ᶜ) (nhds C)) :
    IsComplexLittleOAtZero κ (fun z => F z - C * (‖z‖ ^ κ : ℝ)) := by
  have hn := continuous_norm.continuousAt.tendsto.comp (h.sub (tendsto_const_nhds (x := C)))
  simp only [sub_self, norm_zero, Function.comp_def] at hn
  unfold IsComplexLittleOAtZero
  apply hn.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hr := Real.rpow_pos_of_pos (norm_pos_iff.mpr (by assumption)) κ
  have halg (a b c : ℂ) (hb : b ≠ 0) : a / b - c = (a - c * b) / b := by
    grind
  rw [halg _ _ _ (Complex.ofReal_ne_zero.mpr hr.ne'), norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- The norm little-o convention also gives convergence of the signed complex quotient. -/
theorem fusion_normalized_tendsto_of_littleO (κ : ℝ) (F : ℂ → ℂ)
    (h : IsComplexLittleOAtZero κ F) :
    Tendsto (fun z => F z / (‖z‖ ^ κ : ℝ)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  unfold IsComplexLittleOAtZero at h
  conv at h => arg 2; rhs; equals {0}ᶜ => ext z; simp
  simpa only [norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using h

/-! # Probability estimates for the mass decomposition -/

/-- The mass difference is small unless a local error or the exterior difference is large.
This estimate requires no first moment of the exterior part. -/
theorem fusion_probability_split_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Zr Z badr badl goodr goodl : Ω → ℝ≥0∞)
    (hZr : ∀ᵐ ω ∂P, Zr ω = badr ω + goodr ω) (hZ : ∀ᵐ ω ∂P, Z ω = badl ω + goodl ω)
    (hbr : ∀ᵐ ω ∂P, badr ω ≠ ⊤) (hbl : ∀ᵐ ω ∂P, badl ω ≠ ⊤) (hgr : ∀ᵐ ω ∂P, goodr ω ≠ ⊤)
    (hgl : ∀ᵐ ω ∂P, goodl ω ≠ ⊤)
    {e : ℝ} (he : 0 < e) {ε : ℝ≥0∞} (hεe : ENNReal.ofReal e ≤ ε) :
    P {ω | ε ≤ edist (Zr ω).toReal (Z ω).toReal} ≤
      P {ω | ENNReal.ofReal (e / 3) ≤ badr ω} +
      P {ω | ENNReal.ofReal (e / 3) ≤ badl ω} +
      P {ω | ENNReal.ofReal (e / 3) ≤ ENNReal.ofReal |(goodr ω).toReal - (goodl ω).toReal|} := by
  set a : ℝ≥0∞ := ENNReal.ofReal (e / 3) with ha
  have ha0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  set B1 : Set Ω := {ω | a ≤ badr ω} with hB1
  set B2 : Set Ω := {ω | a ≤ badl ω} with hB2
  set B3 : Set Ω := {ω | a ≤ ENNReal.ofReal |(goodr ω).toReal - (goodl ω).toReal|} with hB3
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
    (add_le_add_left (measure_union_le _ _) _))
  filter_upwards [hZr, hZ, hbr, hbl, hgr, hgl] with ω h1 h2 h3 h4 h5 h6 hA
  have he' :=
    (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp (hεe.trans (by
      rw [edist_dist, Real.dist_eq] at hA
      exact hA))
  rcases le_of_three_le_sum he' (toReal_abs_sub_le_of_split h1 h2 h3 h5 h4 h6) with hx | hx | hx
  · left; left
    show a ≤ badr ω
    rw [ha, ← ENNReal.ofReal_toReal h3]
    gcongr
  · left; right
    show a ≤ badl ω
    rw [ha, ← ENNReal.ofReal_toReal h4]
    gcongr
  · right
    exact ENNReal.ofReal_le_ofReal hx

end DOZZ.Proofs

namespace DOZZ.Proofs

open Complex MeasureTheory
open scoped ComplexOrder

/-! # Complex scaling of planar integrals -/

/-- The planar change of variables `x = y*z`, with its exact Jacobian. -/
theorem fusion_integral_mul_complex (F : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0) :
    (∫ x : ℂ, F x) = (‖z‖ ^ 2 : ℝ) * (∫ y : ℂ, F (y * z)) := by
  let r := ‖z‖
  let ξ := z / (r : ℂ)
  have hr := norm_pos_iff.mpr hz
  have hξ : ‖ξ‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hr.ne']
  have hξr : ξ * r = z := by
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')
  let c : Circle := ⟨ξ, by
    change dist ξ 0 = 1
    simpa using hξ⟩
  let g := fun u => F (ξ * u)
  have hs : (∫ y : ℂ, g (r • y)) = (r ^ 2)⁻¹ * (∫ u : ℂ, g u) := by
    simpa only [Complex.finrank_real_complex, Complex.real_smul] using
      Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le)
  conv at hs => lhs; rhs; equals fun y => F (y * z) =>
    funext y
    simp [g, Complex.real_smul]
    congr 1
    rw [← hξr]
    ring
  conv at hs => rhs; rhs; equals ∫ x : ℂ, F x =>
    simpa only [g, rotation_apply] using
      (LinearIsometryEquiv.measurePreserving (rotation c)).integral_comp
        (rotation c).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding F
  have hmul := congrArg (fun a : ℂ => (r ^ 2 : ℝ) * a) hs
  have hc : ((r ^ 2 : ℝ) : ℂ) * (r ^ 2)⁻¹ = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), Complex.ofReal_one]
  grind

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Parameter windows for the two fusion limits -/

/-- The fusion exponent is the scaling degree of the planar integral. -/
theorem fusion_exponent_eq (γ α₁ : ℝ) (hγ : γ ≠ 0) :
    γ * (Q γ - α₁) = 2 + γ ^ 2 / 2 - γ * α₁ := by
  unfold Q
  field_simp

/-- The Taylor domain supplies the subtracted planar-integral window and `κ < 2`. -/
theorem fusion_taylor_parameters (γ α₁ : ℝ) (hγ : 0 < γ)
    (hlo : γ / 2 < α₁) (hsq : 2 < γ ^ 2) (hhi : α₁ < 2 / γ) :
    0 < γ ^ 2 / 2 ∧ γ ^ 2 / 2 < γ * α₁ ∧ γ * α₁ < 2 ∧
      γ * α₁ < γ ^ 2 / 2 + 1 ∧ 0 < γ * (Q γ - α₁) ∧
      γ * (Q γ - α₁) < 2 := by
  have hβ : γ * α₁ < 2 := by
    have := (lt_div_iff₀ hγ).mp hhi
    nlinarith
  rw [fusion_exponent_eq γ α₁ hγ.ne']
  refine ⟨by positivity, by nlinarith, hβ, by linarith, by nlinarith, by nlinarith⟩

/-- The restricted KRV domain supplies the unsubtracted difference window and `κ < 1`. -/
theorem fusion_difference_parameters (γ α₁ : ℝ) (hγ : 0 < γ)
    (hlo : γ / 2 + 1 / γ < α₁) (hhi : α₁ < 2 / γ) :
    0 < γ ^ 2 / 2 ∧ γ ^ 2 / 2 + 1 < γ * α₁ ∧ γ * α₁ < 2 ∧
      0 < γ * (Q γ - α₁) ∧ γ * (Q γ - α₁) < 1 := by
  have hβ : γ * α₁ < 2 := by
    have := (lt_div_iff₀ hγ).mp hhi
    nlinarith
  have hlo' := mul_lt_mul_of_pos_left hlo hγ
  conv at hlo' => lhs; equals γ ^ 2 / 2 + 1 => field_simp
  exact fusion_exponent_eq γ α₁ hγ.ne' ▸ ⟨by positivity, hlo', hβ, by nlinarith, by linarith⟩

/-! # Local moments uniform in the moving root -/

/-- The weighted moment comparison holds between any two centers in a bounded chart. -/
theorem fusion_weightedMoment_location_transfer
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α : ℝ) (z z₀ : ℂ) (ρ R : ℝ) (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8)
    (hR : 0 ≤ R) (hzR : ‖z‖ + ρ ≤ R) (hz₀R : ‖z₀‖ + ρ ≤ R)
    (p : ℝ) (hp : 0 < p) (hp4 : p < 4 / γ ^ 2) :
    weightedGmcBallMoment P M γ α z ρ p ≤
      (ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
          |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p|) *
        weightedGmcBallMoment P M γ α z₀ ρ p := by
  let T := ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 +
      2 * Real.log (1 + R))) / 2 * |p ^ 2 - p|)) *
      ENNReal.ofReal ((1 + R) ^ 4) ^ |p|
  -- monotone convergence in the truncation height
  have hmono : ∀ᵐ ω ∂P, Monotone fun N => (∫⁻ x in Metric.ball z ρ,
      insertionTruncWeight γ α N (x - z) ∂M ω) ^ p := by
    refine Eventually.of_forall fun ω m n hmn => ENNReal.rpow_le_rpow ?_ hp.le
    apply lintegral_mono
    intro x
    simp only [coe_insertionTruncWeight]
    exact insertionTruncWeightE_mono γ α (x - z) hmn
  have hconv := lintegral_tendsto_of_tendsto_of_monotone (fun N =>
    (gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _
      (measurable_coe_nnreal_ennreal.comp ((measurable_insertionTruncWeight γ α N).comp
        (measurable_id.sub_const z))) _ Metric.isOpen_ball.measurableSet).pow_const p) hmono (Eventually.of_forall fun ω =>
    ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
      (insertionTrunc_mass_tendsto γ α (M ω) z ρ))
  apply le_of_tendsto' hconv
  intro N
  refine (gmc_weighted_ball_moment_transfer P X hX γ hγ hγ2 M hM z z₀ ρ R hρ hρ8
    hR hzR hz₀R (insertionTruncWeight γ α N)
    (measurable_insertionTruncWeight γ α N) (N : ℝ≥0) (insertionTruncWeight_le γ α N) p hp
    hp4).trans (mul_le_mul' le_rfl ?_)
  apply lintegral_mono
  intro ω
  refine ENNReal.rpow_le_rpow ?_ hp.le
  apply lintegral_mono
  intro x
  simp only [coe_insertionTruncWeight]
  exact insertionTruncWeightE_le_weight γ α N _

/-- Subcritical weighted moments vanish with a positive power, uniformly in the unit chart. -/
theorem fusion_weightedMoment_small_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α p : ℝ) (hp : 0 < p)
    (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - α))) :
    let ξ := γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2
    0 < ξ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ r : ℝ,
      0 < r → r ≤ 1 / 8 →
      weightedGmcBallMoment P M γ α z r p ≤ C * ENNReal.ofReal (r ^ ξ) := by
  let ξ := γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2
  have hpin := (lt_min_iff.mp hpRange).2
  have hξ : 0 < ξ := by
    rw [div_mul_eq_mul_div] at hpin
    have h' : γ ^ 2 * p < 2 * γ * (Q γ - α) := by
      nlinarith only [(mul_lt_mul_of_pos_left ((lt_div_iff₀ hγ).mp hpin) hγ)]
    dsimp [ξ]
    nlinarith only [(mul_lt_mul_of_pos_left h' hp)]
  let D := ENNReal.ofReal (Real.exp
      (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + 2))) / 2 * |p ^ 2 - p|)) *
    ENNReal.ofReal ((1 + 2) ^ 4) ^ |p|
  refine ⟨hξ, D * ENNReal.ofReal ((8 : ℝ) ^ ξ) * (weightedGmcBallMoment P M γ α 0 (1 / 8) p),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_ne_top_of_nonneg (abs_nonneg p) ENNReal.ofReal_ne_top).lt_top) ENNReal.ofReal_lt_top) (weightedGmcBallMoment_lt_top_of_sharp_range P X hX γ hγ hγ2 M hM
      α 0 (1 / 8) (by norm_num) p hp hpRange), ?_⟩
  intro z hz r hr hr8
  have hscale := gmc_weighted_ball_moment_scale P X hX γ M hM α
    (c := 8 * r) (R := 1 / 8) (by positivity) (by linarith) (by norm_num) (by norm_num) p
  conv at hscale => lhs; arg 6; ring
  conv at hscale => rhs; lhs; rhs; rhs; equals ξ =>
    dsimp [ξ]
    unfold Q
    field_simp
    ring
  rw [Real.mul_rpow (by norm_num) hr.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)] at hscale
  refine le_of_le_of_eq (fusion_weightedMoment_location_transfer P X hX γ hγ hγ2 M hM α z 0 r 2
    hr hr8 (by norm_num) (by linarith) (by simp; linarith) p hp (lt_min_iff.mp hpRange).1) ?_
  rw [hscale]; ring

/-! # Rooting Coulomb inverse moments -/

/-- A fixed Coulomb mass is a measurable functional of its measure. -/
theorem fusion_measurable_coulombMass {N : ℕ} (γ : ℝ) (α : Fin N → ℝ)
    (z : Fin N → ℂ) (αinf : ℝ) :
    Measurable (coulombMass γ · α z αinf) :=
  Measure.measurable_lintegral (measurable_coulombWeight γ α z αinf)

/-! # Signed observables under the rooted identity -/

/-- Finite absolute rooted integrals allow the nonnegative identity to be read as a real identity.
Both sides are integrable; no first moment of the Coulomb mass is required. -/
theorem fusion_rooted_nonnegative_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (f : ℂ → ℝ) (hf : Measurable f) (hf0 : ∀ u, 0 ≤ f u)
    (G : Measure ℂ → ℝ≥0∞) (hG : Measurable G)
    (hb : (∫⁻ u, ENNReal.ofReal (f u) *
      (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P) ∂gmcReferenceMeasure) < ⊤) :
    Integrable (fun ω => (G (M ω)).toReal * (∫ u, f u ∂M ω)) P ∧
    Integrable (fun u => f u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal)
      gmcReferenceMeasure ∧
    (∫ ω, (G (M ω)).toReal * (∫ u, f u ∂M ω) ∂P) =
      ∫ u, f u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal
        ∂gmcReferenceMeasure := by
  /- Rooted expectations of measurable functionals are measurable in the insertion point. -/
  have fusion_rooted_expectation_measurable :
      Measurable (fun u => ∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P) := by
    let _ : IsProbabilityMeasure P := hX.1
    obtain ⟨N, hN, hf, he⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
    have heq : (fun u => ∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P) =
        (fun u => ∫⁻ ω, G (gmcRootedMeasure γ u (N ω)) ∂P) := by
      funext u
      exact lintegral_congr_ae (he.mono fun ω h => by simp [h])
    exact heq ▸ (hG.comp (measurable_gmcRootedMeasure_family N hN hf γ)).lintegral_prod_right'
  let L := fun ω => (∫⁻ u, ENNReal.ofReal (f u) ∂M ω) * G (M ω)
  let R := fun u => ENNReal.ofReal (f u) *
    (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P)
  have hL : AEMeasurable L P := by
    have hM' := gmc_measure_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
    exact ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).comp_aemeasurable hM').mul
      (hG.comp_aemeasurable hM')
  have hR := (ENNReal.measurable_ofReal.comp hf).mul
    (fusion_rooted_expectation_measurable)
  have hid : (∫⁻ ω, L ω ∂P) = ∫⁻ u, R u ∂gmcReferenceMeasure := by
    trans ∫⁻ ω, ∫⁻ u, ENNReal.ofReal (f u) * G (M ω) ∂M ω ∂P
    · apply lintegral_congr
      intro ω
      exact (lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hf)).symm
    rw [DOZZ.equatorGFF_rooted_GMC_identity P X hX γ hγ hγ2 M hM
      (fun u _ μ => ENNReal.ofReal (f u) * G μ)
      ((ENNReal.measurable_ofReal.comp (hf.comp measurable_fst)).mul
        (hG.comp (measurable_snd.comp measurable_snd)))]
    apply lintegral_congr
    intro u
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hLb := hid ▸ hb
  have heL : ∀ ω, (L ω).toReal = (G (M ω)).toReal * (∫ u, f u ∂M ω) := by
    intro ω
    rw [ENNReal.toReal_mul, mul_comm,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable]
  have heR : ∀ u, (R u).toReal = f u *
      (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal := by
    intro u
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf0 u)]
  refine ⟨(integrable_toReal_of_lintegral_ne_top hL hLb.ne).congr (ae_of_all _ heL), (integrable_toReal_of_lintegral_ne_top hR.aemeasurable hb.ne).congr (ae_of_all _ heR), ?_⟩
  rw [integral_congr_ae (ae_of_all _ fun ω => (heL ω).symm)]
  refine Eq.trans (integral_toReal hL (ae_lt_top' hL hLb.ne)) ?_
  exact congrArg ENNReal.toReal hid ▸ Eq.trans (integral_toReal hR.aemeasurable (ae_lt_top hR hb.ne)).symm (integral_congr_ae (ae_of_all _ heR))

/-- The signed rooted formula follows by separately integrating the positive and negative parts.
The sole analytic condition is the finite absolute rooted integral. -/
theorem fusion_rooted_real_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (f : ℂ → ℝ) (hf : Measurable f)
    (hfi : ∀ᵐ ω ∂P, Integrable f (M ω))
    (G : Measure ℂ → ℝ≥0∞) (hG : Measurable G)
    (hb : (∫⁻ u, ENNReal.ofReal |f u| *
      (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P) ∂gmcReferenceMeasure) < ⊤) :
    Integrable (fun ω => (G (M ω)).toReal * (∫ u, f u ∂M ω)) P ∧
    Integrable (fun u => f u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal)
      gmcReferenceMeasure ∧
    (∫ ω, (G (M ω)).toReal * (∫ u, f u ∂M ω) ∂P) =
      ∫ u, f u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal
        ∂gmcReferenceMeasure := by
  let fp := fun u => max (f u) 0
  let fn := fun u => max (-f u) 0
  obtain ⟨hLp, hRp, hep⟩ := fusion_rooted_nonnegative_integral P X hX γ hγ hγ2 M hM
    fp (hf.max measurable_const) (fun _ => le_max_right _ _) G hG (by
      apply lt_of_le_of_lt (lintegral_mono ?_) hb
      intro u
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))) le_rfl)
  obtain ⟨hLn, hRn, hen⟩ := fusion_rooted_nonnegative_integral P X hX γ hγ hγ2 M hM
    fn (hf.neg.max measurable_const) (fun _ => le_max_right _ _) G hG (by
      apply lt_of_le_of_lt (lintegral_mono ?_) hb
      intro u
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))) le_rfl)
  have hsplit : ∀ u, f u = fp u - fn u := by
    intro u
    dsimp only [fp, fn]
    by_cases h : 0 ≤ f u
    · simp
    · simp
  have heL : (fun ω => (G (M ω)).toReal * (∫ u, fp u ∂M ω) -
      (G (M ω)).toReal * (∫ u, fn u ∂M ω)) =ᵐ[P]
      (fun ω => (G (M ω)).toReal * (∫ u, f u ∂M ω)) := by
    filter_upwards [hfi] with ω hω
    rw [← mul_sub, ← integral_sub hω.pos_part hω.neg_part]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun u => (hsplit u).symm)
  have heR : (fun u => fp u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal -
      fn u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal) =
      (fun u => f u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal) := by
    funext u
    rw [← sub_mul, ← hsplit u]
  refine ⟨(hLp.sub hLn).congr heL, heR ▸ hRp.sub hRn, ?_⟩
  rw [integral_congr_ae heL.symm, integral_sub hLp hLn, hep, hen, ← integral_sub hRp hRn,
    heR]

/-! # Complex rooting for the pure second derivative kernel -/

/-- Rooting a complex spatial observable follows from the two signed real identities. -/
theorem fusion_rooted_complex_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (f : ℂ → ℂ) (hf : Measurable f)
    (hfi : ∀ᵐ ω ∂P, Integrable f (M ω))
    (G : Measure ℂ → ℝ≥0∞) (hG : Measurable G)
    (hb : (∫⁻ u, ENNReal.ofReal ‖f u‖ *
      (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P) ∂gmcReferenceMeasure) < ⊤) :
    Integrable (fun ω => (G (M ω)).toReal * (∫ u, f u ∂M ω)) P ∧
    Integrable (fun u => f u *
      (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal) gmcReferenceMeasure ∧
    (∫ ω, (G (M ω)).toReal * (∫ u, f u ∂M ω) ∂P) =
      ∫ u, f u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal
        ∂gmcReferenceMeasure := by
  obtain ⟨hLr, hRr, her⟩ := fusion_rooted_real_integral P X hX γ hγ hγ2 M hM
    (fun u => (f u).re) (Complex.measurable_re.comp hf) (hfi.mono fun _ h => h.re) G hG (by
      apply lt_of_le_of_lt (lintegral_mono ?_) hb
      intro u
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)) le_rfl)
  obtain ⟨hLi, hRi, hei⟩ := fusion_rooted_real_integral P X hX γ hγ hγ2 M hM
    (fun u => (f u).im) (Complex.measurable_im.comp hf) (hfi.mono fun _ h => h.im) G hG (by
      apply lt_of_le_of_lt (lintegral_mono ?_) hb
      intro u
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm _)) le_rfl)
  let L := fun ω => (G (M ω)).toReal * (∫ u, f u ∂M ω)
  let R := fun u => f u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal
  have heLr : (fun ω => (G (M ω)).toReal * (∫ u, (f u).re ∂M ω)) =ᵐ[P]
      (fun ω => (L ω).re) := by
    filter_upwards [hfi] with ω hω
    simp only [L, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg _ (integral_re hω)
  have heLi : (fun ω => (G (M ω)).toReal * (∫ u, (f u).im ∂M ω)) =ᵐ[P]
      (fun ω => (L ω).im) := by
    filter_upwards [hfi] with ω hω
    simp only [L, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact congrArg _ (integral_im hω)
  have hLint : Integrable L P := Integrable.re_im_iff.mp
    ⟨hLr.congr heLr, hLi.congr heLi⟩
  have hRre : Integrable (fun u => (R u).re) gmcReferenceMeasure := by
    simpa only [R, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      using hRr
  have hRim : Integrable (fun u => (R u).im) gmcReferenceMeasure := by
    simpa only [R, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      using hRi
  have hRint : Integrable R gmcReferenceMeasure := Integrable.re_im_iff.mp ⟨hRre, hRim⟩
  refine ⟨hLint, hRint, ?_⟩
  apply Complex.ext
  · calc
      _ = ∫ ω, (L ω).re ∂P := (integral_re hLint).symm
      _ = _ := integral_congr_ae heLr.symm
      _ = _ := her
      _ = ∫ u, (R u).re ∂gmcReferenceMeasure := by
        apply integral_congr_ae
        filter_upwards [] with u
        simp [R, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      _ = _ := integral_re hRint
  · calc
      _ = ∫ ω, (L ω).im ∂P := (integral_im hLint).symm
      _ = _ := integral_congr_ae heLi.symm
      _ = _ := hei
      _ = ∫ u, (R u).im ∂gmcReferenceMeasure := by
        apply integral_congr_ae
        filter_upwards [] with u
        simp [R, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      _ = _ := integral_im hRint

/-! # Recovering samplewise spatial integrability from the absolute rooted bound -/

/-- If the weighting functional is nonzero almost surely, the absolute rooted bound implies
samplewise integrability of the spatial observable. -/
theorem fusion_rooted_spatial_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (f : ℂ → ℂ) (hf : Measurable f)
    (G : Measure ℂ → ℝ≥0∞) (hG : Measurable G)
    (hG0 : ∀ᵐ ω ∂P, G (M ω) ≠ 0)
    (hb : (∫⁻ u, ENNReal.ofReal ‖f u‖ *
      (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P) ∂gmcReferenceMeasure) < ⊤) :
    ∀ᵐ ω ∂P, Integrable f (M ω) := by
  let L := fun ω => (∫⁻ u, ENNReal.ofReal ‖f u‖ ∂M ω) * G (M ω)
  have hM' := gmc_measure_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
  have hL : AEMeasurable L P :=
    ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf.norm)).comp_aemeasurable hM').mul
      (hG.comp_aemeasurable hM')
  have hid : (∫⁻ ω, L ω ∂P) = ∫⁻ u, ENNReal.ofReal ‖f u‖ *
      (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P) ∂gmcReferenceMeasure := by
    trans ∫⁻ ω, ∫⁻ u, ENNReal.ofReal ‖f u‖ * G (M ω) ∂M ω ∂P
    · apply lintegral_congr
      intro ω
      exact (lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hf.norm)).symm
    rw [DOZZ.equatorGFF_rooted_GMC_identity P X hX γ hγ hγ2 M hM
      (fun u _ μ => ENNReal.ofReal ‖f u‖ * G μ)
      ((ENNReal.measurable_ofReal.comp (hf.norm.comp measurable_fst)).mul
        (hG.comp (measurable_snd.comp measurable_snd)))]
    apply lintegral_congr
    intro u
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hLb : (∫⁻ ω, L ω ∂P) < ⊤ := hid ▸ hb
  filter_upwards [ae_lt_top' hL hLb.ne, hG0] with ω hω h0
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  by_contra ht
  have ht' : (∫⁻ u, ENNReal.ofReal ‖f u‖ ∂M ω) = ⊤ := not_lt_top_iff.mp ht
  dsimp only [L] at hω
  rw [ht', ENNReal.top_mul h0] at hω
  exact lt_irrefl _ hω

/-! # The charge shift in the fusion coefficient -/

/-- The zero-root density fuses the two charges at zero into `α₁ + γ/2`. -/
theorem fusion_coulombWeight_root_zero (γ α₁ α₂ α₃ : ℝ) {x : ℂ} (hx : x ≠ 0) :
    ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel 0 x)) *
      coulombWeight γ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ x =
      coulombWeight γ ![α₁ + γ / 2, α₂] ![0, 1] α₃ x := by
  have hn := norm_pos_iff.mpr hx
  have hp : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hd := div_pos hp hn
  conv_lhs => lhs; rhs; equals (normPlus x / ‖x‖) ^ (γ ^ 2) =>
    have hn := norm_pos_iff.mpr hx
    have hp : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [Real.rpow_def_of_pos (div_pos hp hn), Real.log_div hp.ne' hn.ne']
    simp only [gffKernel, zero_sub, norm_neg, normPlus, norm_zero, max_eq_left zero_le_one,
      Real.log_one, add_zero]
    congr 1
    ring
  simp only [coulombWeight, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, sub_zero, coulombWeight_rpow_ofReal hd]
  rw [← mul_assoc, ← mul_assoc, coulombWeight_ofReal_rpow_mul hd,
    ← mul_assoc, coulombWeight_ofReal_rpow_mul hd]
  ring

/-- For an atomless zero root, the rooted mass equals the mass with shifted charge. -/
theorem fusion_rootedMass_charge_shift (γ α₁ α₂ α₃ : ℝ) (μ : Measure ℂ)
    (hμ : μ {0} = 0) :
    coulombMass γ (gmcRootedMeasure γ 0 μ) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ =
      coulombMass γ μ ![α₁ + γ / 2, α₂] ![0, 1] α₃ := by
  have hd : Measurable (fun x =>
      ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel 0 x))) := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_pointRootPotential.comp
      (measurable_const.prodMk measurable_id))).exp
  rw [coulombMass_eq_lintegral_coulombWeight, gmcRootedMeasure,
    lintegral_withDensity_eq_lintegral_mul μ hd (measurable_coulombWeight _ _ _ _),
    coulombMass_eq_lintegral_coulombWeight]
  apply lintegral_congr_ae
  have hx : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]
    simpa using hμ
  filter_upwards [hx] with x hx
  exact fusion_coulombWeight_root_zero γ α₁ α₂ α₃ hx

/-- The rooted mass used in fusion has the shifted-charge interpretation almost surely. -/
theorem fusion_gammaHalfRootedMass_eq_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ : ℝ) :
    ∀ᵐ ω ∂P, gammaHalfRootedMass γ α₁ α₂ α₃ M ω =
      coulombMass γ (M ω) ![α₁ + γ / 2, α₂] ![0, 1] α₃ := by
  filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0] with ω hω
  exact fusion_rootedMass_charge_shift γ α₁ α₂ α₃ _ hω

/-! # A uniform lower bound for the rooted density

The covariance kernel is bounded below globally. Thus rooting preserves every fixed-disk
lower bound for the mass, uniformly in the location of the root.
-/

/-- The equator covariance is bounded below even with the totalized diagonal value. -/
theorem fusion_gffKernel_lower (u x : ℂ) : -Real.log 2 ≤ gffKernel u x := by
  have hu : 1 ≤ normPlus u := le_max_left _ _
  have hx : 1 ≤ normPlus x := le_max_left _ _
  have hu0 : 0 < normPlus u := lt_of_lt_of_le zero_lt_one hu
  have hx0 : 0 < normPlus x := lt_of_lt_of_le zero_lt_one hx
  have hud : ‖u‖ ≤ normPlus u := le_max_right _ _
  have hxd : ‖x‖ ≤ normPlus x := le_max_right _ _
  have hb : ‖u - x‖ ≤ 2 * (normPlus u * normPlus x) := by
    have h1 := le_mul_of_one_le_right hu0.le hx
    have h2 := le_mul_of_one_le_left hx0.le hu
    have hn := norm_sub_le u x
    linarith
  by_cases hdiag : u = x
  · subst x
    simp only [gffKernel, sub_self, norm_zero, Real.log_zero, neg_zero, zero_add]
    have hlog := Real.log_nonneg hu
    have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  · have hlog := Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hdiag)) hb
    rw [Real.log_mul (by norm_num) (mul_pos hu0 hx0).ne',
      Real.log_mul hu0.ne' hx0.ne'] at hlog
    unfold gffKernel
    linarith

/-- Rooting uniformly preserves a lower bound for any Coulomb mass. -/
theorem fusion_rootedCoulombMass_lower {N : ℕ} (γ : ℝ) (u : ℂ) (μ : Measure ℂ)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ) :
    ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)) * coulombMass γ μ α z αinf ≤
      coulombMass γ (gmcRootedMeasure γ u μ) α z αinf := by
  have hd : Measurable (fun x =>
      ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x))) := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_pointRootPotential.comp
      (measurable_const.prodMk measurable_id))).exp
  rw [coulombMass_eq_lintegral_coulombWeight, coulombMass_eq_lintegral_coulombWeight,
    gmcRootedMeasure, lintegral_withDensity_eq_lintegral_mul μ hd
      (measurable_coulombWeight _ _ _ _),
    ← lintegral_const_mul _ (measurable_coulombWeight _ _ _ _)]
  exact lintegral_mono fun x => mul_le_mul' (by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (fusion_gffKernel_lower u x) (sq_nonneg γ)
      linarith) le_rfl

/-- Every nonpositive power of the rooted mass is dominated by a fixed-disk inverse power. -/
theorem fusion_rootedMass_inverse_domination {N : ℕ} (γ : ℝ) (u : ℂ) (μ : Measure ℂ)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ) (hz : ∀ j, ‖z j‖ ≤ 1)
    (s : ℝ) (hs : s ≤ 0) :
    ENNReal.rpow (coulombMass γ (gmcRootedMeasure γ u μ) α z αinf) s ≤
      ENNReal.rpow
        (ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)) *
          (ENNReal.ofReal (2 ^ (-∑ j, |γ * α j|)) *
            ENNReal.ofReal (4 ^ (-|γ * αinf|)))) s *
        ENNReal.rpow (μ (Metric.ball 3 (1 / 8))) s := by
  /- A fixed disk lower bound is uniform in all roots in the unit disk and in the rooting point. -/
  have fusion_rootedMass_disk_lower :
      (ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)) *
        (ENNReal.ofReal (2 ^ (-∑ j, |γ * α j|)) *
          ENNReal.ofReal (4 ^ (-|γ * αinf|)))) *
        μ (Metric.ball 3 (1 / 8)) ≤
        coulombMass γ (gmcRootedMeasure γ u μ) α z αinf := by
    apply le_trans ?_ (fusion_rootedCoulombMass_lower γ u μ α z αinf)
    simpa only [show (2 : ℝ) + 2 = 4 by norm_num,
      show (((2 : ℝ) + 1 : ℝ) : ℂ) = 3 by norm_num, mul_assoc] using
      mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)))) (coulombMass_ge_exterior_ball μ γ α z αinf
        (Rr := 2) (by norm_num) (fun j => by linarith [hz j]))
  have h := ennreal_rpow_antitone_of_nonpos
    (fusion_rootedMass_disk_lower) hs
  rwa [ennreal_mul_rpow_of_ne_zero_ne_top _ _ (by
    apply mul_ne_zero
    · positivity
    · positivity) (by finiteness)] at h

/-- The fixed-disk domination gives a uniform finite inverse moment for all rooting points. -/
theorem fusion_rootedMass_inverse_moment_uniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) {N : ℕ} (α : Fin N → ℝ) (αinf s : ℝ) (hs : s ≤ 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (u : ℂ) (z : Fin N → ℂ), (∀ j, ‖z j‖ ≤ 1) →
      (∫⁻ ω, ENNReal.rpow (coulombMass γ (gmcRootedMeasure γ u (M ω)) α z αinf) s ∂P) ≤ C := by
  let c := ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)) *
    (ENNReal.ofReal (2 ^ (-∑ j, |γ * α j|)) *
      ENNReal.ofReal (4 ^ (-|γ * αinf|)))
  refine ⟨ENNReal.rpow c s * gmcMassMoment P M (Metric.ball (3 : ℂ) (1 / 8)) s,
    ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero (by
      apply mul_ne_zero
      · positivity
      · positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))).lt_top (gmc_ball_moment_lt_top_any_center P X hX γ hγ hγ2 M hM
      3 (1 / 8) (by norm_num) le_rfl s (lt_of_le_of_lt hs (by positivity))), ?_⟩
  intro u z hz
  refine le_of_le_of_eq (lintegral_mono fun ω => fusion_rootedMass_inverse_domination γ u _ α z αinf hz s hs) ?_
  simp only [ENNReal.rpow_eq_pow]
  rw [lintegral_const_mul'' _ ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
    Metric.isOpen_ball.measurableSet).pow_const s)]
  rfl

/-! # The real fusion kernel and the Coulomb mass -/

/-- Off the insertion points, the real fusion kernel is the Coulomb weight. -/
theorem fusion_gammaHalfKernel_weight (γ α₁ α₂ α₃ : ℝ) (z x : ℂ)
    (hxz : x ≠ z) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) =
      coulombWeight γ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ x := by
  have hp : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h0 := norm_pos_iff.mpr hx0
  have h1 := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  have hz := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  simp only [coulombWeight, Fin.prod_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.prod_univ_zero, mul_one, sub_zero]
  rw [coulombWeight_rpow_ofReal (div_pos hp hz), coulombWeight_rpow_ofReal (div_pos hp h0),
    coulombWeight_rpow_ofReal (div_pos hp h1), coulombWeight_rpow_ofReal hp,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hp h0).le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hp hz).le _), ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (div_pos hp hz).le _)
        (mul_nonneg (Real.rpow_nonneg (div_pos hp h0).le _)
          (Real.rpow_nonneg (div_pos hp h1).le _)))]
  congr 1
  unfold gammaHalfKernel
  rw [Real.div_rpow hp.le hz.le, Real.div_rpow hp.le h0.le, Real.div_rpow hp.le h1.le]
  conv_lhs => lhs; rhs; rhs; equals γ * (-γ / 2) + γ * α₁ + γ * α₂ + γ * α₃ => ring
  rw [Real.rpow_add hp, Real.rpow_add hp, Real.rpow_add hp]
  rw [show γ * (-γ / 2) = -(γ ^ 2 / 2) by ring, Real.rpow_neg hz.le]
  grind

/-- The mass in the fusion moment is the integral of the displayed real kernel. -/
theorem fusion_gammaHalfMass_kernel (γ α₁ α₂ α₃ : ℝ) (z : ℂ) (μ : Measure ℂ)
    (hz : μ {z} = 0) (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ =
      ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ := by
  rw [coulombMass_eq_lintegral_coulombWeight]
  apply lintegral_congr_ae
  have haz : ∀ᵐ x ∂μ, x ≠ z := by rw [ae_iff]; simpa using hz
  have ha0 : ∀ᵐ x ∂μ, x ≠ 0 := by rw [ae_iff]; simpa using h0
  have ha1 : ∀ᵐ x ∂μ, x ≠ 1 := by rw [ae_iff]; simpa using h1
  filter_upwards [haz, ha0, ha1] with x hxz hx0 hx1
  exact (fusion_gammaHalfKernel_weight γ α₁ α₂ α₃ z x hxz hx0 hx1).symm

/-- The fusion kernel is jointly measurable in the negative insertion and the integration point. -/
theorem fusion_measurable_gammaHalfKernel (γ α₁ α₂ α₃ : ℝ) :
    Measurable (fun q : ℂ × ℂ => gammaHalfKernel γ α₁ α₂ α₃ q.1 q.2) := by
  unfold gammaHalfKernel normPlus
  fun_prop

/-- Away from the limiting root, the moving rooted kernel converges pointwise. -/
theorem fusion_rootedKernel_tendsto (moving : Bool) (γ α₁ α₂ α₃ : ℝ) (y x : ℂ) (hx : x ≠ 0) :
    Filter.Tendsto (fun z => gammaHalfKernel γ α₁ α₂ α₃ (fusionInsertion moving z) x *
        Real.exp (γ ^ 2 * gffKernel (y * z) x)) (nhds 0)
      (nhds (gammaHalfKernel γ α₁ α₂ α₃ 0 x * Real.exp (γ ^ 2 * gffKernel 0 x))) := by
  have hk : ContinuousAt (gammaHalfKernel γ α₁ α₂ α₃ · x) 0 := by
    apply ContinuousAt.div_const
    apply ContinuousAt.mul_const
    apply ContinuousAt.rpow_const
    · fun_prop
    · left
      simpa using norm_ne_zero_iff.mpr hx
  have hg : ContinuousAt (fun z => gffKernel (y * z) x) 0 := by
    unfold gffKernel normPlus
    apply ContinuousAt.add
    · apply ContinuousAt.add
      · apply ContinuousAt.neg
        apply ContinuousAt.log
        · fun_prop
        · simpa using norm_ne_zero_iff.mpr hx
      · apply ContinuousAt.log
        · fun_prop
        · simp
    · exact continuousAt_const
  have h : Continuous (fusionInsertion moving) := by
    cases moving
    · exact continuous_const
    exact continuous_id
  simpa [Function.comp_def] using ((hk.tendsto.comp (show Filter.Tendsto (fusionInsertion moving)
    (nhds 0) (nhds 0) by simpa using h.continuousAt (x := 0) |>.tendsto)).mul
    (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hg)).tendsto)

/-! # Fused-charge domination of the local rooted kernel -/

/-- On the half-unit disk the remaining insertion at one contributes a bounded factor. -/
theorem fusion_oneRoot_factor_bound (x : ℂ) (hx : ‖x‖ ≤ 1 / 2) (e : ℝ) :
    (‖x - 1‖ ^ e)⁻¹ ≤ (2 : ℝ) ^ |e| := by
  have hd : (1 / 2 : ℝ) ≤ ‖x - 1‖ := by
    have h := norm_sub_norm_le (1 : ℂ) x
    rw [norm_sub_rev] at h
    norm_num at h
    linarith
  rw [← Real.rpow_neg (by linarith : 0 ≤ ‖x - 1‖)]
  simpa using coulombWeight_rpow_le (L := 2) (by norm_num)
    (y := ‖x - 1‖) (by norm_num; exact hd) (by
      have h := norm_sub_le x 1
      norm_num at h
      linarith) (-e)

/-- The local rooted kernel is bounded by the sum of the two fused-charge weights. -/
theorem fusion_rootedKernel_local_bound (moving : Bool) (γ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ)
    (hα : γ / 2 ≤ α₁) (y z x : ℂ) (hy : y ≠ 0)
    (hx : x ≠ 0) (hxu : x ≠ y * z) (hsmall : ‖x‖ ≤ 1 / 2)
    (hu : ‖y * z‖ ≤ 1) :
    gammaHalfKernel γ α₁ α₂ α₃ (fusionInsertion moving z) x * Real.exp (γ ^ 2 * gffKernel (y * z) x) ≤
      (2 ^ |γ * α₂| * (1 + 2 / ‖y‖) ^ (γ ^ 2 / 2)) *
        (‖x‖ ^ (-γ * (α₁ + γ / 2)) + ‖x - y * z‖ ^ (-γ * (α₁ + γ / 2))) := by
  /- The colliding singularities have the fused exponent at either root. -/
  have fusion_movingRoot_power_bound :
      ‖x - fusionInsertion moving z‖ ^ (γ ^ 2 / 2) / (‖x‖ ^ (γ * α₁) * ‖x - y * z‖ ^ (γ ^ 2)) ≤
        (1 + 2 / ‖y‖) ^ (γ ^ 2 / 2) *
          (‖x‖ ^ (-γ * (α₁ + γ / 2)) + ‖x - y * z‖ ^ (-γ * (α₁ + γ / 2))) := by
    have h := fusion_mixed_power_bound _ _ _
      _ (γ ^ 2 / 2) (γ * α₁)
      (norm_pos_iff.mpr hx) (norm_pos_iff.mpr (sub_ne_zero.mpr hxu)) (norm_nonneg _)
      (by positivity) (by positivity) (by
        have h := mul_le_mul_of_nonneg_left hα hγ.le
        nlinarith only [h]) (fusion_movingRoot_distance_bound moving y z x hy)
    have he : 2 * (γ ^ 2 / 2) = γ ^ 2 := by ring
    have he' : -(γ * α₁ + γ ^ 2 / 2) = -γ * (α₁ + γ / 2) := by ring
    simpa [he, he'] using h
  have hpx : normPlus x = 1 := max_eq_left (by linarith)
  have hpu : normPlus (y * z) = 1 := max_eq_left hu
  have hd : 0 < ‖x - y * z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxu)
  conv_lhs => rhs; equals ‖x - y * z‖ ^ (-γ ^ 2) =>
    rw [gffKernel, hpx, hpu, Real.log_one, add_zero, add_zero,
      norm_sub_rev, Real.rpow_def_of_pos hd]
    congr 1
    ring
  unfold gammaHalfKernel
  rw [hpx, Real.one_rpow, mul_one, Real.rpow_neg hd.le]
  trans (‖x - fusionInsertion moving z‖ ^ (γ ^ 2 / 2) /
    (‖x‖ ^ (γ * α₁) * ‖x - y * z‖ ^ (γ ^ 2))) * 2 ^ |γ * α₂|
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (fusion_oneRoot_factor_bound x hsmall _) (by positivity))
    ring
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (fusion_movingRoot_power_bound) (by positivity)) ?_
  ring

/-- The small-disk contribution is bounded by local masses with the fused charge. -/
theorem fusion_rootedKernel_smallBall_le (moving : Bool) (γ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ)
    (hα : γ / 2 ≤ α₁) (y z : ℂ) (hy : y ≠ 0) (μ : Measure ℂ)
    (h0 : μ {0} = 0) (hu0 : μ {y * z} = 0)
    (δ : ℝ) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) (huδ : ‖y * z‖ ≤ δ) :
    (∫⁻ x in Metric.ball 0 δ,
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ (fusionInsertion moving z) x *
        Real.exp (γ ^ 2 * gffKernel (y * z) x)) ∂μ) ≤
      ENNReal.ofReal (2 ^ |γ * α₂| * (1 + 2 / ‖y‖) ^ (γ ^ 2 / 2)) *
        (weightedGmcBallMass γ μ (α₁ + γ / 2) 0 δ +
          weightedGmcBallMass γ μ (α₁ + γ / 2) (y * z) (2 * δ)) := by
  let C := 2 ^ |γ * α₂| * (1 + 2 / ‖y‖) ^ (γ ^ 2 / 2)
  let w : ℂ → ℝ≥0∞ := fun x => ENNReal.rpow (ENNReal.ofReal ‖x‖) (-γ * (α₁ + γ / 2))
  let v : ℂ → ℝ≥0∞ := fun x => ENNReal.rpow (ENNReal.ofReal ‖x - y * z‖) (-γ * (α₁ + γ / 2))
  have hw : Measurable w := by
    measurability
  have hv : Measurable v := by
    measurability
  have ha0 : ∀ᵐ x ∂μ.restrict (Metric.ball 0 δ), x ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa using h0
  have hau : ∀ᵐ x ∂μ.restrict (Metric.ball 0 δ), x ≠ y * z := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa using hu0
  have hbound : (∫⁻ x in Metric.ball 0 δ,
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ (fusionInsertion moving z) x *
        Real.exp (γ ^ 2 * gffKernel (y * z) x)) ∂μ) ≤
      ∫⁻ x in Metric.ball 0 δ, ENNReal.ofReal C * (w x + v x) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ha0, hau, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx0 hxu hx
    have hxδ : ‖x‖ < δ := by simpa using hx
    have h := ENNReal.ofReal_le_ofReal
      (fusion_rootedKernel_local_bound moving γ α₁ α₂ α₃ hγ hα y z x hy hx0 hxu
        (by linarith) (by linarith))
    apply h.trans_eq
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    dsimp [w, v]
    rw [ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hx0),
      ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxu))]
  have hsub : Metric.ball (0 : ℂ) δ ⊆ Metric.ball (y * z) (2 * δ) := by
    intro x hx
    have hxδ : ‖x‖ < δ := by simpa using hx
    have h := norm_sub_le x (y * z)
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  trans ENNReal.ofReal C * ((∫⁻ x in Metric.ball 0 δ, w x ∂μ) +
    ∫⁻ x in Metric.ball 0 δ, v x ∂μ)
  · refine le_of_le_of_eq hbound ?_
    have hsum : Measurable (fun x => w x + v x) := hw.add hv
    rw [lintegral_const_mul _ hsum, lintegral_add_left hw]
  apply mul_le_mul' le_rfl
  simp only [weightedGmcBallMass, sub_zero]
  gcongr

end DOZZ.Proofs
