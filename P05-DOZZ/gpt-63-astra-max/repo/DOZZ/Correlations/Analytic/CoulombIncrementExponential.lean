/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Correlations.Analytic.NormalizedObservableIncrement
public import DOZZ.ShiftEquations.PoleSubtracted.CutoffMoments

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-! The threshold and Hölder estimate for the complex annular increments. -/

/-- Splitting at an annular mass threshold converts a small positive moment and a higher
moment envelope into an explicit bound for the complex increment. -/
theorem annular_threshold_estimate
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y D B F : Ω → ℝ≥0∞) (hY : Measurable Y)
    (hB : AEMeasurable B P) (u : ℝ≥0∞) (hu : u ≠ 0) (hu' : u ≠ ⊤)
    (m q : ℝ) (hm : 0 < m) (hq : 1 < q)
    (hsmall : ∀ᵐ ω ∂P, Y ω < u → F ω ≤ u * D ω)
    (hlarge : ∀ᵐ ω ∂P, F ω ≤ B ω) :
    (∫⁻ ω, F ω ∂P) ≤ u * (∫⁻ ω, D ω ∂P) +
      (∫⁻ ω, B ω ^ q ∂P) ^ (1 / q) *
        ((∫⁻ ω, Y ω ^ m ∂P) / u ^ m) ^ (1 / (q / (q - 1))) := by
  let S := {ω | u ≤ Y ω}
  have hS : MeasurableSet S := hY measurableSet_Ici
  let I : Ω → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hI : Measurable I := measurable_const.indicator hS
  have hp : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
  have hIp : (∫⁻ ω, I ω ^ (q / (q - 1)) ∂P) = P S := by
    conv_lhs => rhs; equals I =>
      funext ω
      by_cases hω : ω ∈ S
      · simp [I, Set.indicator_of_mem hω, ENNReal.one_rpow]
      · simp [I, Set.indicator_of_notMem hω, ENNReal.zero_rpow_of_pos hp]
    rw [lintegral_indicator_const hS]
    exact one_mul _
  calc
    (∫⁻ ω, F ω ∂P) ≤ ∫⁻ ω, u * D ω + B ω * I ω ∂P := lintegral_mono_ae (by
      filter_upwards [hsmall, hlarge] with ω hs hl
      by_cases hω : ω ∈ S
      · simpa only [I, Set.indicator_of_mem hω, mul_one] using
          hl.trans le_add_self
      · exact (hs (lt_of_not_ge hω)).trans le_self_add)
    _ = u * (∫⁻ ω, D ω ∂P) + ∫⁻ ω, B ω * I ω ∂P := by
      rw [lintegral_add_right' _ (by fun_prop),
        lintegral_const_mul' _ _ hu']
    _ ≤ u * (∫⁻ ω, D ω ∂P) +
        (∫⁻ ω, B ω ^ q ∂P) ^ (1 / q) * P S ^ (1 / (q / (q - 1))) := add_le_add_right (by
        simpa [hIp] using lintegral_mul_le_holder hB hI.aemeasurable hq) _
    _ ≤ _ := add_le_add_right
      (mul_le_mul_right (ENNReal.rpow_le_rpow (by
        exact (measure_mono (fun ω hω => ENNReal.rpow_le_rpow hω hm.le)).trans (meas_ge_le_lintegral_div
          (hY.aemeasurable.pow_const m) (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hu) hu').ne'
          (ENNReal.rpow_ne_top_of_nonneg hm.le hu')))
        (show 0 ≤ 1 / (q / (q - 1)) from (one_div_pos.mpr hp).le)) _) _

/-! The threshold estimate for the a.e. measurable masses of an arbitrary GMC version. -/

/-- Passing to a measurable representative permits the threshold estimate for the literal
mass of any `IsGMCOf` version. -/
theorem annular_threshold_estimate_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y D B F : Ω → ℝ≥0∞) (hY : AEMeasurable Y P)
    (hB : AEMeasurable B P) (u : ℝ≥0∞) (hu : u ≠ 0) (hu' : u ≠ ⊤)
    (m q : ℝ) (hm : 0 < m) (hq : 1 < q)
    (hsmall : ∀ᵐ ω ∂P, Y ω < u → F ω ≤ u * D ω)
    (hlarge : ∀ᵐ ω ∂P, F ω ≤ B ω) :
    (∫⁻ ω, F ω ∂P) ≤ u * (∫⁻ ω, D ω ∂P) +
      (∫⁻ ω, B ω ^ q ∂P) ^ (1 / q) *
        ((∫⁻ ω, Y ω ^ m ∂P) / u ^ m) ^ (1 / (q / (q - 1))) := by
  have he : (∫⁻ ω, hY.mk Y ω ^ m ∂P) = ∫⁻ ω, Y ω ^ m ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hY.ae_eq_mk] with ω hω
    rw [hω]
  simpa only [he] using annular_threshold_estimate P _ D B F
    hY.measurable_mk hB u hu hu' m q hm hq (by
      filter_upwards [hsmall, hY.ae_eq_mk] with ω hω he
      simpa only [← he] using hω) hlarge

/-! The threshold estimate with one common envelope for both signs of the mass power. -/

/-- A lower negative-power envelope and an upper positive-power envelope control both terms in
the annular threshold estimate. No first-moment hypothesis on the annular mass is used. -/
theorem cpow_common_threshold
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (L Z Y U : Ω → ℝ) (lo hi : ℝ) (p : ℂ)
    (hY : AEMeasurable Y P)
    (hH : AEMeasurable (fun ω => ENNReal.ofReal (L ω ^ lo + U ω ^ hi)) P)
    (hL : ∀ᵐ ω ∂P, 0 < L ω) (hLZ : ∀ᵐ ω ∂P, L ω ≤ Z ω)
    (hYpos : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hZU : ∀ᵐ ω ∂P, Z ω + Y ω ≤ U ω)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hlop : lo ≤ p.re - 1) (hphi : p.re ≤ hi)
    (u : ℝ) (hu : 0 < u) (m q : ℝ) (hm : 0 < m) (hq : 1 < q) :
    (∫⁻ ω, ENNReal.ofReal ‖((Z ω + Y ω : ℝ) : ℂ) ^ p - Z ω ^ p‖ ∂P) ≤
      ENNReal.ofReal u * ENNReal.ofReal (2 * ‖p‖) *
        (∫⁻ ω, ENNReal.ofReal (L ω ^ lo + U ω ^ hi) ∂P) +
      (ENNReal.ofReal 2 ^ q *
        (∫⁻ ω, ENNReal.ofReal (L ω ^ lo + U ω ^ hi) ^ q ∂P)) ^ (1 / q) *
        ((∫⁻ ω, ENNReal.ofReal (Y ω) ^ m ∂P) / ENNReal.ofReal u ^ m) ^
          (1 / (q / (q - 1))) := by
  let H (ω : Ω) := ENNReal.ofReal (L ω ^ lo + U ω ^ hi)
  let F (ω : Ω) := ENNReal.ofReal ‖((Z ω + Y ω : ℝ) : ℂ) ^ p - Z ω ^ p‖
  have hs : ∀ᵐ ω ∂P, ENNReal.ofReal (Y ω) < ENNReal.ofReal u →
      F ω ≤ ENNReal.ofReal u * (ENNReal.ofReal (2 * ‖p‖) * H ω) := by
    filter_upwards [hL, hLZ, hYpos, hZU] with ω hL hLZ hY hZU hsmall
    have hyu := (ENNReal.ofReal_lt_ofReal_iff hu).mp hsmall
    have he := (cpow_common_envelope _ _ _ _ lo hi p
      hL hLZ hY hZU hlo hhi hlop hphi).1
    have hU := (hL.trans_le hLZ).trans_le
      ((le_add_of_nonneg_right hY).trans hZU)
    have hE : 0 ≤ L ω ^ lo + U ω ^ hi :=
      add_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg hU.le _)
    have hnonneg : 0 ≤ 2 * ‖p‖ := by positivity
    have hh := ENNReal.ofReal_le_ofReal (he.trans (mul_le_mul_of_nonneg_left hyu.le
      (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hE)))
    rw [ENNReal.ofReal_mul (mul_nonneg hnonneg hE),
      ENNReal.ofReal_mul hnonneg] at hh
    simpa only [F, H, mul_comm, mul_left_comm, mul_assoc] using hh
  have hb : (∫⁻ ω, (ENNReal.ofReal 2 * H ω) ^ q ∂P) =
      ENNReal.ofReal 2 ^ q * ∫⁻ ω, H ω ^ q ∂P := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q)]
    exact lintegral_const_mul'' _ (hH.pow_const q)
  simpa only [lintegral_const_mul'' _ hH, hb, H, F, mul_assoc] using annular_threshold_estimate_ae P
    (fun ω => ENNReal.ofReal (Y ω)) (fun ω => ENNReal.ofReal (2 * ‖p‖) * H ω)
    (fun ω => ENNReal.ofReal 2 * H ω) F (ENNReal.measurable_ofReal.comp_aemeasurable hY)
    (aemeasurable_const.mul hH) (ENNReal.ofReal u) (ENNReal.ofReal_pos.mpr hu).ne'
    ENNReal.ofReal_ne_top m q hm hq hs (by
      filter_upwards [hL, hLZ, hYpos, hZU] with ω hL hLZ hY hZU
      simpa only [F, H, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using
        ENNReal.ofReal_le_ofReal (cpow_common_envelope (L ω) (Z ω) (Y ω) (U ω) lo hi p
          hL hLZ hY hZU hlo hhi hlop hphi).2)

/-! Converting negative lower-mass and positive upper-mass moments to envelope moments. -/

/-- The common real mass envelope has a uniform higher-moment bound whenever its two
endpoint ENNReal moments do. This includes zero and negative endpoint orders. -/
theorem mass_envelope_moment_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L U : Ω → ℝ≥0∞)
    (hL : AEMeasurable L P) (hU : AEMeasurable U P)
    (hLp : ∀ᵐ ω ∂P, L ω ≠ 0 ∧ L ω ≠ ⊤)
    (hUp : ∀ᵐ ω ∂P, U ω ≠ 0 ∧ U ω ≠ ⊤)
    (lo hi q : ℝ) (hq : 1 ≤ q) (KL KU : ℝ≥0∞)
    (hbL : (∫⁻ ω, L ω ^ (lo * q) ∂P) ≤ KL)
    (hbU : (∫⁻ ω, U ω ^ (hi * q) ∂P) ≤ KU) :
    (∫⁻ ω, ENNReal.ofReal ((L ω).toReal ^ lo + (U ω).toReal ^ hi) ^ q ∂P) ≤
      2 ^ (q - 1) * (KL + KU) := by
  have he : ∀ᵐ ω ∂P,
      ENNReal.ofReal ((L ω).toReal ^ lo + (U ω).toReal ^ hi) = L ω ^ lo + U ω ^ hi := by
    filter_upwards [hLp, hUp] with ω hl hu
    rw [ENNReal.ofReal_add (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hl.1 hl.2),
      ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hu.1 hu.2),
      ENNReal.ofReal_toReal hl.2, ENNReal.ofReal_toReal hu.2]
  refine le_trans ?_ (mul_le_mul' le_rfl (add_le_add hbL hbU))
  rw [← lintegral_add_left' (hL.pow_const _), ← lintegral_const_mul'' _ (by fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [he] with ω hω
  rw [hω]
  simpa only [← ENNReal.rpow_mul] using
    ENNReal.rpow_add_le_mul_rpow_add_rpow (L ω ^ lo) (U ω ^ hi) hq

/-! The common-envelope threshold estimate for the actual nested Coulomb masses. -/

/-- The actual nested Coulomb mass-power increment has the common-envelope threshold bound.
The lower envelope is one charge-independent disk mass, and the upper envelope is the full
Coulomb mass. -/
theorem coulomb_nested_increment_threshold
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (hz : Function.Injective z) (αinf A : ℝ)
    (hα : ∀ i, |α i| ≤ A) (hinf : |αinf| ≤ A)
    (ha : ∀ i, α i < Q γ) (hiinf : αinf < Q γ)
    (O₀ O₁ : Set ℂ) (h₀ : MeasurableSet O₀) (h₁ : MeasurableSet O₁) (hsub : O₀ ⊆ O₁)
    (R : ℝ) (hR : 1 ≤ R) (hzR : ∀ i, 2 * ‖z i‖ ≤ R)
    (hO : Metric.ball (((R + 1 : ℝ)) : ℂ) (1 / 8) ⊆ O₀)
    (lo hi : ℝ) (p : ℂ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (hlop : lo ≤ p.re - 1) (hphi : p.re ≤ hi)
    (u m q : ℝ) (hu : 0 < u) (hm : 0 < m) (hq : 1 < q) :
    let c := ENNReal.ofReal (2 ^ (-(N * (γ * A)))) *
      ENNReal.ofReal ((R + 2) ^ (-(γ * A)))
    let H := fun ω => ENNReal.ofReal
      ((c * M ω (Metric.ball (R + 1 : ℝ) (1 / 8))).toReal ^ lo +
        (coulombMass γ (M ω) α z αinf).toReal ^ hi)
    (∫⁻ ω, ENNReal.ofReal
      ‖((∫⁻ x in O₁, coulombWeight γ α z αinf x ∂M ω).toReal : ℂ) ^ p -
        (∫⁻ x in O₀, coulombWeight γ α z αinf x ∂M ω).toReal ^ p‖ ∂P) ≤
      ENNReal.ofReal u * ENNReal.ofReal (2 * ‖p‖) * (∫⁻ ω, H ω ∂P) +
      (ENNReal.ofReal 2 ^ q * (∫⁻ ω, H ω ^ q ∂P)) ^ (1 / q) *
        ((∫⁻ ω, ENNReal.ofReal
          (∫⁻ x in O₁ \ O₀, coulombWeight γ α z αinf x ∂M ω).toReal ^ m ∂P) /
          ENNReal.ofReal u ^ m) ^ (1 / (q / (q - 1))) := by
  dsimp only
  let c := ENNReal.ofReal (2 ^ (-(N * (γ * A)))) *
    ENNReal.ofReal ((R + 2) ^ (-(γ * A)))
  let B := Metric.ball (((R + 1 : ℝ)) : ℂ) (1 / 8)
  let L (ω : Ω) := (c * M ω B).toReal
  let Z (ω : Ω) := (∫⁻ x in O₀, coulombWeight γ α z αinf x ∂M ω).toReal
  let Y (ω : Ω) := (∫⁻ x in O₁ \ O₀, coulombWeight γ α z αinf x ∂M ω).toReal
  let U (ω : Ω) := (coulombMass γ (M ω) α z αinf).toReal
  have hc : c ≠ 0 := mul_ne_zero
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)).ne'
  have hfull := coulomb_mass_pos_finite_ae P X hX γ hγ hγ2 M hM z hz α αinf ha hiinf
  have hLm : AEMeasurable L P := by
    simpa only [L, Function.comp_def, Pi.mul_def] using
      ENNReal.measurable_toReal.comp_aemeasurable (aemeasurable_const.mul (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM B
        Metric.isOpen_ball.measurableSet))
  have hLZ : ∀ᵐ ω ∂P, L ω ≤ Z ω := by
    filter_upwards [hfull] with ω hω
    refine ENNReal.toReal_mono ?_
      (retained_uniform_disk_lower _ γ hγ A α z αinf hα hinf O₀ R hR hzR hO)
    apply ne_top_of_le_ne_top _ (setLIntegral_le_lintegral _ _)
    simpa only [← coulombMass_eq_lintegral_coulombWeight] using hω.2
  have hreal : ∀ᵐ ω ∂P, Z ω + Y ω =
      (∫⁻ x in O₁, coulombWeight γ α z αinf x ∂M ω).toReal ∧ Z ω + Y ω ≤ U ω := by
    filter_upwards [hfull] with ω hω
    have he := nested_weighted_mass_real _ _
      O₀ O₁ h₀ h₁ hsub hω.2
    exact ⟨he.1, he.1.le.trans he.2⟩
  refine le_of_eq_of_le ?_ (cpow_common_threshold P L Z Y U lo hi p (ENNReal.measurable_toReal.comp_aemeasurable
    (gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _
      (measurable_coulombWeight γ α z αinf) _ (h₁.diff h₀))) (by
    have ht := (hLm.pow_const lo).add ((ENNReal.measurable_toReal.comp_aemeasurable
      (gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM α z αinf)).pow_const hi)
    simpa only [Function.comp_def, Pi.add_def] using
      ENNReal.measurable_ofReal.comp_aemeasurable ht) (by
    filter_upwards [(open_mass_pos_finite_ae P X hX γ hγ hγ2 M hM B
      Metric.isOpen_ball Metric.isBounded_ball (Metric.nonempty_ball.mpr (by norm_num)))] with ω hω
    exact ENNReal.toReal_pos (mul_ne_zero hc hω.1) (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hω.2)) hLZ
    (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
    (hreal.mono (fun _ h => h.2)) hlo hhi hlop hphi u hu m q hm hq)
  apply lintegral_congr_ae
  filter_upwards [hreal] with ω hω
  rw [hω.1]

/-! Linear cutoff growth of the imaginary normalization. -/

/-- The exact deterministic exponent from the norm tilt is bounded by a constant times
`(r + 1)` times the squared imaginary charge size. -/
theorem normalized_imaginary_growth
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (γ : ℝ) (hγ : γ ≠ 0) (z : Fin N → ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → ∀ β : Fin (N + 1) → ℂ,
      (normalizedVertexPolynomial P Xc γ z r β).re +
        gaussianVariance P (fun ω => ∑ i, (β i).re *
          Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)) / 2 +
        (γ * ∑ i, (β i.castSucc).re * equatorCircleMean (z i) r) *
          (complexMomentPower γ β).re ≤
        C * (r + 1) * ∑ i, (β i).im ^ 2 := by
  classical
  obtain ⟨C, hC, hv⟩ := mixed_vertex_variance_growth P X Xc hX hc z
  let B : ℝ := 1 + ∑ i, (Real.log (normPlus (z i)) + 1)
  have hB : 0 < B := by
    dsimp only [B]
    have := Finset.sum_nonneg (s := Finset.univ)
      (f := fun i : Fin N => Real.log (normPlus (z i)) + 1)
      (fun i _ => by linarith [CirclePotential.log_normPlus_nonneg (z i)])
    linarith
  refine ⟨C / 2 + B * (N + 1 : ℕ), by positivity, ?_⟩
  intro r hr β
  conv_lhs => equals gaussianVariance P (fun ω => ∑ i, (β i).im *
    Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)) / 2 +
    γ * (complexMomentPower γ β).im *
      ∑ i, (β i.castSucc).im * equatorCircleMean (z i) r =>
    unfold normalizedVertexPolynomial
    rw [Complex.sub_re, jointVertexPolynomial_re P Xc _ _ (fun i => hc.2.1 _ _) β]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_sum, Complex.im_sum, mul_zero, sub_zero, zero_add]
    ring
  conv_lhs => rhs; lhs; equals -∑ i, (β i).im =>
    unfold complexMomentPower
    simp_all
  have hb := imaginary_pin_le (fun i => (β i).im)
    _ B hB.le (fun i => (by
      have he := equator_circle_mean_abs_le (z i) r
      have he1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
      have hi := Finset.single_le_sum
        (f := fun j : Fin N => Real.log (normPlus (z j)) + 1)
        (fun j _ => by linarith [CirclePotential.log_normPlus_nonneg (z j)]) (Finset.mem_univ i)
      have ha := abs_add_le (equatorCircleMean (z i) r - Real.log (normPlus (z i)))
        (Real.log (normPlus (z i)))
      rw [sub_add_cancel, abs_of_nonneg (CirclePotential.log_normPlus_nonneg (z i))] at ha
      linarith))
  have hvar := hv r hr (fun i => (β i).im)
  have hs : 0 ≤ ∑ i, (β i).im ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hn : (0 : ℝ) ≤ (N + 1 : ℕ) := Nat.cast_nonneg _
  trans C * (r + 1) * (∑ i, (β i).im ^ 2) / 2 +
    B * (N + 1 : ℕ) * ∑ i, (β i).im ^ 2
  · linarith
  nlinarith [mul_nonneg (mul_nonneg hB.le hn) (mul_nonneg hr hs)]

/-! Every negative order is available for the common fixed-disk lower mass. -/

/-! Uniform higher moments of the common envelope in the complex increment estimate. -/

/-- Strict moment slack gives uniform higher moments of the actual Coulomb envelope. The
lower disk mass supplies the negative endpoint; the uniform Seiberg moment estimate
`coulombMass_moment_uniform_pos` supplies the positive endpoint. -/
theorem coulomb_envelope_uniform_moment
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z : Fin N → ℂ) (hz : Function.Injective z)
    (δ R Zs A g : ℝ) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hR : 1 ≤ R)
    (hZs : 0 ≤ Zs) (hg : 0 < g)
    (hsep : ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖)
    (hzn : ∑ j, ‖z j‖ ≤ Zs) (hzR : ∀ i, 2 * ‖z i‖ ≤ R)
    (center : ℂ) (c : ℝ≥0∞) (hc : c ≠ 0) (hc' : c ≠ ⊤)
    (lo hi q : ℝ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hq : 1 ≤ q) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (α : Fin N → ℝ) (αinf : ℝ),
      (∀ i, |α i| ≤ A) → |αinf| ≤ A → (∀ i, α i < Q γ) → αinf < Q γ →
      hi * q + g ≤ 4 / γ ^ 2 →
      (∀ i, hi * q + g ≤ 2 / γ * (Q γ - α i)) →
      hi * q + g ≤ 2 / γ * (Q γ - αinf) →
      (∫⁻ ω, ENNReal.ofReal ((c * M ω (Metric.ball center (1 / 8))).toReal ^ lo +
        (coulombMass γ (M ω) α z αinf).toReal ^ hi) ^ q ∂P) ≤ K := by
  /- Multiplying a fixed positive-radius disk mass by any positive finite constant preserves
all its nonpositive moments. -/
  have scaled_disk_negative_moment (r : ℝ) (hr : 0 < r) (hrsmall : r ≤ 1 / 8) (c : ℝ≥0∞)
      (hc : c ≠ 0) (hc' : c ≠ ⊤) (t : ℝ) (ht : t ≤ 0) :
      (∫⁻ ω, (c * M ω (Metric.ball center r)) ^ t ∂P) < ⊤ := by
    have hi := gmc_ball_moment_lt_top_any_center P X hX γ hγ hγ2 M hM center r hr hrsmall t
      (lt_of_le_of_lt ht (by positivity : (0 : ℝ) < 4 / γ ^ 2))
    simp_rw [ennreal_mul_rpow_of_ne_zero_ne_top _ _ hc hc' t]
    rw [lintegral_const_mul'' _ ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
      (Metric.ball center r) Metric.isOpen_ball.measurableSet).pow_const t)]
    finiteness
  let : IsProbabilityMeasure P := hX.1
  let L (ω : Ω) := c * M ω (Metric.ball center (1 / 8))
  let KL := ∫⁻ ω, L ω ^ (lo * q) ∂P
  obtain ⟨KU, hKU, hUbound⟩ : ∃ KU : ℝ≥0∞, KU < ⊤ ∧
      ∀ (α : Fin N → ℝ) (αinf : ℝ), (∀ i, |α i| ≤ A) → |αinf| ≤ A →
        hi * q + g ≤ 4 / γ ^ 2 →
        (∀ i, hi * q + g ≤ 2 / γ * (Q γ - α i)) →
        hi * q + g ≤ 2 / γ * (Q γ - αinf) →
        (∫⁻ ω, coulombMass γ (M ω) α z αinf ^ (hi * q) ∂P) ≤ KU := by
    by_cases hzero : hi = 0
    · refine ⟨1, ENNReal.one_lt_top, fun α αinf _ _ _ _ _ => ?_⟩
      simp only [hzero, zero_mul, ENNReal.rpow_zero, lintegral_const, measure_univ, mul_one]
      exact le_rfl
    · obtain ⟨KU, hKU, hb⟩ := coulombMass_moment_uniform_pos
        P X hX γ hγ hγ2 M hM N hδ hδ8 hR (A := A) hZs hg
      refine ⟨KU, hKU, fun α αinf hα hinf hbulk hroot hinfty => ?_⟩
      exact hb z α αinf _ hsep hzn hzR hα hinf
        (mul_pos (lt_of_le_of_ne hhi (Ne.symm hzero)) (by linarith)) hbulk hroot hinfty
  refine ⟨(2 : ℝ≥0∞) ^ (q - 1) * (KL + KU), ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by norm_num))
    (ENNReal.add_lt_top.mpr ⟨scaled_disk_negative_moment (1 / 8) (by norm_num) le_rfl c hc hc'
        (lo * q) (mul_nonpos_of_nonpos_of_nonneg hlo (by linarith)), hKU⟩), ?_⟩
  intro α αinf hα hinf ha hiinf hbulk hroot hinfty
  exact mass_envelope_moment_le P L
    (fun ω => coulombMass γ (M ω) α z αinf) (by
      simpa only [L, Pi.mul_def] using aemeasurable_const.mul
        (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
          Metric.isOpen_ball.measurableSet))
    (gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM α z αinf) (by
      filter_upwards [(open_mass_pos_finite_ae P X hX γ hγ hγ2 M hM
        (Metric.ball center (1 / 8)) Metric.isOpen_ball Metric.isBounded_ball
        (Metric.nonempty_ball.mpr (by norm_num)))] with ω hω
      exact ⟨mul_ne_zero hc hω.1, ENNReal.mul_ne_top hc' hω.2⟩)
    (coulomb_mass_pos_finite_ae P X hX γ hγ hγ2 M hM z hz α αinf ha hiinf)
    lo hi q hq KL KU le_rfl (hUbound α αinf hα hinf hbulk hroot hinfty)

/-! Uniform exponential decay of the actual complex Coulomb mass-power increment. -/

/-- The spatial increment of the complex mass power decays exponentially, uniformly on a
bounded charge box satisfying strict positive-moment and root slack. Both signs of `Re p`
are allowed. -/
theorem coulomb_power_increment_exponential
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z : Fin N → ℂ) (hz : Function.Injective z)
    (δ R Zs A a gap m g lo hi q b : ℝ)
    (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hR : 1 ≤ R) (hZs : 0 ≤ Zs)
    (hsep : ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖)
    (hzn : ∑ j, ‖z j‖ ≤ Zs) (hzR : ∀ i, 2 * ‖z i‖ ≤ R)
    (hgap : 0 < gap) (ha : a + gap < Q γ) (hm : 0 < m) (hm1 : m ≤ 1)
    (hms : m < min (4 / γ ^ 2) (2 / γ * (Q γ - (a + gap))))
    (hg : 0 < g) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hq : 1 < q)
    (hbulk : hi * q + g ≤ 4 / γ ^ 2)
    (hroot : hi * q + g ≤ 2 / γ * (Q γ - a)) :
    ∃ K κ : ℝ, 0 ≤ K ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (β : Fin (N + 1) → ℂ), (∀ i, |(β i).re| ≤ A) → (∀ i, (β i).re ≤ a) →
        lo ≤ (complexMomentPower γ β).re - 1 →
        (complexMomentPower γ β).re ≤ hi → ‖complexMomentPower γ β‖ ≤ b →
        (∫⁻ ω, ENNReal.ofReal
          ‖((∫⁻ x in retainedRegion z (n + 1 : ℕ),
              coulombWeight γ (fun i => (β i.castSucc).re) z (β (Fin.last N)).re x ∂M ω).toReal : ℂ) ^
                complexMomentPower γ β -
            ((∫⁻ x in retainedRegion z n,
              coulombWeight γ (fun i => (β i.castSucc).re) z ((β (Fin.last N)).re) x ∂M ω).toReal : ℂ) ^
                complexMomentPower γ β‖ ∂P) ≤ ENNReal.ofReal (K * Real.exp (-κ * n)) := by
  classical
  /- The complete excluded Coulomb mass has a uniform exponentially decaying small moment
on every bounded charge box with a strict upper charge gap. -/
  have complement_exponential_moment :
      ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ᶠ n : ℕ in atTop,
        ∀ (α : Fin N → ℝ) (αinf : ℝ), (∀ i, |α i| ≤ A) → |αinf| ≤ A →
          (∀ i, α i ≤ a) → αinf ≤ a →
          (∫⁻ ω, (∫⁻ x in (retainedRegion z n)ᶜ,
            coulombWeight γ α z αinf x ∂M ω) ^ m ∂P) ≤
            ENNReal.ofReal (Real.exp (-(γ * gap * m) * n)) * K := by
    obtain ⟨C, hC, hb⟩ := retained_complement_moment_decay
      P X hX γ hγ hγ2 M hM z δ hδ (hδ8.trans (by norm_num)) (fun k j => hsep j k) A a gap m hgap ha hm hm1 hms
    refine ⟨ENNReal.ofReal (2 ^ (γ * gap * m)) * C,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC, ?_⟩
    filter_upwards [retained_cutoff_geometry_eventually z δ 1 hδ] with n hn
    intro α αinf hα hinf hαup hinfup
    have he := hb α αinf hα hinf hαup hinfup _ hn.1 hn.2.1 hn.2.2.1
    rw [scaled_exp_radius_power,
      ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)] at he
    simpa [mul_assoc, mul_comm, mul_left_comm] using he
  let c := ENNReal.ofReal (2 ^ (-(N * (γ * A)))) *
    ENNReal.ofReal ((R + 2) ^ (-(γ * A)))
  have hc : c ≠ 0 := mul_ne_zero
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)).ne'
  have hc' : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hhiq : hi ≤ hi * q := by nlinarith
  obtain ⟨H₁, hH₁, henv₁⟩ := coulomb_envelope_uniform_moment
    P X hX γ hγ hγ2 M hM z hz δ R Zs A g hδ hδ8 hR hZs hg hsep hzn hzR
    ((R + 1 : ℝ)) c hc hc' lo hi 1 hlo hhi le_rfl
  obtain ⟨Hq, hHq, henvq⟩ := coulomb_envelope_uniform_moment
    P X hX γ hγ hγ2 M hM z hz δ R Zs A g hδ hδ8 hR hZs hg hsep hzn hzR
    ((R + 1 : ℝ)) c hc hc' lo hi q hlo hhi hq.le
  obtain ⟨C, hC, htail⟩ := complement_exponential_moment
  let D := ENNReal.ofReal (2 * b) * H₁
  let B := (ENNReal.ofReal 2 ^ q * Hq) ^ (1 / q)
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH₁.ne
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (by positivity)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top) hHq.ne)
  obtain ⟨K, κ, hK, hκ, hdec⟩ := threshold_finite_constants
    D B C hD hB hC.ne (γ * gap * m) m q (by positivity) hm hq
  refine ⟨K, κ, hK, hκ, ?_⟩
  filter_upwards [htail, retained_cutoff_geometry_eventually z δ R hδ] with n hn hgeo
  intro β hβA hβa hβlo hβhi hβnorm
  let α := fun i : Fin N => (β i.castSucc).re
  let αinf := (β (Fin.last N)).re
  let p := complexMomentPower γ β
  let O₀ := retainedRegion z n
  let O₁ := retainedRegion z (n + 1 : ℕ)
  let H (ω : Ω) := ENNReal.ofReal
    ((c * M ω (Metric.ball ((R + 1 : ℝ)) (1 / 8))).toReal ^ lo +
      (coulombMass γ (M ω) α z αinf).toReal ^ hi)
  have hα : ∀ i, |α i| ≤ A := (hβA ·.castSucc)
  have hinf : |αinf| ≤ A := hβA _
  have haq : ∀ i, α i < Q γ := fun i => (hβa i.castSucc).trans_lt (by linarith)
  have hiq : αinf < Q γ := (hβa (Fin.last N)).trans_lt (by linarith)
  have hroots : ∀ i, hi * q + g ≤ 2 / γ * (Q γ - α i) := fun i =>
    hroot.trans (mul_le_mul_of_nonneg_left (by linarith [hβa i.castSucc]) (by positivity))
  have hinfty : hi * q + g ≤ 2 / γ * (Q γ - αinf) :=
    hroot.trans (mul_le_mul_of_nonneg_left (by grind) (by positivity))
  have henv1 : (∫⁻ ω, H ω ∂P) ≤ H₁ := by
    have he := henv₁ α αinf hα hinf haq hiq
      (by linarith)
      (fun i => by grind)
      (by linarith)
    simpa only [ENNReal.rpow_one] using he
  have henvQ : (∫⁻ ω, H ω ^ q ∂P) ≤ Hq :=
    henvq α αinf hα hinf haq hiq hbulk hroots hinfty
  have hO : Metric.ball (((R + 1 : ℝ)) : ℂ) (1 / 8) ⊆ O₀ :=
    exterior_ball_subset_retainedRegion z R hR hzR _ (Nat.cast_nonneg _) hgeo.2.2.2
  have hsub : O₀ ⊆ O₁ := retainedRegion_mono z
    (by norm_num)
  let u := Real.exp (-((γ * gap * m) / (2 * m)) * n)
  have hest := coulomb_nested_increment_threshold
    P X hX γ hγ hγ2 M hM α z hz αinf A hα hinf haq hiq O₀ O₁
    (retainedRegion_isOpen z _).measurableSet
    (retainedRegion_isOpen z _).measurableSet hsub R hR hzR hO lo hi p
    hlo hhi hβlo hβhi u m q (Real.exp_pos _) hm hq
  have hsmall : (∫⁻ ω, ENNReal.ofReal
      (∫⁻ x in O₁ \ O₀, coulombWeight γ α z αinf x ∂M ω).toReal ^ m ∂P) ≤
      ENNReal.ofReal (Real.exp (-(γ * gap * m) * n)) * C := by
    apply (lintegral_mono (fun ω => ENNReal.rpow_le_rpow
      ((ENNReal.ofReal_toReal_le).trans (lintegral_mono_set
        (show O₁ \ O₀ ⊆ O₀ᶜ from fun _ h => h.2))) hm.le)).trans
    exact hn α αinf hα hinf (hβa ·.castSucc) (hβa _)
  refine le_trans hest ?_
  refine le_trans ?_ (hdec _ (Nat.cast_nonneg _))
  apply add_le_add
  · have hc₁ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hβnorm (by norm_num : (0 : ℝ) ≤ 2))
    exact (mul_le_mul' (mul_le_mul' le_rfl hc₁) henv1).trans_eq (mul_assoc _ _ _)
  · apply mul_le_mul'
    · exact ENNReal.rpow_le_rpow (mul_le_mul' le_rfl henvQ) (by positivity)
    · gcongr

/-! Summable actual analytic cutoff increments on thin complex polydiscs. -/

/-- Uniform spatial moment slack gives exponentially decaying increments of the actual
holomorphic cutoff observables. The allowed imaginary width is positive and depends only on
the stated real charge box and moment margins. -/
theorem normalized_cutoff_exponential_polydisc
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (z : Fin N → ℂ) (hz : Function.Injective z)
    (δ R Zs A a gap m g lo hi q b : ℝ)
    (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hR : 1 ≤ R) (hZs : 0 ≤ Zs)
    (hsep : ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖)
    (hzn : ∑ j, ‖z j‖ ≤ Zs) (hzR : ∀ i, 2 * ‖z i‖ ≤ R)
    (hgap : 0 < gap) (ha : a + gap < Q γ) (hm : 0 < m) (hm1 : m ≤ 1)
    (hms : m < min (4 / γ ^ 2) (2 / γ * (Q γ - (a + gap))))
    (hg : 0 < g) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hq : 1 < q)
    (hbulk : hi * q + g ≤ 4 / γ ^ 2)
    (hroot : hi * q + g ≤ 2 / γ * (Q γ - a))
    (center radius : Fin (N + 1) → ℝ) (hradius : ∀ i, 0 < radius i)
    (hbox : ∀ β ∈ complexPolydisc (fun i => center i) radius,
      (∀ i, |(β i).re| ≤ A) ∧ (∀ i, (β i).re ≤ a) ∧
        lo ≤ (complexMomentPower γ β).re - 1 ∧
        (complexMomentPower γ β).re ≤ hi ∧ ‖complexMomentPower γ β‖ ≤ b) :
    ∃ K κ d : ℝ, 0 ≤ K ∧ 0 < κ ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      ∀ β ∈ complexPolydisc (fun i => (center i : ℂ)) radius,
        (∑ i, (β i).im ^ 2) ≤ d →
        ‖normalizedVertexMoment P Xc M (retainedRegion z ((n + 1 : ℕ) : ℝ))
            γ z ((n + 1 : ℕ) : ℝ) β -
          normalizedVertexMoment P Xc M (retainedRegion z (n : ℝ))
            γ z (n : ℝ) β‖ ≤ K * Real.exp (-κ * n) := by
  classical
  /- Holomorphic uniqueness aligns the vertex cutoffs, after which the integral norm inequality
and real Gaussian tilt give the literal Coulomb mass-power increment. -/
  have normalized_cutoff_increment_norm_le (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) (O₀ O₁ : Set ℂ)
      (ho₀ : IsOpen O₀) (hb₀ : Bornology.IsBounded O₀) (hn₀ : O₀.Nonempty) (ho₁ : IsOpen O₁)
      (hb₁ : Bornology.IsBounded O₁) (hn₁ : O₁.Nonempty) (hO₀ : O₀ ⊆ retainedRegion z r)
      (hO₁ : O₁ ⊆ retainedRegion z s) (a R : Fin (N + 1) → ℝ) (hR : ∀ i, 0 < R i)
      (hbulk : ∀ β ∈ complexPolydisc (fun i => a i) R,
        (complexMomentPower γ β).re < 4 / γ ^ 2) (β : Fin (N + 1) → ℂ)
      (hβ : β ∈ complexPolydisc (fun i => a i) R) :
      let b := fun i => (β i).re
        let L := fun ω => ∑ i, b i * Xc ω (mixedVertexCenters z i) (mixedVertexTimes N s i)
        let p := complexMomentPower γ β
        let A := γ * ∑ i, b i.castSucc * equatorCircleMean (z i) s
        ENNReal.ofReal ‖normalizedVertexMoment P Xc M O₁ γ z s β -
          normalizedVertexMoment P Xc M O₀ γ z r β‖ ≤
          ENNReal.ofReal (Real.exp ((normalizedVertexPolynomial P Xc γ z s β).re +
            gaussianVariance P L / 2 + A * p.re)) *
            ∫⁻ ω, ENNReal.ofReal
              ‖((∫⁻ x in O₁, coulombWeight γ (b ·.castSucc) z (b (Fin.last N)) x ∂M ω).toReal : ℂ) ^ p -
                (∫⁻ x in O₀, coulombWeight γ (b ·.castSucc) z (b (Fin.last N)) x ∂M ω).toReal ^ p‖ ∂P := by
    dsimp only
    rw [← normalized_vertex_fixed_region_eqOn P X hX γ hγ hγ2 M hM Xc hc
      z r s hr hrs O₀ ho₀ hb₀ hn₀ hO₀ a R hR hbulk hβ]
    let F (O : Set ℂ) (ω : Ω) := Complex.exp (normalizedVertexPolynomial P Xc γ z s β +
      ∑ i, β i * (Xc ω (mixedVertexCenters z i) (mixedVertexTimes N s i) : ℂ)) *
      ((M ω O).toReal : ℂ) ^ complexMomentPower γ β
    change ENNReal.ofReal ‖(∫ ω, F O₁ ω ∂P) - (∫ ω, F O₀ ω ∂P)‖ ≤ _
    rw [← integral_sub ((normalized_vertex_moment_holomorphic P X hX γ hγ hγ2 M hM Xc hc
      O₁ ho₁ hb₁ hn₁ z s).1 β (hbulk β hβ)) ((normalized_vertex_moment_holomorphic P X hX γ hγ hγ2 M hM Xc hc
      O₀ ho₀ hb₀ hn₀ z s).1 β (hbulk β hβ))]
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal ‖F O₁ ω - F O₀ ω‖ ∂P := by
        simpa only [ofReal_norm] using
          enorm_integral_le_lintegral_enorm (fun ω => F O₁ ω - F O₀ ω)
      _ = _ := by
        simp only [F, ← mul_sub]
        exact normalized_vertex_increment_tilt_norm P X hX γ hγ hγ2 M hM Xc hc
          β z s (hr.trans hrs) O₁ O₀ ho₁.measurableSet ho₀.measurableSet hO₁
            (hO₀.trans (retainedRegion_mono z hrs))
  obtain ⟨K, κ, hK, hκ, hdec⟩ := coulomb_power_increment_exponential
    P X hX γ hγ hγ2 M hM z hz δ R Zs A a gap m g lo hi q b hδ hδ8 hR hZs hsep hzn hzR
      hgap ha hm hm1 hms hg hlo hhi hq hbulk hroot
  obtain ⟨E, hE, hgrowth⟩ := normalized_imaginary_growth P X Xc hX hc γ hγ.ne' z
  let d := κ / (2 * E)
  have hEd : E * d = κ / 2 := by dsimp only [d]; field_simp
  refine ⟨K * Real.exp κ, κ / 2, d, by positivity, half_pos hκ, div_pos hκ (mul_pos (by norm_num) hE), ?_⟩
  filter_upwards [hdec, retained_cutoff_geometry_eventually z δ R hδ] with n hn hgeo
  intro β hβ him
  have hpars := hbox β hβ
  have hr : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hrs : n ≤ ((n + 1 : ℕ) : ℝ) := by norm_num
  have hne :=
    (Metric.nonempty_ball.mpr (by norm_num)).mono (exterior_ball_subset_retainedRegion z R hR hzR _ hr hgeo.2.2.2)
  have hobs := normalized_cutoff_increment_norm_le (n : ℝ) ((n + 1 : ℕ) : ℝ) hr hrs
    (retainedRegion z n) (retainedRegion z (n + 1 : ℕ))
    (retainedRegion_isOpen z _) (retainedRegion_isBounded z _) hne
    (retainedRegion_isOpen z _) (retainedRegion_isBounded z _) (hne.mono (retainedRegion_mono z hrs))
    Set.Subset.rfl Set.Subset.rfl center radius hradius (by
      intro β hβ
      have hb := (hbox β hβ).2.2.2.1
      have hhiq : hi ≤ hi * q := by nlinarith
      linarith) β hβ
  have he := imaginary_decay_absorption K E _ κ _ hK ((mul_le_mul_of_nonneg_left him hE.le).trans_eq hEd) hr
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  refine le_trans (hobs.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hgrowth ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) β))) (hn β hpars.1 hpars.2.1 hpars.2.2.1 hpars.2.2.2.1 hpars.2.2.2.2))) ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  gcongr

/-! Strict real admissibility produces the actual local holomorphic Cauchy family. -/

/-- Every strictly admissible real mixed-frame charge vector has a complex neighborhood on
which the actual normalized cutoff family is eventually holomorphic and has uniform summable
increments. All moment and geometric margins are constructed from the literal inequalities. -/
theorem real_center_cutoff_estimates
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (z : Fin N → ℂ) (hz : Function.Injective z) (α : Fin (N + 1) → ℝ)
    (ha : ∀ i, α i < Q γ)
    (hp : (2 * Q γ - ∑ i, α i) / γ < 4 / γ ^ 2)
    (hpi : ∀ i, (2 * Q γ - ∑ j, α j) / γ < 2 / γ * (Q γ - α i)) :
    ∃ S : Fin (N + 1) → ℝ, (∀ i, 0 < S i) ∧ ∃ K κ : ℝ, 0 ≤ K ∧ 0 < κ ∧
      ∀ᶠ n : ℕ in atTop,
        DifferentiableOn ℂ
          (normalizedVertexMoment P Xc M (retainedRegion z (n : ℝ)) γ z (n : ℝ))
          (complexPolydisc (fun i => (α i : ℂ)) S) ∧
        ∀ β ∈ complexPolydisc (fun i => (α i : ℂ)) S,
          ‖normalizedVertexMoment P Xc M (retainedRegion z ((n + 1 : ℕ) : ℝ))
              γ z ((n + 1 : ℕ) : ℝ) β -
            normalizedVertexMoment P Xc M (retainedRegion z (n : ℝ))
              γ z (n : ℝ) β‖ ≤ K * Real.exp (-κ * n) := by
  classical
  obtain ⟨A, a, gap, m, g, lo, hi, q, b, hA, haa, hgap, hgapQ, hm, hm1, hms,
    hg, hlo, hlop, hhi, hphi, hq, hb, hbulk, hroot⟩ :=
      real_charge_moment_budget γ hγ α _ ha hp hpi
  obtain ⟨δ, hδ, hδ8, hsep⟩ := separated_geometry z hz
  let Zs := ∑ i, ‖z i‖
  let R := 1 + 2 * Zs
  obtain ⟨hR, hzR⟩ := coulomb_exterior_radius_bounds z
  obtain ⟨radius, hradius, hbox⟩ := complex_charge_budget_neighborhood γ α
    A a lo hi b hA haa hlop hphi hb
  obtain ⟨K, κ, d, hK, hκ, hd, hdec⟩ := normalized_cutoff_exponential_polydisc
    P X hX γ hγ hγ2 M hM Xc hc z hz δ R Zs A a gap m g lo hi q b hδ hδ8 hR (Finset.sum_nonneg (fun i _ => norm_nonneg _))
      hsep le_rfl hzR hgap hgapQ hm hm1 hms hg hlo hhi hq hbulk hroot
        α radius hradius hbox
  obtain ⟨S, hS, hsub, hthin⟩ := polydisc_thin_imaginary α radius hradius d hd
  refine ⟨S, hS, K, κ, hK, hκ, ?_⟩
  filter_upwards [hdec, retained_cutoff_geometry_eventually z δ R hδ] with n hn hgeo
  constructor
  · apply (normalized_vertex_moment_holomorphic P X hX γ hγ hγ2 M hM Xc hc
      _ (retainedRegion_isOpen z _)
      (retainedRegion_isBounded z _) ((Metric.nonempty_ball.mpr (by norm_num)).mono (exterior_ball_subset_retainedRegion z R hR hzR _ (Nat.cast_nonneg _) hgeo.2.2.2)) z n).2.mono
    intro β hβ
    change _ < _
    have he := (hbox β (hsub hβ)).2.2.2.1
    have hhiq : hi ≤ hi * q := by nlinarith
    linarith
  · intro β hβ
    exact hn β (hsub hβ) (hthin β hβ)

/-! Holomorphic extension of the literal mixed-frame Coulomb expectation. -/

/-- The normalized cutoff limit gives one holomorphic extension on an open neighborhood of
the full strict mixed-frame moment domain. Every real value is the literal Coulomb expectation;
no continuity or analyticity hypothesis on that expectation is assumed. -/
theorem mixed_coulomb_holomorphic
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (z : Fin N → ℂ) (hz : Function.Injective z) :
    ∃ V : Set (Fin (N + 1) → ℂ), IsOpen V ∧
      (∀ α : Fin (N + 1) → ℝ, (∀ i, α i < Q γ) →
        (2 * Q γ - ∑ i, α i) / γ < 4 / γ ^ 2 →
        (∀ i, (2 * Q γ - ∑ j, α j) / γ < 2 / γ * (Q γ - α i)) →
          (fun i => (α i : ℂ)) ∈ V) ∧
      ∃ f : (Fin (N + 1) → ℂ) → ℂ, DifferentiableOn ℂ f V ∧
        ∀ α : Fin (N + 1) → ℝ, (∀ i, α i < Q γ) →
          (2 * Q γ - ∑ i, α i) / γ < 4 / γ ^ 2 →
          (∀ i, (2 * Q γ - ∑ j, α j) / γ < 2 / γ * (Q γ - α i)) →
            f (fun i => α i) =
              (∫⁻ ω, coulombMass γ (M ω) (α ·.castSucc) z (α (Fin.last N)) ^
                ((2 * Q γ - ∑ i, α i) / γ) ∂P).toReal := by
  classical
  let F (n : ℕ) := normalizedVertexMoment P Xc M
    (retainedRegion z (n : ℝ)) γ z (n : ℝ)
  let f := fun β => limUnder atTop (F · β)
  let D : Set (Fin (N + 1) → ℝ) := {α | (∀ i, α i < Q γ) ∧
    (2 * Q γ - ∑ i, α i) / γ < 4 / γ ^ 2 ∧
      ∀ i, (2 * Q γ - ∑ j, α j) / γ < 2 / γ * (Q γ - α i)}
  have hlocal : ∀ α : D, ∃ S : Fin (N + 1) → ℝ, (∀ i, 0 < S i) ∧
      DifferentiableOn ℂ f (complexPolydisc (fun i => α.val i) S) ∧
        TendstoUniformlyOn F f atTop (complexPolydisc (fun i => α.val i) S) := by
    intro α
    obtain ⟨S, hS, K, κ, hK, hκ, hest⟩ := real_center_cutoff_estimates
      P X hX γ hγ hγ2 M hM Xc hc z hz α.val α.property.1 α.property.2.1 α.property.2.2
    have he := holomorphic_limit_of_eventual_geometric
      _ (isOpen_complexPolydisc _ _) F K κ hK hκ hest
    exact ⟨S, hS, he.1, he.2⟩
  choose S hS hd hlim using hlocal
  let V := ⋃ α : D, complexPolydisc (fun i => α.val i) (S α)
  have hmem (α : Fin (N + 1) → ℝ) (ha : ∀ i, α i < Q γ)
      (hp : (2 * Q γ - ∑ i, α i) / γ < 4 / γ ^ 2)
      (hpi : ∀ i, (2 * Q γ - ∑ j, α j) / γ < 2 / γ * (Q γ - α i)) :
      (fun i => (α i : ℂ)) ∈ V :=
    mem_iUnion.mpr ⟨⟨α, ha, hp, hpi⟩, mem_complexPolydisc_center _ _ (hS _)⟩
  refine ⟨V, isOpen_iUnion (fun α => isOpen_complexPolydisc _ _), hmem, f, ?_, ?_⟩
  · intro β hβ
    obtain ⟨α, hα⟩ := mem_iUnion.mp hβ
    exact ((hd α).differentiableAt ((isOpen_complexPolydisc _ _).mem_nhds hα)).differentiableWithinAt
  · intro α ha hp hpi
    let αD : D := ⟨α, ha, hp, hpi⟩
    exact tendsto_nhds_unique ((hlim αD).tendsto_at (mem_complexPolydisc_center _ _ (hS αD))) (normalized_vertex_real_limit P X hX γ hγ hγ2 M hM Xc hc z hz α hp hpi)

/-! Proof of `DOZZ.unitVolumeStructureConstant_holomorphic_near_extended_domain` in the
canonical three-point frame. -/

/-- The canonical extended three-point domain supplies the mixed-frame charge inequalities. -/
theorem structure_extended_moment_domain (γ : ℝ) (α : Fin 3 → ℝ)
    (hα : ExtendedSeiberg3 γ (α 0) (α 1) (α 2)) :
    (∀ i, α i < Q γ) ∧ (2 * Q γ - ∑ i, α i) / γ < 4 / γ ^ 2 ∧
      ∀ i, (2 * Q γ - ∑ j, α j) / γ < 2 / γ * (Q γ - α i) := by
  obtain ⟨h0, h1, h2, hp⟩ := hα
  have he : (2 * Q γ - ∑ i, α i) / γ = -sExp γ (α 0) (α 1) (α 2) := by
    simp only [Fin.sum_univ_three, sExp]
    ring
  have hp' := lt_min_iff.mp hp
  refine ⟨?_, by linarith, ?_⟩
  · intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro i
    rw [he]
    fin_cases i
    · exact (lt_min_iff.mp hp'.2).1
    · exact (lt_min_iff.mp (lt_min_iff.mp hp'.2).2).1
    · exact (lt_min_iff.mp (lt_min_iff.mp hp'.2).2).2

/-- Proof of the canonical-frame statement
`DOZZ.unitVolumeStructureConstant_holomorphic_near_extended_domain`. -/
theorem unitVolumeStructureConstant_holomorphic_near_extended_domain
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ V : Set (Fin 3 → ℂ), IsOpen V ∧
      (∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V) ∧
      ∃ f : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ f V ∧
        ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
          f (complexifyNCharges α) =
            (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ) := by
  obtain ⟨Xc, hc⟩ := exists_equatorGFF_circle_average_witness X hX
  obtain ⟨V, hV, hmem, f, hf, hreal⟩ := mixed_coulomb_holomorphic
    P X hX γ hγ hγ2 M hM Xc hc (![0, 1] : Fin 2 → ℂ) (by
      intro i j he
      fin_cases i <;> fin_cases j <;> simp_all)
  refine ⟨V, hV, ?_, ((2 / γ : ℂ) * f ·), ?_, ?_⟩
  · intro α hα
    obtain ⟨ha, hp, hpi⟩ := structure_extended_moment_domain γ α hα
    exact hmem α ha hp hpi
  · exact hf.const_mul _
  · intro α hα
    obtain ⟨ha, hp, hpi⟩ := structure_extended_moment_domain γ α hα
    have hcharges : (α ·.castSucc) = ![α 0, α 1] := by
      ext i
      fin_cases i <;> rfl
    have hsum : (∑ i : Fin 3, α i) = (∑ i : Fin 2, (![α 0, α 1]) i) + α 2 := by
      simp [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (2 / γ) * f (fun i => α i) = _
    simp only [hreal α ha hp hpi, hcharges, hsum, show Fin.last 2 = (2 : Fin 3) from rfl]
    unfold unitVolumeStructureConstant
    push_cast
    congr 1
    congr 1
    exact congrArg ENNReal.toReal (rho_moment_eq_coulomb_moment P X hX γ hγ hγ2 M hM _ _ _).symm

end DOZZ.Proofs
