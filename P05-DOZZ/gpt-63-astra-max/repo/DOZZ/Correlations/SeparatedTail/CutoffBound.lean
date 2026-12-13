/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Correlations.Tails.OffCenterPinCopy
public import DOZZ.GMC.SharpMoments.CutoffUIBound

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal

/-! The finite-circle equator/Dirichlet covariance discrepancy on the unit disks of the separated
joint-tail estimate. -/

/-- The regular Green logarithm has an absolute bound independent of the disk center. -/
theorem separatedTail_green_regular_log_abs_le (c x y : ℂ)
    (hx : ‖x-c‖ ≤ 1) (hy : ‖y-c‖ ≤ 1) :
    |Real.log ‖(5/4 : ℝ)^2-(x-c)*star (y-c)‖| ≤ 3 := by
  /- On a unit disk inside the disk of radius `5/4`, the regular Green numerator stays
uniformly separated from zero, including at the coincident pair. -/
  have separatedTail_green_numerator_bounds :
      (9/16 : ℝ) ≤ ‖((5/4 : ℝ) : ℂ)^2-(x-c)*star (y-c)‖ ∧
        ‖((5/4 : ℝ) : ℂ)^2-(x-c)*star (y-c)‖ ≤ 41/16 := by
    have hprod : ‖(x-c)*star (y-c)‖ ≤ 1 := by
      rw [norm_mul, norm_star]
      nlinarith [norm_nonneg (x-c), norm_nonneg (y-c)]
    have hs : ‖((5/4 : ℝ) : ℂ)^2‖ = (25/16 : ℝ) := by
      norm_num
    have hupper := norm_sub_le (((5/4 : ℝ) : ℂ)^2) ((x-c)*star (y-c))
    have hlower := norm_sub_norm_le (((5/4 : ℝ) : ℂ)^2) ((x-c)*star (y-c))
    grind
  obtain ⟨hl, hu⟩ := separatedTail_green_numerator_bounds
  have h0 : 0 < ‖(5/4 : ℝ)^2-(x-c)*star (y-c)‖ := by linarith
  have hlogu := Real.log_le_sub_one_of_pos h0
  have hlogl := Real.one_sub_inv_le_log_of_pos h0
  have hinv : ‖(5/4 : ℝ)^2-(x-c)*star (y-c)‖⁻¹ ≤ (16/9) := by
    refine le_of_le_of_eq ((inv_le_inv₀ h0 (by norm_num)).mpr hl) ?_
    norm_num
  rw [abs_le]
  constructor <;> linarith

/-- The equator regular circle term is bounded on every bounded chart. -/
theorem separatedTail_circle_regular_bounds (c x : ℂ) (R r : ℝ)
    (hR : 1 < R) (hpin : ‖c‖+5/4 ≤ R) (hx : ‖x-c‖+Real.exp (-r) < 5/4) :
    0 ≤ (∫ z, Real.log (normPlus z) ∂circleMeasure x r) ∧
      (∫ z, Real.log (normPlus z) ∂circleMeasure x r) ≤ R := by
  let _ := circleMeasure_isProbability x r
  refine ⟨integral_nonneg (fun z => Real.log_nonneg (le_max_left _ _)), ?_⟩
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae (integrable_circleMeasure_of_circleIntegrable x r continuous_log_normPlus.measurable
      continuous_log_normPlus.continuousOn.circleIntegrable') (integrable_const R) (by
      filter_upwards [interior_circle_norm_le_pin c x R _ r hpin hx] with z hz
      have hnorm := max_le hR.le hz
      exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (le_max_left _ _))).trans (by linarith))

/-- The literal finite-cutoff covariance difference cancels the same circle logarithmic
potential on both sides. This also applies on the diagonal. -/
theorem separatedTail_circle_covariance_discrepancy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (Dc : Ω → ℂ → ℝ → ℝ) (c : ℂ) (R r : ℝ) (hR : 1 < R)
    (hpin : ‖c‖+5/4 ≤ R)
    (hDc : ∀ x y, ‖x-c‖+Real.exp (-r) < 5/4 → ‖y-c‖+Real.exp (-r) < 5/4 →
      (∫ ω, Dc ω x r * Dc ω y r ∂P) =
        ∫ v, ∫ w, diskGreenKernel c (5/4) (by norm_num) v w
          ∂circleMeasure y r ∂circleMeasure x r)
    (x y : ℂ) (hx : ‖x-c‖ ≤ 1) (hy : ‖y-c‖ ≤ 1)
    (hr : Real.exp (-r) < 1/4) :
    |(∫ ω, Xc ω x r * Xc ω y r ∂P) -
      (∫ ω, Dc ω x r * Dc ω y r ∂P)| ≤ 4+2*R := by
  have hxi : ‖x-c‖+Real.exp (-r) < 5/4 := by linarith
  have hyi : ‖y-c‖+Real.exp (-r) < 5/4 := by linarith
  rw [circleField_covariance_eq P X hX Xc hc x y r]
  unfold circleKernel
  rw [integral_integral_gffKernel_eq_logmax, hDc x y hxi hyi,
    integral_integral_diskGreenKernel c x y (5/4) r r (by norm_num) hxi hyi]
  obtain ⟨hxl, hxu⟩ := separatedTail_circle_regular_bounds c x R r hR hpin hxi
  obtain ⟨hyl, hyu⟩ := separatedTail_circle_regular_bounds c y R r hR hpin hyi
  have hreg := abs_le.mp (separatedTail_green_regular_log_abs_le c x y hx hy)
  have hlogl : 0 ≤ Real.log (5/4) := Real.log_nonneg (by norm_num)
  have hlogu : Real.log (5/4) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-! Dirichlet circle cutoff masses remain measurable in their own distribution sigma algebras. -/

/-- Extend the circle field from the unit ball by its central value. This provides a global
measurable Gaussian field without using circles outside the Dirichlet disk. -/
def separatedTail_diskPoint (c x : ℂ) : ℂ := by
  classical
  exact if x ∈ ball c 1 then x else c

theorem separatedTail_diskPoint_measurable (c : ℂ) : Measurable (separatedTail_diskPoint c) :=
  Measurable.ite isOpen_ball.measurableSet measurable_id measurable_const

theorem separatedTail_diskPoint_norm_le (c x : ℂ) : ‖separatedTail_diskPoint c x-c‖ ≤ 1 := by
  unfold separatedTail_diskPoint
  split_ifs with h
  · exact (mem_ball_iff_norm.mp h).le
  · simp

theorem separatedTail_dirichletCircle_isCenteredGaussianField
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Ω → Distr) (Dc : Ω → ℂ → ℝ → ℝ) (c : ℂ)
    (hmD : Measurable (fun ω => fun f : TestFn => D ω f))
    (hm : Measurable[(MeasurableSpace.comap (fun ω => fun f => D ω f)
      MeasurableSpace.pi).prod inferInstance] (fun q : Ω × (ℂ × ℝ) => Dc q.1 q.2.1 q.2.2))
    (hg : IsGaussianProcess (fun q : {q : ℂ × ℝ // ‖q.1-c‖+Real.exp (-q.2) < 5/4} =>
      fun ω => Dc ω q.1.1 q.1.2) P)
    (hmean : ∀ x r, ‖x-c‖+Real.exp (-r) < 5/4 → (∫ ω, Dc ω x r ∂P) = 0)
    (r : ℝ) (hr : Real.exp (-r) < 1/4) :
    IsCenteredGaussianField P (fun ω x => Dc ω (separatedTail_diskPoint c x) r) := by
  have hinside (x : ℂ) : ‖separatedTail_diskPoint c x-c‖+Real.exp (-r) < 5/4 := by
    linarith [separatedTail_diskPoint_norm_le c x]
  refine ⟨(hm.mono (sup_le_sup (MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hmD)) le_rfl) le_rfl).comp (measurable_fst.prodMk
    ((separatedTail_diskPoint_measurable c).comp measurable_snd |>.prodMk measurable_const)), ?_⟩
  intro n x
  exact centeredJointlyGaussian_of_isGaussianProcess P _
    (hg.comp_right (fun i : Fin n => ⟨(separatedTail_diskPoint c (x i), r), hinside (x i)⟩))
    (fun i => hmean _ _ (hinside _))

/-- A Dirichlet Wick mass is measurable in the raw distribution sigma algebra. Its deterministic
variance correction is spatially measurable in the original probability space. -/
theorem separatedTail_dirichletChaosMass_comap_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (D : Ω → Distr) (Dc : Ω → ℂ → ℝ → ℝ) (c : ℂ)
    (hm : Measurable[(MeasurableSpace.comap (fun ω => fun f => D ω f)
      MeasurableSpace.pi).prod inferInstance] (fun q : Ω × (ℂ × ℝ) => Dc q.1 q.2.1 q.2.2))
    (r : ℝ) (hfield : IsCenteredGaussianField P (fun ω x => Dc ω (separatedTail_diskPoint c x) r))
    (ν : Measure ℂ) [SFinite ν] (w : ℂ → ℝ≥0) (hw : Measurable w) (γ : ℝ) :
    Measurable[MeasurableSpace.comap (fun ω => fun f : TestFn => D ω f) MeasurableSpace.pi]
      (fieldChaosMass P (fun ω x => Dc ω (separatedTail_diskPoint c x) r) ν w γ) := by
  have hωx : @Measurable (Ω × ℂ) ℝ
      ((MeasurableSpace.comap (fun ω => fun f => D ω f) MeasurableSpace.pi).prod
        inferInstance) _ (fun q => Dc q.1 (separatedTail_diskPoint c q.2) r) :=
    hm.comp (measurable_fst.prodMk
      ((separatedTail_diskPoint_measurable c).comp measurable_snd |>.prodMk measurable_const))
  have hvInt : Measurable (fun x => ∫ ω, Dc ω (separatedTail_diskPoint c x) r ^ 2 ∂P) := by
    simpa [gaussianVariance, gaussianCovariance, pow_two] using centeredGaussianField_variance_measurable P _ hfield
  exact @Measurable.lintegral_prod_right' Ω ℂ
    (MeasurableSpace.comap (fun ω => fun f : TestFn => D ω f) MeasurableSpace.pi)
    inferInstance ν inferInstance _ ((hw.coe_nnreal_ennreal.comp measurable_snd).mul
      (((hωx.const_mul γ).sub ((hvInt.comp measurable_snd).const_mul (γ^2/2))).exp.ennreal_ofReal))

/-! Measurability of the compact harmonic envelope of the separated joint-tail estimate and its
correlated product bound. -/

/-- Almost-sure spatial continuity makes the compact supremum a measurable random variable.
The proof modifies the field on a measurable null set before taking the uncountable supremum. -/
theorem separatedTail_harmonic_envelope_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : ℂ) (H : Ω → ℂ → ℝ) (hH : Measurable (fun q : Ω × ℂ => H q.1 q.2))
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (H ω) (closedBall c 1)) (l : ℝ) :
    AEMeasurable (fun ω => ⨆ z ∈ closedBall c 1,
      ENNReal.ofReal (Real.exp (l*|H ω z|))) P := by
  classical
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (mem_ae_iff.mp hcont)
  let S := Nᶜ
  have hSm : MeasurableSet S := hNm.compl
  have hS : ∀ᵐ ω ∂P, ω ∈ S := compl_mem_ae_iff.mpr hN0
  have hgood : ∀ ω ∈ S, ContinuousOn (H ω) (closedBall c 1) := by
    intro ω hω
    by_contra hbad
    exact hω (hNsub hbad)
  let f : closedBall c 1 → Ω → ℝ≥0∞ := fun z ω =>
    if ω ∈ S then ENNReal.ofReal (Real.exp (l*|H ω z|)) else 0
  have hf (z : closedBall c 1) : Measurable (f z) := by
    apply Measurable.ite hSm
    · fun_prop
    · exact measurable_const
  have hc (ω : Ω) : Continuous (f · ω) := by
    by_cases hω : ω ∈ S
    · have ht : Continuous (fun z : closedBall c 1 => H ω z) :=
        continuousOn_iff_continuous_domRestrict.mp (hgood ω hω)
      simpa only [f, ite_eq_left hω, Function.comp_def] using
        ENNReal.continuous_ofReal.comp (ht.abs.const_mul l).rexp
    · simpa only [f, ite_eq_right hω] using
        continuous_const
  refine (measurable_iSup_of_lowerSemicontinuous hf (fun ω => (hc ω).lowerSemicontinuous)).aemeasurable.congr ?_
  filter_upwards [hS] with ω hω
  simp [iSup_apply, f, ite_eq_left hω, iSup_subtype]

/-- Correlated positive envelopes with two doubled-order bounds have a uniform product bound.
This elementary sum bound avoids introducing any independence hypothesis. -/
theorem separatedTail_correlated_envelope_product_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E2 E3 : Ω → ℝ≥0∞) (hE2 : AEMeasurable E2 P)
    (B2 B3 : ℝ≥0∞)
    (h2 : (∫⁻ ω, E2 ω ^ (2 : ℝ) ∂P) ≤ B2)
    (h3 : (∫⁻ ω, E3 ω ^ (2 : ℝ) ∂P) ≤ B3) :
    (∫⁻ ω, E2 ω * E3 ω ∂P) ≤ B2+B3 := by
  refine le_trans ?_ (add_le_add h2 h3)
  exact le_of_le_of_eq (lintegral_mono fun ω => by
    simp only [ENNReal.rpow_two, pow_two]
    rcases le_total (E2 ω) (E3 ω) with h | h
    · exact (mul_le_mul_left h _).trans le_add_self
    · exact (mul_le_mul_right h _).trans le_self_add) (lintegral_add_left' (hE2.pow_const _) _)

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal

/-! Finite-cutoff Kahane comparison for every positive moment in the separated joint-tail
estimate. -/

/-- The convex and concave constant tricks cover every positive order with the same
absolute quadratic correction. No limiting Dirichlet chaos is used. -/
theorem separatedTail_fieldChaosMoment_le_of_covariance_discrepancy
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [MeasurableSpace S]
    (PX : Measure ΩX) (PY : Measure ΩY) (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField PX Φ) (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
    (ν : Measure S) [IsFiniteMeasure ν] (w : S → ℝ≥0) (hw : Measurable w)
    (hwb : ∃ b : ℝ≥0, ∀ x, w x ≤ b) (γ C t : ℝ) (hC : 0 ≤ C) (ht : 0 < t)
    (hcov : ∀ᵐ xy ∂ν.prod ν, |(∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂PX) -
      (∫ ω, Ψ ω xy.1 * Ψ ω xy.2 ∂PY)| ≤ C)
    (hdiag : ∀ᵐ x ∂ν, |(∫ ω, Φ ω x ^ 2 ∂PX) - (∫ ω, Ψ ω x ^ 2 ∂PY)| ≤ C) :
    (∫⁻ ω, DOZZ.fieldChaosMass PX Φ ν w γ ω ^ t ∂PX) ≤
      ENNReal.ofReal (Real.exp (γ^2*C/2*|t^2-t|)) *
        (∫⁻ ω, DOZZ.fieldChaosMass PY Ψ ν w γ ω ^ t ∂PY) := by
  rcases le_or_gt 1 t with h | h
  · have hsign : 0 ≤ t^2-t := by nlinarith
    simpa only [abs_of_nonneg hsign] using
      (kahane_field_constant_trick PX PY Φ Ψ hΦ hΨ ν w hw hwb γ C t hC
        (Or.inr h) hcov hdiag).2
  · have hsign : t^2-t ≤ 0 := by nlinarith
    simpa only [abs_of_nonpos hsign, neg_sub] using
      (kahane_field_constant_trick_concave PX PY Φ Ψ hΦ hΨ ν w hw hwb γ C t hC
        ⟨ht,h⟩ hcov hdiag).2

/-! One Hölder exponent works for every charge in the compact parameter sets of
`DOZZ.separatedSingularMass_joint_tail`. -/

/-- The charge restriction in `DOZZ.separatedSingularMass_joint_tail` puts the reflection exponent
below the bulk GMC threshold. -/
theorem separatedTail_reflectionExponent_lt_bulk {γ α : ℝ} (hγ : 0 < γ) (hα : γ/2 < α) :
    reflectionExponent γ α < 4/γ^2 := by
  unfold reflectionExponent Q
  apply (div_lt_iff₀ hγ).mpr
  field_simp
  nlinarith

/-- A deterministic choice close to one keeps half of the supplied strict charge slack.
No charge-dependent choice of the Hölder exponent enters the uniform bound. -/
theorem separatedTail_exists_uniform_holder_slack {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ q : ℝ, 1 < q ∧ ∀ α : ℝ, γ/2 < α → ε < reflectionExponent γ α →
      0 < q*(reflectionExponent γ α-ε) ∧
      q*(reflectionExponent γ α-ε)+ε/2 ≤ reflectionExponent γ α ∧
      q*(reflectionExponent γ α-ε)+ε/2 < 4/γ^2 := by
  let B := 4/γ^2
  have hB : 0 < B := by positivity
  let q := 1+ε/(2*(B+1))
  have hq : 1 < q := by
    have : 0 < ε/(2*(B+1)) := by positivity
    linarith
  refine ⟨q, hq, fun α hα hεα => ?_⟩
  have hpB := separatedTail_reflectionExponent_lt_bulk hγ hα
  have hfrac : ε/(2*(B+1))*(B+1) = ε/2 := by field_simp
  have hmargin : q*(reflectionExponent γ α-ε)+ε/2 ≤ reflectionExponent γ α := by
    dsimp [q]
    have hmul := mul_le_mul_of_nonneg_left
      (show reflectionExponent γ α-ε ≤ B+1 by linarith) (by positivity)
    nlinarith
  exact ⟨mul_pos (by linarith) (sub_pos.mpr hεα), hmargin, hmargin.trans_lt hpB⟩

/-! The Hölder step of the separated joint-tail estimate retains every correlation of the
harmonic and restoration envelope. Only the two Dirichlet cutoff masses are independent. -/

/-- The finite-cutoff mixed moment bound of the separated joint-tail estimate. `E` includes the
Wick variance correction, the harmonic suprema and the correlated restoration scalar. -/
theorem separatedTail_mixed_moment_le_of_independent_domination
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W2 W3 D2 D3 E : Ω → ℝ≥0∞)
    (hD2 : AEMeasurable D2 P) (hD3 : AEMeasurable D3 P)
    (hE : AEMeasurable E P) (hD : IndepFun D2 D3 P)
    (a2 a3 p q : ℝ) (_ha2 : 0 ≤ a2) (_ha3 : 0 ≤ a3)
    (hpq : p.HolderConjugate q)
    (hdom : ∀ᵐ ω ∂P, W2 ω ^ a2 * W3 ω ^ a3 ≤ E ω *
      (D2 ω ^ a2 * D3 ω ^ a3)) :
    (∫⁻ ω, W2 ω ^ a2 * W3 ω ^ a3 ∂P) ≤
      (∫⁻ ω, E ω ^ p ∂P) ^ (1 / p) *
        ((∫⁻ ω, D2 ω ^ (a2 * q) ∂P) *
          (∫⁻ ω, D3 ω ^ (a3 * q) ∂P)) ^ (1 / q) := by
  refine le_trans (lintegral_mono_ae hdom) ?_
  simpa only [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.pos.le,
    ← ENNReal.rpow_mul, lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      (hD2.pow_const (a2*q)) (hD3.pow_const (a3*q)) (hD.comp (ENNReal.continuous_rpow_const.measurable)
        (ENNReal.continuous_rpow_const.measurable))] using ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hE
      ((hD2.pow_const a2).mul (hD3.pow_const a3))

/-- Uniform finite bounds on the three moments give one finite mixed-moment constant. -/
theorem separatedTail_mixed_moment_le_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W2 W3 D2 D3 E : Ω → ℝ≥0∞)
    (hD2 : AEMeasurable D2 P) (hD3 : AEMeasurable D3 P)
    (hE : AEMeasurable E P) (hD : IndepFun D2 D3 P)
    (a2 a3 p q : ℝ) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hpq : p.HolderConjugate q)
    (hdom : ∀ᵐ ω ∂P, W2 ω ^ a2 * W3 ω ^ a3 ≤ E ω *
      (D2 ω ^ a2 * D3 ω ^ a3))
    (BE B2 B3 : ℝ≥0∞)
    (hBE : (∫⁻ ω, E ω ^ p ∂P) ≤ BE)
    (hB2 : (∫⁻ ω, D2 ω ^ (a2 * q) ∂P) ≤ B2)
    (hB3 : (∫⁻ ω, D3 ω ^ (a3 * q) ∂P) ≤ B3) :
    (∫⁻ ω, W2 ω ^ a2 * W3 ω ^ a3 ∂P) ≤
      BE ^ (1 / p) * (B2 * B3) ^ (1 / q) :=
  (separatedTail_mixed_moment_le_of_independent_domination P W2 W3 D2 D3 E hD2 hD3 hE hD
    a2 a3 p q ha2 ha3 hpq hdom).trans (mul_le_mul'
      (ENNReal.rpow_le_rpow hBE (div_nonneg zero_le_one hpq.pos.le))
      (ENNReal.rpow_le_rpow (mul_le_mul' hB2 hB3) (div_nonneg zero_le_one hpq.symm.pos.le)))

/-- The uniform constant in the preceding estimate is finite. -/
theorem separatedTail_mixed_moment_constant_lt_top
    (BE B2 B3 : ℝ≥0∞) (hBE : BE < ⊤) (hB2 : B2 < ⊤) (hB3 : B3 < ⊤)
    (p q : ℝ) (hpq : p.HolderConjugate q) :
    BE ^ (1 / p) * (B2 * B3) ^ (1 / q) < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hpq.pos.le) hBE.ne)
    (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hpq.symm.pos.le) (ENNReal.mul_lt_top hB2 hB3).ne)

/-! The extended-real Markov step for the literal joint-tail event of
`DOZZ.separatedSingularMass_joint_tail`. -/

/-- A mixed moment bound controls the joint upper tail, even for masses which can be infinite.
This keeps the event of `DOZZ.separatedSingularMass_joint_tail` in extended values rather than
replacing it by a real-part event. -/
theorem separatedTail_joint_tail_le_of_mixed_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (W2 W3 : Ω → ℝ≥0∞) (hW2 : AEMeasurable W2 P) (hW3 : AEMeasurable W3 P)
    (a2 a3 : ℝ) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : (∫⁻ ω, W2 ω ^ a2 * W3 ω ^ a3 ∂P) ≤ B)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (P {ω | ENNReal.ofReal u < W2 ω ∧ ENNReal.ofReal v < W3 ω}).toReal ≤
      B.toReal * u ^ (-a2) * v ^ (-a3) := by
  let T : ℝ≥0∞ := ENNReal.ofReal u ^ a2 * ENNReal.ofReal v ^ a3
  have hsub : {ω | ENNReal.ofReal u < W2 ω ∧ ENNReal.ofReal v < W3 ω} ⊆
      {ω | T ≤ W2 ω ^ a2 * W3 ω ^ a3} := fun ω hω =>
    mul_le_mul' (ENNReal.rpow_le_rpow hω.1.le ha2) (ENNReal.rpow_le_rpow hω.2.le ha3)
  have hmarkov := mul_meas_ge_le_lintegral₀ ((hW2.pow_const a2).mul (hW3.pow_const a3)) T
  have hreal := ENNReal.toReal_mono hB ((mul_le_mul_right (measure_mono hsub) T).trans (hmarkov.trans hbound))
  rw [ENNReal.toReal_mul] at hreal
  conv at hreal => lhs; lhs; simp only [T, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hu.le,
    ENNReal.toReal_ofReal hv.le]
  have hpos : 0 < u ^ a2 * v ^ a3 := mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hv _)
  have hr : (P {ω | ENNReal.ofReal u < W2 ω ∧ ENNReal.ofReal v < W3 ω}).toReal ≤
      B.toReal / (u ^ a2 * v ^ a3) := (le_div_iff₀ hpos).mpr (by
    simpa [mul_comm] using hreal)
  convert hr using 1
  rw [Real.rpow_neg hu.le, Real.rpow_neg hv.le]
  ring

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory _root_.Metric _root_.Set
open scoped _root_.ENNReal

/-! Powers and uniform moment bounds of the actual correlated restoration/harmonic envelope. -/

def separatedTail_harmonicEnvelope {Ω : Type*} (c : ℂ)
    (H : Ω → ℂ → ℝ) (L : Ω → ℝ) (l : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (l*|L ω|)) *
    ⨆ z : closedBall c 1, ENNReal.ofReal (Real.exp (l*|H ω z|))

theorem separatedTail_harmonicEnvelope_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (c : ℂ)
    (H : Ω → ℂ → ℝ) (L : Ω → ℝ)
    (hH : Measurable (fun q : Ω × ℂ => H q.1 q.2)) (hL : Measurable L)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (H ω) (closedBall c 1)) (l : ℝ) :
    AEMeasurable (separatedTail_harmonicEnvelope c H L l) P := by
  exact (measurable_ofReal_exp_mul_abs L hL l).aemeasurable.mul (by simpa only [iSup_subtype] using separatedTail_harmonic_envelope_aemeasurable P c H hH hcont l)

/-- The envelope's power is the same envelope at the multiplied linear order. -/
theorem separatedTail_harmonicEnvelope_rpow
    {Ω : Type*} (c : ℂ) (H : Ω → ℂ → ℝ) (L : Ω → ℝ)
    (l r : ℝ) (hr : 0 < r) (ω : Ω) :
    separatedTail_harmonicEnvelope c H L l ω ^ r = separatedTail_harmonicEnvelope c H L (l*r) ω := by
  unfold separatedTail_harmonicEnvelope
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  have hi : (⨆ z : closedBall c 1, ENNReal.ofReal (Real.exp (l*|H ω z|))) ^ r =
      ⨆ z : closedBall c 1, ENNReal.ofReal (Real.exp (l*|H ω z|)) ^ r :=
    (ENNReal.orderIsoRpow r hr).map_iSup _
  rw [hi]
  have he (v : ℝ) : ENNReal.ofReal (Real.exp (l*|v|)) ^ r =
      ENNReal.ofReal (Real.exp ((l*r)*|v|)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2
    ring
  simp_rw [he]

/-- The envelope increases with its linear order. -/
theorem separatedTail_harmonicEnvelope_mono
    {Ω : Type*} (c : ℂ) (H : Ω → ℂ → ℝ) (L : Ω → ℝ)
    {l m : ℝ} (hlm : l ≤ m) (ω : Ω) :
    separatedTail_harmonicEnvelope c H L l ω ≤ separatedTail_harmonicEnvelope c H L m ω := by
  apply mul_le_mul'
  · gcongr
  · gcongr

/-- A uniform all-linear-order bound from the exterior-pinned Markov decomposition controls the
product envelope in Hölder's inequality, including the correlated scalar in both factors. -/
theorem separatedTail_product_envelope_moment_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c2 c3 : ℂ) (H2 H3 : Ω → ℂ → ℝ) (L : Ω → ℝ)
    (hE2 : ∀ l, AEMeasurable (separatedTail_harmonicEnvelope c2 H2 L l) P)
    (C : ℝ → ℝ)
    (hC2 : ∀ l, 0 < l → (∫⁻ ω, separatedTail_harmonicEnvelope c2 H2 L l ω ∂P) ≤ ENNReal.ofReal (C l))
    (hC3 : ∀ l, 0 < l → (∫⁻ ω, separatedTail_harmonicEnvelope c3 H3 L l ω ∂P) ≤ ENNReal.ofReal (C l))
    (l2 l3 p T : ℝ) (hp : 0 < p) (hT : 0 < T) (hl2 : l2*p ≤ T) (hl3 : l3*p ≤ T) :
    (∫⁻ ω, (separatedTail_harmonicEnvelope c2 H2 L l2 ω *
      separatedTail_harmonicEnvelope c3 H3 L l3 ω)^p ∂P) ≤ 2*ENNReal.ofReal (C (2*T)) := by
  have hdom : ∀ ω, (separatedTail_harmonicEnvelope c2 H2 L l2 ω *
      separatedTail_harmonicEnvelope c3 H3 L l3 ω)^p ≤
      separatedTail_harmonicEnvelope c2 H2 L T ω * separatedTail_harmonicEnvelope c3 H3 L T ω := by
    intro ω
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      separatedTail_harmonicEnvelope_rpow _ _ _ _ _ hp,
      separatedTail_harmonicEnvelope_rpow _ _ _ _ _ hp]
    exact mul_le_mul' (separatedTail_harmonicEnvelope_mono _ _ _ hl2 _) (separatedTail_harmonicEnvelope_mono _ _ _ hl3 _)
  refine (lintegral_mono hdom).trans ((separatedTail_correlated_envelope_product_le P _ _ (hE2 T) _ _
    (by
      simpa only [separatedTail_harmonicEnvelope_rpow _ _ _ T 2 (by norm_num), mul_comm] using
        hC2 _ (by positivity)) ?_).trans_eq (by ring))
  simpa only [separatedTail_harmonicEnvelope_rpow _ _ _ T 2 (by norm_num), mul_comm] using
    hC3 _ (by positivity)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory
open scoped _root_.ENNReal _root_.NNReal

/-! The exact finite-cutoff Wick-density ratio of the separated joint-tail estimate, with the
variance discrepancy retained. -/

/-- Spatial almost-everywhere circle splits can be placed on a common sample event.
This is a Fubini step, not a pointwise assertion on all spatial points. -/
theorem separatedTail_circle_split_ae_sample
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [SFinite P] (ν : Measure S) [SFinite ν]
    (Φ Ψ H : Ω → S → ℝ) (L : Ω → ℝ)
    (hΦ : Measurable (fun q : Ω × S => Φ q.1 q.2))
    (hΨ : Measurable (fun q : Ω × S => Ψ q.1 q.2))
    (hH : Measurable (fun q : Ω × S => H q.1 q.2)) (hL : Measurable L)
    (hsplit : ∀ᵐ x ∂ν, (Ψ · x) =ᵐ[P] fun ω => Φ ω x+H ω x-L ω) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂ν, Ψ ω x = Φ ω x+H ω x-L ω := by
  have hm' :=
    measurableSet_eq_fun (hΨ.comp measurable_swap)
      (((hΦ.comp measurable_swap).add (hH.comp measurable_swap)).sub (hL.comp measurable_snd))
  exact (Measure.ae_ae_comm hm').mp hsplit

/-- The Wick ratio for the full and Dirichlet fields is dominated by the correlated
harmonic/restoration envelope and the deterministic covariance correction. -/
theorem separatedTail_fieldChaosMass_le_of_circle_split
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (ν : Measure S) [SFinite ν]
    (Φ Ψ H : Ω → S → ℝ) (L : Ω → ℝ) (E : Ω → ℝ≥0∞)
    (w : S → ℝ≥0) (hw : Measurable w)
    (hfield : IsCenteredGaussianField P Φ) (γ C : ℝ)
    (hsplit : ∀ᵐ ω ∂P, ∀ᵐ x ∂ν, Ψ ω x = Φ ω x+H ω x-L ω)
    (hvar : ∀ᵐ x ∂ν, |(∫ ω, Ψ ω x^2 ∂P)-(∫ ω, Φ ω x^2 ∂P)| ≤ C)
    (hE : ∀ᵐ ω ∂P, ∀ᵐ x ∂ν,
      ENNReal.ofReal (Real.exp (γ*(H ω x-L ω))) ≤ E ω) :
    ∀ᵐ ω ∂P, fieldChaosMass P Ψ ν w γ ω ≤
      ENNReal.ofReal (Real.exp (γ^2*C/2))*E ω*fieldChaosMass P Φ ν w γ ω := by
  have hvInt : Measurable (fun x => ∫ ω, Φ ω x^2 ∂P) := by
    simpa [gaussianVariance, gaussianCovariance, pow_two] using centeredGaussianField_variance_measurable P Φ hfield
  filter_upwards [hsplit,hE] with ω hs he
  unfold fieldChaosMass
  -- Keep the random envelope outside the spatial integral, including extended values.
  calc
    _ ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp (γ^2*C/2))*E ω)*
        (w x*ENNReal.ofReal (Real.exp
          (γ*Φ ω x-γ^2/2*(∫ ω', Φ ω' x^2 ∂P)))) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hs,he,hvar] with x hx hex hvarx
      have hdiff : -(γ^2/2)*((∫ ω', Ψ ω' x^2 ∂P)-(∫ ω', Φ ω' x^2 ∂P)) ≤ γ^2*C/2 := by
        have hl := (abs_le.mp hvarx).1
        nlinarith [sq_nonneg γ]
      conv_lhs => rhs; rhs; rhs; equals γ*(H ω x-L ω) + -(γ^2/2)*((∫ ω', Ψ ω' x^2 ∂P)-
        (∫ ω', Φ ω' x^2 ∂P)) + (γ*Φ ω x-γ^2/2*(∫ ω', Φ ω' x^2 ∂P)) =>
        rw [hx]
        ring
      rw [Real.exp_add, Real.exp_add,
        ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
      have hco := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hdiff)
      refine le_of_le_of_eq (mul_le_mul_right (mul_le_mul_left (mul_le_mul' hex hco) _) _) ?_
      ac_rfl
    _ = _ := by
      have hsp : Measurable (fun x => Φ ω x) :=
        hfield.1.comp (measurable_const.prodMk measurable_id)
      have hm : Measurable (fun x => w x*ENNReal.ofReal
          (Real.exp (γ*Φ ω x-γ^2/2*(∫ ω', Φ ω' x^2 ∂P)))) := hw.coe_nnreal_ennreal.mul
        ((hsp.const_mul γ).sub (hvInt.const_mul _)).exp.ennreal_ofReal
      rw [lintegral_const_mul'' _ hm.aemeasurable]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal

/-! Extract just the finite-circle clauses used by the separated joint-tail estimate from the
exterior-pinned Markov theorem `DOZZ.exists_exteriorPinned_markov_uniform`. -/

/-- The data below are obtained on the original probability space from exterior-pinned Markov.
The restoration scalar is retained literally, and is absent from the independence assertion. -/
structure SeparatedTailMarkovData {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (c : Fin 2 → ℂ)
    (R : ℝ) (hR : 1 < R) (C : ℝ → ℝ) where
  D : Fin 2 → Ω → Distr
  H : Fin 2 → Ω → ℂ → ℝ
  Dc : Fin 2 → Ω → ℂ → ℝ → ℝ
  measurable_D : ∀ i, Measurable (fun ω => fun f : TestFn => D i ω f)
  measurable_H : ∀ i, Measurable (fun q : Ω × ℂ => H i q.1 q.2)
  continuous_H : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (H i ω) (closedBall (c i) 1)
  independent_D : IndepFun (fun ω => fun f : TestFn => D 0 ω f)
    (fun ω => fun f : TestFn => D 1 ω f) P
  measurable_Dc : ∀ i, Measurable[(MeasurableSpace.comap
    (fun ω => fun f : TestFn => D i ω f) MeasurableSpace.pi).prod inferInstance]
      (fun q : Ω × (ℂ × ℝ) => Dc i q.1 q.2.1 q.2.2)
  gaussian_Dc : ∀ i, IsGaussianProcess
    (fun q : {q : ℂ × ℝ // ‖q.1-c i‖+Real.exp (-q.2) < 5/4} =>
      fun ω => Dc i ω q.1.1 q.1.2) P
  mean_Dc : ∀ i x r, ‖x-c i‖+Real.exp (-r) < 5/4 → (∫ ω, Dc i ω x r ∂P) = 0
  split : ∀ i x r, ‖x-c i‖+Real.exp (-r) < 5/4 →
    (fun ω => Xc ω x r) =ᵐ[P] fun ω => Dc i ω x r+H i ω x-
      equatorRestorationScalar Xc R (by linarith) ω
  covariance_Dc : ∀ i x y r s, ‖x-c i‖+Real.exp (-r) < 5/4 →
    ‖y-c i‖+Real.exp (-s) < 5/4 →
    (∫ ω, Dc i ω x r*Dc i ω y s ∂P) =
      ∫ v, ∫ w, diskGreenKernel (c i) (5/4) (by norm_num) v w
        ∂circleMeasure y s ∂circleMeasure x r
  envelope_bound : ∀ i l, 0 < l →
    (∫⁻ ω, separatedTail_harmonicEnvelope (c i) (H i)
      (equatorRestorationScalar Xc R (by linarith)) l ω ∂P) ≤ ENNReal.ofReal (C l)

/-- One realization-independent envelope bound supports all separated center pairs. This lemma
applies `DOZZ.exists_exteriorPinned_markov_uniform` and discards only clauses unused by the
cutoff transfer. -/
theorem separatedTail_exists_markov_data (R : ℝ) (hR : 1 < R) :
    ∃ C : ℝ → ℝ, (∀ l, 0 < l → 0 < C l) ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
        (Xc : Ω → ℂ → ℝ → ℝ), IsEquatorGFF P X → IsCircleAverage P X Xc →
        ∀ c : Fin 2 → ℂ, (∀ i, ‖c i‖+5/4+1/4 ≤ R) →
          (∀ i j, i ≠ j → 3 ≤ ‖c i-c j‖) → Nonempty (SeparatedTailMarkovData P Xc c R hR C) := by
  obtain ⟨C,hC,h⟩ := DOZZ.exists_exteriorPinned_markov_uniform 2 R (5/4) 1 (1/4) hR
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C,hC,fun Ω _ P X Xc hX hc c hpin hsep => ?_⟩
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨D,H,Hi,Dc,ε,q,p,hε,hεδ,hq,hp,hlim,hD,hH,hHm,hHi,hHim,hHic,
    hdecomp,hind,hDext,henv,hDcm,hDcg,hDcs,hDcc⟩ := h Ω P X Xc hX hc c hpin (by
      intro i j hij
      rw [dist_eq_norm]
      linarith [hsep i j hij])
  refine ⟨{
    D := D
    H := Hi
    Dc := Dc
    measurable_D := fun i => Measurable.of_eval (fun f => ((hD i).2.1 f).1)
    measurable_H := hHi
    continuous_H := ?_
    independent_D := ?_
    measurable_Dc := hDcm
    gaussian_Dc := hDcg
    mean_Dc := fun i x r hx => (hDcs i x r hx).2.1
    split := fun i x r hx => (hDcs i x r hx).2.2
    covariance_Dc := ?_
    envelope_bound := ?_ }⟩
  · intro i
    filter_upwards [hdecomp] with ω hω
    exact (hω.2.2.1 i).2.continuousOn.mono (closedBall_subset_ball (by norm_num))
  · exact hind.indepFun (show some 0 ≠ some 1 by decide)
  · intro i x y r s hx hy
    have hv := hDcc i x y r s hx hy
    rw [covariance_eq_sub (hDcs i x r hx).1 (hDcs i y s hy).1,
      (hDcs i x r hx).2.1, (hDcs i y s hy).2.1, zero_mul, sub_zero] at hv
    exact hv
  · intro i l hl
    simpa only [separatedTail_harmonicEnvelope, iSup_subtype] using henv i l hl

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory Topology
open scoped _root_.ENNReal

/-! A common subsequence carries out the passage from cutoff mixed moments to limiting masses in
the separated joint-tail estimate. -/

/-- Fatou passes a two-variable mixed moment bound through convergence in probability.
The same subsequence is used for both variables. No independence of the limits is needed. -/
theorem separatedTail_mixed_moment_le_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f2 f3 : ℕ → Ω → ℝ≥0∞) (g2 g3 : Ω → ℝ≥0∞)
    (hf2 : ∀ n, AEMeasurable (f2 n) P) (hf3 : ∀ n, AEMeasurable (f3 n) P)
    (hfin2 : ∀ n, ∀ᵐ ω ∂P, f2 n ω ≠ ⊤)
    (hfin3 : ∀ n, ∀ᵐ ω ∂P, f3 n ω ≠ ⊤)
    (hgfin2 : ∀ᵐ ω ∂P, g2 ω ≠ ⊤) (hgfin3 : ∀ᵐ ω ∂P, g3 ω ≠ ⊤)
    (hconv2 : TendstoInMeasure P (fun n ω => (f2 n ω).toReal) atTop
      (fun ω => (g2 ω).toReal))
    (hconv3 : TendstoInMeasure P (fun n ω => (f3 n ω).toReal) atTop
      (fun ω => (g3 ω).toReal))
    (a2 a3 : ℝ) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (C : ℝ≥0∞) (hbound : ∀ n, (∫⁻ ω, f2 n ω ^ a2 * f3 n ω ^ a3 ∂P) ≤ C) :
    (∫⁻ ω, g2 ω ^ a2 * g3 ω ^ a3 ∂P) ≤ C := by
  obtain ⟨ns, hns, h2⟩ := hconv2.exists_seq_tendsto_ae
  obtain ⟨ms, _hms, h3⟩ := (hconv3.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  have hlim : ∀ᵐ ω ∂P, Tendsto
      (fun n => f2 (ns (ms n)) ω ^ a2 * f3 (ns (ms n)) ω ^ a3) atTop
      (𝓝 (g2 ω ^ a2 * g3 ω ^ a3)) := by
    filter_upwards [h2, h3, (ae_all_iff.mpr hfin2), (ae_all_iff.mpr hfin3), hgfin2, hgfin3]
      with ω h2ω h3ω hf2ω hf3ω hg2ω hg3ω
    have heq (x y : ℝ≥0∞) (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
        ENNReal.ofReal (x.toReal ^ a2 * y.toReal ^ a3) = x ^ a2 * y ^ a3 := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _), ENNReal.toReal_rpow,
        ENNReal.toReal_rpow, ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg ha2 hx),
        ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg ha3 hy)]
    simpa only [Function.comp_def, heq _ _ (hf2ω _) (hf3ω _),
      heq _ _ hg2ω hg3ω] using ENNReal.tendsto_ofReal (((Real.continuousAt_rpow_const _ a2 (Or.inr ha2)).tendsto.comp
        (h2ω.comp _hms.tendsto_atTop)).mul ((Real.continuousAt_rpow_const _ a3 (Or.inr ha3)).tendsto.comp h3ω))
  rw [lintegral_congr_ae (hlim.mono fun ω hω => hω.liminf_eq.symm)]
  refine le_trans (lintegral_liminf_le' (fun n => ((hf2 _).pow_const a2).mul ((hf3 _).pow_const a3))) ?_
  exact le_trans liminf_le_limsup (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => hbound _))

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! The Dirichlet moments for the separated joint-tail estimate come from the equator weighted
cutoff bound `DOZZ.equatorGFF_GMC_weighted_cutoff_bound` by finite Kahane. -/

/-- The softened singular weight is bounded and globally measurable. -/
def separatedTail_softWeight (γ α s : ℝ) (c x : ℂ) : ℝ≥0 :=
  ((‖x-c‖+s)^(-γ*α)).toNNReal

theorem separatedTail_softWeight_measurable (γ α s : ℝ) (c : ℂ) :
    Measurable (separatedTail_softWeight γ α s c) :=
  (limitWeightedFatou_weight_measurable _ s).comp (measurable_id.sub_const c)

/-- A Dirichlet circle cutoff moment is bounded by the literal equator cutoff moment.
The same reference density and softened weight are used on both sides. -/
theorem separatedTail_dirichlet_cutoff_moment_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (Dc : Ω → ℂ → ℝ → ℝ) (c : ℂ) (R δ γ α t : ℝ)
    (hR : 1 < R) (hpin : ‖c‖+5/4 ≤ R) (hδ : 0 < δ) (hδ4 : δ < 1/4)
    (he : -γ*α ≤ 0) (ht : 0 < t)
    (hfield : IsCenteredGaussianField P (fun ω x => Dc ω (separatedTail_diskPoint c x) (Real.log (1/δ))))
    (hDc : ∀ x y, ‖x-c‖+δ < 5/4 → ‖y-c‖+δ < 5/4 →
      (∫ ω, Dc ω x (Real.log (1/δ))*Dc ω y (Real.log (1/δ)) ∂P) =
        ∫ v, ∫ w, diskGreenKernel c (5/4) (by norm_num) v w
          ∂circleMeasure y (Real.log (1/δ)) ∂circleMeasure x (Real.log (1/δ))) :
    (∫⁻ ω, fieldChaosMass P (fun ω x => Dc ω (separatedTail_diskPoint c x) (Real.log (1/δ)))
      (gmcReferenceMeasure.restrict (ball c 1)) (separatedTail_softWeight γ α δ c) γ ω ^ t ∂P) ≤
      ENNReal.ofReal (Real.exp (γ^2*(4+2*R)/2*|t^2-t|)) *
        (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ α c 1 δ ω ^ t ∂P) := by
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  have hscale : Real.exp (-Real.log (1/δ)) = δ := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  have hcomp (x y : ℂ) (hx : x ∈ ball c 1) (hy : y ∈ ball c 1) :
      |(∫ ω, Dc ω (separatedTail_diskPoint c x) (Real.log (1/δ))*
        Dc ω (separatedTail_diskPoint c y) (Real.log (1/δ)) ∂P)-
        (∫ ω, Xc ω x (Real.log (1/δ))*Xc ω y (Real.log (1/δ)) ∂P)| ≤ 4+2*R := by
    simp only [separatedTail_diskPoint, ite_eq_left hx, ite_eq_left hy, abs_sub_comm]
    exact separatedTail_circle_covariance_discrepancy P X hX Xc hc Dc c R (Real.log (1/δ)) hR hpin
      (by simpa only [hscale] using hDc) x y (mem_ball_iff_norm.mp hx).le
      (mem_ball_iff_norm.mp hy).le (by simpa only [hscale] using hδ4)
  have hb := separatedTail_fieldChaosMoment_le_of_covariance_discrepancy P P _ _ hfield
    (circleAverage_isCenteredGaussianField P X hX Xc hc _)
    (gmcReferenceMeasure.restrict (ball c 1)) (separatedTail_softWeight γ α δ c)
    (separatedTail_softWeight_measurable γ α δ c) (⟨(δ^(-γ*α)).toNNReal, fun x => limitWeightedFatou_weight_le he hδ (x-c)⟩)
    γ (4+2*R) t (by linarith) ht (((Measure.ae_prod_iff_ae_ae ((isOpen_ball.measurableSet.preimage measurable_fst).inter
      (isOpen_ball.measurableSet.preimage measurable_snd))).mpr
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun x hx =>
        (ae_restrict_mem isOpen_ball.measurableSet).mono fun y hy => ⟨hx,hy⟩)).mono fun xy hxy => hcomp xy.1 xy.2 hxy.1 hxy.2) (by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      simpa only [pow_two] using hcomp x x hx hx)
  have heq (ω : Ω) : fieldChaosMass P (fun ω x => Xc ω x (Real.log (1/δ)))
      (gmcReferenceMeasure.restrict (ball c 1)) (separatedTail_softWeight γ α δ c) γ ω =
      cutoffWeightedGmcBallMass P Xc γ α c 1 δ ω := by
    rw [← regularizedGMC_weighted_eq_fieldChaosMass P X hX Xc hc γ _ _
      isOpen_ball.measurableSet _ (separatedTail_softWeight_measurable γ α δ c)]
    rfl
  simpa only [heq] using hb

/-! The domination step of `DOZZ.separatedSingularMass_joint_tail` applied to the literal equator
weighted cutoff mass. -/

/-- The circle split and Green covariance in the exterior-pinned Markov theorem
`DOZZ.exists_exteriorPinned_markov_uniform` supply the actual weighted-cutoff comparison, with
its correlated scalar retained. -/
theorem separatedTail_actual_cutoff_mass_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (Dc H : Ω → ℂ → ℝ) (L : Ω → ℝ) (c : ℂ) (R δ γ α : ℝ)
    (hR : 1 < R) (hpin : ‖c‖+5/4 ≤ R) (hδ : 0 < δ) (hδ4 : δ < 1/4) (hγ : 0 < γ)
    (hfield : IsCenteredGaussianField P (fun ω x => Dc ω (separatedTail_diskPoint c x)))
    (hH : Measurable (fun q : Ω × ℂ => H q.1 q.2)) (hL : Measurable L)
    (hsplit : ∀ x ∈ ball c 1, (Xc · x (Real.log (1/δ))) =ᵐ[P]
      fun ω => Dc ω x+H ω x-L ω)
    (hDc : ∀ x y, ‖x-c‖+δ < 5/4 → ‖y-c‖+δ < 5/4 →
      (∫ ω, Dc ω x*Dc ω y ∂P) =
        ∫ v, ∫ w, diskGreenKernel c (5/4) (by norm_num) v w
          ∂circleMeasure y (Real.log (1/δ)) ∂circleMeasure x (Real.log (1/δ))) :
    ∀ᵐ ω ∂P, cutoffWeightedGmcBallMass P Xc γ α c 1 δ ω ≤
      ENNReal.ofReal (Real.exp (γ^2*(4+2*R)/2))*separatedTail_harmonicEnvelope c H L γ ω *
        fieldChaosMass P (fun ω x => Dc ω (separatedTail_diskPoint c x))
          (gmcReferenceMeasure.restrict (ball c 1)) (separatedTail_softWeight γ α δ c) γ ω := by
  let _ : IsProbabilityMeasure P := hX.1
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  let ν := gmcReferenceMeasure.restrict (ball c 1)
  have hscale : Real.exp (-Real.log (1/δ)) = δ := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  have hs : ∀ᵐ x ∂ν, (Xc · x (Real.log (1/δ))) =ᵐ[P]
      fun ω => Dc ω (separatedTail_diskPoint c x)+H ω x-L ω := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    simpa only [separatedTail_diskPoint, ite_eq_left hx] using hsplit x hx
  have hv : ∀ᵐ x ∂ν, |(∫ ω, Xc ω x (Real.log (1/δ))^2 ∂P)-
      (∫ ω, Dc ω (separatedTail_diskPoint c x)^2 ∂P)| ≤ 4+2*R := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    have hn := (mem_ball_iff_norm.mp hx).le
    simpa only [separatedTail_diskPoint, ite_eq_left hx, pow_two] using separatedTail_circle_covariance_discrepancy P X hX Xc hc
      (fun ω x _ => Dc ω x) c R _ hR hpin
      (by simpa only [hscale] using hDc) x x hn hn (by simpa only [hscale] using hδ4)
  have h := separatedTail_fieldChaosMass_le_of_circle_split P ν _ _ H L
    (separatedTail_harmonicEnvelope c H L γ) (separatedTail_softWeight γ α δ c)
    (separatedTail_softWeight_measurable γ α δ c) hfield γ (4+2*R) (separatedTail_circle_split_ae_sample P ν _ _ H L hfield.1 (hc.1 _) hH hL hs) hv (ae_of_all P fun ω => (ae_restrict_mem isOpen_ball.measurableSet).mono fun x hx =>
      by
          refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (show H ω x-L ω ≤ |H ω x|+|L ω| by grind) hγ.le))) ?_
          refine le_of_eq_of_le ?_ (mul_le_mul_right (le_iSup
            _ ⟨x,(ball_subset_closedBall hx)⟩) _)
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 2
          ring)
  have heq (ω : Ω) : fieldChaosMass P (fun ω x => Xc ω x (Real.log (1/δ))) ν
      (separatedTail_softWeight γ α δ c) γ ω = cutoffWeightedGmcBallMass P Xc γ α c 1 δ ω := by
    rw [← regularizedGMC_weighted_eq_fieldChaosMass P X hX Xc hc γ _ _
      isOpen_ball.measurableSet _ (separatedTail_softWeight_measurable γ α δ c)]
    rfl
  simpa only [heq] using h

/-! Assemble the actual exterior-pinned cutoff domination, Kahane and Hölder estimates. -/

/-- The absolute quadratic correction is uniformly bounded on a positive bounded order range. -/
theorem separatedTail_abs_quadratic_le {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    |t^2-t| ≤ T^2+T := by
  trans t^2+t
  · refine le_of_le_of_eq (abs_sub _ _) ?_
    grind
  nlinarith

/-- The finite-cutoff mixed moment bound of the separated joint-tail estimate, with constants
independent of centers, charges, and cutoff. The only input beyond the actual Markov realization
is the equator cutoff bound. -/
theorem separatedTail_cutoff_mixed_bound_of_markov_data
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (c : Fin 2 → ℂ) (R : ℝ) (hR : 1 < R) (hpin : ∀ i, ‖c i‖+5/4 ≤ R)
    (C : ℝ → ℝ) (data : SeparatedTailMarkovData P Xc c R hR C)
    (γ : ℝ) (hγ : 0 < γ) (α a : Fin 2 → ℝ) (hα : ∀ i, 0 ≤ α i)
    (p q T : ℝ) (hpq : p.HolderConjugate q) (hT : 0 < T)
    (ha : ∀ i, 0 < a i) (haT : ∀ i, a i ≤ T) (haqT : ∀ i, a i*q ≤ T)
    (B : ℝ≥0∞) (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ < 1/4)
    (hB : ∀ i, (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ (α i) (c i) 1 δ ω ^ (a i*q) ∂P) ≤ B) :
    (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ (α 0) (c 0) 1 δ ω ^ (a 0) *
      cutoffWeightedGmcBallMass P Xc γ (α 1) (c 1) 1 δ ω ^ (a 1) ∂P) ≤
      (ENNReal.ofReal (Real.exp (γ^2*(4+2*R)/2*(2*T*p))) *
        (2*ENNReal.ofReal (C (2*(γ*T*p))))) ^ (1/p) *
      ((ENNReal.ofReal (Real.exp (γ^2*(4+2*R)/2*(T^2+T)))*B) *
        (ENNReal.ofReal (Real.exp (γ^2*(4+2*R)/2*(T^2+T)))*B)) ^ (1/q) := by
  /- Measurability in separate raw distribution sigma algebras preserves independence of the
finite-cutoff Dirichlet masses. -/
  have separatedTail_indepFun_of_comap_measurable (D2 : Ω → (TestFn → ℝ))
      (D3 : Ω → (TestFn → ℝ)) (W2 : Ω → (ℝ≥0∞)) (W3 : Ω → (ℝ≥0∞)) (hD : IndepFun D2 D3 P)
      (hW2 : Measurable[MeasurableSpace.comap D2 inferInstance] W2)
      (hW3 : Measurable[MeasurableSpace.comap D3 inferInstance] W3) : IndepFun W2 W3 P := indep_of_indep_of_le hD (measurable_iff_comap_le.mp hW2) (measurable_iff_comap_le.mp hW3)
  let _ : IsProbabilityMeasure P := hX.1
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  let r := Real.log (1/δ)
  let L := equatorRestorationScalar Xc R (show 0 < R by linarith)
  let d := ENNReal.ofReal (Real.exp (γ^2*(4+2*R)/2))
  let E (i : Fin 2) (l : ℝ) := separatedTail_harmonicEnvelope (c i) (data.H i) L l
  let D (i : Fin 2) := fieldChaosMass P (fun ω x => data.Dc i ω (separatedTail_diskPoint (c i) x) r)
    (gmcReferenceMeasure.restrict (ball (c i) 1)) (separatedTail_softWeight γ (α i) δ (c i)) γ
  let W (i : Fin 2) := cutoffWeightedGmcBallMass P Xc γ (α i) (c i) 1 δ
  have hscale : Real.exp (-r) = δ := by
    simp [r, one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  have hfield (i : Fin 2) :=
    separatedTail_dirichletCircle_isCenteredGaussianField P (data.D i) (data.Dc i) (c i)
      (data.measurable_D i) (data.measurable_Dc i) (data.gaussian_Dc i)
      (data.mean_Dc i) r (hscale ▸ hδ4)
  have hDm (i : Fin 2) : Measurable (D i) := centeredGaussianField_fieldChaosMass_measurable
    P _ (hfield i) _ _ (separatedTail_softWeight_measurable _ _ _ _) γ
  have hDi : IndepFun (D 0) (D 1) P := separatedTail_indepFun_of_comap_measurable _ _ _ _
    data.independent_D
    (separatedTail_dirichletChaosMass_comap_measurable P (data.D 0) (data.Dc 0) (c 0)
      (data.measurable_Dc 0) r (hfield 0) _ _ (separatedTail_softWeight_measurable _ _ _ _) γ)
    (separatedTail_dirichletChaosMass_comap_measurable P (data.D 1) (data.Dc 1) (c 1)
      (data.measurable_Dc 1) r (hfield 1) _ _ (separatedTail_softWeight_measurable _ _ _ _) γ)
  have hLm := equatorRestorationScalar_measurable X Xc hc R (by linarith)
  have hEm (i : Fin 2) (l : ℝ) := separatedTail_harmonicEnvelope_aemeasurable
    P (c i) (data.H i) L (data.measurable_H i) hLm (data.continuous_H i) l
  have hdom (i : Fin 2) : ∀ᵐ ω ∂P, W i ω ≤ d*E i γ ω*D i ω := by
    apply separatedTail_actual_cutoff_mass_le P X hX Xc hc (fun ω x => data.Dc i ω x r)
      _ L _ R δ γ _ hR (hpin i) hδ hδ4 hγ (hfield i)
      (data.measurable_H i) hLm
    · intro x hx
      exact data.split i x r (by linarith [mem_ball_iff_norm.mp hx])
    · intro x y hx hy
      exact data.covariance_Dc i x y r r (by simpa [hscale] using hx)
        (by simpa [hscale] using hy)
  let Eall : Ω → ℝ≥0∞ := fun ω => d^(a 0+a 1)* (E 0 (γ*a 0) ω*E 1 (γ*a 1) ω)
  have hproduct : ∀ᵐ ω ∂P, W 0 ω ^ a 0*W 1 ω ^ a 1 ≤
      Eall ω*(D 0 ω ^ a 0*D 1 ω ^ a 1) := by
    filter_upwards [hdom 0,hdom 1] with ω h0 h1
    have h := mul_le_mul' (ENNReal.rpow_le_rpow h0 (ha 0).le)
      (ENNReal.rpow_le_rpow h1 (ha 1).le)
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (ha 0).le,
      ENNReal.mul_rpow_of_nonneg _ _ (ha 1).le] at h
    have he0 := separatedTail_harmonicEnvelope_rpow (c 0) (data.H 0) L γ (a 0) (ha 0) ω
    have he1 := separatedTail_harmonicEnvelope_rpow (c 1) (data.H 1) L γ _ (ha 1) ω
    rw [he0,he1] at h
    refine h.trans_eq ?_
    dsimp [Eall]
    rw [ENNReal.rpow_add _ _ (by positivity)
      (by finiteness)]
    ac_rfl
  have hDB (i : Fin 2) : (∫⁻ ω, D i ω^(a i*q) ∂P) ≤
      ENNReal.ofReal (Real.exp (γ^2*(4+2*R)/2*(T^2+T)))*B := by
    have h := separatedTail_dirichlet_cutoff_moment_le P X hX Xc hc (data.Dc i) (c i) R δ γ (α i)
      (a i*q) hR (hpin i) hδ hδ4 (by nlinarith [hα i])
      (mul_pos (ha i) hpq.symm.pos) (hfield i)
      (by
        intro x y hx hy
        exact data.covariance_Dc i x y r r
          (by simpa [hscale] using hx) (by simpa [hscale] using hy))
    refine h.trans (mul_le_mul' ?_ (hB i))
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left (separatedTail_abs_quadratic_le (mul_nonneg (ha i).le hpq.symm.pos.le) (haqT i))
    positivity
  refine separatedTail_mixed_moment_le_uniform P (W 0) (W 1) (D 0) (D 1) Eall
    (hDm 0).aemeasurable (hDm 1).aemeasurable (aemeasurable_const.mul
      ((hEm 0 _).mul (hEm 1 _))) hDi (a 0) (a 1) p q (ha 0).le (ha 1).le
    hpq hproduct _ _ _ ?_ (hDB 0) (hDB 1)
  have hp := hpq.pos
  have hEnv := separatedTail_product_envelope_moment_le P (c 0) (c 1) (data.H 0) (data.H 1) L
    (hEm 0) C (data.envelope_bound 0) (data.envelope_bound 1)
    (γ*a 0) (γ*a 1) p (γ*T*p) hp (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (haT 0) hγ.le) hp.le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (haT 1) hγ.le) hp.le)
  have hpower : ∀ ω, Eall ω^p = d^((a 0+a 1)*p)*
      (E 0 (γ*a 0) ω*E 1 (γ*a 1) ω)^p := by
    intro ω
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul]
  simp_rw [hpower]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (mul_nonneg (add_nonneg (ha 0).le (ha 1).le) hp.le)
    (by finiteness))]
  refine mul_le_mul' ?_ hEnv
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show a 0+a 1 ≤ 2*T by linarith [haT 0,haT 1]) hp.le) (by positivity)

/-! Mixed moments of two bounded weights pass from regularized GMC to the actual GMC. -/

/-- The common-subsequence mixed Fatou lemma applies to any two bounded weights on bounded balls. -/
theorem separatedTail_bounded_weight_mixed_moment_limit_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (z2 z3 : ℂ) (w2 w3 : ℂ → ℝ≥0) (hw2 : Measurable w2) (hw3 : Measurable w3)
    (b2 b3 : ℝ≥0) (hb2 : ∀ y, w2 y ≤ b2) (hb3 : ∀ y, w3 y ≤ b3)
    (a2 a3 : ℝ) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (C : ℝ≥0∞) (n₀ : ℕ)
    (hbound : ∀ n : ℕ, n₀ ≤ n →
      (∫⁻ ω, (∫⁻ x in ball z2 1, (w2 (x-z2) : ℝ≥0∞)
        ∂regularizedGMC P Xc γ n ω)^a2 *
        (∫⁻ x in ball z3 1, (w3 (x-z3) : ℝ≥0∞)
          ∂regularizedGMC P Xc γ n ω)^a3 ∂P) ≤ C) :
    (∫⁻ ω, (∫⁻ x in ball z2 1, w2 (x-z2) ∂M ω)^a2 *
      (∫⁻ x in ball z3 1, w3 (x-z3) ∂M ω)^a3 ∂P) ≤ C := by
  have hm (z : ℂ) (w : ℂ → ℝ≥0) (hw : Measurable w) (n : ℕ) :
      AEMeasurable (fun ω => ∫⁻ x in ball z 1, (w (x-z) : ℝ≥0∞)
        ∂regularizedGMC P Xc γ ((n+n₀ : ℕ) : ℝ) ω) P := by
    have hwm := (hw.comp (measurable_id.sub_const z)).coe_nnreal_ennreal
    have h : Measurable (fun ω => ∫⁻ x, (ball z 1).indicator
        (fun x => (w (x-z) : ℝ≥0∞)) x ∂regularizedGMC P Xc γ ((n+n₀ : ℕ) : ℝ) ω) :=
      (Measure.measurable_lintegral (hwm.indicator isOpen_ball.measurableSet)).comp
        (regularizedGMC_measurable P X hX Xc hXc γ _)
    simpa only [lintegral_indicator isOpen_ball.measurableSet] using h.aemeasurable
  have hfin (z : ℂ) (w : ℂ → ℝ≥0) (b : ℝ≥0) (hb : ∀ y, w y ≤ b) (n : ℕ) :
      ∀ᵐ ω ∂P, (∫⁻ x in ball z 1, (w (x-z) : ℝ≥0∞)
        ∂regularizedGMC P Xc γ ((n+n₀ : ℕ) : ℝ) ω) ≠ ⊤ := by
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ ((n+n₀ : ℕ) : ℝ)] with ω hω
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (weightedSetLIntegral_le_const_mul _ z 1 w b hb)
  have hgfin (z : ℂ) (w : ℂ → ℝ≥0) (b : ℝ≥0) (hb : ∀ y, w y ≤ b) :
      ∀ᵐ ω ∂P, (∫⁻ x in ball z 1, w (x-z) ∂M ω) ≠ ⊤ := by
    exact ae_of_all P fun ω => by
      have := hM.1 ω
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
        (weightedSetLIntegral_le_const_mul _ z 1 w b hb)
  apply separatedTail_mixed_moment_le_of_tendstoInMeasure P _ _ _ _
    (hm z2 w2 hw2) (hm z3 w3 hw3) (hfin z2 w2 b2 hb2) (hfin z3 w3 b3 hb3)
    (hgfin z2 w2 b2 hb2) (hgfin z3 w3 b3 hb3)
    ((regularizedGMC_weighted_mass_tendstoInMeasure P X hX γ hγ hγ2 M hM Xc hXc
      z2 1 w2 hw2 b2 hb2).comp (tendsto_add_atTop_nat n₀))
    ((regularizedGMC_weighted_mass_tendstoInMeasure P X hX γ hγ hγ2 M hM Xc hXc
      z3 1 w3 hw3 b3 hb3).comp (tendsto_add_atTop_nat n₀)) a2 a3 ha2 ha3 C
  exact fun n => hbound _ (Nat.le_add_left n₀ n)

/-! Two bounded softened weights, followed by monotone removal of the two root cutoffs. -/

/-- Removing both root softenings preserves the mixed moment bound. The finite positive
marginal moments come from the GMC moment range
`DOZZ.equatorGFF_GMC_weighted_local_moment_range`; no limiting independence is asserted. -/
theorem separatedTail_singular_mixed_moment_le_of_cutoff
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (z2 z3 : ℂ) (α2 α3 : ℝ) (hα2 : 0 ≤ α2) (hα3 : 0 ≤ α3)
    (a2 a3 : ℝ) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hf2 : ∀ᵐ ω ∂P, weightedGmcBallMass γ (M ω) α2 z2 1 ≠ ⊤)
    (hf3 : ∀ᵐ ω ∂P, weightedGmcBallMass γ (M ω) α3 z3 1 ≠ ⊤)
    (C : ℝ≥0∞)
    (hbound : ∀ δ : ℝ, 0 < δ → δ < 1/4 →
      (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ α2 z2 1 δ ω ^ a2 *
        cutoffWeightedGmcBallMass P Xc γ α3 z3 1 δ ω ^ a3 ∂P) ≤ C) :
    (∫⁻ ω, weightedGmcBallMass γ (M ω) α2 z2 1 ^ a2 *
      weightedGmcBallMass γ (M ω) α3 z3 1 ^ a3 ∂P) ≤ C := by
  /- Fixed softening permits the ordinary bounded-test GMC convergence. At small cutoffs,
the softened weights are dominated by the literal cutoff singular weights. -/
  have separatedTail_softened_mixed_moment_le_of_cutoff (s : ℝ) (hs : 0 < s) :
      (∫⁻ ω, (∫⁻ x in ball z2 1, ENNReal.ofReal ((‖x-z2‖+s)^(-γ*α2)) ∂M ω)^a2 *
        (∫⁻ x in ball z3 1, ENNReal.ofReal ((‖x-z3‖+s)^(-γ*α3)) ∂M ω)^a3 ∂P) ≤ C := by
    have he2 : -γ*α2 ≤ 0 := by nlinarith
    have he3 : -γ*α3 ≤ 0 := by nlinarith
    obtain ⟨n₀, hn₀⟩ := limitWeightedFatou_exists_nat_exp_neg_le (lt_min hs (by norm_num : (0:ℝ)<1/8))
    refine separatedTail_bounded_weight_mixed_moment_limit_le P X hX γ hγ hγ2 M hM Xc hXc z2 z3
      (fun y => ((‖y‖+s)^(-γ*α2)).toNNReal) (fun y => ((‖y‖+s)^(-γ*α3)).toNNReal)
      (limitWeightedFatou_weight_measurable _ _) (limitWeightedFatou_weight_measurable _ _)
      (s^(-γ*α2)).toNNReal (s^(-γ*α3)).toNNReal
      (limitWeightedFatou_weight_le he2 hs) (limitWeightedFatou_weight_le he3 hs)
      a2 a3 ha2 ha3 C n₀ ?_
    intro n hn
    have hδ : 0 < Real.exp (-n) := Real.exp_pos _
    have hδs := (hn₀ n hn).trans (min_le_left _ _)
    have hlog : Real.log (1/Real.exp (-n)) = n := by
      simp
    apply le_trans (lintegral_mono fun ω => mul_le_mul'
      (ENNReal.rpow_le_rpow (lintegral_mono fun x =>
        limitWeightedFatou_ofReal_rpow_le (norm_nonneg _) hδ hδs he2) ha2)
      (ENNReal.rpow_le_rpow (lintegral_mono fun x =>
        limitWeightedFatou_ofReal_rpow_le (norm_nonneg _) hδ hδs he3) ha3))
    simpa [cutoffWeightedGmcBallMass, hlog] using hbound _ hδ (lt_of_le_of_lt
      ((hn₀ n hn).trans (min_le_right _ _)) (by norm_num))
  let s : ℕ → ℝ := fun n => 1/(n+1)
  have hs : ∀ n, 0 < s n := fun n => by positivity
  have hsanti : Antitone s := fun n m hnm =>
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    (∫⁻ x in ball z2 1, ENNReal.ofReal ((‖x-z2‖+s n)^(-γ*α2)) ∂M ω)^a2 *
    (∫⁻ x in ball z3 1, ENNReal.ofReal ((‖x-z3‖+s n)^(-γ*α3)) ∂M ω)^a3
  have hm (n : ℕ) : AEMeasurable (f n) P :=
    ((gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _
      (limitWeightedFatou_ofReal_weight_measurable z2 _ _) _ isOpen_ball.measurableSet).pow_const a2).mul
    ((gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _
      (limitWeightedFatou_ofReal_weight_measurable z3 _ _) _ isOpen_ball.measurableSet).pow_const a3)
  have hlim : ∀ᵐ ω ∂P, Tendsto (f · ω) atTop
      (𝓝 (weightedGmcBallMass γ (M ω) α2 z2 1 ^ a2 * weightedGmcBallMass γ (M ω) α3 z3 1 ^ a3)) := by
    filter_upwards [hf2,hf3] with ω h2 h3
    exact ENNReal.Tendsto.mul ((limitWeightedFatou_mass_tendsto _ γ α2 hγ hα2 z2 1 hs hsanti hs0).ennrpow_const a2) (Or.inr (ENNReal.rpow_ne_top_of_nonneg ha3 h3)) ((limitWeightedFatou_mass_tendsto _ γ α3 hγ hα3 z3 1 hs hsanti hs0).ennrpow_const a3)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg ha2 h2))
  rw [lintegral_congr_ae (hlim.mono fun ω hω => hω.liminf_eq.symm)]
  refine le_trans (lintegral_liminf_le' hm) ?_
  exact le_trans liminf_le_limsup (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n =>
    separatedTail_softened_mixed_moment_le_of_cutoff (s n) (hs n)))

/-! The compact geometry and charge sets select one mixed-cutoff moment constant for the
separated joint-tail estimate. -/

/-- Uniformity is selected before choosing centers, charges or cutoff. Each Dirichlet order
stays at least `ε/2` below its insertion and bulk thresholds. -/
theorem separatedTail_cutoff_mixed_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (K2 K3 : Set ℂ) (hK2 : IsCompact K2) (hK3 : IsCompact K3)
    (hsep : ∀ z2 ∈ K2, ∀ z3 ∈ K3, 3 ≤ ‖z2-z3‖)
    (A2 A3 : Set ℝ) (hA2 : IsCompact A2) (hA3 : IsCompact A3)
    (hα2 : ∀ α ∈ A2, γ/2 < α ∧ α < Q γ)
    (hα3 : ∀ α ∈ A3, γ/2 < α ∧ α < Q γ)
    (ε : ℝ) (hε : 0 < ε)
    (hε2 : ∀ α ∈ A2, ε < reflectionExponent γ α)
    (hε3 : ∀ α ∈ A3, ε < reflectionExponent γ α) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ z2 ∈ K2, ∀ z3 ∈ K3, ∀ α2 ∈ A2, ∀ α3 ∈ A3, ∀ δ : ℝ,
        0 < δ → δ < 1/4 →
        (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ α2 z2 1 δ ω ^ (reflectionExponent γ α2-ε) *
          cutoffWeightedGmcBallMass P Xc γ α3 z3 1 δ ω ^ (reflectionExponent γ α3-ε) ∂P) ≤ B := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨q,hq,hqs⟩ := separatedTail_exists_uniform_holder_slack hγ hε
  let p := Real.conjExponent q
  have hpq : p.HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  let T : ℝ := 4/γ^2
  have hadm (α : ℝ) (hα : α ∈ A2 ∪ A3) :
      γ/2 < α ∧ α < Q γ ∧ ε < reflectionExponent γ α := by
    rcases hα with h | h
    · grind
    · grind
  let params : ℝ → ℝ × ℝ := fun α => (α, q*(reflectionExponent γ α-ε))
  obtain ⟨C0,hC0,hC0b⟩ := DOZZ.equatorGFF_GMC_weighted_cutoff_bound P X hX γ hγ hγ2 Xc hc
    (params '' (A2 ∪ A3)) ((hA2.union hA3).image (by unfold params reflectionExponent; fun_prop)) (by
      rintro _ ⟨α,hα,rfl⟩
      obtain ⟨hαlo,hαhi,hαε⟩ := hadm α hα
      obtain ⟨ht,hti,htb⟩ := hqs α hαlo hαε
      refine ⟨hαhi,ht,lt_min ?_ ?_⟩
      · linarith
      · have he : 2/γ*(Q γ-α) = reflectionExponent γ α := by unfold reflectionExponent; ring
        linarith)
    (K2 ∪ K3) (hK2.union hK3) 1 (by norm_num)
  obtain ⟨Z,hZ⟩ := (hK2.union hK3).exists_bound_of_continuousOn (f := (‖·‖))
    continuous_norm.continuousOn
  let R := max Z 0+3
  have hR : 1 < R := by linarith [le_max_right Z 0]
  have hnorm (z : ℂ) (hz : z ∈ K2 ∪ K3) : ‖z‖ ≤ max Z 0 := by
    have hn : ‖z‖ ≤ Z := by
      simpa using hZ z hz
    exact hn.trans (le_max_left _ _)
  obtain ⟨C,hC,hdata⟩ := separatedTail_exists_markov_data R hR
  let b := ENNReal.ofReal C0
  let BD := ENNReal.ofReal (Real.exp (γ^2*(4+2*R)/2*(T^2+T)))*b
  let BE : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ^2*(4+2*R)/2*(2*T*p)))*
    (2*ENNReal.ofReal (C (2*(γ*T*p))))
  have hBD : BD < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨BE^(1/p)*(BD*BD)^(1/q),
    separatedTail_mixed_moment_constant_lt_top BE BD BD (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)) hBD hBD p q hpq, ?_⟩
  intro z2 hz2 z3 hz3 α2 hα2mem α3 hα3mem δ hδ hδ4
  let c := ![z2,z3]
  let α := ![α2,α3]
  let a : Fin 2 → ℝ := fun i => reflectionExponent γ (α i)-ε
  have hcK : ∀ i, c i ∈ K2 ∪ K3 := by
    intro i
    fin_cases i
    · exact Or.inl hz2
    · exact Or.inr hz3
  have hαA : ∀ i, α i ∈ A2 ∪ A3 := by
    intro i
    fin_cases i
    · exact Or.inl hα2mem
    · exact Or.inr hα3mem
  have hpin : ∀ i, ‖c i‖+5/4+1/4 ≤ R := by
    intro i
    have hn := hnorm _ (hcK i)
    linarith
  obtain ⟨data⟩ := hdata Ω P X Xc hX hc c hpin (by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hsep z2 hz2 z3 hz3
    · simp [c, norm_sub_rev]
      exact hsep z2 hz2 z3 hz3
    · exact (hij rfl).elim)
  have ha (i : Fin 2) := sub_pos.mpr (hadm _ (hαA i)).2.2
  have hqa (i : Fin 2) : a i*q < T := by
    have hh := (hqs _ (hadm _ (hαA i)).1 (hadm _ (hαA i)).2.2).2.2
    dsimp [T,a]
    nlinarith
  have haT (i : Fin 2) : a i ≤ T := by
    refine le_trans ?_ (hqa i).le
    nlinarith [ha i]
  have hbare (i : Fin 2) : (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ (α i) (c i) 1 δ ω ^ (a i*q) ∂P) ≤ b := by
    simpa only [params,a,b,mul_comm,Real.rpow_eq_pow,Real.one_rpow,mul_one,ENNReal.rpow_eq_pow] using hC0b _ ⟨α i,hαA i,rfl⟩ _ (hcK i) δ 1 hδ (by linarith) le_rfl
  exact separatedTail_cutoff_mixed_bound_of_markov_data P X hX Xc hc c R hR
    (fun i => by have := hpin i; linarith) C data γ hγ α a
    (fun i => by grind) p q T hpq (by positivity) ha haT
    (fun i => (hqa i).le) b δ hδ hδ4 hbare

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory
open scoped _root_.ENNReal _root_.NNReal

/-! Uniform mixed moments for the actual singular masses of the separated joint-tail estimate. -/

/-- Sharp marginal moments make the singular masses finite almost surely. -/
theorem separatedTail_weighted_mass_ae_finite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α a : ℝ) (hα : α < Q γ) (ha : 0 < a)
    (hrange : a < min (4/γ^2) (reflectionExponent γ α)) (z : ℂ) :
    ∀ᵐ ω ∂P, weightedGmcBallMass γ (M ω) α z 1 ≠ ⊤ := by
  exact (ae_lt_top' ((gmc_weighted_mass_aemeasurable P X hX γ hγ hγ2 M hM α z 1).pow_const a) ((equatorGFF_GMC_weighted_local_moment_range P X hX γ hγ hγ2 M hM
    α hα a ha z 1 (by norm_num)).mpr (by
      simpa [reflectionExponent, div_mul_eq_mul_div] using hrange)).ne).mono fun ω hω => (ENNReal.rpow_eq_top_iff_of_pos ha).not.mp hω.ne

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory _root_.Metric _root_.Set
open scoped _root_.ENNReal _root_.NNReal

/-! Bounded multipliers preserve the uniform mixed moment estimate of the separated joint-tail
argument. -/

/-- The literal extended-real insertion mass is dominated by the bare singular mass. -/
theorem separatedTail_localSingularMass_le
    {Ω : Type*} (M : Ω → Measure ℂ) (F : ℂ → ℝ) (z : ℂ) (γ α : ℝ)
    (S : ℝ≥0∞) (hS : S ≠ ⊤) (hF : ∀ x, ENNReal.ofReal (F x) ≤ S) (ω : Ω) :
    localSingularMass M F z γ α ω ≤ S * weightedGmcBallMass γ (M ω) α z 1 := by
  classical
  unfold localSingularMass weightedGmcBallMass
  rw [← lintegral_const_mul' S _ hS, ← lintegral_indicator measurableSet_ball]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ ball z 1
  · simpa only [hx, ite_true, Set.indicator_of_mem] using
      mul_le_mul_left (hF x) _
  · simp only [hx, ite_false]
    exact zero_le

/-- One finite constant works for all bounded multipliers and all insertion orders below `T`. -/
theorem separatedTail_local_mixed_moment_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    (F2 F3 : ℂ → ℝ) (z2 z3 : ℂ) (γ α2 α3 a2 a3 T : ℝ)
    (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha2T : a2 ≤ T) (ha3T : a3 ≤ T)
    (S B : ℝ≥0∞) (hS1 : 1 ≤ S) (hS : S ≠ ⊤)
    (hF2 : ∀ x, ENNReal.ofReal (F2 x) ≤ S) (hF3 : ∀ x, ENNReal.ofReal (F3 x) ≤ S)
    (hB : (∫⁻ ω, weightedGmcBallMass γ (M ω) α2 z2 1 ^ a2 *
      weightedGmcBallMass γ (M ω) α3 z3 1 ^ a3 ∂P) ≤ B) :
    (∫⁻ ω, localSingularMass M F2 z2 γ α2 ω ^ a2 *
      localSingularMass M F3 z3 γ α3 ω ^ a3 ∂P) ≤ S^(2*T)*B := by
  calc
    _ ≤ ∫⁻ ω, (S*weightedGmcBallMass γ (M ω) α2 z2 1)^a2 *
        (S*weightedGmcBallMass γ (M ω) α3 z3 1)^a3 ∂P := by
      apply lintegral_mono
      intro ω
      exact mul_le_mul' (ENNReal.rpow_le_rpow (separatedTail_localSingularMass_le M F2 z2 γ α2 S hS hF2 ω) ha2)
        (ENNReal.rpow_le_rpow (separatedTail_localSingularMass_le M F3 z3 γ α3 S hS hF3 ω) ha3)
    _ = S^(a2+a3) * ∫⁻ ω, weightedGmcBallMass γ (M ω) α2 z2 1 ^ a2 *
        weightedGmcBallMass γ (M ω) α3 z3 1 ^ a3 ∂P := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ ha2, ENNReal.mul_rpow_of_nonneg _ _ ha3]
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (add_nonneg ha2 ha3) hS)]
      apply lintegral_congr
      intro ω
      rw [ENNReal.rpow_add _ _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hS1)) hS]
      ac_rfl
    _ ≤ S^(2*T)*B := mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le hS1
      (by linarith)) hB

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-! The separated joint-tail inequality `DOZZ.separatedSingularMass_joint_tail` for the
two-insertion tail [KRV, Lemma 7.3] (erratum K9, see docs/ERRATA-AND-DEVIATIONS.md), proved here
with its literal statement. -/

/-- The proof transfers the exterior-pinned decomposition to the actual equator GMC and applies
Markov to its uniform mixed singular moment. -/
theorem _root_.DOZZ.separatedSingularMass_joint_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (K2 K3 : Set ℂ) (hK2 : IsCompact K2) (hK3 : IsCompact K3)
    (hpos2 : ∀ z ∈ K2, 2 ≤ ‖z‖) (hpos3 : ∀ z ∈ K3, 2 ≤ ‖z‖)
    (hsep : ∀ z2 ∈ K2, ∀ z3 ∈ K3, 3 ≤ ‖z2 - z3‖)
    (A2 A3 : Set ℝ) (hA2 : IsCompact A2) (hA3 : IsCompact A3)
    (hα2 : ∀ α ∈ A2, γ / 2 < α ∧ α < Q γ)
    (hα3 : ∀ α ∈ A3, γ / 2 < α ∧ α < Q γ)
    (F2s F3s : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
    (hF2 : UniformPositiveC1Family K2 F2s radius supBound derivBound lowerBound)
    (hF3 : UniformPositiveC1Family K3 F3s radius supBound derivBound lowerBound)
    (ε : ℝ) (hε : 0 < ε)
    (hε2 : ∀ α ∈ A2, ε < reflectionExponent γ α)
    (hε3 : ∀ α ∈ A3, ε < reflectionExponent γ α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ z2 ∈ K2, ∀ z3 ∈ K3, ∀ α2 ∈ A2, ∀ α3 ∈ A3,
        ∀ F2 ∈ F2s z2, ∀ F3 ∈ F3s z3, ∀ u v : ℝ, 1 ≤ u → 1 ≤ v →
          (P {ω | ENNReal.ofReal u < localSingularMass M F2 z2 γ α2 ω ∧
            ENNReal.ofReal v < localSingularMass M F3 z3 γ α3 ω}).toReal ≤
            C * Real.rpow u (-reflectionExponent γ α2 + ε) *
              Real.rpow v (-reflectionExponent γ α3 + ε) := by
  /- The actual two-root mixed moment has the same uniform finite bound after the cutoff limit. -/
  have separatedTail_singular_mixed_moment_uniform :
      ∃ B : ℝ≥0∞, B < ⊤ ∧
        ∀ z2 ∈ K2, ∀ z3 ∈ K3, ∀ α2 ∈ A2, ∀ α3 ∈ A3,
          (∫⁻ ω, weightedGmcBallMass γ (M ω) α2 z2 1 ^ (reflectionExponent γ α2-ε) *
            weightedGmcBallMass γ (M ω) α3 z3 1 ^ (reflectionExponent γ α3-ε) ∂P) ≤ B := by
    obtain ⟨Xc,hc,_⟩ := hM.2
    obtain ⟨B,hB,hBb⟩ := separatedTail_cutoff_mixed_moment_uniform P X hX Xc hc γ hγ hγ2 K2 K3 hK2 hK3
      hsep A2 A3 hA2 hA3 hα2 hα3 ε hε hε2 hε3
    refine ⟨B,hB,fun z2 hz2 z3 hz3 α2 hα2mem α3 hα3mem => ?_⟩
    have ha2 := sub_pos.mpr (hε2 α2 hα2mem)
    have ha3 := sub_pos.mpr (hε3 α3 hα3mem)
    apply separatedTail_singular_mixed_moment_le_of_cutoff P X hX γ hγ hγ2 M hM Xc hc z2 z3 α2 α3
      (by grind) (by grind)
      _ _ ha2.le ha3.le
      (separatedTail_weighted_mass_ae_finite P X hX γ hγ hγ2 M hM α2 _ (hα2 α2 hα2mem).2 ha2 (lt_min (by linarith [separatedTail_reflectionExponent_lt_bulk hγ (hα2 α2 hα2mem).1]) (by linarith)) z2)
      (separatedTail_weighted_mass_ae_finite P X hX γ hγ hγ2 M hM α3 _ (hα3 α3 hα3mem).2 ha3 (lt_min (by linarith [separatedTail_reflectionExponent_lt_bulk hγ (hα3 α3 hα3mem).1]) (by linarith)) z3) B
    grind
  let _ : IsProbabilityMeasure P := hX.1
  have _ := hpos2
  have _ := hpos3
  obtain ⟨B,hB,hbound⟩ := separatedTail_singular_mixed_moment_uniform
  let T : ℝ := 4/γ^2
  have hT : 0 < T := by positivity
  let S : ℝ≥0∞ := ENNReal.ofReal (max supBound 1)
  have hS : S ≠ ⊤ := ENNReal.ofReal_ne_top
  have hS1 : 1 ≤ S := by
    simpa only [S, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (le_max_right supBound 1)
  let Bfinal := S^(2*T)*B
  have hBfinal : Bfinal ≠ ⊤ := (ENNReal.mul_lt_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hS).lt_top hB).ne
  refine ⟨Bfinal.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro z2 hz2 z3 hz3 α2 hα2mem α3 hα3mem F2 hF2mem F3 hF3mem u v hu hv
  have hf2 := hF2.2.2.2.2 z2 hz2 F2 hF2mem
  have hf3 := hF3.2.2.2.2 z3 hz3 F3 hF3mem
  have hFs2 (x : ℂ) : ENNReal.ofReal (F2 x) ≤ S := ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans ((hf2.2.1 x).2.trans (le_max_left _ _)))
  have hFs3 (x : ℂ) : ENNReal.ofReal (F3 x) ≤ S := ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans ((hf3.2.1 x).2.trans (le_max_left _ _)))
  have ha2 : 0 ≤ reflectionExponent γ α2-ε := (sub_pos.mpr (hε2 α2 hα2mem)).le
  have ha3 : 0 ≤ reflectionExponent γ α3-ε := (sub_pos.mpr (hε3 α3 hα3mem)).le
  have ha2T : reflectionExponent γ α2-ε ≤ T := by
    have hh := separatedTail_reflectionExponent_lt_bulk hγ (hα2 α2 hα2mem).1
    linarith
  have ha3T : reflectionExponent γ α3-ε ≤ T := by
    have hh := separatedTail_reflectionExponent_lt_bulk hγ (hα3 α3 hα3mem).1
    linarith
  have hm := separatedTail_local_mixed_moment_le P M F2 F3 z2 z3 γ α2 α3
    (reflectionExponent γ α2-ε) (reflectionExponent γ α3-ε) T ha2 ha3 ha2T ha3T
    S B hS1 hS hFs2 hFs3 (hbound z2 hz2 z3 hz3 α2 hα2mem α3 hα3mem)
  have ht := separatedTail_joint_tail_le_of_mixed_moment P
    (localSingularMass M F2 z2 γ α2) (localSingularMass M F3 z3 γ α3)
    (localSingularMass_aemeasurable P X hX γ hγ hγ2 M hM F2 hf2.1 z2 α2)
    (localSingularMass_aemeasurable P X hX γ hγ hγ2 M hM F3 hf3.1 z3 α3)
    _ _ ha2 ha3 Bfinal hBfinal hm u v (by linarith) (by linarith)
  conv at ht => rhs; lhs; rhs; rhs; ring
  conv at ht => rhs; rhs; rhs; ring
  assumption

end DOZZ.Proofs
