module

import DOZZ.Correlations.SeparatedTail.MixedMoment
public import DOZZ.Complex.Charge
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import DOZZ.ShiftEquations.PoleSubtracted.MomentBounds
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import DOZZ.Correlations.Continuity.UnitVolume
public import DOZZ.Correlations.Symmetry.InversionSwap
public import DOZZ.GMC.Construction.GMCVertexTiltInputs
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Correlations.Tails.ParameterIntegralLimit
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.FieldChaosNegativePower
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DOZZ.GMC.Construction.GMCGeneralTiltLimit
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Correlations.Tails.WilliamsSourceInputLaw
public import DOZZ.Correlations.Tails.OriginPolarMass
public import DOZZ.GMC.SharpMoments.SeibergUniform
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Correlations.Residue.TailMoments
public import DOZZ.Correlations.Tails.IndependentProductLaw
public import DOZZ.Correlations.Tails.TranslatedPolar
public import DOZZ.Correlations.SeparatedTail.SingularMoment
public import Mathlib.Algebra.Order.Chebyshev
import DOZZ.GFFStructure.CircleCovariance
import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.Complex.Identity

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} {X : Ω → Distr} {γ : ℝ}
  (hγ : 0 < γ) (hX : IsEquatorGFF P X) (hγ2 : γ < 2) {M : Ω → Measure ℂ} {z : Fin N → ℂ}
  (hz : Function.Injective z) {δ : ℝ} (hM : IsGMCOf P X γ M) {Zs : ℝ} (A : ℝ) {Xc : Ω → ℂ → ℝ → ℝ}
  {R g lo : ℝ} (hc : IsCircleAverage P X Xc) {O₀ : Set ℂ} (hδ : 0 < δ) {hi : ℝ} {O₁ : Set ℂ}
  (hδ8 : δ ≤ 1 / 8) {r : ℝ} (hr : 0 ≤ r) (hR : 1 ≤ R) (hXc : IsCircleAverage P X Xc)
  (hZs : 0 ≤ Zs) (h₀ : MeasurableSet O₀) (p : ℂ) (hsep : ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖)
  (hzn : ∑ j, ‖z j‖ ≤ Zs) (hsub : O₀ ⊆ O₁) (h₁ : MeasurableSet O₁) (hzR : ∀ i, 2 * ‖z i‖ ≤ R)
  {m : ℝ} (hg : 0 < g) {q : ℝ} {β : Fin (N + 1) → ℂ} (hlo : lo ≤ 0) (hlop : lo ≤ p.re - 1)
  (hhi : 0 ≤ hi) {u : ℝ} (hphi : p.re ≤ hi) (hm : 0 < m) (hO₀ : O₀ ⊆ retainedRegion z r)
  (hu : 0 < u) (hq : 1 < q)

include hm hq in
/-- Passing to a measurable representative permits the threshold estimate for the literal
mass of any `IsGMCOf` version. -/
theorem annular_threshold_estimate_ae {Y : Ω → ℝ≥0∞} (D : Ω → ℝ≥0∞) {B : Ω → ℝ≥0∞} (F : Ω → ℝ≥0∞) (hY : AEMeasurable Y P) (hB : AEMeasurable B P) {u : ℝ≥0∞} (hu : u ≠ 0) (hu' : u ≠ ⊤) (hsmall : ∀ᵐ ω ∂P, Y ω < u → F ω ≤ u * D ω) (hlarge : ∀ᵐ ω ∂P, F ω ≤ B ω) :
     ∫⁻ ω, F ω ∂P  ≤ u *  ∫⁻ ω, D ω ∂P  +
      (∫⁻ ω, B ω ^ q ∂P) ^ (1 / q) *
        ((∫⁻ ω, Y ω ^ m ∂P) / u ^ m) ^ (1 / (q / (q - 1))) := by
  have hs : ∀ᵐ ω ∂P, hY.mk Y ω < u → F ω ≤ u * D ω := by
    filter_upwards [hsmall, hY.ae_eq_mk] with ω hω he
    grind
  have he : (∫⁻ ω, hY.mk Y ω ^ m ∂P) = ∫⁻ ω, Y ω ^ m ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hY.ae_eq_mk] with ω hω
    grind
  simpa only [he] using (show (∫⁻ ω, F ω ∂P) ≤ u * (∫⁻ ω, D ω ∂P) + (∫⁻ ω, B ω ^ q ∂P) ^ (1 / q) * ((∫⁻ ω, (hY.mk Y) ω ^ m ∂P) / u ^ m) ^ (1 / (q / (q - 1))) by
      let S := {ω | u ≤ (hY.mk Y) ω}
      have hS : MeasurableSet S := hY.measurable_mk measurableSet_Ici
      let I : Ω → ℝ≥0∞ := S.indicator (fun _ => 1)
      have hI : Measurable I := measurable_const.indicator hS
      have hp : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
      have hmark : P S ≤ _ := (measure_mono fun ω hω => ENNReal.rpow_le_rpow hω hm.le).trans (meas_ge_le_lintegral_div
                                                   (hY.measurable_mk.aemeasurable.pow_const m) (by positivity)
                                                   (ENNReal.rpow_ne_top_of_nonneg hm.le hu'))
      have hbound : ∀ᵐ ω ∂P, F ω ≤ u * D ω + B ω * I ω := by
        filter_upwards [hs, hlarge] with ω hs hl
        by_cases hω : ω ∈ S
        · simpa only [I, Set.indicator_of_mem hω, mul_one] using
            hl.trans le_add_self
        · exact (hs (lt_of_not_ge hω)).trans le_self_add
      exact ((lintegral_mono_ae hbound).trans_eq (by
         rw [lintegral_add_right' (fun ω => u * D ω) (by fun_prop),
           lintegral_const_mul' _ _ hu'])).trans (LE.le.trans (add_le_add_right (by
                     simpa only [show (∫⁻ ω, I ω ^ (q / (q - 1)) ∂P) = P S by
                         rw [show (fun ω => I ω ^ (q / (q - 1))) = I by
                             grind [Set.indicator_of_mem, ENNReal.one_rpow, Set.indicator_of_notMem, ENNReal.zero_rpow_of_pos], lintegral_indicator_const hS]
                         simp] using lintegral_mul_le_holder hq hB hI.aemeasurable) _) (add_le_add_right
(mul_le_mul_right (ENNReal.rpow_le_rpow hmark
  (by positivity)) _) _)))

include hlo hhi

/-- On a positive mass interval, every exponent between a nonpositive lower endpoint and a
nonnegative upper endpoint is controlled by the corresponding endpoint masses. -/
theorem rpow_between_mass_envelope {L x U p : ℝ} (hL : 0 < L) (hLx : L ≤ x) (hxU : x ≤ U) (hlop : lo ≤ p) (hphi : p ≤ hi) :
    x ^ p ≤ L ^ lo + U ^ hi := by
  have hx  := hL.trans_le hLx
  rcases le_total x 1 with hx1 | hx1
  · exact ((Real.rpow_le_rpow_of_exponent_ge hx hx1 hlop).trans (Real.rpow_le_rpow_of_nonpos hL hLx hlo)).trans (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _))
  · exact ((Real.rpow_le_rpow_of_exponent_le hx1 hphi).trans (Real.rpow_le_rpow hx.le hxU hhi)).trans (le_add_of_nonneg_left (by positivity))

include hlop hphi

/-- A single mass envelope controls both the derivative and the absolute value bounds of a
complex-power increment, uniformly over the given exponent range. -/
theorem cpow_common_envelope {L Z Y U : ℝ} (hL : 0 < L) (hLZ : L ≤ Z) (hY : 0 ≤ Y) (hZU : Z + Y ≤ U) :
    ‖(Z + Y : ℝ) ^ p - (Z : ℂ) ^ p‖ ≤
       2 * ‖p‖ * (L ^ lo + U ^ hi)  * Y ∧
    ‖((Z + Y : ℝ) : ℂ) ^ p - Z ^ p‖ ≤ 2 * (L ^ lo + U ^ hi) := by
  have hZ  := hL.trans_le hLZ
  have hZU'  := (le_add_of_nonneg_right hY).trans hZU
  have hLZY  := hLZ.trans (le_add_of_nonneg_right hY)
  have hz := rpow_between_mass_envelope hlo hhi hL hLZ hZU' (by linarith) hphi
  have hzy := rpow_between_mass_envelope hlo hhi hL hLZY hZU (by linarith) hphi
  constructor
  · apply (show ‖((Z + Y : ℝ) : ℂ) ^ p - Z ^ p‖ ≤ ‖p‖ * (Z ^ (p.re - 1) + (Z + Y) ^ (p.re - 1)) * Y by
        let F : ℝ → ℂ := fun x => x ^ p
        let D : ℝ → ℂ := fun x => p * x ^ (p - 1)
        have hd (x : ℝ) (hx : x ∈ Set.Icc Z (Z + Y)) : HasDerivAt F (D x) x := by
          have hp  := hZ.trans_le hx.1
          exact (Complex.hasStrictDerivAt_cpow_const
            (Complex.ofReal_mem_slitPlane.mpr hp)).hasDerivAt.comp_ofReal
        have hb (x : ℝ) (hx : x ∈ Set.Ico Z (Z + Y)) :
            ‖D x‖ ≤ ‖p‖ * (Z ^ (p.re - 1) + (Z + Y) ^ (p.re - 1)) := by
          have hp  := hZ.trans_le hx.1
          dsimp [D]
          rw [norm_mul, norm_cpow_positive hp, Complex.sub_re, Complex.one_re]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg p)
          rcases le_or_gt 0 (p.re - 1) with he | he
          · have h := Real.rpow_le_rpow hp.le hx.2.le he
            grind [Real.rpow_nonneg]
          · have h := Real.rpow_le_rpow_of_nonpos hZ hx.1 he.le
            grind [Real.rpow_nonneg]
        have h := norm_image_sub_le_of_norm_deriv_le_segment'
          (fun x hx => (hd x hx).hasDerivWithinAt) hb (Z + Y)
          (by grind)
        linarith).trans
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_left (add_le_add (rpow_between_mass_envelope hlo hhi hL hLZ hZU' hlop (by linarith)) (rpow_between_mass_envelope hlo hhi hL hLZY hZU hlop (by linarith))) (norm_nonneg p)
    nlinarith
  · exact ((norm_sub_le _ _).trans_eq (by rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.norm_cpow_eq_rpow_re_of_pos hZ])).trans (by linarith)

include hm hq hu in
/-- A lower negative-power envelope and an upper positive-power envelope control both terms in
the annular threshold estimate. No first-moment hypothesis on the annular mass is used. -/
theorem cpow_common_threshold (L : Ω → ℝ) {Z Y U : Ω → ℝ} (hY : AEMeasurable Y P) (hH : AEMeasurable (fun ω => ENNReal.ofReal (L ω ^ lo + U ω ^ hi)) P) (hL : ∀ᵐ ω ∂P, 0 < L ω) (hLZ : ∀ᵐ ω ∂P, L ω ≤ Z ω) (hYpos : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hZU : ∀ᵐ ω ∂P, Z ω + Y ω ≤ U ω) :
    (∫⁻ ω, ENNReal.ofReal ‖(Z ω + Y ω : ℝ) ^ p - (Z ω : ℂ) ^ p‖ ∂P) ≤
      ENNReal.ofReal u * ENNReal.ofReal (2 * ‖p‖) *
        (∫⁻ ω, ENNReal.ofReal (L ω ^ lo + U ω ^ hi) ∂P) +
      ((ENNReal.ofReal 2) ^ q *
        (∫⁻ ω, (ENNReal.ofReal (L ω ^ lo + U ω ^ hi)) ^ q ∂P)) ^ (1 / q) *
        ((∫⁻ ω, (ENNReal.ofReal (Y ω)) ^ m ∂P) / (ENNReal.ofReal u) ^ m) ^
          (1 / (q / (q - 1))) := by
  let H ω := ENNReal.ofReal (L ω ^ lo + U ω ^ hi)
  let F ω := ENNReal.ofReal ‖((Z ω + Y ω : ℝ) : ℂ) ^ p - (Z ω : ℂ) ^ p‖
  simpa only [lintegral_const_mul'' _ hH, show (∫⁻ ω, (ENNReal.ofReal 2 * H ω) ^ q ∂P) =
      (ENNReal.ofReal 2) ^ q * ∫⁻ ω, H ω ^ q ∂P by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q)]
      apply lintegral_const_mul'' <;> fun_prop, H, mul_assoc] using (annular_threshold_estimate_ae (P := P) (Y := fun ω => ENNReal.ofReal _) (B := fun ω => ENNReal.ofReal 2 * H ω) (u := ENNReal.ofReal u) (m := m) (q := q) hm hq (fun ω => ENNReal.ofReal (2 * ‖p‖) * H ω) F (ENNReal.measurable_ofReal.comp_aemeasurable hY) (aemeasurable_const.mul hH) (by positivity) ENNReal.ofReal_ne_top (by
                                                                       filter_upwards [hL, hLZ, hYpos, hZU] with ω hL hLZ hY hZU hsmall
                                                                       have hh := ENNReal.ofReal_le_ofReal ((cpow_common_envelope (lo := lo) (hi := hi) p hlo hlop hhi hphi hL hLZ hY hZU).1.trans (mul_le_mul_of_nonneg_left ((ENNReal.ofReal_lt_ofReal_iff hu).mp hsmall).le
                                                                                               (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (add_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg ((hL.trans_le hLZ).trans_le
                                                                                                                                                                                             ((le_add_of_nonneg_right hY).trans hZU)).le _)))))
                                                                       grind [ENNReal.ofReal_mul, mul_comm]) (by
                                                                       filter_upwards [hL, hLZ, hYpos, hZU] with ω hL hLZ hY hZU
                                                                       simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using
                                                                         ENNReal.ofReal_le_ofReal (cpow_common_envelope (lo := lo) (hi := hi) p hlo hlop hhi hphi hL hLZ hY hZU).2))

omit hlo hhi hlop hphi

/-- Complex powers of measurable nonnegative real masses are measurable, including at zero. -/
theorem measurable_cpow_nonnegative {A : Type*} [MeasurableSpace A] {f : A → ℝ} (hf : Measurable f) (hn : ∀ a, 0 ≤ f a) : Measurable  fun a => (f a : ℂ) ^ p  := by
  fun_prop

include hγ hX hγ2 hM hXc in
/-- Mixed real circle vertices tilt every measurable chaos functional. -/
theorem mixed_vertex_tilt_functional (a : Fin N → ℝ) {r : Fin N → ℝ} (H : Measure ℂ → ℝ≥0∞) (hH : Measurable H) :
     ∫⁻ ω, ENNReal.ofReal (Real.exp ( ∑ i, a i * Xc ω (z i) (r i)  -
      gaussianVariance P (fun ω' => ∑ i, a i * Xc ω' (z i) (r i)) / 2)) * H (M ω) ∂P  =
      ∫⁻ ω, H ((M ω).withDensity  fun x => ENNReal.ofReal (Real.exp
        (γ * ∑ i, a i * ∫ v, gffKernel x v ∂circleMeasure (z i) (r i))) ) ∂P := by
  obtain ⟨c, hc, hcov⟩ := mixed_circle_covariance_uniform    hX hXc a z r
  have ht := equatorGFF_GMC_tilt (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (c := c) (H := fun _ => H) hX hXc hM (circle_vertices_gaussianL2Limit (P := P) (X := X) (Xc := Xc) hX hXc ..) hγ hγ2 hcov (hH.comp measurable_snd)
  grind

/-- The common real mass envelope has a uniform higher-moment bound whenever its two
endpoint ENNReal moments do. This includes zero and negative endpoint orders. -/
theorem mass_envelope_moment_le {L U : Ω → ℝ≥0∞} (hL : AEMeasurable L P) (hU : AEMeasurable U P) (hLp : ∀ᵐ ω ∂P, L ω ≠ 0 ∧ L ω ≠ ⊤) (hUp : ∀ᵐ ω ∂P, U ω ≠ 0 ∧ U ω ≠ ⊤) (hq : 1 ≤ q) {KL KU : ℝ≥0∞} (hbL :  ∫⁻ ω, L ω ^ (lo * q) ∂P  ≤ KL) (hbU :  ∫⁻ ω, U ω ^ (hi * q) ∂P  ≤ KU) :
     ∫⁻ ω, ENNReal.ofReal ((L ω).toReal ^ lo + (U ω).toReal ^ hi) ^ q ∂P  ≤
      2 ^ (q - 1) * (KL + KU) := by
  have he : ∀ᵐ ω ∂P,
      ENNReal.ofReal ((L ω).toReal ^ lo + (U ω).toReal ^ hi) = L ω ^ lo + U ω ^ hi := by
    filter_upwards [hLp, hUp] with ω hl hu
    grind [ENNReal.ofReal_add, Real.rpow_nonneg, ENNReal.ofReal_rpow_of_pos, ENNReal.toReal_pos, ENNReal.ofReal_toReal]
  calc
    _ ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ (q - 1) *
        (L ω ^ (lo * q) + U ω ^ (hi * q)) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [he] with ω hω
      grind [ENNReal.rpow_mul, ENNReal.rpow_add_le_mul_rpow_add_rpow]
    _ ≤ _ := Eq.trans_le (by
          rw [lintegral_const_mul'' _ (by exact (hL.pow_const (lo * q)).add (by fun_prop)), lintegral_add_left' (hL.pow_const _)]) (mul_le_mul' le_rfl (add_le_add hbL hbU))

include hlo hhi hγ hX hγ2 hM hz hδ hδ8 hR hZs hsep hzn hzR hg in
/-- Strict moment slack gives uniform higher moments of the actual Coulomb envelope. The
lower disk mass supplies the negative endpoint; the uniform Seiberg moment estimate
`coulombMass_moment_uniform_pos` supplies the positive endpoint. -/
theorem coulomb_envelope_uniform_moment (center : ℂ) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) (hq : 1 ≤ q) :
    ∃ K , K < ⊤ ∧ ∀ α αinf,
      (∀ i, |α i| ≤ A) → |αinf| ≤ A → (∀ i, α i < Q γ) → αinf < Q γ →
      hi * q + g ≤ 4 / γ ^ 2 →
      (∀ i, hi * q + g ≤ 2 / γ * (Q γ - α i)) →
      hi * q + g ≤ 2 / γ * (Q γ - αinf) →
       ∫⁻ ω, ENNReal.ofReal ((c * M ω (Metric.ball center (1 / 8))).toReal ^ lo +
        (coulombMass γ (M ω) α z αinf).toReal ^ hi) ^ q ∂P  ≤ K := by
  let  := hX.1
  let L ω := c * M ω (Metric.ball center (1 / 8))
  obtain ⟨KU, hKU, hUbound⟩ : ∃ KU , KU < ⊤ ∧
      ∀ (α : Fin N → ℝ) (αinf : ℝ), (∀ i, |α i| ≤ A) → |αinf| ≤ A →
        hi * q + g ≤ 4 / γ ^ 2 →
        (∀ i, hi * q + g ≤ 2 / γ * (Q γ - α i)) →
        hi * q + g ≤ 2 / γ * (Q γ - αinf) →
         ∫⁻ ω, coulombMass γ (M ω) α z αinf ^ (hi * q) ∂P  ≤ KU := by
    by_cases hzero : hi = 0
    · refine ⟨1, ENNReal.one_lt_top, fun α αinf _ _ _ _ _ => ?_⟩
      bound
    · obtain ⟨KU, hKU, hb⟩ := coulombMass_moment_uniform_pos     hX hγ hγ2 hM N hδ hδ8 hR hZs hg
      refine ⟨KU, hKU, fun α αinf hα hinf hbulk hroot hinfty => ?_⟩
      exact hb z α αinf _ hsep hzn hzR hα hinf
        (by positivity) hbulk hroot hinfty
  refine ⟨(2 : ℝ≥0∞) ^ (q - 1) * ( ∫⁻ ω, L ω ^ (lo * q) ∂P  + KU), ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by norm_num))
    (ENNReal.add_lt_top.mpr ⟨show  ∫⁻ ω, (c * M ω _) ^ (lo * q) ∂P  < ⊤ by
      have hm := gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
        (Metric.ball center (1 / 8)) Metric.isOpen_ball.measurableSet
      simp_rw [ennreal_mul_rpow_of_ne_zero_ne_top hc hc' _]
      rw [lintegral_const_mul'' _ (by fun_prop)]
      exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero hc hc').lt_top (gmc_ball_moment_lt_top_any_center     hX hγ hγ2 hM _ center _ (by norm_num) le_rfl (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hlo (by linarith)) (by positivity))), hKU⟩), ?_⟩
  intro α αinf hα hinf ha hiinf hbulk hroot hinfty
  exact mass_envelope_moment_le        (by
      simpa only [Pi.mul_def] using aemeasurable_const.mul
        (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
          Metric.isOpen_ball.measurableSet)) (gmc_coulombMass_aemeasurable    (M := M) hX hγ hγ2 hM z α αinf) (by
      filter_upwards [ open_mass_pos_finite_ae (P := P) (X := X) (γ := γ) (M := M) (O := Metric.ball center (1 / 8)) hX hγ hγ2 hM Metric.isOpen_ball Metric.isBounded_ball (by simp) ] with ω hω
      grind [mul_ne_zero, ENNReal.mul_ne_top]) (coulomb_mass_pos_finite_ae      hX hγ hγ2 hM z hz α ha hiinf) hq le_rfl (hUbound α αinf hα hinf hbulk hroot hinfty)

include h₀ hsub h₁ in
/-- Finite full mass makes the nested mass decomposition valid after taking real values. -/
theorem nested_weighted_mass_real {μ : Measure ℂ} (w : ℂ → ℝ≥0∞) (hfin :  ∫⁻ x, w x ∂μ  ≠ ⊤) :
    (∫⁻ x in O₀, w x ∂μ).toReal + (∫⁻ x in O₁ \ O₀, w x ∂μ).toReal =
        (∫⁻ x in O₁, w x ∂μ).toReal ∧
      (∫⁻ x in O₁, w x ∂μ).toReal ≤ (∫⁻ x, w x ∂μ).toReal := by
  constructor
  · rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral O₀ w)) (ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral (O₁ \ O₀) w)),
      show  ∫⁻ x in O₀, w x ∂μ  +  ∫⁻ x in O₁ \ O₀, w x ∂μ  = ∫⁻ x in O₁, w x ∂μ by
        have he := measure_inter_add_sdiff (μ := μ.withDensity w) O₁ h₀
        simp_all [Set.inter_eq_right.mpr hsub]]
  grind [ENNReal.toReal_mono, setLIntegral_le_lintegral]

include hm hq

include hlo hhi hlop hphi hu hγ hX hγ2 hM hz hR hzR h₀ hsub h₁ in
/-- The actual nested Coulomb mass-power increment has the common-envelope threshold bound.
The lower envelope is one charge-independent disk mass, and the upper envelope is the full
Coulomb mass. -/
theorem coulomb_nested_increment_threshold {α : Fin N → ℝ} {αinf : ℝ} (hα : ∀ i, |α i| ≤ A) (hinf : |αinf| ≤ A) (ha : ∀ i, α i < Q γ) (hiinf : αinf < Q γ) (hO : Metric.ball ( (R + 1 : ℝ)  : ℂ) (1 / 8) ⊆ O₀) :
    let c := ENNReal.ofReal (2 ^ (-(N * (γ * A)))) *
      ENNReal.ofReal ((R + 2) ^ (-(γ * A)))
    let H := fun ω => ENNReal.ofReal
      ((c * M ω (Metric.ball  (R + 1 : ℝ)  (1 / 8))).toReal ^ lo +
        (coulombMass γ (M ω) α z αinf).toReal ^ hi)
     ∫⁻ ω, ENNReal.ofReal
      ‖((∫⁻ x in O₁, coulombWeight γ α z αinf x ∂M ω).toReal : ℂ) ^ p -
        (∫⁻ x in O₀, coulombWeight γ α z αinf x ∂M ω).toReal ^ p‖ ∂P  ≤
      ENNReal.ofReal u * ENNReal.ofReal (2 * ‖p‖) *  ∫⁻ ω, H ω ∂P  +
      ( ENNReal.ofReal 2  ^ q *  ∫⁻ ω, H ω ^ q ∂P ) ^ (1 / q) *
        ((∫⁻ ω,  ENNReal.ofReal
          (∫⁻ x in O₁ \ O₀, coulombWeight γ α z αinf x ∂M ω).toReal  ^ m ∂P) /
           ENNReal.ofReal u  ^ m) ^ (1 / (q / (q - 1))) := by
  let B := Metric.ball ( (R + 1 : ℝ)  : ℂ) (1 / 8)
  let L ω := ( ENNReal.ofReal ((2 : ℝ) ^ (-(N * (γ * A)))) *
        ENNReal.ofReal ((R + 2) ^ (-(γ * A)))  * M ω B).toReal
  let Z ω := (∫⁻ x in O₀, coulombWeight γ α z αinf x ∂M ω).toReal
  let Y ω := (∫⁻ x in O₁ \ O₀, coulombWeight γ α z αinf x ∂M ω).toReal
  let U ω := (coulombMass γ (M ω) α z αinf).toReal
  have hfull := coulomb_mass_pos_finite_ae     (αinf := αinf) hX hγ hγ2 hM z hz α ha hiinf
  have hLm : AEMeasurable L P := by
    have hb := gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM B
      Metric.isOpen_ball.measurableSet
    fun_prop
  have hUm  := ENNReal.measurable_toReal.comp_aemeasurable
                             (gmc_coulombMass_aemeasurable     hX hγ hγ2 hM z α αinf)
  have hreal : ∀ᵐ ω ∂P, Z ω + Y ω =
      (∫⁻ x in O₁, coulombWeight γ α z αinf x ∂M ω).toReal ∧ Z ω + Y ω ≤ U ω := by
    filter_upwards [hfull] with ω hω
    have he := nested_weighted_mass_real   h₀ hsub h₁ (coulombWeight γ α z αinf)  hω.2 
    exact ⟨he.1, he.1.le.trans  he.2 ⟩
  exact Eq.trans_le (by
          apply lintegral_congr_ae
          filter_upwards [hreal] with ω hω
          grind) (cpow_common_threshold          p hlo hlop hhi hphi hm hu hq L (ENNReal.measurable_toReal.comp_aemeasurable
                                                                         (gmc_setLIntegral_aemeasurable     hX hγ hγ2 hM (measurable_coulombWeight α γ z αinf) (h₁.diff h₀))) (by fun_prop) (by
      filter_upwards [ open_mass_pos_finite_ae (P := P) (X := X) (γ := γ) (M := M) (O := B) hX hγ hγ2 hM Metric.isOpen_ball Metric.isBounded_ball (Metric.nonempty_ball.mpr (by norm_num)) ] with ω hω
      exact ENNReal.toReal_pos (mul_ne_zero (by positivity) hω.1) (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hω.2)) (by
      filter_upwards [hfull] with ω hω
      exact ENNReal.toReal_mono (by
          apply ne_top_of_le_ne_top _ (setLIntegral_le_lintegral ..)
          exact hω.2)
        (by
          have hsum : ∑ j, |γ * α j| ≤ N * (γ * A) := by
            calc
              _ ≤ ∑ _j : Fin N, γ * A := Finset.sum_le_sum fun j _ => by
               simp_all [abs_of_pos hγ]
              _ = _ := by simp
          have hi : |γ * αinf| ≤ γ * A := by
            simp_all [abs_of_pos hγ]
          exact (mul_le_mul' (by bound) le_rfl).trans
            (retained_coulomb_mass_ge_exterior_ball    γ α αinf hR hzR hO _))) (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (hreal.mono fun _ h => h.2))

/-- Any positive annular moment decay rate, finite envelopes, and strict Hölder exponent yield
an exponentially decaying threshold bound. The chosen threshold is `exp(-rate*r/(2*m))`. -/
theorem threshold_finite_constants {D B C : ℝ≥0∞} (hD : D ≠ ⊤) (hB : B ≠ ⊤) (hC : C ≠ ⊤) (rate : ℝ) (hrate : 0 < rate) :
    ∃ K κ , 0 ≤ K ∧ 0 < κ ∧ ∀ r , 0 ≤ r →
      ENNReal.ofReal (Real.exp (-(rate / (2 * m)) * r)) * D +
        B * ( ENNReal.ofReal (Real.exp (-rate * r)) * C  /
           ENNReal.ofReal (Real.exp (-(rate / (2 * m)) * r))  ^ m) ^
            (1 / (q / (q - 1))) ≤ ENNReal.ofReal (K * Real.exp (-κ * r)) := by
  let τ := rate / (2 * m)
  let h := 1 / (q / (q - 1))
  refine ⟨D.toReal + B.toReal * C.toReal ^ h, min τ ((rate - τ * m) * h), add_nonneg ENNReal.toReal_nonneg
(by positivity), lt_min (div_pos hrate (by positivity)) (by rw [show rate - τ * m = rate / 2 by grind]; positivity), fun r hr => ?_⟩
  have hb : ENNReal.ofReal (Real.exp (-τ * r)) * ENNReal.ofReal D.toReal + ENNReal.ofReal B.toReal * ( ENNReal.ofReal (Real.exp (-rate * r)) * ENNReal.ofReal C.toReal  /  ENNReal.ofReal (Real.exp (-τ * r))  ^ m) ^ h ≤ ENNReal.ofReal ((D.toReal + B.toReal * C.toReal ^ h) * Real.exp (- min τ ((rate - τ * m) * h)  * r)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_rpow_of_nonneg
          (by positivity) (one_div_pos.mpr (by positivity)).le,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [mul_comm] using  show Real.exp (-τ * r) * D.toReal + B.toReal * (C.toReal * Real.exp (-rate * r) / Real.exp (-τ * r) ^ m) ^ h ≤ (D.toReal + B.toReal * C.toReal ^ h) * Real.exp _ by
          rw [show (C.toReal * Real.exp _ / Real.exp _ ^ m) ^ h = C.toReal ^ h * Real.exp (-((rate - τ * m) * h) * r) by
              rw [show C.toReal * Real.exp _ / Real.exp _ ^ m =
                  C.toReal * Real.exp (-(rate - τ * m) * r) by
                  rw [← Real.exp_mul, mul_div_assoc, ← Real.exp_sub]
                  ring_nf, Real.mul_rpow ENNReal.toReal_nonneg (Real.exp_nonneg _), ← Real.exp_mul]
              ring_nf]
          have h1 : Real.exp (-τ * r) ≤ Real.exp (- min τ ((rate - τ * m) * h)  * r) := by
            bound
          have h2 : Real.exp (-((rate - τ * m) * h) * r) ≤
              Real.exp (- min τ ((rate - τ * m) * h)  * r) := by
            bound
          exact (add_le_add (mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg)
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) ENNReal.toReal_nonneg)).trans_eq (by ring) 
  grind [ENNReal.ofReal_toReal]

omit hm hq

/-- Scaling both nonnegative masses scales their complex-power difference by the real power
of the scale. This includes zero masses and exponent zero. -/
theorem cpow_scaled_difference_norm {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖((c * x : ℝ) : ℂ) ^ p - (c * y : ℝ) ^ p‖ =
      c ^ p.re * ‖(x : ℂ) ^ p - y ^ p‖ := by
  simp [Complex.mul_cpow_ofReal_nonneg hc.le hx p, Complex.mul_cpow_ofReal_nonneg hc.le hy p, ← mul_sub, Complex.norm_cpow_eq_rpow_re_of_pos hc]

include hγ hX hγ2 hM hXc h₀ h₁ hr hO₀ in
/-- The norm integral of the actual complex increment is exactly a deterministic imaginary
Wick factor times the norm integral of the retained Coulomb mass-power increment. -/
theorem normalized_vertex_increment_tilt_norm (hO₁ : O₁ ⊆ retainedRegion z r) :
    let a := fun i => (β i).re
    let L := fun ω => ∑ i, a i * Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)
    let p := complexMomentPower γ β
    let A := γ * ∑ i, a i.castSucc * equatorCircleMean (z i) r
    (∫⁻ ω, ENNReal.ofReal ‖Complex.exp (normalizedVertexPolynomial P Xc γ z r β +
      ∑ i, β i * (Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i))) *
        ((M ω O₁).toReal ^ p - (M ω O₀).toReal ^ p)‖ ∂P) =
      ENNReal.ofReal (Real.exp ((normalizedVertexPolynomial P Xc γ z r β).re +
        gaussianVariance P L / 2 + A * p.re)) *
        ∫⁻ ω, ENNReal.ofReal
          ‖((∫⁻ x in O₁, coulombWeight γ (fun i => a i.castSucc) z (a (Fin.last N)) x ∂M ω).toReal : ℂ) ^ p -
            (∫⁻ x in O₀, coulombWeight γ (fun i => a i.castSucc) z (a (Fin.last N)) x ∂M ω).toReal ^ p‖ ∂P := by
  dsimp only
  let a := fun i => (β i).re
  let L (ω : Ω) := ∑ i, a i * Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)
  let p := complexMomentPower γ β
  let A := γ * ∑ i, a i.castSucc * equatorCircleMean (z i) r
  let D := (normalizedVertexPolynomial P Xc γ z r β).re + gaussianVariance P L / 2
  let H (μ : Measure ℂ) := ENNReal.ofReal ‖((μ O₁).toReal : ℂ) ^ p - ((μ O₀).toReal : ℂ) ^ p‖
  have he ω :
      ENNReal.ofReal ‖Complex.exp (normalizedVertexPolynomial P Xc γ z r β +
        ∑ i, β i * (Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i) : ℂ)) *
          (((M ω O₁).toReal : ℂ) ^ p - ((M ω O₀).toReal : ℂ) ^ p)‖ =
      ENNReal.ofReal (Real.exp D) *
        (ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) * H (M ω)) := by
    rw [norm_mul, Complex.norm_exp, show (normalizedVertexPolynomial .. +
        ∑ i, β i * (Xc .. : ℂ)).re =
        D + (L ω - gaussianVariance P L / 2) by
        simp [D, L, a], Real.exp_add,
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ring
  conv_lhs =>
    arg 2
    ext ω
    rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mixed_vertex_tilt_functional hγ hX hγ2 hM hXc a H (by
      have hm (O : Set ℂ) (hO : MeasurableSet O)  :=
        measurable_cpow_nonnegative p (ENNReal.measurable_toReal.comp (Measure.measurable_coe hO)) fun _ => ENNReal.toReal_nonneg
      fun_prop)]
  have hs μ :
      H (μ.withDensity fun x => ENNReal.ofReal (Real.exp (γ * ∑ i, a i *
       ∫ v, gffKernel x v ∂circleMeasure (mixedVertexCenters z i)
         (mixedVertexTimes N r i)))) =
      ENNReal.ofReal (Real.exp (A * p.re)) * ENNReal.ofReal
        ‖((∫⁻ x in O₁, coulombWeight γ (fun i => a i.castSucc) z (a (Fin.last N)) x ∂μ).toReal : ℂ) ^ p -
          (∫⁻ x in O₀, coulombWeight γ (fun i => a i.castSucc) z (a (Fin.last N)) x ∂μ).toReal ^ p‖ := by
    dsimp only [H]
    rw [mixed_tilted_retained_measure_eq γ a r z hr h₁ μ hO₁,
      mixed_tilted_retained_measure_eq γ a r z hr h₀ μ hO₀,
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), cpow_scaled_difference_norm p (Real.exp_pos A) ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← Real.exp_mul,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  simp_rw [hs]
  grind [lintegral_const_mul', ENNReal.ofReal_ne_top, mul_assoc, ENNReal.ofReal_mul, Real.exp_nonneg, Real.exp_add]

/-- The real part of joint Wick normalization is the difference of the real and imaginary
coordinate variances. -/
theorem jointVertexPolynomial_re {r : Fin N → ℝ} (hm : ∀ i, MemLp (fun ω => Xc ω (z i) (r i)) 2 P) (β : Fin N → ℂ) :
    (jointVertexPolynomial P Xc z r β).re =
      -gaussianVariance P (fun ω => ∑ i, (β i).re * Xc ω (z i) (r i)) / 2 +
        gaussianVariance P (fun ω => ∑ i, (β i).im * Xc ω (z i) (r i)) / 2 := by
  rw [vertex_variance_expansion hm _,
    vertex_variance_expansion hm _]
  unfold jointVertexPolynomial
  simp
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- A finite linear combination's variance is bounded using only the individual second moments.
The coordinates need not be independent. -/
theorem vertex_variance_le_card_sum {I : Type*} [Fintype I] (L : I → Ω → ℝ) (hm : ∀ i, MemLp (L i) 2 P) (a : I → ℝ) :
    gaussianVariance P (fun ω => ∑ i, a i * L i ω) ≤
      Fintype.card I * ∑ i, a i ^ 2 * gaussianVariance P (L i) := by
  classical
  let Z i ω := a i * L i ω
  have hZ i  := (hm i).const_mul (a i)
  have hs  :=
    memLp_finsetSum Finset.univ fun i _ => hZ i
  have hi i : Integrable (fun ω => Z i ω ^ 2) P := by
    simpa only [sq, Pi.mul_def] using (hZ i).integrable_mul (hZ i)
  have hsi : Integrable (fun ω => (∑ i, Z i ω) ^ 2) P := by
    simpa only [sq, Pi.mul_def] using hs.integrable_mul hs
  have hsum  :=
    integrable_finsetSum Finset.univ fun i _ => hi i
  have hb := integral_mono_ae hsi (hsum.const_mul (Fintype.card I))
    (Filter.Eventually.of_forall fun ω => by
     apply sq_sum_le_card_mul_sum_sq <;> assumption )
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hi i] at hb
  have he i :  ∫ ω, Z i ω ^ 2 ∂P  = a i ^ 2 * gaussianVariance P (L i) := by
    unfold gaussianVariance gaussianCovariance
    grind [integral_const_mul]
  simp_rw [he] at hb
  simpa only [gaussianVariance, gaussianCovariance, sq] using hb

include hX hc in
/-- The actual circle coordinate's raw second moment includes both regular equator pins. -/
theorem circle_raw_variance (z : ℂ) :
    gaussianVariance P (fun ω => Xc ω z r) = r + 2 * equatorCircleMean z r := by
  obtain ⟨_, hm⟩ := circleAverage_isGaussianProcess P X Xc hX hc
  rw [show gaussianVariance P _ =
      ProbabilityTheory.covariance (fun ω => Xc ω z r) (fun ω => Xc ω z r) P by
      simp [gaussianVariance, gaussianCovariance, ProbabilityTheory.covariance, hm z r], show ∀ (z : ℂ) (r s : ℝ), ProbabilityTheory.covariance (fun ω => Xc ω z r) (fun ω => Xc ω z s) P = min r s + equatorCircleMean z r + equatorCircleMean z s by
      intro z r s
      rw [(fun x y r => circleAverage_covariance x y hX r hc)]
      simp [circleLogPotential_concentric, equatorCircleMean, integral_log_normPlus_circleMeasure_eq_closed], min_self]
  ring

/-- A bounded pin vector gives a quadratic bound in all imaginary charges, including the
outward vertex. -/
theorem imaginary_pin_le (b : Fin (N + 1) → ℝ) {A : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i, |A i| ≤ B) :
    -(∑ i, b i) *  ∑ i, b i.castSucc * A i  ≤
      B * (N + 1 : ℕ) * ∑ i, b i ^ 2 := by
  classical
  let S := ∑ i, |b i|
  have hsub : ∑ i : Fin N, |b i.castSucc| ≤ S := by
    simp [S, Fin.sum_univ_castSucc]
  have hsq : S ^ 2 ≤ (N + 1 : ℕ) * ∑ i, b i ^ 2 := by
    simpa using  sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |b i|) 
  calc
    _ ≤ _ := ((le_abs_self _).trans_eq (by rw [abs_mul, abs_neg])).trans ((mul_le_mul (Finset.abs_sum_le_sum_abs _ _ : |∑ i, b i| ≤ S) (((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
                                                                                          grind [mul_le_mul_of_nonneg_left])).trans ((Finset.sum_mul ..).symm.trans_le (mul_le_mul_of_nonneg_right hsub hB))) (abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _ : 0 ≤ S)).trans_eq (by ring))
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsq hB).trans_eq (by ring)

include hX hc

/-- The exact deterministic exponent from the norm tilt is bounded by a constant times
`(r + 1)` times the squared imaginary charge size. -/
theorem normalized_imaginary_growth (hγ : γ ≠ 0) :
    ∃ C , 0 < C ∧ ∀ r , 0 ≤ r → ∀ β ,
      (normalizedVertexPolynomial P Xc γ z r β).re +
        gaussianVariance P (fun ω => ∑ i, (β i).re *
          Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)) / 2 +
        (γ * ∑ i, (β i.castSucc).re * equatorCircleMean (z i) r) *
          (complexMomentPower γ β).re ≤
        C * (r + 1) * ∑ i, (β i).im ^ 2 := by
  classical
  obtain ⟨C, hC, hv⟩ := (show ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 0 ≤ r → ∀ a : Fin _ → ℝ, gaussianVariance P (fun ω => ∑ i, a i * Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)) ≤ C * (r + 1) * ∑ i, a i ^ 2 by
      classical
      let B  := 1 + ∑ i, (Real.log (normPlus (z i)) + 1)
      have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by
                    grind [CirclePotential.log_normPlus_nonneg])
      have hpin i r (hr : 0 ≤ r) : equatorCircleMean (z i) r ≤ B := by
        have he := equator_circle_mean_abs_le (z i) r
        have he1  := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
        have hi  :=
          Finset.single_le_sum (f := fun j : Fin N => Real.log _ + 1) (fun j _ => by linarith [CirclePotential.log_normPlus_nonneg (z j)])
            (Finset.mem_univ i)
        grind
      refine ⟨(N + 1) * (1 + 2 * B), by positivity, ?_⟩
      intro r hr a
      have hdiag i :
          gaussianVariance P (fun ω => Xc ω (mixedVertexCenters z i)
            (mixedVertexTimes N r i)) ≤ (1 + 2 * B) * (r + 1) := by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [mixedVertexCenters, mixedVertexTimes, Fin.snoc_last]
          rw [circle_raw_variance hX hc, outward_equator_mean hr]
          nlinarith
        · simp only [mixedVertexCenters, mixedVertexTimes, Fin.snoc_castSucc]
          rw [circle_raw_variance hX hc]
          have hi := hpin j r hr
          nlinarith
      calc
        _ ≤ (N + 1) * ∑ i, a i ^ 2 *
            gaussianVariance .. := by simpa using (vertex_variance_le_card_sum (P := P) (fun i ω => Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)) (fun i => hc.2.1 _ _) a)
        _ ≤ (N + 1) * ∑ i, a i ^ 2 * ((1 + 2 * B) * (r + 1)) := by
          bound
        _ = _ := by rw [← Finset.sum_mul]; ring)
  let B  := 1 + ∑ i, (Real.log (normPlus (z i)) + 1)
  have hB : 0 < B := by
    grind [Finset.sum_nonneg, CirclePotential.log_normPlus_nonneg]
  have hpin i r (hr : 0 ≤ r) :
      |equatorCircleMean (z i) r| ≤ B := by
    have he := equator_circle_mean_abs_le (z i) r
    have he1  := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
    have hi := Finset.single_le_sum
      (f := fun j : Fin N => Real.log _ + 1)
       fun j _ => by linarith [CirclePotential.log_normPlus_nonneg (z j)]  (Finset.mem_univ i)
    grind [CirclePotential.log_normPlus_nonneg]
  refine ⟨C / 2 + B * (N + 1 : ℕ), by positivity, ?_⟩
  intro r hr β
  rw [show (normalizedVertexPolynomial ..).re + gaussianVariance .. / 2 + (γ * ∑ i, (β i.castSucc).re * equatorCircleMean (z i) r) * (complexMomentPower ..).re = gaussianVariance P (fun ω => ∑ i, (β i).im * Xc ω (mixedVertexCenters ..) (mixedVertexTimes ..)) / 2 + γ * (complexMomentPower ..).im * ∑ i, (β i.castSucc).im * equatorCircleMean (z i) r by
      unfold normalizedVertexPolynomial
      rw [Complex.sub_re, jointVertexPolynomial_re (P := P) (Xc := Xc) (fun i => hc.2.1 _ _) β]
      simp
      ring,
    show γ * (complexMomentPower ..).im = -∑ i, (β i).im by
      unfold complexMomentPower
      simp_all]
  have hb := imaginary_pin_le (fun i => (β i).im) hB.le fun i => hpin i r hr
  have hvar := hv r hr fun i => (β i).im
  have hs : 0 ≤ ∑ i, (β i).im ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn : (0 : ℝ) ≤ (N + 1 : ℕ) := Nat.cast_nonneg _
  calc
    _ ≤ C * (r + 1) * (∑ i, (β i).im ^ 2) / 2 +
        B * (N + 1 : ℕ) * ∑ i, (β i).im ^ 2 := by linarith
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hB.le hn) (mul_nonneg hr hs)]

include hγ hγ2 hM

include hr hO₀ in
/-- Holomorphic uniqueness aligns the vertex cutoffs, after which the integral norm inequality
and real Gaussian tilt give the literal Coulomb mass-power increment. -/
theorem normalized_cutoff_increment_norm_le {s : ℝ} (hrs : r ≤ s) (ho₀ : IsOpen O₀) (hb₀ : Bornology.IsBounded O₀) (hn₀ : O₀.Nonempty) (ho₁ : IsOpen O₁) (hb₁ : Bornology.IsBounded O₁) (hn₁ : O₁.Nonempty) (hO₁ : O₁ ⊆ retainedRegion z s) {a R : Fin (N + 1) → ℝ} (hR : ∀ i, 0 < R i) (hbulk : ∀ β ∈ complexPolydisc (fun i => (a i)) R,
      (complexMomentPower γ β).re < 4 / γ ^ 2) (hβ : β ∈ complexPolydisc (fun i => (a i)) R) :
    let b := fun i => (β i).re
    let L := fun ω => ∑ i, b i * Xc ω (mixedVertexCenters z i) (mixedVertexTimes N s i)
    let p := complexMomentPower γ β
    let A := γ * ∑ i, b i.castSucc * equatorCircleMean (z i) s
    ENNReal.ofReal ‖normalizedVertexMoment P Xc M O₁ γ z s β -
      normalizedVertexMoment P Xc M O₀ γ z r β‖ ≤
      ENNReal.ofReal (Real.exp ((normalizedVertexPolynomial P Xc γ z s β).re +
        gaussianVariance P L / 2 + A * p.re)) *
        ∫⁻ ω, ENNReal.ofReal
          ‖(∫⁻ x in O₁, coulombWeight γ (fun i => b i.castSucc) z (b (Fin.last N)) x ∂M ω).toReal ^ p -
            ((∫⁻ x in O₀, coulombWeight γ (fun i => b i.castSucc) z (b (Fin.last N)) x ∂M ω).toReal : ℂ) ^ p‖ ∂P := by
  rw [← (show Set.EqOn _ (normalizedVertexMoment P Xc M O₀ γ z r) _ by
      apply eqOn_polydisc_of_real_box R hR ((normalized_vertex_moment_holomorphic γ hγ hγ2 hX hM s z hc ho₀ hb₀ hn₀).2.mono hbulk) ((normalized_vertex_moment_holomorphic γ hγ hγ2 hX hM r z hc ho₀ hb₀ hn₀).2.mono hbulk)
      intro β _
      rw [normalized_vertex_moment_ofReal M hX hγ hγ2 hM hc β (hr.trans hrs) ho₀ hb₀ hn₀ (hO₀.trans (retainedRegion_mono z hrs)),
        normalized_vertex_moment_ofReal M hX hγ hγ2 hM hc β hr ho₀ hb₀ hn₀ hO₀]) hβ]
  let F O ω := Complex.exp (normalizedVertexPolynomial P Xc γ z s β +
    ∑ i, β i *  Xc ω (mixedVertexCenters z i) (mixedVertexTimes N s i) ) *
    (M ω O).toReal ^ complexMomentPower γ β
  change ENNReal.ofReal ‖ ∫ ω, F .. ∂P  - (∫ ω, F .. ∂P)‖ ≤ _
  rw [← integral_sub ((normalized_vertex_moment_holomorphic γ hγ hγ2 hX hM s z hc ho₁ hb₁ hn₁).1 β (hbulk β hβ)) ((normalized_vertex_moment_holomorphic γ hγ hγ2 hX hM s z hc ho₀ hb₀ hn₀).1 β (hbulk β hβ))]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ‖F O₁ ω - F O₀ ω‖ ∂P := by
      simpa using enorm_integral_le_lintegral_enorm fun ω => F O₁ ω - F O₀ ω
    _ = _ := by
      simp only [F, ← mul_sub]
      exact normalized_vertex_increment_tilt_norm hγ hX hγ2 hM (hr.trans hrs) hc ho₀.measurableSet ho₁.measurableSet (hO₀.trans (retainedRegion_mono z hrs)) hO₁

include hm hq hlo hhi hz hδ hδ8 hR hZs hsep hzn hzR hg

/-- Uniform spatial moment slack gives exponentially decaying increments of the actual
holomorphic cutoff observables. The allowed imaginary width is positive and depends only on
the stated real charge box and moment margins. -/
theorem normalized_cutoff_exponential_polydisc {a gap b : ℝ} (hgap : 0 < gap) (ha : a + gap < Q γ) (hm1 : m ≤ 1) (hms : m < min (4 / γ ^ 2) (2 / γ * (Q γ - (a + gap)))) (hbulk : hi * q + g ≤ 4 / γ ^ 2) (hroot : hi * q + g ≤ 2 / γ * (Q γ - a)) {center radius : Fin (N + 1) → ℝ} (hradius : ∀ i, 0 < radius i) (hbox : ∀ β ∈ complexPolydisc (fun i => (center i)) radius,
      (∀ i, |(β i).re| ≤ A) ∧ (∀ i, (β i).re ≤ a) ∧
        lo ≤ (complexMomentPower γ β).re - 1 ∧
        (complexMomentPower γ β).re ≤ hi ∧ ‖complexMomentPower γ β‖ ≤ b) :
    ∃ K κ d , 0 ≤ K ∧ 0 < κ ∧ 0 < d ∧ ∀ᶠ n  in atTop,
      ∀ β ∈ complexPolydisc (fun i => (center i)) radius,
        (∑ i, (β i).im ^ 2) ≤ d →
        ‖normalizedVertexMoment P Xc M (retainedRegion z (n + 1 : ℕ))
            γ z (n + 1 : ℕ) β -
          normalizedVertexMoment P Xc M (retainedRegion z n)
            γ z n β‖ ≤ K * Real.exp (-κ * n) := by
  classical
  obtain ⟨K, κ, hK, hκ, hdec⟩ := (show ∃ K κ : ℝ, 0 ≤ K ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ (β : Fin (N + 1) → ℂ), (∀ i, |(β i).re| ≤ A) → (∀ i, (β i).re ≤ a) → lo ≤ (complexMomentPower γ β).re - 1 → (complexMomentPower γ β).re ≤ hi → ‖complexMomentPower γ β‖ ≤ b → (∫⁻ ω, ENNReal.ofReal ‖((∫⁻ x in retainedRegion z ((n + 1 : ℕ) : ℝ), coulombWeight γ (fun i => (β i.castSucc).re) z ((β (Fin.last N)).re) x ∂M ω).toReal : ℂ) ^ complexMomentPower γ β - ((∫⁻ x in retainedRegion z (n : ℝ), coulombWeight γ (fun i => (β i.castSucc).re) z ((β (Fin.last N)).re) x ∂M ω).toReal : ℂ) ^ complexMomentPower γ β‖ ∂P) ≤ ENNReal.ofReal (K * Real.exp (-κ * n)) by
      classical
      let c := ENNReal.ofReal ((2 : ℝ) ^ (-(N * (γ * A)))) *
        ENNReal.ofReal ((R + 2) ^ (-(γ * A)))
      have hc : c ≠ 0 := mul_ne_zero
        (by positivity)
        (by positivity)
      have hc' : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      have hhiq : hi ≤ hi * q := by nlinarith
      obtain ⟨H₁, hH₁, henv₁⟩ := coulomb_envelope_uniform_moment (P := P) (X := X) (γ := γ) (M := M) (z := z) (δ := δ) (R := R) (Zs := Zs) (g := g) (c := c) (lo := lo) (hi := hi) (q := 1) hγ hX hγ2 hz hM A hδ hδ8 hR hZs hsep hzn hzR hg hlo hhi (((R + 1 : ℝ)) : ℂ) hc hc' le_rfl
      obtain ⟨Hq, hHq, henvq⟩ := coulomb_envelope_uniform_moment (P := P) (X := X) (γ := γ) (M := M) (z := z) (δ := δ) (R := R) (Zs := Zs) (g := g) (c := c) (lo := lo) (hi := hi) (q := q) hγ hX hγ2 hz hM A hδ hδ8 hR hZs hsep hzn hzR hg hlo hhi (((R + 1 : ℝ)) : ℂ) hc hc' hq.le
      obtain ⟨C, hC, htail⟩ := complement_exponential_moment (P := P) (X := X) (M := M) (δ := δ) (a := a) (gap := gap) (m := m) γ hγ hγ2 hX hM z hδ (by linarith) (fun k j => hsep j k) A hgap ha hm hm1 hms
      let D := ENNReal.ofReal (2 * b) * H₁
      let B := ((ENNReal.ofReal 2) ^ q * Hq) ^ (1 / q)
      obtain ⟨K, κ, hK, hκ, hdec⟩ := threshold_finite_constants (D := D) (B := B) (C := C) (m := m) (q := q) hm hq (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH₁.ne) (ENNReal.rpow_ne_top_of_nonneg
    (by positivity)
    (ENNReal.mul_ne_top (by simp) hHq.ne)) hC.ne (γ * gap * m) (by positivity)
      refine ⟨K, κ, hK, hκ, ?_⟩
      filter_upwards [htail, retained_cutoff_geometry_eventually z δ R hδ] with n hn hgeo
      intro β hβA hβa hβlo hβhi hβnorm
      let α := fun i : Fin N => (β i.castSucc).re
      let αinf := (β (Fin.last N)).re
      let O₀ := retainedRegion z n
      let O₁ := retainedRegion z (n + 1 : ℕ)
      let H ω := ENNReal.ofReal
        ((c * M ω (Metric.ball ((R + 1 : ℝ)) (1 / 8))).toReal ^ lo +
          (coulombMass γ (M ω) α z αinf).toReal ^ hi)
      have hα : ∀ i, |α i| ≤ A := fun i => hβA i.castSucc
      have hinf : |αinf| ≤ A := hβA (Fin.last N)
      have haq : ∀ i, α i < Q γ := fun i => (hβa i.castSucc).trans_lt (by linarith)
      have hiq : αinf < Q γ := (hβa (Fin.last N)).trans_lt (by linarith)
      have hroots : ∀ i, hi * q + g ≤ 2 / γ * (Q γ - α i) := fun i =>
        hroot.trans (mul_le_mul_of_nonneg_left (by grind) (by positivity))
      have hinfty : hi * q + g ≤ 2 / γ * (Q γ - αinf) :=
        hroot.trans (mul_le_mul_of_nonneg_left (by grind) (by positivity))
      have henv1 : (∫⁻ ω, H ω ∂P) ≤ H₁ := by
        have he := henv₁ α αinf hα hinf haq hiq
          (by linarith)
          (fun i => by grind)
          (by linarith)
        grind [ENNReal.rpow_one]
      have henvQ  :=
        henvq α αinf hα hinf haq hiq hbulk hroots hinfty
      let u := Real.exp (-((γ * gap * m) / (2 * m)) * n)
      have hest := coulomb_nested_increment_threshold (P := P) (X := X) (γ := γ) (M := M) (α := α) (z := z) (αinf := αinf) (O₀ := O₀) (O₁ := O₁) (R := R) (lo := lo) (hi := hi) (u := u) (m := m) (q := q) hγ hX hγ2 hz hM A hR (retainedRegion_isOpen z _).measurableSet (complexMomentPower γ β) (retainedRegion_mono z
                              (by simp)) (retainedRegion_isOpen z _).measurableSet hzR hlo hβlo hhi hβhi hm (Real.exp_pos _) hq hα hinf haq hiq (exterior_ball_subset_retainedRegion (z := z) (R := R) (r := n) hR hzR (Nat.cast_nonneg _) hgeo.2.2.2)
      calc
        _ ≤ ENNReal.ofReal u * D + B *
            ((ENNReal.ofReal (Real.exp (-(γ * gap * m) * n)) * C) /
              (ENNReal.ofReal u) ^ m) ^ (1 / (q / (q - 1))) := hest.trans (by
              apply add_le_add
              · exact (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
                                              (mul_le_mul_of_nonneg_left hβnorm (by norm_num : (0 : ℝ) ≤ 2)))) henv1).trans_eq (mul_assoc _ _ _)
              · apply mul_le_mul'
                · exact ENNReal.rpow_le_rpow (mul_le_mul' le_rfl henvQ) (by positivity)
                · apply ENNReal.rpow_le_rpow _ (by positivity)
                  exact ENNReal.div_le_div_right (by
                      apply (lintegral_mono fun ω => ENNReal.rpow_le_rpow
                       ((ENNReal.ofReal_toReal_le).trans (lintegral_mono_set
                         fun _ h => h.2)) hm.le).trans
                      bound) _)
        _ ≤ _ := hdec n (Nat.cast_nonneg _))
  obtain ⟨E, hE, hgrowth⟩ := normalized_imaginary_growth (P := P) (X := X) (Xc := Xc) (γ := γ) (z := z) hX hc hγ.ne'
  let d := κ / (2 * E)
  have hEd : E * d = κ / 2 := by grind
  refine ⟨K * Real.exp κ, κ / 2, d, by positivity, half_pos hκ, by positivity, ?_⟩
  filter_upwards [hdec, retained_cutoff_geometry_eventually z δ R hδ] with n hn hgeo
  intro β hβ him
  have hpars := hbox β hβ
  have hr : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hrs : n ≤ ((n + 1 : ℕ) : ℝ) := by simp
  have hne  :=
    (Metric.nonempty_ball.mpr (by positivity)).mono (exterior_ball_subset_retainedRegion (z := z) (R := R) hR hzR hr hgeo.2.2.2)
  have hdet := hgrowth (n + 1 : ℕ) (Nat.cast_nonneg _) β
  have hdet' : (normalizedVertexPolynomial P Xc γ z (n + 1 : ℕ) β).re +
        gaussianVariance P (fun ω => ∑ i, (β i).re * Xc ω (mixedVertexCenters z i)
          (mixedVertexTimes N (n + 1 : ℕ) i)) / 2 +
        (γ * ∑ i, (β i.castSucc).re * equatorCircleMean (z i) (n + 1 : ℕ)) *
          (complexMomentPower γ β).re ≤ E * (n + 2) * ∑ i, (β i).im ^ 2 := by
    grind
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  exact ((normalized_cutoff_increment_norm_le (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (z := z) (r := n) (s := (n + 1 : ℕ)) (O₀ := retainedRegion z n) (O₁ := (retainedRegion z (n + 1 : ℕ))) (a := center) (R := radius) (β := β) hγ hX hγ2 hM hc hr Set.Subset.rfl hrs (retainedRegion_isOpen z _) (retainedRegion_isBounded z _) hne (retainedRegion_isOpen z _) (retainedRegion_isBounded z _) (hne.mono (retainedRegion_mono z hrs)) Set.Subset.rfl hradius (by
 intro β hβ
 have hb := (hbox β hβ).2.2.2.1
 nlinarith) hβ).trans (mul_le_mul'
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hdet')) (hn β hpars.1 hpars.2.1 hpars.2.2.1 hpars.2.2.2.1 hpars.2.2.2.2))).trans (by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by
              have hthin := ((mul_le_mul_of_nonneg_left him hE.le).trans_eq hEd)
              have he : E * (n + 2) * ((∑ i, (β i).im ^ 2) : ℝ) - κ * n ≤ κ - κ / 2 * n := by
                nlinarith
              exact (Eq.trans_le (by
            rw [Real.exp_sub, show -κ * n = -(κ * n) by ring, Real.exp_neg]
            ring_nf) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hK)).trans_eq (by
                      rw [Real.exp_sub]
                      have heq : -(κ / 2) * n = -(κ / 2 * n) := by ring
                      grind [Real.exp_neg])))

end DOZZ.Proofs
