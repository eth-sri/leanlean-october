module

public import DOZZ.GMC.Construction.RootedMeasureKernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Isometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import DOZZ.FourPoint.TaylorTimeIntegration
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.GMC.Construction.RootedIdentity
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.Reflected.OuterMassLimit
import Mathlib.Topology.Sequences
public import DOZZ.FourPoint.Fusion.MovingMass
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.FourPoint.Fusion.MovingRootExterior
public import DOZZ.FourPoint.Fusion.MovingRootFiniteness
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import DOZZ.FourPoint.Fusion.RootOnlySmallBall
import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.FourPoint.Reflected.SpatialCutoffs
public import DOZZ.FourPoint.Reflected.OuterKernelLimit
public import DOZZ.FourPoint.TwoRootedDomination
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Correlations.ComplexifyNCharges

public section

open MeasureTheory Set Complex Filter Topology ProbabilityTheory
open scoped ENNReal ComplexOrder NNReal

namespace DOZZ.Proofs

variable {Ω U : Type*} [MeasurableSpace Ω] {E : Type*} (γ : ℝ) {P : Measure Ω} {X : Ω → Distr}
  [MeasurableSpace U] (hX : IsEquatorGFF P X) (α₁ : ℝ) [MeasurableSpace E] (hγ : 0 < γ)
  (hγ2 : γ < 2) {μ : U → Measure E} (α₂ : ℝ) {M : Ω → Measure ℂ} (hμ : Measurable μ)
  (hM : IsGMCOf P X γ M) (α₃ : ℝ) (z y : ℂ) (hfinite : ∀ u, IsFiniteMeasure (μ u)) (hz : z ≠ 0)
  (δ : ℝ)

include hμ hfinite

/-- Real signed integration is measurable for a finite family even without a common mass bound. -/
theorem fusion_measurable_real_integral_finite_family {f : U × E → ℝ} (hf : Measurable f) :
    Measurable  fun u => ∫ x, f (u, x) ∂μ u  := by
  let J u := ∫⁻ x, ENNReal.ofReal |f (u, x)| ∂μ u
  rw [show (fun u => ∫ x, f _ ∂μ u) =
      fun u => if J u < ⊤ then ((fun u => ∫⁻ x, ENNReal.ofReal (f (u, x)) ∂μ u) u).toReal - ((fun u => ∫⁻ x, ENNReal.ofReal (-f (u, x)) ∂μ u) u).toReal else 0 by
      funext u
      by_cases hJfin : J u < ⊤
      · rw [ite_eq_left hJfin]
        exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
          ⟨(hf.comp measurable_prodMk_left).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr hJfin⟩
      · rw [ite_eq_right hJfin]
        apply integral_undef
        intro hi
        exact hJfin ((hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral)]
  exact Measurable.ite (measurableSet_lt (measurable_lintegral_finite_family hμ hfinite (ENNReal.measurable_ofReal.comp hf.norm)) measurable_const)
    ((measurable_lintegral_finite_family hμ hfinite (ENNReal.measurable_ofReal.comp hf)).ennreal_toReal.sub (measurable_lintegral_finite_family hμ hfinite (ENNReal.measurable_ofReal.comp hf.neg)).ennreal_toReal) measurable_const

/-- Complex integration is measurable by its real and imaginary parts on the integrable locus. -/
theorem fusion_measurable_integral_finite_family {f : U × E → ℂ} (hf : Measurable f) :
    Measurable  fun u => ∫ x, f (u, x) ∂μ u  := by
  let J u := ∫⁻ x, ENNReal.ofReal ‖f (u, x)‖ ∂μ u
  rw [show (fun u => ∫ x, f _ ∂μ u) = fun u => if J u < ⊤ then
      (∫ x, (f _).re ∂μ u : ℝ) + (∫ x, (f _).im ∂μ u : ℝ) * Complex.I else 0 by
      funext u
      by_cases hJfin : J u < ⊤
      · rw [ite_eq_left hJfin]
        exact (integral_re_add_im ⟨(hf.comp measurable_prodMk_left).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr hJfin⟩).symm
      · rw [ite_eq_right hJfin]
        apply integral_undef
        intro hi
        exact hJfin ((hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral)]
  exact Measurable.ite (measurableSet_lt (measurable_lintegral_finite_family hμ hfinite (ENNReal.measurable_ofReal.comp hf.norm)) measurable_const)
    ((Complex.measurable_ofReal.comp (fusion_measurable_real_integral_finite_family hμ hfinite (Complex.measurable_re.comp hf))).add ((Complex.measurable_ofReal.comp (fusion_measurable_real_integral_finite_family hμ hfinite (Complex.measurable_im.comp hf))).mul_const Complex.I))
    measurable_const

omit hμ hfinite

include hz in
/-- The planar change of variables `x = y*z`, with its exact Jacobian. -/
theorem fusion_integral_mul_complex (F : ℂ → ℂ) :
     ∫ x , F x  = (‖z‖ ^ 2 : ℝ) *  ∫ y , F (y * z)  := by
  let r := ‖z‖
  let ξ := z / (r : ℂ)
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hξ : ‖ξ‖ = 1 := by
    dsimp only [ξ, r]
    simp_all
  have hξr : ξ * (r : ℂ) = z := by
    dsimp only [ξ]
    field_simp
  let c : Circle := ⟨ξ, by
    change dist ξ 0 = 1
    simp_all⟩
  let g := fun u : ℂ => F (ξ * u)
  have hrot :  ∫ u , g u  = ∫ x , F x := by
    exact (LinearIsometryEquiv.measurePreserving _).integral_comp
            (rotation c).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding F
  have hs :  ∫ y , g (r • y)  = (((r ^ 2)⁻¹ : ℝ) : ℂ) *  ∫ u , g u  := by
    simpa using Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le)
  have hpoint : (fun y : ℂ => g (r • y)) = fun y => F (y * z) := by
    funext y
    rw [Complex.real_smul]
    grind
  aesop

include hγ

include hX hγ2 hM in
/-- If the weighting functional is nonzero almost surely, the absolute rooted bound implies
samplewise integrability of the spatial observable. -/
theorem fusion_rooted_spatial_integrable {f : ℂ → ℂ} (hf : Measurable f) {G : Measure ℂ → ℝ≥0∞} (hG : Measurable G) (hG0 : ∀ᵐ ω ∂P, G (M ω) ≠ 0) (hb :  ∫⁻ u, ENNReal.ofReal ‖f u‖ *
       ∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P  ∂gmcReferenceMeasure  < ⊤) :
    ∀ᵐ ω ∂P, Integrable f (M ω) := by
  let L ω := (∫⁻ u, ENNReal.ofReal ‖f u‖ ∂M ω) * G (M ω)
  have hM' := equatorGFF_GMC_aemeasurable    (M := M) hX hγ hγ2 hM
  have hL : AEMeasurable L P :=
    ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf.norm)).comp_aemeasurable hM').mul
      (hG.comp_aemeasurable hM')
  have hid :  ∫⁻ ω, L ω ∂P  = ∫⁻ u, ENNReal.ofReal ‖f u‖ *
       ∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P  ∂gmcReferenceMeasure := Eq.trans (by
                                                                          apply lintegral_congr
                                                                          intro ω
                                                                          exact (lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hf.norm)).symm) ((equatorGFF_rooted_GMC_identity (P := P) (X := X) (M := M) (H := fun u _ μ => ENNReal.ofReal _ * G μ) hX γ hγ hγ2 hM (by fun_prop)).trans (by grind [lintegral_const_mul', ENNReal.ofReal_ne_top]))
  have hLb : _ < ⊤ := hid ▸ hb
  filter_upwards [ae_lt_top' hL hLb.ne, hG0] with ω hω h0
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  by_contra ht
  dsimp only [L] at hω
  simp_all

/-- The fused subcritical charge leaves room for a small positive moment. -/
theorem fusion_small_moment_order (hα₁ : α₁ < 2 / γ) :
    ∃ p , 0 < p ∧ p ≤ 1 ∧
      p < min (4 / γ ^ 2) (2 / γ * (Q γ - (α₁ + γ / 2))) := by
  have hgap : 0 < Q γ - (α₁ + γ / 2) := by unfold Q; linarith
  let b := min (4 / γ ^ 2) (2 / γ * (Q γ - (α₁ + γ / 2)))
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  refine ⟨min 1 b / 2, by positivity, ?_, ?_⟩
  · grind
  grind

include hX hγ2 hM in
/-- The limiting inverse expectation is finite, as needed for `toReal` continuity. -/
theorem fusionMovingMass_inverse_expectation_finite {s : ℝ} (hs : s ≤ 0) :
     ∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ y 0 (M ω) ^ s ∂P  < ⊤ := by
  obtain ⟨C, hC, hbound⟩ := fusionMovingMass_inverse_moment_uniform γ hX α₁ hγ α₂ hγ2 α₃ hM s hs
  exact (hbound y 0 (by simp)).trans_lt hC

omit hγ

theorem fusionMovingKernel_joint_measurable :
    Measurable  fun q : (ℂ × ℂ) × ℂ => fusionMovingKernel γ α₁ α₂ α₃ q.1.1 q.1.2 q.2  := by
  have hK : Measurable  fun q : (ℂ × ℂ) × ℂ => gammaHalfKernel γ α₁ α₂ α₃ q.1.2 q.2  :=
    by simpa only [Function.comp_def] using (fusion_measurable_gammaHalfKernel ..).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hD : Measurable  fun q : (ℂ × ℂ) × ℂ => Real.exp (γ ^ 2 * gffKernel (q.1.1 * q.1.2) q.2)  :=
    ((measurable_pointRootPotential.comp (((measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_fst)).prodMk
                                            measurable_snd)).const_mul _).exp
  change Measurable fun q : _ => ENNReal.ofReal
   _
  fun_prop

include hz in
/-- The pure derivative contributes the phase `z⁻²` in addition to its real scaling degree. -/
theorem fusion_localR1_kernel_scaled (hlocal : ‖y * z‖ < 1 / 2) :
     gammaHalfKernel γ α₁ α₂ α₃ z (y * z)  / (y * z - z) ^ 2 =
      (‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) / z ^ 2 *
        planarWirtingerKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
          (‖y * z - 1‖ ^ (-γ * α₂) : ℝ) := by
  rw [show gammaHalfKernel .. = ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) * (‖y - 1‖ ^ (γ ^ 2 / 2) / ‖y‖ ^ (γ * α₁)) * ‖y * z - 1‖ ^ (-γ * α₂) by
      have hn : normPlus _ = 1 := max_eq_left (by linarith)
      unfold gammaHalfKernel
      rw [hn, Real.one_rpow, mul_one, show y * z - z = (y - 1) * z by ring, norm_mul, norm_mul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        Real.rpow_sub (norm_pos_iff.mpr hz), neg_mul .., Real.rpow_neg (by positivity)]
      ring]
  unfold planarWirtingerKernel
  rw [show y * z - z = (y - 1) * z by ring, show (1 - y) ^ 2 = (y - 1) ^ 2 by ring]
  push_cast
  field_simp

include hX hγ hγ2 hM in
theorem fusionRootOnlyBadMass_aemeasurable :
    AEMeasurable (fun ω => fusionRootOnlyBadMass γ α₁ α₂ α₃ y z δ (M ω)) P :=
  gmc_setLIntegral_aemeasurable hX hγ hγ2 hM (fusionRootOnlyKernel_measurable _ _ _ _ _) Metric.isOpen_ball.measurableSet

/-- Exterior domination holds before taking expectations. -/
theorem fusionRootOnlyGoodMass_le (hδ : 0 < δ) (_hz : ‖z‖ ≤ δ) (hu : ‖y * z‖ ≤ δ / 2) (hu1 : ‖y * z‖ ≤ 1) (μ : Measure ℂ) :
    fusionRootOnlyGoodMass γ α₁ α₂ α₃ y z δ μ ≤
      ENNReal.ofReal (2 ^ (3 * (γ ^ 2 / 2))) *
        fusionRootOnlyGoodMass γ α₁ α₂ α₃ y 0 δ μ := by
  unfold fusionRootOnlyGoodMass
  rw [← lintegral_const_mul _ (fusionRootOnlyKernel_measurable (γ := γ) ..)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (by measurability)] with x hx
  have h := ENNReal.ofReal_le_ofReal
    (fusion_rootedKernel_exterior_bound γ α₁ α₂ α₃ 0 (norm_ne_zero_iff.mp (ne_of_gt (by linarith))) (by simp) (by linarith) hu1)
  grind [fusionRootOnlyKernel, ENNReal.ofReal_mul, Real.rpow_nonneg]

/-- The integration-point kernel is continuous away from its two singular roots; its moving
insertion has a nonnegative exponent and does not need to be excluded. -/
theorem reflected_spatial_kernel_continuousOn :
    ContinuousOn (gammaHalfKernel γ α₁ α₂ α₃ z)  {0, 1} ᶜ := by
  intro x hx
  have h0 : 0 < ‖x‖ := norm_pos_iff.mpr fun h => hx (by grind)
  have h1 : 0 < ‖x-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hx (by grind))
  exact (((((continuous_id.sub continuous_const).norm.continuousAt).rpow_const
             (Or.inr (by positivity))).mul ((show Continuous normPlus by unfold normPlus; fun_prop).continuousAt.rpow_const (Or.inl (show 0 < normPlus x by unfold normPlus; positivity).ne'))).div
    ((continuous_norm.continuousAt.rpow_const (Or.inl h0.ne')).mul (((continuous_id.sub continuous_const).norm.continuousAt).rpow_const (Or.inl h1.ne'))) (mul_ne_zero (by positivity)
      (by positivity))).continuousWithinAt

/-- Nonnegative-order moments of the retained cut are integrable, including when the cut
mass vanishes, and equal their extended-real expectations. -/
theorem reflected_reflection_cut_real_moment {α : ℝ} (H : ℝ) {q : ℝ} {B : Ω → BrownianPath × BrownianPath} {Z : Ω → Measure ℝ} (hα : α < Q γ) (hData : IsReflectionData P γ α B Z) (hq0 : 0 ≤ q) (hq : q < 4/γ^2) :
    Integrable (fun ω => (twoSidedReflectionCutMass γ H B Z ω).toReal ^q) P ∧
     ∫ ω, (twoSidedReflectionCutMass γ H B Z ω).toReal ^q ∂P  =
      (∫⁻ ω, twoSidedReflectionCutMass γ H B Z ω ^q ∂P).toReal := by
  have hm := twoSidedReflectionCutMass_aemeasurable B Z γ H (conditionedPair_aemeasurable hData.1) hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1
  have hf  :=
    lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.rpow_le_rpow
      (twoSidedReflectionCutMass_le_mass B Z ω γ H) hq0)
      (reflected_reflection_mass_moment_lt_top γ q hα hData hq)
  constructor
  · simpa only [ENNReal.toReal_rpow] using
      integrable_toReal_of_lintegral_ne_top (hm.pow_const q) hf.ne
  · simpa only [ENNReal.toReal_rpow] using
      integral_toReal (hm.pow_const q) (ae_lt_top' (hm.pow_const q) hf.ne)

end DOZZ.Proofs
