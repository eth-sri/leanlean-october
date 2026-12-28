module

public import DOZZ.FourPoint.Fusion.DifferenceKernel
public import DOZZ.FourPoint.TwoRootedDomination
import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.FourPoint.Reflected.ParetoIncrement
public import DOZZ.FourPoint.Fusion.RootOnlyConvergence
public import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.FourPoint.Reflected.OuterMassLimit
public import DOZZ.FourPoint.Fusion.MovingMass
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.SourceOuterMoments
public import DOZZ.FourPoint.TaylorTimeIntegration
public import DOZZ.FourPoint.Reflected.SourceLateralWitness
public import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.FourPoint.Fusion.DifferenceExteriorExpectation
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Hypergeom.ODE.ConnectionEulerTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.FourPoint.Fusion.MovingMassConvergence
public import DOZZ.FourPoint.Fusion.MovingRootFiniteness
public import DOZZ.FourPoint.Fusion.MovingRootSmallBall
public import DOZZ.FourPoint.Fusion.RootOnlySmallBall
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.FourPoint.FourPointT

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {γ : ℝ}
  (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (α₁ : ℝ) {μ : Measure ℂ}
  (α₂ : ℝ) (hM : IsGMCOf P X γ M) (hlo : γ / 2 + 1 / γ < α₁) (α₃ : ℝ) (hα₁ : α₁ < 2 / γ) (p : ℝ)
  (hα₂ : α₂ < Q γ) (h0 : μ {0} = 0) (hα₃ : α₃ < Q γ) {z : ℂ} (t : ℝ) (h1 : μ {1} = 0) (hp : 0 ≤ p)
  (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) (hs : s ≤ 0)

include h0 h1

/-- Finite Coulomb masses give integrability and the real integral of the displayed kernel. -/
theorem fusion_gammaHalfKernel_integral (hz : μ {z} = 0) (hf : coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ≠ ⊤) :
    Integrable (gammaHalfKernel γ α₁ α₂ α₃ z) μ ∧
      (∫ x, gammaHalfKernel γ α₁ α₂ α₃ z x ∂μ) =
        (coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃).toReal := by
  have hm : Measurable  fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)  := ENNReal.measurable_ofReal.comp
                                                                                 ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp  (measurable_const.prodMk measurable_id))
  rw [Eq.symm (DOZZ.Proofs.gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ z hz h0 h1)] at hf ⊢
  have he : (fun x => (ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)).toReal) =
      gammaHalfKernel γ α₁ α₂ α₃ z := by
    funext x
    exact ENNReal.toReal_ofReal (gammaHalfKernel_nonneg γ α₁ α₂ α₃ z x)
  constructor
  · simpa only [he] using integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf
  · simpa only [he] using integral_toReal hm.aemeasurable
      (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)

/-- The signed kernel difference integrates to the difference of the two finite masses. -/
theorem fusion_difference_mass_integral (hz : μ {z} = 0) (hfz : coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ≠ ⊤) (hf0 : coulombMass γ μ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ ≠ ⊤) :
    Integrable (fusionDifferenceKernel γ α₁ α₂ α₃ z) μ ∧
       ∫ x, fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂μ  =
        (coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃).toReal -
        (coulombMass γ μ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃).toReal := by
  obtain ⟨hiz, hez⟩ := fusion_gammaHalfKernel_integral α₁ α₂ α₃ h0 h1 hz hfz
  obtain ⟨hi0, he0⟩ := fusion_gammaHalfKernel_integral α₁ α₂ α₃ h0 h1 h0 hf0
  exact ⟨hiz.sub hi0, by simp [fusionDifferenceKernel, integral_sub hiz hi0, hez, he0]⟩

omit h0 h1

def fusionInterpolatedMass (γ α₁ α₂ α₃ t : ℝ) (y z : ℂ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal t * fusionMovingMass γ α₁ α₂ α₃ y z μ +
    ENNReal.ofReal (1 - t) * fusionRootOnlyMass γ α₁ α₂ α₃ y z μ

include hX hγ hγ2 hM hs in
/-- The larger inverse order is uniform over the complete interpolation segment. -/
theorem fusionInterpolatedMass_inverse_uniform :
    ∃ C , C < ⊤ ∧ ∀ t ∈ Icc 0 1, ∀ y z , ‖z‖ ≤ 1 →
       ∫⁻ ω, fusionInterpolatedMass γ α₁ α₂ α₃ t y z (M ω) ^ s ∂P  ≤ C := by
  obtain ⟨C1, hC1, hb1⟩ := fusionMovingMass_inverse_moment_uniform γ hX α₁ hγ α₂ hγ2 α₃ hM s hs
  obtain ⟨C2, hC2, hb2⟩ :=  show ∃ C , C < ⊤ ∧ ∀ y z : ℂ, ‖z‖ ≤ 1 →  ∫⁻ ω, fusionRootOnlyMass γ α₁ α₂ α₃ y z _ ^ s ∂P  ≤ C by
      obtain ⟨C, hC, hbound⟩ := fusion_rootedMass_inverse_moment_uniform hX hγ hγ2 hM _ α₃ hs
      refine ⟨C, hC, ?_⟩
      intro y z hz
      rw [show  ∫⁻ ω, fusionRootOnlyMass .. ^ s ∂P  =
          ∫⁻ ω, coulombMass .. ^ s ∂P by
          apply lintegral_congr_ae
          filter_upwards [fusionRootOnlyMass_eq_rooted_ae α₁ hX α₂ hγ hγ2 α₃ hM ..]
            with ω hω
          rw [hω]]
      apply hbound
      intro j
      fin_cases j
      · norm_num
      · norm_num
      · norm_num 
  refine ⟨C1 + C2, ENNReal.add_lt_top.mpr ⟨hC1, hC2⟩, ?_⟩
  intro t ht y z hz
  exact ((lintegral_mono fun ω => fusion_convexMass_inverse_bound ht hs).trans_eq (lintegral_add_left' ((fusionMovingMass_aemeasurable hX hγ hγ2 hM α₁ α₂ α₃ y z).pow_const s) _)).trans (add_le_add (hb1 y z hz) (hb2 y z hz))

/-- The unit-chart cutoff and the remaining insertion weight after `x = y*z`. -/
def fusionInterpolatedFactor {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ s t : ℝ) (y z : ℂ) : ℝ :=
  if ‖y * z‖ < 1 / 2 then ‖y * z - 1‖ ^ (-γ * α₂) *
    (∫⁻ ω, fusionInterpolatedMass γ α₁ α₂ α₃ t y z (M ω) ^ s ∂P).toReal else 0

include hX hγ hγ2 hM

/-- Joint measurability includes the interpolation time. -/
theorem fusionInterpolatedFactor_measurable :
    Measurable  fun q : ℝ ×  ℂ × ℂ  => fusionInterpolatedFactor P M γ α₁ α₂ α₃ s q.1 q.2.1 q.2.2  := by
  apply Measurable.ite
  · measurability
  · exact ((((measurable_fst.comp measurable_snd).mul (measurable_snd.comp measurable_snd)).sub_const (1 : ℂ)).norm.pow_const _).mul
      (show Measurable  fun q : ℝ ×  ℂ × ℂ  => ∫⁻ ω, fusionInterpolatedMass γ α₁ α₂ α₃ q.1 q.2.1 q.2.2 (M ω) ^ s ∂P  by
        let _  := hX.1
        obtain ⟨N, hN, hf, he⟩ := equatorGFF_GMC_measurable_version hX hγ hγ2 hM
        have hy : Measurable  fun q : (ℝ ×  ℂ × ℂ ) × Ω => q.1.2.1  :=
          measurable_fst.comp (measurable_snd.comp measurable_fst)
        have hz : Measurable  fun q : (ℝ ×  ℂ × ℂ ) × Ω => q.1.2.2  :=
          measurable_snd.comp (measurable_snd.comp measurable_fst)
        have ht : Measurable  fun q : (ℝ ×  ℂ × ℂ ) × Ω => q.1.1  := measurable_fst.comp measurable_fst
        have hmeas : Measurable  fun q : ℝ ×  ℂ × ℂ  => ∫⁻ ω,
            fusionInterpolatedMass γ α₁ α₂ α₃ q.1 q.2.1 q.2.2 (N ω) ^ s ∂P  :=
          ((((ENNReal.measurable_ofReal.comp ht).mul (by
            apply measurable_lintegral_finite_family (hN.comp measurable_snd)  fun q => hf q.2 
            simpa only using (fusionMovingKernel_joint_measurable γ α₁ α₂ α₃).comp (((hy.comp measurable_fst).prodMk (hz.comp measurable_fst)).prodMk measurable_snd))).add
              ((ENNReal.measurable_ofReal.comp (measurable_const.sub ht)).mul (by
            apply measurable_lintegral_finite_family (hN.comp measurable_snd)  fun q => hf q.2 
            simpa only using (show Measurable  fun q : (ℂ × ℂ) × ℂ => fusionRootOnlyKernel γ α₁ α₂ α₃ q.1.1 q.1.2 q.2  by
                have hK : Measurable  fun q : (ℂ × ℂ) × ℂ => gammaHalfKernel γ α₁ α₂ α₃ 0 q.2  :=
                  by simpa only [Function.comp_def] using (fusion_measurable_gammaHalfKernel ..).comp (measurable_const.prodMk measurable_snd)
                have hr : Measurable  fun q : (ℂ × ℂ) × ℂ => (q.1.1 * q.1.2, q.2)  :=
                  ((measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_fst)).prodMk
                    measurable_snd
                have hD : Measurable  fun q : (ℂ × ℂ) × ℂ => Real.exp (γ ^ 2 * gffKernel (q.1.1 * q.1.2) q.2)  :=
                  by exact ((measurable_pointRootPotential.comp hr).const_mul _).exp
                change Measurable  fun q : (ℂ × ℂ) × ℂ => ENNReal.ofReal
                  _ 
                fun_prop).comp (((hy.comp measurable_fst).prodMk (hz.comp measurable_fst)).prodMk measurable_snd)))).pow_const s).lintegral_prod_right'
        rw [show (fun q : ℝ ×  ℂ × ℂ  => ∫⁻ ω,
            fusionInterpolatedMass γ α₁ α₂ α₃ q.1 q.2.1 q.2.2 _ ^ s ∂P) =
             fun q : ℝ ×  ℂ × ℂ  => ∫⁻ ω,
            fusionInterpolatedMass γ α₁ α₂ α₃ q.1 q.2.1 q.2.2 (N ω) ^ s ∂P  by
            funext q
            exact lintegral_congr_ae (he.mono fun ω h => by grind)]
        assumption).ennreal_toReal
  fun_prop

include hs in
/-- A uniform inverse moment bound also controls the entire remaining scaled factor. -/
theorem fusionInterpolatedFactor_uniform_bound :
    ∃ B , 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 1, ∀ y z , ‖z‖ ≤ 1 →
      |fusionInterpolatedFactor P M γ α₁ α₂ α₃ s t y z| ≤ B := by
  obtain ⟨C, hC, hbound⟩ := fusionInterpolatedMass_inverse_uniform hX hγ hγ2 α₁ α₂ hM α₃ s hs
  let b := max ((1 / 2 : ℝ) ^ (-γ * α₂)) ((3 / 2 : ℝ) ^ (-γ * α₂))
  have hb : 0 ≤ b := le_trans (by positivity) (le_max_left ..)
  refine ⟨b * C.toReal, by positivity, ?_⟩
  intro t ht y z hz
  dsimp only [fusionInterpolatedFactor]
  split_ifs with hyz
  · have hu : ‖y * z - 1‖ ≤  3 / 2  := by
      grind [norm_sub_le, norm_one]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (by
        by_cases he : 0 ≤ -γ * α₂
        · bound
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by
              have h := norm_sub_norm_le (1 : ℂ) (y * z)
              grind [norm_one, norm_sub_rev]) (le_of_not_ge he)).trans
            (le_max_left _ _)) (ENNReal.toReal_mono hC.ne (hbound t ht y z hz))
      ENNReal.toReal_nonneg hb
  · simpa using mul_nonneg hb ENNReal.toReal_nonneg

/-- Rooting the unrooted segment gives exactly the two moving rooted endpoints. -/
theorem fusionUnrootedSegment_rooted_ae (y : ℂ) :
    ∀ᵐ ω ∂P, fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ (y * z) (M ω)) =
      fusionInterpolatedMass γ α₁ α₂ α₃ t y z (M ω) := by
  filter_upwards [fusionMovingMass_eq_rooted_ae hX hγ hγ2 hM α₁ α₂ α₃ y z,
    fusionRootOnlyMass_eq_rooted_ae α₁ hX α₂ hγ hγ2 α₃ hM y z] with ω h1 h0
  simp [fusionUnrootedSegment, fusionInterpolatedMass, h1, h0]

include hα₁ hα₂ hα₃ ht hz hz4

/-- An integrable signed reference observable can be rooted against the segment inverse power. -/
theorem fusion_segment_rooting (hs : s < 0) {f : ℂ → ℝ} (hfm : Measurable f) (hfi : Integrable f gmcReferenceMeasure) :
    Integrable (fun ω => (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ s).toReal *  ∫ x, f x ∂M ω ) P ∧
    Integrable (fun u => f u * (∫⁻ ω,
      fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ u (M ω)) ^ s ∂P).toReal) gmcReferenceMeasure ∧
     ∫ ω, (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ s).toReal *  ∫ x, f x ∂M ω  ∂P  =
      ∫ u, f u * (∫⁻ ω,
        fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ u (M ω)) ^ s ∂P).toReal ∂gmcReferenceMeasure := by
  let G μ := fusionUnrootedSegment γ α₁ α₂ α₃ t z μ ^ s
  have hG := fusionUnrootedSegment_measurable (γ := γ) s α₁ α₂ α₃ z t
  obtain ⟨C, hC, hb⟩ :=  show ∃ C , C < ⊤ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ∀ u : ℂ,  ∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ u (M ω)) ^ s ∂P  ≤ C by
      obtain ⟨C, hC, hb⟩ := fusionInterpolatedMass_inverse_uniform     hX hγ hγ2 α₁ α₂ hM α₃ s hs.le
      refine ⟨C, hC, ?_⟩
      intro t ht z hz hz1 u
      have he :  ∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ u (M ω)) ^ s ∂P  =
          ∫⁻ ω, fusionInterpolatedMass γ α₁ α₂ α₃ t (u / z) z (M ω) ^ s ∂P := by
        apply lintegral_congr_ae
        filter_upwards [fusionUnrootedSegment_rooted_ae     (z := z) hX hγ hγ2 α₁ α₂ hM α₃ t (u / z)] with ω hω
        grind
      simp_all 
  have habs :  ∫⁻ u, ENNReal.ofReal |f u| *  ∫⁻ ω, G _ ∂P  ∂gmcReferenceMeasure  < ⊤ := (lintegral_mono fun u => mul_le_mul' le_rfl (hb t ht z hz (by linarith) u)).trans_lt ((lintegral_mul_const _ (by fun_prop)).trans_lt (ENNReal.mul_lt_top (by
                                                                                                         have h := hfi.hasFiniteIntegral
                                                                                                         rw [hasFiniteIntegral_iff_norm] at h
                                                                                                         assumption) hC))
  have hsample := fusion_rooted_spatial_integrable (P := P) (X := X) (M := M) (f := fun u =>  f u ) (G := G) γ hX hγ hγ2 hM (Complex.measurable_ofReal.comp hfm) hG (by
      filter_upwards [fusion_gammaHalfMass_pos_finite_ae (P := P) (X := X) (M := M) (z := z) γ hX α₁ hγ α₂ hγ2 α₃ hM hα₁ hα₂ hα₃ hz hz4,
        fusion_zeroMass_pos_finite_ae (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 α₁ hM α₂ α₃ hα₂ hα₃ hα₁] with ω hωz hω0
      have hf : fusionUnrootedSegment γ α₁ α₂ α₃ t z _ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωz.2,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω0.2⟩
      intro he
      rcases ENNReal.rpow_eq_zero_iff.mp he with ⟨_, hp⟩ | ⟨ht, _⟩
      · linarith
      grind) (by simp_all)
  exact fusion_rooted_real_integral (P := P) (X := X) (γ := γ) (M := M) (f := f) (G := G) hX hγ hγ2 hM hfm hG (hsample.mono fun ω h => by
                                                   convert h.re using 1) habs

include hlo hp

/-- The local signed mass difference has exactly the rescaled rooted segment integral. -/
theorem fusion_localDifference_rooting_scaled :
     ∫ ω, (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal *
       ∫ x in Metric.ball 0 (1 / 2), fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂M ω  ∂P  =
      ‖z‖ ^ (γ * (Q γ - α₁)) *
        ∫ y , planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
          fusionInterpolatedFactor P M γ α₁ α₂ α₃ (-p - 1) t y z := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  obtain ⟨hk, hβ, hβ2, _, _⟩ := fusion_difference_parameters  α₁ hγ hα₁ hlo
  have h := (fusion_segment_rooting      (f := B.indicator _) hX hγ hγ2 α₁ α₂ hM α₃ hα₁ hα₂ hα₃ t ht (-p - 1) hz hz4 (by linarith) ((show Measurable _ by simpa only [Function.comp_def] using (fusionDifferenceKernel_measurable γ α₁ α₂ α₃).comp (measurable_const.prodMk measurable_id : Measurable fun x : ℂ => (z, x))).indicator Metric.isOpen_ball.measurableSet) (fusion_difference_local_integrable γ α₁ α₂ α₃ z hk hβ hβ2 hz)).2.2
  rw [show (fun u => B.indicator _ u *
      (∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z _ ^ (-p - 1) ∂P).toReal) =
      B.indicator  fun u => fusionDifferenceKernel γ α₁ α₂ α₃ z u *
        (∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ u (M ω)) ^ (-p - 1) ∂P).toReal  by
      funext u
      by_cases hu : u ∈ B
      · simp only [Set.indicator_of_mem hu]
      simp_all, integral_indicator  Metric.isOpen_ball.measurableSet , gmcReferenceMeasure_restrict_unit_chart (O := B) Metric.isOpen_ball.measurableSet fun x hx => by
     grind [Metric.mem_ball, dist_zero_right]] at h
  simp only [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] at h
  rw [h, show  ∫ x in Metric.ball _ _, fusionDifferenceKernel γ α₁ α₂ α₃ z x * (∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z _ ^ (-p - 1) ∂P).toReal  = ‖z‖ ^ (2 + γ ^ 2 / 2 - γ * α₁) * ∫ y , planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) 1 y * fusionInterpolatedFactor P M γ α₁ α₂ α₃ (-p - 1) t y z by
      let B := Metric.ball (0 : ℂ) (1 / 2)
      let F := B.indicator fun x  => fusionDifferenceKernel γ α₁ α₂ α₃ z x *
       (∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ x (M ω)) ^ (-p - 1) ∂P).toReal
      have hp y : F (y * z) = ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) *
          (planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
            fusionInterpolatedFactor P M γ α₁ α₂ α₃ ( -p - 1  : ℝ) t y z) := by
        by_cases hy : ‖y * z‖ < 1 / 2
        · dsimp only [F]
          rw [Set.indicator_of_mem (by grind [Metric.mem_ball, dist_zero_right]), fusion_difference_kernel_scaled (y := y) γ α₁ α₂ α₃ z hz hy]
          rw [show ∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure ..) ^ ( -p - 1  : ℝ) ∂P  =
              ∫⁻ ω, fusionInterpolatedMass γ α₁ α₂ α₃ t y z (M ω) ^ ( -p - 1  : ℝ) ∂P by
              apply lintegral_congr_ae
              filter_upwards [fusionUnrootedSegment_rooted_ae (P := P) (X := X) (γ := γ) (M := M) (z := z) hX hγ hγ2 α₁ α₂ hM α₃ t y] with ω hω
              grind]
          simp only [fusionInterpolatedFactor, ite_eq_left hy]
          ring
        · have hyB : y * z ∉ B := by grind [Metric.mem_ball, dist_zero_right]
          simp_all [F, fusionInterpolatedFactor]
      have h :  ∫ x , F x  = ‖z‖ ^ 2 * ∫ y , F _ := Complex.ofReal_inj.mp (by simpa only [integral_complex_ofReal, Complex.ofReal_mul] using  fusion_integral_mul_complex z hz  fun x =>  F x   )
      rw [funext hp, integral_const_mul] at h
      have hpow : ‖z‖ ^ (2 : ℕ) * ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) =
          ‖z‖ ^ (2 + γ ^ 2 / 2 - γ * α₁) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hz)]
        ring_nf
      exact ((integral_indicator  Metric.isOpen_ball.measurableSet ).symm.trans h).trans (by grind),
    ← fusion_exponent_eq  α₁ hγ.ne']

/-- Local rooting and the exterior mass majorant justify splitting the signed expectation. -/
theorem fusion_difference_spatial_expectation_split :
    let I := fun ω => (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal
    let f := fusionDifferenceKernel γ α₁ α₂ α₃ z
     ∫ ω, I ω *  ∫ x, f x ∂M ω  ∂P  =
       ∫ ω, I ω *  ∫ x in Metric.ball 0 (1 / 2), f x ∂M ω  ∂P  +
       ∫ ω, I ω *  ∫ x in (Metric.ball 0 (1 / 2))ᶜ, f x ∂M ω  ∂P  := by
  intro I f
  let B := Metric.ball (0 : ℂ) (1 / 2)
  obtain ⟨hk, hβ, hβ2, _, _⟩ := fusion_difference_parameters  α₁ hγ hα₁ hlo
  have hl := (fusion_segment_rooting      (f := B.indicator f) hX hγ hγ2 α₁ α₂ hM α₃ hα₁ hα₂ hα₃ t ht (-p - 1) hz hz4 (by linarith) ((show Measurable f by simpa only [Function.comp_def] using (fusionDifferenceKernel_measurable γ α₁ α₂ α₃).comp (measurable_const.prodMk measurable_id : Measurable fun x : ℂ => (z, x))).indicator Metric.isOpen_ball.measurableSet) (fusion_difference_local_integrable γ α₁ α₂ α₃ z hk hβ hβ2 hz)).1
  simp only [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] at hl
  obtain ⟨C, _, hb⟩ := fusion_difference_exterior_expectation_bound (P := P) (X := X) (γ := γ) (M := M) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (p := p) hp hX hγ hγ2 hM hα₁ hα₂ hα₃
  rw [integral_congr_ae (by
      filter_upwards [fusion_gammaHalfMass_pos_finite_ae (P := P) (X := X) (M := M) (z := z) γ hX α₁ hγ α₂ hγ2 α₃ hM hα₁ hα₂ hα₃ hz hz4,
        fusion_zeroMass_pos_finite_ae (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 α₁ hM α₂ α₃ hα₂ hα₃ hα₁,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hbω haω hωz hω0 hω1
      rw [← integral_add_compl  Metric.isOpen_ball.measurableSet  (fusion_difference_mass_integral (γ := γ) (z := z) (μ := M ω) α₁ α₂ α₃ hω0 hω1 hωz hbω.2 haω.2).1, mul_add]), integral_add hl (hb t ht z hz hz4).1]

omit ht

/-- The full signed time integral splits into its local and exterior parts. -/
theorem fusion_difference_time_split :
    let I := fun t ω => (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal
    let f := fusionDifferenceKernel γ α₁ α₂ α₃ z
     ∫ t in Icc 0 1, ∫ ω, I t ω *  ∫ x, f x ∂M ω  ∂P  =
      (∫ t in Icc 0 1, ∫ ω, I t ω *  ∫ x in Metric.ball 0 (1 / 2), f x ∂M ω  ∂P) +
       ∫ t in Icc 0 1, ∫ ω, I t ω *  ∫ x in (Metric.ball 0 (1 / 2))ᶜ, f x ∂M ω  ∂P  := by
  intro I f
  have hm := fusion_segment_time_expectation_measurable (P := P) (X := X) (γ := γ) (M := M) (f :=  (Metric.ball (0 : ℂ) (1 / 2))ᶜ.indicator f ) hX hγ hγ2 (-p - 1) α₁ hM α₂ α₃ z ((show Measurable f by simpa only [Function.comp_def] using (fusionDifferenceKernel_measurable ..).comp (measurable_const.prodMk measurable_id : Measurable fun x : ℂ => (z, x))).indicator Metric.isOpen_ball.measurableSet.compl)
  simp only [integral_indicator Metric.isOpen_ball.measurableSet.compl] at hm
  obtain ⟨C, _, hb⟩ := fusion_difference_exterior_expectation_bound (P := P) (X := X) (γ := γ) (M := M) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (p := p) hp hX hγ hγ2 hM hα₁ hα₂ hα₃
  exact Eq.trans (by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          apply fusion_difference_spatial_expectation_split <;> assumption) (integral_add (by
      obtain ⟨hk, hβ, hβ2, _, _⟩ := fusion_difference_parameters (γ := γ) α₁ hγ hα₁ hlo
      obtain ⟨B, _, hb⟩ := fusionInterpolatedFactor_uniform_bound (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 α₁ α₂ hM α₃ (-p - 1) (by linarith)
      have hm := fusion_segment_time_expectation_measurable (P := P) (X := X) (γ := γ) (M := M) (f :=  (Metric.ball (0 : ℂ) (1 / 2)).indicator (fusionDifferenceKernel γ α₁ α₂ α₃ z) ) hX hγ hγ2 (-p - 1) α₁ hM α₂ α₃ z ((show Measurable _ by simpa only [Function.comp_def] using (fusionDifferenceKernel_measurable ..).comp (measurable_const.prodMk measurable_id : Measurable fun x : ℂ => (z, x))).indicator Metric.isOpen_ball.measurableSet)
      simp only [integral_indicator Metric.isOpen_ball.measurableSet] at hm
      apply (integrable_const (‖z‖ ^ (γ * (Q γ - α₁)) *  ∫ y , ‖planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) 1 y‖ * B )).mono' hm.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [fusion_localDifference_rooting_scaled (P := P) (X := X) (γ := γ) (M := M) (z := z) hX hγ hγ2 α₁ α₂ hM hlo α₃ hα₁ p hα₂ hα₃ t hp ht hz hz4,
        norm_mul, Real.norm_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply norm_integral_le_of_norm_le ((planar_difference_integral hk hβ2 hβ 1).1.norm.mul_const B)
      exact ae_of_all _ fun y => by
        rw [norm_mul, Real.norm_eq_abs]
        bound) (by
      apply (integrable_const (C * ‖z‖)).mono' hm.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      grind))

omit hz hz4 hlo hp

/-- A single uniform majorant gives spatial and time dominated convergence over the mass
segment. -/
theorem fusionInterpolatedTimeIntegral_tendsto (hα : γ / 2 ≤ α₁) (hs : s < 0) {K : ℂ → ℂ} (hKm : Measurable K) (hK : Integrable K volume) :
    Tendsto (fun z  => ∫ t in Icc 0 1,
      (∫ y , K y * (fusionInterpolatedFactor P M γ α₁ α₂ α₃ s t y z)))
      (nhds 0) (nhds ((∫ y , K y) *
        (∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P).toReal)) := by
  obtain ⟨B, hB, hb⟩ := fusionInterpolatedFactor_uniform_bound hX hγ hγ2 α₁ α₂ hM α₃ s hs.le
  let D := (∫ y , ‖K y‖) * B
  have hm := fusionInterpolatedFactor_measurable hX hγ hγ2 α₁ α₂ hM α₃ s
  have hmeas : ∀ᶠ z  in nhds 0, AEStronglyMeasurable
      (fun t  => ∫ y , K y * (fusionInterpolatedFactor P M γ α₁ α₂ α₃ s t y z : ℂ))
      (volume.restrict (Icc 0 1)) := by
    apply Eventually.of_forall
    intro z
    have hfactor : Measurable  fun q : ℝ × ℂ =>
        (fusionInterpolatedFactor P M γ α₁ α₂ α₃ s q.1 q.2 z : ℂ)  := by
      fun_prop
    have hf  :=
      (hKm.comp measurable_snd).mul hfactor
    exact hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have h := tendsto_integral_filter_of_dominated_convergence _
    hmeas (by
      have hz : ∀ᶠ z : ℂ in nhds 0, ‖z‖ ≤ 1 :=
        ((continuous_norm.tendsto _).eventually_lt_const (by simp)).mono fun _ h => h.le
      filter_upwards [hz] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (norm_integral_le_of_norm_le (hK.norm.mul_const B)
  (ae_of_all _ fun y => by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  bound)).trans_eq (integral_mul_const _ _)) (integrable_const D) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      obtain ⟨B, hB, hbound⟩ := fusionInterpolatedFactor_uniform_bound hX hγ hγ2 α₁ α₂ hM α₃ s hs.le
      have hF : ∀ᶠ z : ℂ in nhds 0, AEStronglyMeasurable
          (fun y => K y * (fusionInterpolatedFactor P M γ α₁ α₂ α₃ s t y z)) volume := by
        apply Eventually.of_forall
        measurability
      have h := tendsto_integral_filter_of_dominated_convergence _
        hF (by
          have hz : ∀ᶠ z : ℂ in nhds 0, ‖z‖ ≤ 1 := ((continuous_norm.tendsto _).eventually_lt_const (by simp)).mono fun z h => h.le
          filter_upwards [hz] with z hz
          exact ae_of_all _ fun y => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            bound) (hK.norm.mul_const B) (by
          filter_upwards [Measure.ae_ne volume (0 : ℂ)] with y hy
          have hf : Tendsto (fusionInterpolatedFactor P M γ α₁ α₂ α₃ s t y) (nhds 0) (nhds ((∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ y 0 (M ω) ^ s ∂P).toReal)) := by
              have he : Tendsto (fun z => ∫⁻ ω, fusionInterpolatedMass γ α₁ α₂ α₃ t y z (M ω) ^ s ∂P)
                  (nhds 0) (nhds (∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ y 0 (M ω) ^ s ∂P)) := by
                apply tendsto_iff_seq_tendsto.mpr
                intro z hz
                let _  := hX.1
                obtain ⟨p, hp, hp1, hpR⟩ := fusion_small_moment_order γ α₁ hγ hα₁
                obtain ⟨C, hC, hb⟩ := fusionInterpolatedMass_inverse_uniform hX hγ hγ2 α₁ α₂ hM α₃ (2 * s) (by linarith)
                have hn : ∀ᶠ n in atTop, ‖z n‖ ≤ 1 / 16 ∧ ‖y * z n‖ ≤ 1 / 32 := by
                  have h2 : Tendsto (fun n => ‖y * z n‖) atTop (nhds 0) := by
                    simpa only [Function.comp_def, mul_zero, norm_zero] using (show Continuous (fun w  => ‖y * w‖) by fun_prop).continuousAt.tendsto.comp hz
                  exact (((show Tendsto _ atTop _ by simpa only [Function.comp_def, norm_zero] using continuous_norm.continuousAt.tendsto.comp hz).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16)).and
                    (h2.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 32))).mono fun _ h => ⟨h.1.le, h.2.le⟩
                obtain ⟨N, hN⟩ := eventually_atTop.mp hn
                let a n ω := fusionMovingMass γ α₁ α₂ α₃ y (z (n + N)) (M ω)
                let b n ω := fusionRootOnlyMass γ α₁ α₂ α₃ y (z (n + N)) (M ω)
                let f n ω := fusionInterpolatedMass γ α₁ α₂ α₃ t y (z (n + N)) (M ω)
                let g ω := fusionMovingMass γ α₁ α₂ α₃ y 0 (M ω)
                have ham n : AEMeasurable (a n) P := fusionMovingMass_aemeasurable hX hγ hγ2 hM α₁ α₂ α₃ y _
                have hbm n : AEMeasurable (b n) P := (gmc_lintegral_aemeasurable hX hγ hγ2 hM (fusionRootOnlyKernel_measurable _ _ _ _ _))
                have hfm n : AEMeasurable (f n) P := (ham n).const_mul _ |>.add ((hbm n).const_mul _)
                have hgm  := fusionMovingMass_aemeasurable hX hγ hγ2 hM α₁ α₂ α₃ y 0
                have hc := fusion_convexMass_tendstoInMeasure ht ham hbm (fun n => (show ∀ᵐ ω ∂P, fusionMovingMass γ α₁ α₂ α₃ y _ _ ≠ ⊤ by
                    have hz := (hN _ (Nat.le_add_left N n)).1
                    have hyz := (hN _ (Nat.le_add_left N n)).2
                    obtain ⟨_, C, hC, hb⟩ := fusion_rootedKernel_smallBall_moment hX hγ hγ2 hM α₂ α₃ hα hp hp1 hpR y hy
                    have hbad  :=
                      fusion_mass_finite_of_moment (fusionMovingBadMass_aemeasurable γ hX hγ hM y _ hγ2 α₁ α₂ α₃ _)
                        hp (lt_of_le_of_lt (hb _ (by norm_num) le_rfl ((z (n + N)) : ℂ) (by linarith))
                          (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top))
                    have hgood0 : ∀ᵐ ω ∂P, fusionMovingGoodMass γ α₁ α₂ α₃ y 0 (1 / 16) (M ω) ≠ ⊤ := by
                      filter_upwards [fusion_limitingRootedKernel_finite_ae hX hγ hγ2 hM hα₁ hα₂ hα₃] with ω hω
                      exact (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (by
                        grind [fusionMovingKernel])).ne
                    filter_upwards [hbad, hgood0] with ω hωb hωg
                    have hg := fusionMovingGoodMass_le γ y _ (M ω) α₁ α₂ α₃ (by norm_num) hz (by linarith) (by linarith)
                    rw [fusionMovingMass_split]
                    exact ENNReal.add_ne_top.mpr ⟨hωb, ne_top_of_le_ne_top
                      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωg) hg⟩) : ∀ n, ∀ᵐ ω ∂P, a n ω ≠ ⊤) (fun n => (show ∀ᵐ ω ∂P, fusionRootOnlyMass γ α₁ α₂ α₃ y _ _ ≠ ⊤ by
                    have hz := (hN _ (Nat.le_add_left N n)).1
                    have hyz := (hN _ (Nat.le_add_left N n)).2
                    obtain ⟨_, C, hC, hb⟩ := fusion_rootOnlyKernel_smallBall_moment hγ hα y hy hX hγ2 hM α₂ α₃ hp hp1 hpR
                    have hbad  :=
                      fusion_mass_finite_of_moment (fusionRootOnlyBadMass_aemeasurable γ hX α₁ hγ hγ2 α₂ hM α₃ _ y _)
                        hp (lt_of_le_of_lt (hb _ (by norm_num) le_rfl ((z (n + N)) : ℂ) (by linarith))
                          (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top))
                    have hgood0 : ∀ᵐ ω ∂P, fusionRootOnlyGoodMass γ α₁ α₂ α₃ y 0 (1 / 16) (M ω) ≠ ⊤ := by
                      filter_upwards [fusion_limitingRootedKernel_finite_ae hX hγ hγ2 hM hα₁ hα₂ hα₃] with ω hω
                      exact (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (by
                        grind [fusionRootOnlyKernel])).ne
                    filter_upwards [hbad, hgood0] with ω hωb hωg
                    have hg := fusionRootOnlyGoodMass_le γ α₁ α₂ α₃ _ y _ (by norm_num) hz (by linarith) (by linarith) (M ω)
                    rw [fusionRootOnlyMass_split]
                    exact ENNReal.add_ne_top.mpr ⟨hωb, ne_top_of_le_ne_top
                      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωg) hg⟩) : ∀ n, ∀ᵐ ω ∂P, b n ω ≠ ⊤) (fusionMovingMass_tendstoInMeasure_seq hX hγ hγ2 hM hα hα₁ hα₂ hα₃ hp hp1 hpR hy (hz.comp (tendsto_add_atTop_nat N))) (fusionRootOnlyMass_tendstoInMeasure_seq hX hγ hγ2 hM hα hα₁ hα₂ hα₃ hp hp1 hpR hy (hz.comp (tendsto_add_atTop_nat N)))
                have hgfin : ∀ᵐ ω ∂P, g ω ≠ ⊤ := by
                  simpa only [g, fusionMovingMass, fusionMovingKernel, mul_zero] using
                    (fusion_limitingRootedKernel_finite_ae hX hγ hγ2 hM hα₁ hα₂ hα₃).mono fun _ h => h.ne
                have hfb n : ∫⁻ ω, f n ω ^ (2 * s) ∂P ≤ C := hb t ht y _ (by grind)
                have hgb : ∫⁻ ω, g ω ^ (2 * s) ∂P ≤ C := by
                  simpa only [show fusionInterpolatedMass γ α₁ α₂ α₃ t y 0 = fusionMovingMass γ α₁ α₂ α₃ y 0 by
                      funext μ
                      unfold fusionInterpolatedMass fusionRootOnlyMass fusionRootOnlyKernel fusionMovingMass fusionMovingKernel
                      rw [← add_mul, ← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]
                      simp] using (hb t ht y 0 (by simp))
                exact (tendsto_add_atTop_iff_nat N).mp
                  (momentConv_tendsto_of_rpow_ne_top hgfin hC.ne hfm hc hs.ne (by grind) hfb (fun n =>
                                                    momentConv_ae_rpow_ne_top_of_neg hC.ne (hfm n) hs (by linarith) (hfb n)) (momentConv_ae_rpow_ne_top_of_neg hC.ne hgm hs (by linarith) hgb))
              have h := (show Tendsto (fun z  => ‖y * z - 1‖ ^ (-γ * α₂)) _ _ by
                  simpa only [Function.comp_def, Real.one_rpow] using
                    (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.comp (by
                      have hc : Continuous  fun z : ℂ => y * z - (1 : ℂ)  :=
                        (continuous_const.mul continuous_id).sub continuous_const
                      simpa using hc.norm.tendsto (0 : ℂ))).mul ((ENNReal.continuousAt_toReal (fusionMovingMass_inverse_expectation_finite γ hX α₁ hγ hγ2 α₂ hM α₃ y hs.le).ne).tendsto.comp he)
              simp only [one_mul, Function.comp_def] at h
              apply h.congr'
              filter_upwards [((show Tendsto _ _ _ by exact (continuous_const.mul continuous_id).norm.tendsto _).eventually_lt_const (by norm_num) : ∀ᶠ z  in nhds 0, ‖y * z‖ < 1 / 2)] with z hz
              simp only [fusionInterpolatedFactor, ite_eq_left hz]
          rw [show (∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ y 0 _ ^ s ∂P) =
              ∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P by simp [fusionMovingMass, fusionMovingKernel]] at hf
          exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hf))
      simpa only [integral_mul_const] using h)
  simp_all

omit hX hγ hγ2 hM hα₁ hα₂ hα₃

/-- Both the interpolation derivative and its absolute value have finite time integrals. -/
theorem fusion_inverse_interpolation_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t  => -p * (b - a) * (t * b + (1 - t) * a) ^ (-p - 1)) (Icc 0 1) volume ∧
     ∫ t in Icc 0 1, ‖-p * (b - a) * (t * b + (1 - t) * a) ^ (-p - 1)‖  =
      |b ^ (-p) - a ^ (-p)| := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < t * b + (1 - t) * a := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t; positivity
    · have h1 := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hb
      have h2 := mul_nonneg (sub_nonneg.mpr ht.2) ha.le
      linarith
  refine ⟨((show ContinuousOn (fun t  => (t * b + (1 - t) * a) ^ (-p - 1)) _ by
      apply ContinuousOn.rpow_const
      · fun_prop
      grind).integrableOn_Icc).const_mul _, ?_⟩
  have hnonneg : 0 ≤ ∫ t in Icc (0 : ℝ) 1, (t * b + (1 - t) * a) ^ (-p - 1) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    apply Real.rpow_nonneg <;> grind
  rw [integral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (hpos t ht).le _)]), integral_const_mul, fusion_inverse_interpolation p ha hb, abs_mul, abs_mul, abs_of_nonneg hnonneg]
  simp

/-- Absolute time integration and the two endpoint inverse moments supply the integrability
needed for Fubini. -/
theorem fusion_inverse_expectation_interpolation [IsFiniteMeasure P] {a b : Ω → ℝ} (ha : AEStronglyMeasurable a P) (hb : AEStronglyMeasurable b P) (hpos : ∀ᵐ ω ∂P, 0 < a ω ∧ 0 < b ω) (hai : Integrable (fun ω => a ω ^ (-p)) P) (hbi : Integrable (fun ω => b ω ^ (-p)) P) :
     ∫ ω, b ω ^ (-p) ∂P  -  ∫ ω, a ω ^ (-p) ∂P  =
      ∫ t in Icc 0 1, ∫ ω, -p * (b ω - a ω) *
        (t * b ω + (1 - t) * a ω) ^ (-p - 1) ∂P := by
  let T := volume.restrict (Icc (0 : ℝ) 1)
  have ham : AEStronglyMeasurable (fun q : _ => a q.1) (P.prod T) :=
    ha.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hbm : AEStronglyMeasurable (fun q : _ => b q.1) (P.prod T) :=
    hb.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  exact ((integral_sub hbi hai).symm.trans (by
apply integral_congr_ae
filter_upwards [hpos] with ω hω
grind [fusion_inverse_interpolation, integral_const_mul])).trans (integral_integral_swap (by
      apply (integrable_prod_iff (((hbm.sub ham).const_mul _).mul
                                    (((measurable_snd.aestronglyMeasurable.mul hbm).add ((aestronglyMeasurable_const.sub measurable_snd.aestronglyMeasurable).mul ham)).aemeasurable.pow_const _).aestronglyMeasurable)).mpr
      constructor
      · filter_upwards [hpos] with ω hω
        exact (fusion_inverse_interpolation_integrable p hω.1 hω.2).1
      · apply (hbi.sub hai).norm.congr
        filter_upwards [hpos] with ω hω
        exact (fusion_inverse_interpolation_integrable p hω.1 hω.2).2.symm))

include hX hγ hM hα₂ hα₃

/-- Restricted fusion of [KRV-local]: signed rooting and scaling give the collision asymptotic on
the restricted range. -/
theorem gammaHalf_KRV_restricted_fusion {μ : ℝ} (hγsq : γ ^ 2 < 2) (hμ : 0 < μ) (hαlo : γ / 2 + 1 / γ < α₁) (hαhi : α₁ < 2 / γ) (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) :
    let κ := γ * (Q γ - α₁)
    ∃ r : ℂ → ℝ,
      (∀ z, fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
        structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ +
           -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re  *
            structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ *
               ‖z‖ ^ κ  + r z) ∧
        Tendsto (fun z => r z / ‖z‖ ^ κ)
          (nhdsWithin 0 {z  | z ≠ 0}) (nhds 0) := by
  intro κ
  have hγ2 : γ < 2 := by nlinarith
  let p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
  let C :=  -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re  *
    structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃
  let F := fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃
  let C₀ := structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃
  have hnorm := (tendsto_const_nhds (x :=  2 * μ ^ (-p) / γ * Real.Gamma p )).mul
    (show Tendsto (fun z : ℂ => ((∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p) ∂P).toReal - (∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ ^ (-p) ∂P).toReal) / ‖z‖ ^ (γ * (Q γ - α₁))) (nhdsWithin 0 {0}ᶜ) (nhds (-p * gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p)) by
      have hp : 0 ≤ p := (div_pos (by linarith) hγ).le
      obtain ⟨_, _, _, _, hκ⟩ := fusion_difference_parameters (γ := γ) α₁ hγ hαhi hαlo
      have hl : Tendsto (fun z : ℂ => (∫ t in Icc (0 : ℝ) 1, ∫ ω, (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal *  ∫ x in Metric.ball (0 : ℂ) (1 / 2), fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂M ω  ∂P) / ‖z‖ ^ (γ * (Q γ - α₁))) (nhdsWithin 0 {0}ᶜ) (nhds (gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p)) := by
          obtain ⟨hk, hβ, hβ2, _, _⟩ := fusion_difference_parameters (γ := γ) α₁ hγ hαhi hαlo
          let K := planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) 1
          have hc := fusionInterpolatedTimeIntegral_tendsto (P := P) (X := X) (γ := γ) (M := M) (K :=  fun y => (K y : ℂ) ) hX hγ hγ2 α₁ α₂ hM α₃ hαhi hα₂ hα₃ (-p - 1) (by grind) (by linarith) (Complex.measurable_ofReal.comp (by
              unfold K planarDifferenceKernel
              fun_prop)) (planar_difference_integral hk hβ2 hβ 1).1.ofReal 
          rw [show  ∫ y : ℂ, (K y : ℂ)  = planarGaussConstant _ _ by
              simpa using (planar_difference_integral hk hβ2 hβ 1).2] at hc
          have hr := Complex.continuous_re.continuousAt.tendsto.comp hc
          simp only [Function.comp_def, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, show  ∫⁻ ω, fusionMovingMass .. ^ (-p - 1) ∂P  =
              ∫⁻ ω, gammaHalfRootedMass .. ^ (-p - 1) ∂P by
              apply lintegral_congr_ae
              filter_upwards [fusionMovingMass_eq_rooted_ae (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 hM α₁ α₂ α₃ 1 0] with ω h
              simp only [mul_zero] at h
              rw [h]
              rfl] at hr
          change Tendsto _ _ (nhds (gammaHalfRootedCoefficient ..)) at hr
          apply (hr.mono_left nhdsWithin_le_nhds).congr'
          have hz4 : ∀ᶠ z : ℂ in nhdsWithin 0 {0}ᶜ, ‖z‖ ≤ _ :=
            (((continuous_norm.tendsto _).eventually_lt_const (by simp : ‖(0 : ℂ)‖ < (1 / 4 : ℝ))).filter_mono
              nhdsWithin_le_nhds).mono fun _ h => h.le
          filter_upwards [hz4, self_mem_nhdsWithin] with z hz4 hz
          rw [show  ∫ t in Icc _ 1, ∫ ω,
              (fusionUnrootedSegment γ α₁ α₂ α₃ t z _ ^ (-p - 1)).toReal *
                 ∫ x in Metric.ball _ _, fusionDifferenceKernel .. ∂M ω  ∂P  =
              ‖z‖ ^ (γ * (Q γ - α₁)) * ∫ t in Icc _ 1,
                ∫ y , K y * fusionInterpolatedFactor P M γ α₁ α₂ α₃ _ t .. by
              rw [← integral_const_mul]
              apply integral_congr_ae
              filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
              exact fusion_localDifference_rooting_scaled (P := P) (X := X) (γ := γ) (M := M) (z := z) hX hγ hγ2 α₁ α₂ hM hαlo α₃ hαhi p hα₂ hα₃ t hp ht (by assumption) hz4, mul_div_cancel_left₀ _ (by positivity)]
      have h := (tendsto_const_nhds (x := -p)).mul (hl.add (by
          let E z := ∫ t in Icc (0 : ℝ) 1, ∫ ω,
    (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal *
       ∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ, fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂M ω  ∂P
          obtain ⟨C, _, hb⟩ := fusion_difference_exterior_expectation_bound (P := P) (X := X) (γ := γ) (M := M) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (p := p) hp hX hγ hγ2 hM hαhi hα₂ hα₃
          have hE (z : ℂ) : z ≠ 0 → ‖z‖ ≤ 1 / 4 → ‖E z‖ ≤ C * ‖z‖ := by
            intro hz hz4
            simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
              sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] using  norm_integral_le_of_norm_le (integrable_const (μ := volume.restrict (Icc (0 : ℝ) 1)) _)
                                                                         (by
                                                                           filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
                                                                           exact (hb t ht z hz hz4).2) 
          have ho : IsComplexLittleOAtZero ( γ * (Q γ - α₁)  : ℝ)  fun z =>  E z   := by
            apply power_bound_littleO (κ := ( γ * (Q γ - α₁)  : ℝ)) (1 - ( γ * (Q γ - α₁)  : ℝ)) C (1 / 4) (by linarith) (by norm_num)
            simp_all
          simpa only [Function.comp_def, ← Complex.ofReal_div, Complex.ofReal_re, Complex.zero_re] using  Complex.continuous_re.continuousAt.tendsto.comp (fusion_normalized_tendsto_of_littleO (κ := ( γ * (Q γ - α₁)  : ℝ)) ho)))
      simp only [add_zero] at h
      apply h.congr'
      have hz4 : ∀ᶠ z : ℂ in nhdsWithin 0 {0}ᶜ, ‖z‖ ≤ 1 / 4 :=
        (((continuous_norm.tendsto _).eventually_lt_const (by simp)).filter_mono
          nhdsWithin_le_nhds).mono fun _ h => h.le
      filter_upwards [hz4, self_mem_nhdsWithin] with z hz4 hz
      rw [show (∫⁻ ω, coulombMass γ _ _ _ α₃ ^ (-p) ∂P).toReal - (∫⁻ ω, coulombMass γ _ _ _ α₃ ^ (-p) ∂P).toReal = -p * ∫ t in Icc _ 1, ∫ ω, (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal *  ∫ x, fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂M ω  ∂P by
          let _  := hX.1
          let a ω := coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃
          let b ω := coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃
          have ha := gmc_coulombMass_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 hM ![0, 0, 1] ![-γ / 2, α₁, α₂] α₃
          have hb := gmc_coulombMass_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 hM ![z, 0, 1] ![-γ / 2, α₁, α₂] α₃
          have hap := fusion_zeroMass_pos_finite_ae (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 α₁ hM α₂ α₃ hα₂ hα₃ hαhi
          have hbp := fusion_gammaHalfMass_pos_finite_ae (P := P) (X := X) (M := M) (z := z) γ hX α₁ hγ α₂ hγ2 α₃ hM hαhi hα₂ hα₃ (by grind) hz4
          obtain ⟨C, _, hbound⟩ := coulomb_inverse_moment_uniform_roots (P := P) (X := X) (M := M) (q := p) γ α₃ hX hγ hγ2 hM _ hp
          have hbv j : ‖ ![z, 0, 1]  j‖ ≤ 1 := by
            fin_cases j
            · change ‖z‖ ≤ 1; linarith
            · simp
            simp
          have hat :  ∫⁻ ω, a ω ^ (-p) ∂P  ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound _ (by intro j; fin_cases j <;> simp))
          have hbt  := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound _ hbv)
          have hi := fusion_inverse_expectation_interpolation (P := P) (a := fun ω => (a ω).toReal) (b := fun ω => (b ω).toReal) p ha.ennreal_toReal.aestronglyMeasurable hb.ennreal_toReal.aestronglyMeasurable (by
              filter_upwards [hap, hbp] with ω haω hbω
              grind [ENNReal.toReal_pos]) (by simpa only [ENNReal.toReal_rpow] using integrable_toReal_of_lintegral_ne_top (ha.pow_const _) hat) (by simpa only [ENNReal.toReal_rpow] using integrable_toReal_of_lintegral_ne_top (hb.pow_const _) hbt)
          rw [show  ∫ ω, (a ω).toReal ^ (-p) ∂P  = (∫⁻ ω, a ω ^ (-p) ∂P).toReal by simpa only [ENNReal.toReal_rpow] using integral_toReal (ha.pow_const _) (ae_lt_top' (ha.pow_const _) hat), show  ∫ ω, (b ω).toReal ^ (-p) ∂P  = (∫⁻ ω, b ω ^ (-p) ∂P).toReal by simpa only [ENNReal.toReal_rpow] using integral_toReal (hb.pow_const _) (ae_lt_top' (hb.pow_const _) hbt)] at hi
          rw [hi, ← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [hap, hbp,
            gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
            gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
            gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω haω hbω hωz hω0 hω1
          rw [← ENNReal.toReal_rpow, show (fusionUnrootedSegment γ α₁ α₂ α₃ t z _).toReal =
              t * (b ω).toReal + (1 - t) * (a ω).toReal by
              grind [fusionUnrootedSegment, ENNReal.toReal_add, ENNReal.mul_ne_top, ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal], (fusion_difference_mass_integral (γ := γ) (z := z) α₁ α₂ α₃ hω0 hω1 hωz hbω.2 haω.2).2]
          ring,
        fusion_difference_time_split (P := P) (X := X) (γ := γ) (M := M) (z := z) hX hγ hγ2 α₁ α₂ hM hαlo α₃ hαhi p hα₂ hα₃ hp (by grind) hz4]
      ring)
  rw [fusion_normalized_rootedCoefficient   (γ := γ) (M := M) (μ := μ) hX hγ hγ2 α₁ hM α₂ α₃ hμ hs] at hnorm
  refine ⟨fun z => F z - C₀ - C * ‖z‖ ^ κ, ?_, ?_⟩
  · grind
  · have h := (show Tendsto (fun z : ℂ => (F z - C₀) / ‖z‖ ^ κ)
      _ (nhds C) by
        apply hnorm.congr'
        apply Eventually.of_forall
        intro z
        rw [← show F 0 = C₀ by
            simpa only [F, neg_div] using fourPointT_zero_eq_structureConstant (P := P) (X := X) (M := M) (μ := μ) (α₂ := α₂) (α₃ := α₃) γ α₁ hγ hγ2 hμ (by unfold Q; linarith) hα₂ hα₃ (by linarith) hX hM]
        grind [fourPointT, fourPointSExp, ENNReal.rpow_eq_pow]).sub (tendsto_const_nhds (x := C))
    simp at h
    rw [show {z : ℂ | z ≠ 0} = {0}ᶜ by rfl]
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := by assumption
    field_simp

end DOZZ.Proofs
