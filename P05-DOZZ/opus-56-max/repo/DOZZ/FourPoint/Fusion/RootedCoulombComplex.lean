module

public import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.FourPoint.Fusion.MovingRootFiniteness
import DOZZ.FourPoint.TaylorTimeIntegration
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The uniform inverse moments `fusion_rootedMass_inverse_moment_uniform` supply the
absolute-integrability condition in complex rooting. All insertion points are in the unit chart. -/
theorem fusion_rooted_coulomb_complex_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {N : ℕ} {α : Fin N → ℝ} {z : Fin N → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) {αinf : ℝ} (s : ℝ) (hs : s < 0) (hmfin : ∀ᵐ ω ∂P, coulombMass γ (M ω) α z αinf < ⊤) {f : ℂ → ℂ} (hf : Measurable f) (hfi : Integrable f gmcReferenceMeasure) :
    (∀ᵐ ω ∂P, Integrable f (M ω)) ∧
    Integrable (fun ω => (coulombMass γ (M ω) α z αinf ^ s).toReal *
       ∫ u, f u ∂M ω ) P ∧
    Integrable (fun u => f u *
      (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ u (M ω)) α z αinf ^ s ∂P).toReal)
      gmcReferenceMeasure ∧
     ∫ ω, (coulombMass γ (M ω) α z αinf ^ s).toReal *  ∫ u, f u ∂M ω  ∂P  =
      ∫ u, f u *
        (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ u (M ω)) α z αinf ^ s ∂P).toReal
        ∂gmcReferenceMeasure := by
  let G μ := coulombMass γ μ α z αinf ^ s
  have hG  := (fusion_measurable_coulombMass (α := α) (z := z) γ αinf).pow_const s
  obtain ⟨C, hC, hbound⟩ := fusion_rootedMass_inverse_moment_uniform      hX hγ hγ2 hM α αinf hs.le
  have hb :  ∫⁻ u, ENNReal.ofReal ‖_‖ *
       ∫⁻ ω, G _ ∂P  ∂gmcReferenceMeasure  < ⊤ := (lintegral_mono fun u => mul_le_mul' le_rfl (hbound u z hz)).trans_lt ((lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hf.norm)).trans_lt (ENNReal.mul_lt_top ((hasFiniteIntegral_iff_norm _).mp hfi.hasFiniteIntegral) hC))
  have hfM := fusion_rooted_spatial_integrable      γ hX hγ hγ2 hM hf hG (by
      filter_upwards [hmfin] with ω hω
      intro he
      rcases ENNReal.rpow_eq_zero_iff.mp he with ⟨_, hp⟩ | ⟨ht, _⟩
      · grind
      grind) hb
  exact ⟨hfM, by
      obtain ⟨hLr, hRr, her⟩ := fusion_rooted_real_integral (P := P) (X := X) (γ := γ) (M := M) (f := fun u => (f u).re) (G := G) hX hγ hγ2 hM (Complex.measurable_re.comp hf) hG (hfM.mono fun _ h => h.re) (by
          apply lt_of_le_of_lt (lintegral_mono ?_) hb
          intro u
          bound)
      obtain ⟨hLi, hRi, hei⟩ := fusion_rooted_real_integral (P := P) (X := X) (γ := γ) (M := M) (f := fun u => (f u).im) (G := G) hX hγ hγ2 hM (Complex.measurable_im.comp hf) hG (hfM.mono fun _ h => h.im) (by
          apply lt_of_le_of_lt (lintegral_mono ?_) hb
          intro u
          bound)
      let L ω := (G (M ω)).toReal *  ∫ u, f u ∂M ω 
      let R u := f u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal
      have heLr : (fun ω => (G (M ω)).toReal *  ∫ u, (f u).re ∂M ω ) =ᵐ[P]
           fun ω => (L ω).re  := by
        filter_upwards [hfM] with ω hω
        simp only [L, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact congrArg _ (integral_re hω)
      have heLi : (fun ω => (G (M ω)).toReal *  ∫ u, (f u).im ∂M ω ) =ᵐ[P]
           fun ω => (L ω).im  := by
        filter_upwards [hfM] with ω hω
        simp only [L, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact congrArg _ (integral_im hω)
      have hLint : Integrable L P := Integrable.re_im_iff.mp
        ⟨hLr.congr heLr, hLi.congr heLi⟩
      have hRint : Integrable R gmcReferenceMeasure := Integrable.re_im_iff.mp ⟨by measurability, by measurability⟩
      refine ⟨hLint, hRint, ?_⟩
      apply Complex.ext
      · exact ((integral_re hLint).symm.trans (integral_congr_ae heLr.symm)).trans ((her.trans (by
simp [R])).trans (integral_re hRint))
      · exact ((integral_im hLint).symm.trans (integral_congr_ae heLi.symm)).trans ((hei.trans (by
simp [R])).trans (integral_im hRint))⟩

end DOZZ.Proofs
