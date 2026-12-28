module

public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.FourPoint.Reflected.SourceParetoWeights
import Mathlib.Tactic
public import DOZZ.FourPoint.Dual.SourceRadialMoments
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.AnnularLower
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.FourPoint.Dual.SourceDecouplingBound
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.FourPoint.Reflected.SourceOuterMoments
public import Mathlib.Analysis.Convex.Deriv
public import DOZZ.FourPoint.ReflectedOuter.ZeroMassRelations
public import DOZZ.FourPoint.Dual.LeadingRadialMoment
public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
public import DOZZ.FourPoint.ReflectedOuter.DeletedDisk
public import DOZZ.FourPoint.ReflectedOuter.MassPerturbation
public import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.Brownian.Reflection.MassBlocks
public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.FourPoint.Dual.OuterInverseGuard

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω Λ : Type*} [MeasurableSpace Ω] {X : Ω → Distr} {α : Type*} {Xc : Ω → ℂ → ℝ → ℝ}
  {P : Measure Ω} (hc : IsCircleAverage P X Xc)
  (hm : Measurable (fun v : Ω × (ℂ × ℝ) => Xc v.1 v.2.1 v.2.2)) {γ t : ℝ} [MeasurableSpace Λ]
  [MeasurableSpace α] (α₁ : ℝ) {θlo : ℝ} {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (hγ : γ ≠ 0)
  (α₂ : ℝ) {θhi : ℝ} (p : ℝ) {N : Ω → Measure ℂ} {O : Ω → ℝ≥0∞} (α₃ : ℝ)
  (hfin : ∀ ω K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → N ω K < ⊤) {Z : Ω → Measure ℝ}
  (hZ : IsLateralGMCOf P γ Z) (hp : 0 < p) {A : Ω → α} {h ξ : ℝ} (hlo : 0 ≤ θlo) {O' : Λ → ℝ≥0∞}
  (hhi : 0 ≤ θhi) {z : ℂ} (hα₁ : α₁ < Q γ) (hA : AEMeasurable A P) (ht : 0 ≤ t)
  (hO : AEMeasurable O P) {T : ℝ≥0} (hz : ‖z‖ < ‖z‖^(1-ξ)) (hT : (T : ℝ) = -Real.log ‖z‖+h)
  (hr : Real.exp (-(T : ℝ)) ≤ ‖z‖^(1-ξ)) (hpos : ∀ᵐ ω ∂P, 0 < (O ω).toReal)
  (hiZ : IndepFun (originRadialPath Xc) Z P) (hη : Real.exp (-(T : ℝ)) < 1)
  {B : Ω → BrownianPath × BrownianPath} {Z₀ : Ω → Measure ℝ}
  (hData : IsReflectionData P γ α₁ B Z₀)
  (hlaw : P.map (fun ω => (originRadialPath Xc ω,dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ)) = (P.prod P).map (fun ω : Ω × Ω => (originRadialPath Xc ω.1, ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)), ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)* ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2)))

include hγ

/-- The actual inner kernel integral is squeezed by its radial polar mass, with both explicit
scalar factors. The bound is valid before taking any stochastic expectation. -/
theorem dual_inner_kernel_mass_squeeze {R : ℝ} (A : TwoSidedPath) (M : Measure ℂ) (hR : 0 ≤ R) (hR₁ : R < 1) (hz : 0 < ‖z‖) (hT : Real.exp (-T) < 1) (hsep : Real.exp (-T) ≤ R * ‖z‖) :
    let η := Real.exp (-T)
    let V := ∫⁻ s in Ioi T, ENNReal.ofReal
      (Real.exp (γ * (A s - (Q γ - α₁) * s))) ∂lateralProjectedGMC γ A M
    ENNReal.ofReal ((1-R) ^ (2 : ℝ) * (1-η)⁻¹ ^ (-|γ*α₂|) * ‖z‖ ^ (2 : ℝ)) * V ≤
       ∫⁻ x in {x  | 0 < ‖x‖ ∧ ‖x‖ < η},
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M  ∧
     ∫⁻ x in {x  | 0 < ‖x‖ ∧ ‖x‖ < η},
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M  ≤
      ENNReal.ofReal ((1+R) ^ (2 : ℝ) * (1-η)⁻¹ ^ |γ*α₂| * ‖z‖ ^ (2 : ℝ)) * V := by
  rw [← reflected_inner_radial_polar  ..]
  let E  := {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)}
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hb x (hx : x ∈ E) :  (1 - R) ^ (2 : ℝ) * (1 -  Real.exp (-↑T) )⁻¹ ^ (-|γ * α₂|)  * (‖z‖ ^ (2 : ℝ) * ‖x‖ ^ (-(γ * α₁))) ≤ dualFusionKernel γ α₁ α₂ α₃ z x ∧ dualFusionKernel γ α₁ α₂ α₃ z x ≤  (1 + R) ^ (2 : ℝ) * (1 -  Real.exp (-↑T) )⁻¹ ^ |γ * α₂|  * (‖z‖ ^ (2 : ℝ) * ‖x‖ ^ (-(γ * α₁))) := by
      rw [dual_kernel_eq_scaled_half (x := x) γ α₁ α₂ α₃ hγ z]
      have hh := reflected_inner_kernel_squeeze (γ := 2) R (γ * α₁ / 2) (γ * α₂ / 2) (γ * α₃ / 2) hR hR₁ (by positivity) hT hz hx.1 (hx.2.le.trans hsep) hx.2.le
      rw [show (2 : ℝ) ^ 2 / 2 = 2 by norm_num,
        show 2 * (γ * α₁ / 2) = γ * α₁ by ring,
        show 2 * (γ * α₂ / 2) = γ * α₂ by ring] at hh
      exact hh
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hE] with x hx
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    grind
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hE] with x hx
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    grind

/-- The independently reinserted dual inner mass is squeezed by the restarted radial
functional of the translated lateral projection. The chaos parameter remains `γ`. -/
theorem dual_copied_inner_mass_squeeze {R : ℝ} (A : TwoSidedPath) {N : Measure ℂ} (h0 : N {0} = 0) (hR : 0 ≤ R) (hR₁ : R < 1) (hz : 0 < ‖z‖) (hT : Real.exp (-T) < 1) (hsep : Real.exp (-T) ≤ R * ‖z‖) :
    let η := Real.exp (-T)
    let V := ∫⁻ u,  if 0 < u then ENNReal.ofReal (Real.exp
      (γ * (brownianShiftPath T (radialPositiveHalf A) (Real.toNNReal u) -
        (Q γ - α₁) * u))) else 0 
      ∂(N.map  fun x => -Real.log ‖x‖ ).map  fun s => s - (T : ℝ) 
    let β := ‖z‖ ^ (2 : ℝ) * Real.exp (γ * (A T - (Q γ - α₁) * T))
    let I := ∫⁻ x in {x  | 0 < ‖x‖ ∧ ‖x‖ < η},
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) *
        ENNReal.ofReal (reflected_global_reinsertionWeight γ A x) ∂N
    ENNReal.ofReal ((1-R) ^ (2 : ℝ) * (1-η)⁻¹ ^ (-|γ*α₂|) * β) * V ≤ I ∧
      I ≤ ENNReal.ofReal ((1+R) ^ (2 : ℝ) * (1-η)⁻¹ ^ |γ*α₂| * β) * V := by
  let W x := ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)
  have hW : Measurable W :=
    ((reflected_global_reinsertionWeight_measurable γ).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hk  :=
    (dual_kernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal
  have hU : MeasurableSet {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-(T : ℝ))} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hb := dual_inner_kernel_mass_squeeze α₁ hγ α₂ α₃ A (N.withDensity W) hR hR₁ hz hT hsep
  rw [reflected_reinserted_lateral_projection A γ h0,
    reflected_inner_polar_restart (γ := γ) ..] at hb
  dsimp only at hb ⊢
  rw [setLIntegral_withDensity_eq_setLIntegral_mul N hW hk hU] at hb
  have he c : ENNReal.ofReal (c * ‖z‖ ^ (2 : ℝ)) *
      (ENNReal.ofReal (Real.exp (γ * (A T - (Q γ - α₁) * T))) *
         ∫⁻ u,  if 0 < u then ENNReal.ofReal (Real.exp
          (γ * (brownianShiftPath T (radialPositiveHalf A) (Real.toNNReal u) -
            (Q γ - α₁) * u))) else 0 
          ∂(N.map fun x => -Real.log ‖x‖).map fun s => s - (T : ℝ) ) =
      ENNReal.ofReal (c * (‖z‖ ^ (2 : ℝ) *
        Real.exp (γ * (A T - (Q γ - α₁) * T)))) *
         ∫⁻ u,  if 0 < u then ENNReal.ofReal (Real.exp
          (γ * (brownianShiftPath T (radialPositiveHalf A) (Real.toNNReal u) -
            (Q γ - α₁) * u))) else 0 
          ∂(N.map fun x => -Real.log ‖x‖).map fun s => s - (T : ℝ)  := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul' (by positivity), mul_assoc]
  grind [Pi.mul_apply]

omit hγ

include hA in
/-- The independent radial-law/inner/outer model equals the source radial/outer/inner
model. Tonelli and product symmetry apply before converting either expectation to real. -/
theorem dual_radial_copy_lintegral_regroup [IsProbabilityMeasure P] {F : α ×  Ω × Ω  → ℝ≥0∞} (hF : Measurable F) :
     ∫⁻ v, F v ∂(P.map A).prod (P.prod P)  =
      ∫⁻ v , F (A v.1.1,(v.2,v.1.2)) ∂(P.prod P).prod P := by
  let G (v : Ω ×  Ω × Ω ) := F (A v.1,(v.2.2,v.2.1))
  have hG : AEMeasurable G (P.prod (P.prod P)) := hF.comp_aemeasurable
    (by fun_prop)
  have he := (measurePreserving_prodAssoc P P P).lintegral_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding G
  change  ∫⁻ v , F (A v.1.1,(v.2,v.1.2)) ∂(P.prod P).prod P  =
    ∫⁻ v, G v ∂P.prod _ at he
  rw [he, lintegral_prod _ hG, lintegral_prod _ hF.aemeasurable, lintegral_map' hF.lintegral_prod_right'.aemeasurable hA]
  apply lintegral_congr
  intro ω
  exact (lintegral_prod_swap   _).symm

include hfin in
/-- Reorder the actual independently reinserted kernel masses before converting their
inverse expectation to real. All parameterized masses are measurable on the lateral carrier. -/
theorem dual_copied_inverse_moment_triple [IsProbabilityMeasure P] (hA : AEMeasurable (originRadialPath Xc) P) (hN : Measurable N) (s : ℝ) {r : ℝ} :
    dualCopiedSeparatedInverseMoment P Xc N γ α₁ α₂ α₃ p z s r =
      ∫⁻ v ,
        ( ∫⁻ x in reflected_innerRegion s,
          ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
            ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc v.1.1) x) ∂N v.2 +
          ∫⁻ x in reflected_outerRegion r,
          ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
            ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc v.1.1) x) ∂N v.1.2 )^(-p)
          ∂(P.prod P).prod P := by
  let J U a ω := ∫⁻ x in U,
ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω
  have hm U hU hU0 :
      Measurable (fun v : TwoSidedPath × Ω => J U v.1 v.2) :=
    reflected_chart_parameter_mass_measurable hU hN (fun ω K hK hKU => hfin ω K hK (hKU.trans hU0)) (((dual_kernel_measurable ..).comp measurable_snd).ennreal_ofReal.mul
        (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)
  exact dual_radial_copy_lintegral_regroup hA ((((show Measurable (fun v  => J (reflected_innerRegion s) v.1 v.2) by
      apply hm _ ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
      simp).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
                                                                           ((show Measurable (fun v  => J (reflected_outerRegion r) v.1 v.2) by
      apply hm _ ((isOpen_lt continuous_const continuous_norm).inter
        (by simp))
      simp).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).pow_const _)

include hp ht

/-- Concavity controls every contraction of the added mass without using a first moment. -/
theorem dual_inverse_increment_scale_lower {A θ : ℝ} (hA : 0 < A) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ*(A^(-p)-(A+t)^(-p)) ≤ A^(-p)-(A+θ*t)^(-p) := by
  have hh := (show ConcaveOn ℝ _  fun t  => A^(-p)-(A+t)^(-p)  by
      let g t := A^(-p)-(A+t)^(-p)
      have hd t (ht : t ∈ Ici 0) : HasDerivAt g (p*(A+t)^(-p-1)) t := by
        have ht0 : 0 ≤ t := ht
        have hh := (Real.hasDerivAt_rpow_const (x := A+t) (p := -p)
          (Or.inl (by positivity))).comp t ((hasDerivAt_id t).const_add A)
        have hh' := hh.const_sub (A^(-p))
        grind
      have hm : AntitoneOn (deriv g) (interior (Ici 0)) := by
        intro x hx y hy hxy
        have hx0  := interior_subset hx
        have hy0  := interior_subset hy
        rw [(hd x hx0).deriv, (hd y hy0).deriv]
        grind [mul_le_mul_of_nonneg_left, Real.rpow_le_rpow_of_nonpos]
      exact hm.concaveOn_of_deriv (convex_Ici 0)
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
        fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt).2
     le_rfl   ht 
    (sub_nonneg.mpr hθ1) hθ (by simp)
  simp_all

/-- A relative kernel factor changes the signed inverse increment by at most the same
relative factor times the unscaled loss. This avoids using the divergent inner first moment. -/
theorem dual_negative_increment_relative_scale {A θ : ℝ} (hA : 0 < A) (hθ : 0 ≤ θ) :
    |((A+θ*t)^(-p)-A^(-p))-((A+t)^(-p)-A^(-p))| ≤
      |θ-1| *(A^(-p)-(A+t)^(-p)) := by
  by_cases hθ1 : θ ≤ 1
  · have hlow := dual_inverse_increment_scale_lower p hp ht hA hθ hθ1
    have hmono : _ ≤ (A+θ*t)^(-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add le_rfl (mul_le_of_le_one_left ht hθ1)) (neg_nonpos.mpr hp.le)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have hθpos  := lt_of_lt_of_le zero_lt_one (le_of_not_ge hθ1)
    have hlow := dual_inverse_increment_scale_lower p hp (mul_nonneg hθ ht) hA (by positivity) ((div_le_one hθpos).mpr (le_of_not_ge hθ1))
    rw [show  1/θ *(θ*t) = t by field_simp] at hlow
    have hscaled := mul_le_mul_of_nonneg_left hlow hθpos.le
    have hm : (A+θ*t)^(-p) ≤ _ :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add le_rfl (le_mul_of_one_le_left ht (le_of_not_ge hθ1))) (neg_nonpos.mpr hp.le)
    rw [show θ*(1/θ*(A^(-p)-(A+θ*t)^(-p))) = A^(-p)-(A+θ*t)^(-p) by field_simp] at hscaled
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith

include hlo hhi

/-- The literal inner-kernel squeeze gives a relative error in the signed increment,
controlled by the unscaled inverse-power loss. -/
theorem dual_negative_increment_kernel_squeeze {A u : ℝ} (hA : 0 < A) (hu : θlo*t ≤ u) (hv : u ≤ θhi*t) :
    |((A+u)^(-p)-A^(-p))-((A+t)^(-p)-A^(-p))| ≤
      max |θlo-1| |θhi-1| * (A^(-p)-(A+t)^(-p)) := by
  have hLoss : 0 ≤ _-(A+t)^(-p) := sub_nonneg.mpr
    (Real.rpow_le_rpow_of_nonpos hA (by linarith) (neg_nonpos.mpr hp.le))
  have hLower : (A+θhi*t)^(-p)-A^(-p) ≤ (A+u)^(-p)-A^(-p) := by
    simpa using dual_negative_increment_antitone hA zero_le_one hp.le ((mul_nonneg hlo ht).trans hu) hv
  have hUpper : (A+u)^(-p)-A^(-p) ≤ (A+θlo*t)^(-p)-A^(-p) := by
    simpa using dual_negative_increment_antitone hA zero_le_one hp.le (by positivity) hu
  have hLo := (dual_negative_increment_relative_scale p hp ht hA hlo).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ |θhi-1|) hLoss)
  have hHi := (dual_negative_increment_relative_scale p hp ht hA hhi).trans
    (mul_le_mul_of_nonneg_right (le_max_right |θlo-1| _) hLoss)
  grind

omit ht

/-- Integrate a kernel squeeze using only the retained inverse moment. The two inner
masses can depend on the entire sample; no independence or inner first moment is needed. -/
theorem dual_negative_increment_kernel_integral {A t u : Ω → ℝ} (hA : ∀ᵐ ω ∂P, 0 < A ω) (ht : ∀ᵐ ω ∂P, 0 ≤ t ω) (hsqueeze : ∀ᵐ ω ∂P, θlo*t ω ≤ u ω ∧ u ω ≤ θhi*t ω) (hAm : AEMeasurable A P) (htm : AEMeasurable t P) (hum : AEMeasurable u P) (hInv : Integrable (fun ω =>  A ω ^(-p)) P) :
    |(∫ ω, (A ω+u ω)^(-p)- A ω ^(-p) ∂P)-
      (∫ ω, (A ω+t ω)^(-p)- A ω ^(-p) ∂P)| ≤
      max |θlo-1| |θhi-1| *  ∫ ω,  A ω ^(-p)-(A ω+t ω)^(-p) ∂P  := by
  have hInt (v : Ω → ℝ) (hv : ∀ᵐ ω ∂P, 0 ≤ v ω) (hvm : AEMeasurable v P) :
      Integrable (fun ω => (A ω+v ω)^(-p)- A ω ^(-p)) P := by
    apply hInv.mono' (by fun_prop)
    filter_upwards [hA, hv] with ω hAω hvω
    exact dual_negative_increment_abs_le hp.le hAω hvω
  have hit := hInt t ht htm
  rw [← integral_sub (hInt u (by
              filter_upwards [ht, hsqueeze] with ω htω hs
              exact (mul_nonneg hlo htω).trans hs.1) hum) hit]
  simpa only [Real.norm_eq_abs, integral_const_mul] using  norm_integral_le_of_norm_le
                                                  (f := fun ω =>  (A ω+u ω)^(-p)- A ω ^(-p) -((A ω+t ω)^(-p)- A ω ^(-p)))
                                                  ((show Integrable _ P by
      convert hit.neg using 1
      aesop).const_mul _) (by
                                                    filter_upwards [hA, ht, hsqueeze] with ω hAω htω hs
                                                    apply dual_negative_increment_kernel_squeeze <;> grind)

/-- A finite polar comparison proves finiteness of the squeezed kernel mass and controls
its signed increment without a first moment of either inner mass. -/
theorem dual_ennreal_kernel_increment_error {I V : ℝ≥0∞} {A β : ℝ} (hA : 0 < A) (hβ : 0 ≤ β) (hV : V ≠ ⊤) (hs : ENNReal.ofReal (θlo*β)*V ≤ I ∧
      I ≤ ENNReal.ofReal (θhi*β)*V) :
    I ≠ ⊤ ∧
    |((A+I.toReal)^(-p)-A^(-p))-((A+β*V.toReal)^(-p)-A^(-p))| ≤
      max |θlo-1| |θhi-1| * (A^(-p)-(A+β*V.toReal)^(-p)) := by
  have hI  := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV) hs.2
  have hl : θlo*(β*V.toReal) ≤ I.toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hlo hβ), mul_assoc] using
      ENNReal.toReal_mono hI hs.1
  have hh : I.toReal ≤ θhi*(β*V.toReal) := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hhi hβ), mul_assoc] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV) hs.2
  grind [dual_negative_increment_kernel_squeeze, mul_nonneg, ENNReal.toReal_nonneg]

include hO hpos

/-- The finite retained inverse expectation controls the actual copied inverse expectation.
Every extended-to-real conversion is justified by finite masses and finite inverse integrals. -/
theorem dual_ennreal_kernel_inverse_expectation_error {I V : Ω → ℝ≥0∞} {β : Ω → ℝ} (hI : AEMeasurable I P) (hV : AEMeasurable V P) (hβ : AEMeasurable β P) (hβpos : ∀ᵐ ω ∂P, 0 ≤ β ω) (hVfin : ∀ᵐ ω ∂P, V ω ≠ ⊤) (hInv :  ∫⁻ ω, O ω^(-p) ∂P  ≠ ⊤) (hs : ∀ᵐ ω ∂P, ENNReal.ofReal (θlo*β ω)*V ω ≤ I ω ∧
      I ω ≤ ENNReal.ofReal (θhi*β ω)*V ω) :
    |(∫⁻ ω, (O ω+I ω)^(-p) ∂P).toReal-(∫⁻ ω, O ω^(-p) ∂P).toReal-
      (∫ ω, ((O ω).toReal+β ω*(V ω).toReal)^(-p)-(O ω).toReal^(-p) ∂P)| ≤
      max |θlo-1| |θhi-1| *
         ∫ ω, (O ω).toReal^(-p)-((O ω).toReal+β ω*(V ω).toReal)^(-p) ∂P  := by
  have hIfin : ∀ᵐ ω ∂P, I ω ≠ ⊤ := by
    filter_upwards [hpos, hβpos, hVfin, hs] with ω hOω hβω hVω hsω
    exact (dual_ennreal_kernel_increment_error   p hp hlo hhi hOω hβω hVω hsω).1
  have hOfin : ∀ᵐ ω ∂P, O ω ≠ ⊤ := by
    filter_upwards [hpos] with ω hω
    intro he
    simp_all
  have hreal : (fun ω => ((O ω+I ω)^(-p)).toReal) =ᵐ[P]
       fun ω => ((O ω).toReal+(I ω).toReal)^(-p)  := by
    filter_upwards [hOfin, hIfin] with ω hOω hIω
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_add hOω hIω]
  have hK :  ∫⁻ ω, (O ω+I ω)^(-p) ∂P  ≠ ⊤ := by
    apply ne_top_of_le_ne_top hInv
    apply lintegral_mono
    intro ω
    change _^_ ≤ O ω^(-p)
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow le_self_add hp.le)
  have hmK := (hO.add hI).pow_const (-p)
  have hmO := hO.pow_const (-p)
  have hiO : Integrable (fun ω => (O ω).toReal^(-p)) P := by
    simpa only [ENNReal.toReal_rpow] using integrable_toReal_of_lintegral_ne_top hmO hInv
  have hb := dual_negative_increment_kernel_integral  (θlo := θlo) (θhi := θhi) (t := fun ω => β ω*(V ω).toReal) p hp hlo hhi hpos (by filter_upwards [hβpos] with ω hω; positivity) (by
      filter_upwards [hs, hIfin, hVfin, hβpos] with ω hsω hIω hVω hβω
      constructor
      · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hlo hβω), mul_assoc] using
          ENNReal.toReal_mono hIω hsω.1
      · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hhi hβω), mul_assoc] using
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVω) hsω.2) hO.ennreal_toReal (hβ.mul hV.ennreal_toReal) hI.ennreal_toReal hiO
  rw [integral_sub ((integrable_toReal_of_lintegral_ne_top hmK hK).congr hreal) hiO, show  ∫ ω, ((O ω).toReal+(I ω).toReal)^(-p) ∂P  =
      (∫⁻ ω, (O ω+I ω)^(-p) ∂P).toReal by
      rw [← integral_congr_ae hreal]
      exact integral_toReal hmK (ae_lt_top' hmK hK), show  ∫ ω, (O ω).toReal^(-p) ∂P  = (∫⁻ ω, O ω^(-p) ∂P).toReal by simpa only [ENNReal.toReal_rpow] using integral_toReal hmO (ae_lt_top' hmO hInv)] at hb
  assumption

omit hp hlo hhi

include hA

/-- The copied exterior inherits positive real mass and its integrable inverse power
from the actual source exterior, with exact expectation equality. -/
theorem dual_joint_law_outer_inverse_data {R : Measure Λ} {A' : Λ → α} (hA' : AEMeasurable A' R) (hO' : AEMeasurable O' R) (hlaw : P.map (fun ω => (A ω,O ω)) = R.map  fun ω => (A' ω,O' ω) ) (hInv : Integrable (fun ω => (O ω).toReal^(-p)) P) :
    (∀ᵐ ω ∂R, 0 < (O' ω).toReal) ∧
    Integrable (fun ω => (O' ω).toReal^(-p)) R ∧
     ∫ ω, (O ω).toReal^(-p) ∂P  = ∫ ω, (O' ω).toReal^(-p) ∂R := by
  have hpair := hA.prodMk hO
  have hpair' := hA'.prodMk hO'
  have hs : MeasurableSet {v : α × ℝ≥0∞ | 0 < v.2.toReal} :=
    measurableSet_lt measurable_const measurable_snd.ennreal_toReal
  have hp := (ae_map_iff hpair hs).mpr hpos
  rw [hlaw] at hp
  have hHm : Measurable (fun v => v.2.toReal^(-p) : α × ℝ≥0∞ → ℝ) := measurable_snd.ennreal_toReal.pow_const _
  have hi  :=
    (integrable_map_measure hHm.aestronglyMeasurable hpair).mpr hInv
  rw [hlaw] at hi
  refine ⟨(ae_map_iff hpair' hs).mp hp, (integrable_map_measure hHm.aestronglyMeasurable hpair').mp hi, ?_⟩
  simp_all [← integral_map hpair hHm.aestronglyMeasurable, ← integral_map hpair' hHm.aestronglyMeasurable]

omit hpos

/-- The extended-valued retained inverse expectation is preserved before real conversion. -/
theorem dual_joint_law_outer_inverse_lintegral {R : Measure Λ} {A' : Λ → α} (hA' : AEMeasurable A' R) (hO' : AEMeasurable O' R) (hlaw : P.map (fun ω => (A ω,O ω)) = R.map  fun ω => (A' ω,O' ω) ) :
     ∫⁻ ω, O ω^(-p) ∂P  = ∫⁻ ω, O' ω^(-p) ∂R := by
  let H (v : α × ℝ≥0∞) := v.2^(-p)
  have hH : Measurable H := measurable_snd.pow_const _
  rw [← lintegral_map' hH.aemeasurable (hA.prodMk hO),
    ← lintegral_map' hH.aemeasurable (hA'.prodMk hO'), hlaw]

omit hA hO

include hγ hT hη in
/-- The copied plane carrier's projection is the original lateral source. This identifies
the actual kernel bounds simultaneously for every copied radial path. -/
theorem dual_source_copied_inner_kernel_squeeze {R : ℝ} {A : Ω → TwoSidedPath} (heN : N =ᵐ[P]  fun ω => (M ω).withDensity (lateralRadialWeight γ (A ω)) ) (heZ : Z =ᵐ[P]  fun ω => lateralProjectedGMC γ (A ω) (M ω) ) (hz : z ≠ 0) (hR : 0 ≤ R) (hR₁ : R < 1) (hsep : Real.exp (-T) ≤ R*‖z‖) :
    ∀ᵐ ω ∂P, ∀ a ,
      let η := Real.exp (-T)
      let V := ∫⁻ u,  if 0 < u then ENNReal.ofReal (Real.exp
        (γ*(brownianShiftPath T (radialPositiveHalf a) (Real.toNNReal u)-(Q γ-α₁)*u))) else 0 
        ∂(Z ω).map  fun s => s-(T : ℝ) 
      let β := dualPathRadialScale γ (Q γ-α₁) h z a
      let I := ∫⁻ x in reflected_innerRegion η,
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
          ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω
      ENNReal.ofReal ((1-R)^(2 : ℝ)*(1-η)⁻¹^(-|γ*α₂|)*β)*V ≤ I ∧
        I ≤ ENNReal.ofReal ((1+R)^(2 : ℝ)*(1-η)⁻¹^|γ*α₂| *β)*V := by
  filter_upwards [reflected_removed_carrier_projection γ heN, heZ] with ω hNω hZω a
  have hb := dual_copied_inner_mass_squeeze α₁ hγ α₂ α₃ a hNω.1 hR hR₁ (norm_pos_iff.mpr hz) hη hsep
  rw [hNω.2, ← hZω] at hb
  rw [show dualPathRadialScale γ _ h z a =
      ‖z‖^(2 : ℝ)*Real.exp (γ*(a T-(Q γ-α₁)*T)) by
      have he := dual_radial_scale_eq_restart γ (Q γ-α₁) (fun _ _ => a) h hz ()
      aesop]
  assumption

/-- Finiteness of the reference inner mass transfers to the actual copied polar integral
through its joint exterior law. -/
theorem dual_copied_joint_law_finite {ζ : Type*} [MeasurableSpace ζ] {R : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {Y : Ω → ζ} (hY : AEMeasurable Y P) {V : Ω × Ω → ℝ≥0∞} (hV : AEMeasurable V (P.prod P)) {J : Λ → ℝ≥0∞} (hJ : AEMeasurable J R) (hLaw : (P.prod P).map (fun ω => (Y ω.1,V ω)) = (P.map Y).prod (R.map J)) (hfinite : ∀ᵐ ω ∂R, J ω ≠ ⊤) : ∀ᵐ ω ∂P.prod P, V ω ≠ ⊤ := by
  have hset : MeasurableSet {v : ζ × ℝ≥0∞ | v.2 ≠ ⊤} :=
    (measurable_snd (measurableSet_singleton ⊤)).compl
  have hm := (ae_map_iff (hY.comp_fst.prodMk hJ.comp_snd) hset).mpr (measurePreserving_snd.quasiMeasurePreserving.ae hfinite)
  rw [dual_independent_copy_map_law hY hJ, ← hLaw] at hm
  exact (ae_map_iff (hY.comp_fst.prodMk hV) hset).mp hm

include hfin hT hc hm hM hZ hα₁ hz hr hiZ hData hlaw

/-- The copied exterior/path model has a finite actual polar mass by the source joint law. -/
theorem dual_source_copied_polar_finite_ae (hX : IsEquatorGFF P X) (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) (hγ : 0 < γ) (hγ₂ : γ < 2) (hNm : Measurable N) (hz0 : z ≠ 0) :
    ∀ᵐ ω  ∂(P.prod P).prod P,  ∫⁻ t,
       if 0 < t then ENNReal.ofReal (Real.exp (γ*
        (brownianShiftPath T (radialPositiveHalf (originRadialPath Xc ω.1.1))
          (Real.toNNReal t)-(Q γ-α₁)*t))) else 0 
        ∂(Z ω.2).map (fun s => s-(T : ℝ))  ≠ ⊤ := by
  let _  := hX.1
  let A := originRadialPath Xc
  let U := reflected_outerRegion (‖z‖^(1-ξ))
  have hA := originRadialPath_aemeasurable    hc hcont
  exact (dual_path_outer_polar_finite_transport (P := P) (S := P) (A := A) (Z :=  fun ω => (Z ω).map fun s : ℝ => s-(T : ℝ) ) γ hA hA.comp_fst ((dual_outerMass_measure_measurable ..).comp_aemeasurable
(equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM)) ((reflected_chart_parameter_mass_measurable (U := U) (N := N) ((isOpen_lt continuous_const continuous_norm).inter (by simp)) hNm (by
                                               intro ω K hK hKU
                                               apply hfin ω K hK
                                               intro x hx hx0
                                               exact (hKU hx).2 (by grind)) (((dual_kernel_measurable ..).comp measurable_snd).ennreal_ofReal.mul
                                               (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)).comp_aemeasurable (hA.comp_fst.prodMk measurable_snd.aemeasurable)) ((Measure.measurable_map _ (measurable_id.sub_const _)).comp_aemeasurable hZ.2.2.2.1) (by
      filter_upwards [hZ.2.2.2.2.1] with ω hω a b
      rw [Measure.map_apply (by fun_prop)
        measurableSet_Icc, show (fun s : ℝ => s-(T : ℝ)) ⁻¹' Icc a b = Icc (a+T) (b+T) by simp]
      grind) hlaw T).mp (by
      let _  := hX.1
      have hA := originRadialPath_aemeasurable (P := P) (X := X) (Xc := Xc) hc hcont
      let _ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
      let D ω := brownianShiftPath T (radialPositiveHalf (originRadialPath Xc ω))
      have hs : Measurable  fun a => brownianShiftPath T (radialPositiveHalf a)  :=
        continuous_brownianShiftPath.measurable.comp
          (measurable_const.prodMk continuous_radialPositiveHalf.measurable)
      exact dual_copied_joint_law_finite (P := P) (((((hc.2.1 0 _).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp).prodMk
                    ((dual_outerMass_measure_measurable γ α₁ z α₂ α₃ ξ).comp_aemeasurable
                     (equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM)).ennreal_toReal ) (dual_translated_polar_mass_aemeasurable (P := P) (D := D) (Z := Z) γ _ T (hs.comp_aemeasurable hA) hZ (hiZ.comp₀ hA hZ.2.2.2.1 hs.aemeasurable measurable_id.aemeasurable)) ((measurable_fst.aemeasurable.const_mul γ).exp.ennreal_ofReal.mul
                                                              (actual_cut_mass_joint_aemeasurable (P := P) (B := B) (Z := Z₀) γ (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1)) (dual_source_restart_outer_williams_law (P := P) (X := X) (Xc := Xc) (γ := γ) (M := M) (h := h) (ξ := ξ) (T := T) (Z := Z) (B := B) (Z₀ := Z₀) α₁ hγ α₂ hγ₂ α₃ hX z hα₁ hM hz hc hm hcont hz0 hT hr hZ hiZ hData) (by
          let _ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
          filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
            (reflected_reflection_mass_positive_finite_ae (P := P) (α := α₁) (B := B) (Z := Z₀) γ hγ hγ₂ hα₁ hData)] with q hq
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ne_top_of_le_ne_top hq.2.ne (twoSidedReflectionCutMass_le_mass B Z₀ q.2 γ q.1))))

include hp hη

/-- All measurability, positivity, inverse integrability and polar finiteness inputs to the
copied-kernel relative error are discharged on the supplied source and common plane carrier. -/
theorem dual_source_copied_kernel_inverse_bound (hX : IsEquatorGFF P X) (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) (hγ : 0 < γ) (hγ₂ : γ < 2) (hNm : Measurable N) (heN : N =ᵐ[P]  fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω)) ) (heZ : Z =ᵐ[P]  fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω) ) (hh : 0 < h) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hznorm : ‖z‖ ≤ 1) :
    let A := originRadialPath Xc
    let η := Real.exp (-T)
    let R := Real.exp (-h)
    let θlo := (1-R)^(2 : ℝ)*(1-η)⁻¹^(-|γ*α₂|)
    let θhi := (1+R)^(2 : ℝ)*(1-η)⁻¹^|γ*α₂|
    let O := fun v  => ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)),
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ (A v.1) x) ∂N v.2
    let D := ∫ v ,
      ((O v.1).toReal+dualPathRadialScale γ (Q γ-α₁) h z (A v.1.1)*
        (∫⁻ t,  if 0 < t then ENNReal.ofReal (Real.exp (γ*
          (brownianShiftPath T (radialPositiveHalf (A v.1.1)) (Real.toNNReal t)-(Q γ-α₁)*t))) else 0 
            ∂(Z v.2).map  fun s => s-(T : ℝ) ).toReal)^(-p)-(O v.1).toReal^(-p)
        ∂(P.prod P).prod P
    |(dualCopiedSeparatedInverseMoment P Xc N γ α₁ α₂ α₃ p z η (‖z‖^(1-ξ))).toReal-
      (∫⁻ ω, dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-p) ∂P).toReal-D| ≤
      max |θlo-1| |θhi-1| *  -D  := by
  let _  := hX.1
  let A := originRadialPath Xc
  let η := Real.exp (-(T : ℝ))
  let R := Real.exp (-h)
  let θlo := (1-R)^(2 : ℝ)*(1-η)⁻¹^(-|γ*α₂|)
  let θhi := (1+R)^(2 : ℝ)*(1-η)⁻¹^|γ*α₂|
  let J U (a : TwoSidedPath) ω := ∫⁻ x in U,
ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω
  let O₀ ω := dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ
  let O := fun v : Ω × Ω => J (reflected_outerRegion (‖z‖^(1-ξ))) (A v.1) v.2
  let I := fun v : (Ω × Ω) × Ω => J (reflected_innerRegion η) (A v.1.1) v.2
  let β := fun v : (Ω × Ω) × Ω => dualPathRadialScale γ (Q γ-α₁) h z (A v.1.1)
  let V := fun v : (Ω × Ω) × Ω => ∫⁻ t,
    (if 0 < t then ENNReal.ofReal (Real.exp (γ*
      (brownianShiftPath T (radialPositiveHalf (A v.1.1)) (Real.toNNReal t)-(Q γ-α₁)*t))) else 0)
        ∂(Z v.2).map fun s => s-(T : ℝ)
  let QP := (P.prod P).prod P
  have hA := originRadialPath_aemeasurable (P := P) (X := X) (Xc := Xc) hc hcont
  have hmRegion U hU hU0 :
      Measurable (fun v : TwoSidedPath × Ω => J U v.1 v.2) :=
    reflected_chart_parameter_mass_measurable (U := U) (N := N) hU hNm (fun ω K hK hKU => hfin ω K hK (hKU.trans hU0)) (((dual_kernel_measurable ..).comp measurable_snd).ennreal_ofReal.mul
        (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)
  have hi : Measurable (fun v : TwoSidedPath × Ω => J (reflected_innerRegion η) v.1 v.2) := by
    apply hmRegion _ ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
    simp
  have hOm : AEMeasurable O (P.prod P) :=
    (show Measurable (fun v : TwoSidedPath × Ω => J (reflected_outerRegion (‖z‖^(1-ξ))) v.1 v.2) by
      apply hmRegion _ ((isOpen_lt continuous_const continuous_norm).inter
        (by simp))
      simp).comp_aemeasurable (hA.comp_fst.prodMk measurable_snd.aemeasurable)
  have hO₀m : AEMeasurable O₀ P := (dual_outerMass_measure_measurable γ α₁ z α₂ α₃ ξ).comp_aemeasurable
    (equatorGFF_GMC_aemeasurable     hX hγ hγ₂ hM)
  have hrnorm : ‖z‖^(1-ξ) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (norm_nonneg z) hznorm
      (sub_nonneg.mpr hξ1.le)
  obtain ⟨C, _, hC⟩ := dual_outerMass_inverse_moment_uniform (P := P) (X := X) (γ := γ) (M := M) (q := p) hX hγ hγ₂ hM α₁ α₂ α₃ hp.le
  have hInv₀ : (∫⁻ ω, O₀ ω^(-p) ∂P) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hC z ξ hznorm hrnorm)
  have hInvEq := dual_joint_law_outer_inverse_lintegral (P := P) (A := A) (O := O₀) (O' := O) p hA hO₀m hA.comp_fst hOm hlaw
  let ZT ω := (Z ω).map fun s : ℝ => s-(T : ℝ)
  have hZT : AEMeasurable ZT P := (Measure.measurable_map _ (measurable_id.sub_const _)).comp_aemeasurable hZ.2.2.2.1
  have hZTfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, ZT ω (Icc a b) < ⊤ := by
    filter_upwards [hZ.2.2.2.2.1] with ω hω a b
    have he : (fun s : ℝ => s-(T : ℝ)) ⁻¹' Icc a b = Icc (a+T) (b+T) := by
      simp
    change (Z ω).map _ _ < ⊤
    rw [Measure.map_apply (by fun_prop)
      measurableSet_Icc, he]
    grind
  have hDm : Measurable (fun a : TwoSidedPath => brownianShiftPath T (radialPositiveHalf a)) :=
    continuous_brownianShiftPath.measurable.comp
      (measurable_const.prodMk continuous_radialPositiveHalf.measurable)
  have hR0 : 0 ≤ R := (Real.exp_pos _).le
  have hR1 : R < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hb := dual_ennreal_kernel_inverse_expectation_error (P := QP) (I := I) (V := V) (β := β) (θlo := θlo) (θhi := θhi) p hp (by positivity) (by positivity) hOm.comp_fst (measurePreserving_fst.quasiMeasurePreserving.ae (dual_joint_law_outer_inverse_data (P := P) (A := A) (O := O₀) (O' := O) p hA hO₀m ((dual_source_outerMass_positive_finite_ae (P := P) (X := X) (M := M) (α₂ := α₂) (α₃ := α₃) γ α₁ z hX hγ hγ₂ hM ξ hα₁ hα₂ hα₃ hz0 hz1 hznorm hrnorm).mono
                                                                                                                                                                                                                                                                               fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne) hA.comp_fst hOm hlaw (by
                                                                                                                                                                                                                                               have ht := (dual_radial_scale_real_expectation (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (h := h) (ξ := ξ) (z := z) (Q γ-α₁) hX hγ hγ₂ hM hc 0 α₁ α₂ α₃ p hh.le hξ hξ1 hp.le hz0 hznorm).1
                                                                                                                                                                                                                                               simpa using ht)).1) (hi.comp_aemeasurable
 (hA.comp_fst.comp_fst.prodMk measurable_snd.aemeasurable)) (by
      have hZTp : AEMeasurable _ QP := hZT.comp_snd
      have ht := (reflected_measurable_inwardPolarMassCode γ (Q γ-α₁)).comp_aemeasurable
        ((hDm.comp_aemeasurable hA.comp_fst.comp_fst).prodMk hZTp)
      apply ht.congr
      filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hZTfin] with v hv
      apply reflected_inwardPolarMassCode_eq <;> assumption) ((dual_path_radial_scale_measurable γ _ h z).comp_aemeasurable hA.comp_fst.comp_fst) (ae_of_all _ fun v => (Real.exp_pos _).le) (dual_source_copied_polar_finite_ae (P := P) (X := X) (Xc := Xc) (γ := γ) (M := M) (N := N) (Z := Z) (ξ := ξ) (h := h) (z := z) (T := T) (B := B) (Z₀ := Z₀) hc hm α₁ hM α₂ α₃ hfin hZ hα₁ hz hT hr hiZ hData hlaw hX hcont hγ hγ₂ hNm hz0) (by
      rw [lintegral_prod _ (hOm.comp_fst.pow_const _)]
      simp_all) (by
      have ht := dual_source_copied_inner_kernel_squeeze (P := P) (γ := γ) (h := h) (R := R) (A := A) (M := M) (N := N) (Z := Z) (z := z) (T := T) α₁ hγ.ne' α₂ α₃ hT hη heN heZ hz0 hR0 hR1 (show η = R*‖z‖ by
          simp [η, R, hT, Real.exp_add, Real.exp_log (norm_pos_iff.mpr hz0)]).le
      filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae ht] with v hv
      exact hv _)
  rw [← show dualCopiedSeparatedInverseMoment .. =
      ∫⁻ v , (O v.1+I v)^(-p) ∂QP by
      rw [dual_copied_inverse_moment_triple (P := P) (Xc := Xc) (N := N) (γ := γ) (z := z) α₁ α₂ p α₃ hfin hA hNm η]
      apply lintegral_congr
      intro v
      exact congrArg (fun a  => a^(-p)) (by ring), show (∫⁻ v , O v.1^(-p) ∂QP) = ∫⁻ ω, O₀ ω^(-p) ∂P by
      rw [lintegral_prod _ (hOm.comp_fst.pow_const _)]
      simp
      exact hInvEq.symm] at hb
  grind [integral_neg]

end DOZZ.Proofs
