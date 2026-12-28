module

public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.FourPoint.Reflected.Normalization
import Mathlib.Tactic
public import DOZZ.Brownian.Reflection.MomentAssembly
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.AnnularLower
public import DOZZ.FourPoint.Reflected.ChargeShift
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
import DOZZ.FourPoint.Reflected.FreezingInput
import DOZZ.FourPoint.Reflected.OuterMassLimit
public import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.FourPoint.Reflected.SourceRadialMoments
public import Mathlib.MeasureTheory.Integral.Prod
public import DOZZ.FourPoint.Reflected.SourceParetoWeights
public import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.FourPoint.Reflected.LeadingRadialMoment
public import DOZZ.FourPoint.Reflected.ParetoIncrement
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.FourPoint.Reflected.MaximumParetoLaw
public import DOZZ.Brownian.Williams.MaximumGeometry
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω Λ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} [MeasurableSpace Λ]
  (hX : IsEquatorGFF P X) {R : Measure Λ} {γ : ℝ} [IsProbabilityMeasure R] {M : Ω → Measure ℂ}
  (hγ : 0 < γ) (hγ₂ : γ < 2) (hM : IsGMCOf P X γ M) {Xc : Ω → ℂ → ℝ → ℝ}
  (hc : IsCircleAverage P X Xc) {p α₁ : ℝ} (H : ℝ) {α₂ α₃ ξ h : ℝ} (hp : 0 < p) (hα₁ : α₁ < Q γ)
  (hreflect : Q γ-α₁ < γ/2) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {B₀ : Measure BrownianPath}
  (hh : 0 ≤ h) (hB₀ : IsBrownianReal (fun t p => p t) B₀) (hξ₁ : ξ < 1) (hξ : 0 < ξ)
  {B : Ω → BrownianPath × BrownianPath} (hs : 2*Q γ+γ/2 < α₁+α₂+α₃) {Z : Ω → Measure ℝ}
  (hξ1 : ξ < 1) [SFinite B₀] (hData : IsReflectionData P γ α₁ B Z) {z : ℂ} (hz0 : z ≠ 0)
  (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1)

include hγ hγ₂

/-- The last-cut moment converges to the literal source reflection moment. -/
theorem reflected_cut_moment_tendsto {α : ℝ} (hα : α < Q γ) (hreflect : Q γ - α < γ / 2) (hData : IsReflectionData P γ α B Z) :
    Tendsto (fun H  =>
      (∫⁻ ω,  twoSidedReflectionCutMass γ H B Z ω  ^  reflectionExponent γ α  ∂P).toReal)
      atTop (nhds (reflectionBarR P γ α B Z)) := by
  have ha : reflectionExponent γ α ∈ Set.Ioo (0 : ℝ) 1 := by
      unfold reflectionExponent
      constructor
      · positivity
      bound
  have hbulk : 1 < 4 / γ ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
    nlinarith only [hγ, hγ₂]
  obtain ⟨C, -, hb⟩ := reflectionMass_lastCut_bound hγ hγ₂ _ hData.2.1 isCompact_singleton isCompact_singleton (by
      intro ν hνmem
      have he  := mem_singleton_iff.mp hνmem
      subst ν
      exact ⟨sub_pos.mpr hα, hData.1⟩) (fun _ _ => hData.2.2) (by
      intro p hpmem
      have he : p = reflectionExponent γ α := mem_singleton_iff.mp hpmem
      grind)
  have ht : Tendsto (fun H : ℝ => C * Real.exp (-γ * H)) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hγ)).const_mul C
  have hdiff : Tendsto (fun H : ℝ => reflectionBarR P γ α B Z -
      (∫⁻ ω, (twoSidedReflectionCutMass γ H B Z ω) ^ (reflectionExponent γ α) ∂P).toReal)
      atTop (nhds 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
      exact (hb _ (mem_singleton _) _ (mem_singleton _) H hH).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
      exact (hb _ (mem_singleton _) _ (mem_singleton _) H hH).2
    assumption
  have hlimit := (tendsto_const_nhds (x := reflectionBarR P γ α B Z)).sub hdiff
  grind

include hX hM hα₁ hh hξ₁ hξ

/-- The actual first-order expectation is negligible at the reflected leading scale. -/
theorem reflected_first_order_radial_error_littleO (hXc : IsCircleAverage P X Xc) (hreflect : Q γ - α₁ < γ / 2) (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) :
    IsComplexLittleOAtZero (γ * (Q γ - α₁))  fun z =>
      (∫⁻ ω, ENNReal.ofReal (Real.exp
        (γ * Xc ω 0 (-Real.log ‖z‖ + h) - γ * (Q γ - α₁) * (-Real.log ‖z‖ + h) -
          γ ^ 2 / 2 *  -Real.log ‖z‖ )) *
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^
          (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1)) ∂P).toReal  := by
  obtain ⟨C, hC, hb⟩ :=  show ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℂ in nhdsWithin 0 {z : ℂ | z ≠ 0},  ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * Xc ω 0 (-Real.log ‖z‖ + h) - γ * (Q γ - α₁) * (-Real.log ‖z‖ + h) - γ ^ 2 / 2 *  -Real.log ‖z‖ )) * gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1)) ∂P  ≤ ENNReal.ofReal (C * ‖z‖ ^ (γ * (Q γ - α₁) + (1 - ξ) * ((α₁ + γ / 2 - Q γ) ^ 2 / 2))) by
      let ν := Q γ - α₁
      let κ := γ * ν
      let δ := (α₁ + γ / 2 - Q γ) ^ 2 / 2
      obtain ⟨C₀, ε₀, hC₀, hε₀, hb⟩ :=  show ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ (z : ℂ) (ξ : ℝ), 0 < ‖z‖ ^ (1 - ξ) → ‖z‖ ^ (1 - ξ) < ε₀ → ‖z‖ ≤ ‖z‖ ^ (1 - ξ) / 2 →  ∫⁻ ω, gammaHalfOuterMass γ (α₁ + γ) α₂ α₃ (M ω) z ξ ^ (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1)) ∂P  ≤ ENNReal.ofReal (C * (‖z‖ ^ (1 - ξ)) ^ ((α₁ + γ / 2 - Q γ) ^ 2 / 2)) by
          let q := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1
          have hq  := (reflected_freezing_margins hγ hα₁ hreflect hs).2.1
          obtain ⟨C₀, ε₀, hC₀, hε₀, hb⟩ := reflected_freezing_local_input hγ hγ₂ hα₁ hreflect hX hs hM
          let c  := (1 / 2) ^ (γ ^ 2 / 2) * (2 : ℝ) ^ (-|γ * α₂|)
          have hc : 0 < c := by positivity
          refine ⟨c ^ (-q) * C₀, ε₀, mul_pos (Real.rpow_pos_of_pos hc _) hC₀, hε₀, ?_⟩
          intro z ξ he he₀ hz
          have hlower ω : ENNReal.ofReal ((1 / 2 : ℝ) ^ (γ ^ 2 / 2) * (2 : ℝ) ^ (-|γ * α₂|)) * freezingAnnulusMassLocal γ ( α₁ + γ  - γ / 2) (M ω) 0 (‖z‖ ^ (1 - ξ)) (1 / 2) ≤ gammaHalfOuterMass γ (α₁ + γ) α₂ α₃ (M ω) z ξ := by
              let E : Set ℂ := {x | ‖z‖ ^ (1 - ξ) < ‖x‖ ∧ ‖x‖ < 1 / 2}
              have hpoint x (hx : x ∈ E) :
                  ENNReal.ofReal ((1 / 2) ^ (γ ^ 2 / 2) * (2 : ℝ) ^ (-|γ * α₂|)) *
                    ENNReal.ofReal (‖x‖ ^ (-(γ * ( α₁ + γ  - γ / 2)))) ≤
                      coulombWeight γ ![-γ / 2,  α₁ + γ , α₂] ![z, 0, 1] α₃ x := by
                have hn  := he.trans hx.1
                rw [gammaHalfKernel_coulombWeight γ (α₁ + γ) α₂ α₃ z (by grind) (norm_pos_iff.mp hn) (by
                    grind [norm_one]),
                  ← ENNReal.ofReal_mul (by positivity)]
                exact ENNReal.ofReal_le_ofReal
                  (reflected_outer_annular_kernel_lower γ α₂ z (α₁ + γ) α₃ hn hx.2 (hz.trans (div_le_div_of_nonneg_right hx.1.le (by norm_num))))
              rw [show freezingAnnulusMassLocal γ _ (M ω) 0 _ _ =
                  ∫⁻ x in E, ENNReal.ofReal (‖x‖ ^ (-(γ * ( α₁ + γ  - γ / 2)))) ∂ M ω  by simp [freezingAnnulusMassLocal, E], ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact (setLIntegral_mono' ((measurableSet_lt measurable_const measurable_norm).inter
              (measurableSet_lt measurable_norm measurable_const)) hpoint).trans ((lintegral_mono' (Measure.restrict_mono (fun _ hx => hx.1.le) le_rfl) fun _ => le_rfl).trans_eq rfl)
          have hinv ω : gammaHalfOuterMass γ (α₁ + γ) α₂ α₃ (M ω) z ξ ^ (-q) ≤
              ENNReal.ofReal (c ^ (-q)) *
                freezingAnnulusMassLocal γ (α₁ + γ / 2) (M ω) 0 (‖z‖ ^ (1 - ξ)) (1 / 2) ^ (-q) := by
            have hl := hlower ω
            rw [show α₁ + γ - γ / 2 = α₁ + γ / 2 by ring] at hl
            have hh : gammaHalfOuterMass γ (α₁ + γ) α₂ α₃ (M ω) z ξ ^ (-q) ≤
                (ENNReal.ofReal c *
                  freezingAnnulusMassLocal γ (α₁ + γ / 2) (M ω) 0 (‖z‖ ^ (1 - ξ)) (1 / 2)) ^ (-q) := by
              rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
              gcongr
            simp_all [ENNReal.mul_rpow_eq_ite, ENNReal.ofReal_ne_zero_iff.mpr hc, ENNReal.ofReal_rpow_of_pos hc]
          exact ((lintegral_mono hinv).trans ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le (mul_le_mul' le_rfl (hb _ he he₀)))).trans_eq (by
                  rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hc _).le]
                  grind) 
      let D := Real.exp (-γ * ν * h + γ ^ 2 / 2 * h)
      have hD : 0 < D := Real.exp_pos _
      refine ⟨D * C₀, mul_pos hD hC₀, ?_⟩
      let l := nhdsWithin (0 : ℂ) {z : ℂ | z ≠ 0}
      have hn : Tendsto (fun z : ℂ => ‖z‖) l (nhds 0) := by
        simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      have ht (s : ℝ) (hs : 0 < s) : Tendsto (fun z : ℂ => ‖z‖ ^ s) l (nhds 0) := by
        simpa only [Function.comp_def, Real.zero_rpow hs.ne'] using
          ((Real.continuous_rpow_const hs.le).tendsto _).comp hn
      filter_upwards [hn.eventually (gt_mem_nhds zero_lt_one),
        (ht (1 - ξ) (sub_pos.mpr hξ₁)).eventually (gt_mem_nhds hε₀),
        (ht ξ hξ).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with z hz hzε hzξ hz0
      have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hrad : 0 < ‖z‖ ^ (1 - ξ) := Real.rpow_pos_of_pos hp _
      have hsep : ‖z‖ ≤ ‖z‖ ^ (1 - ξ) / 2 := by
        have he : ‖z‖ = ‖z‖ ^ (1 - ξ) * ‖z‖ ^ ξ := by
          simp [← Real.rpow_add hp]
        nlinarith
      have hr : ‖z‖ ≤ ‖z‖ ^ (1 - ξ) := by
        linarith
      have heβ ω : Real.exp
          (γ * Xc ω 0 (-Real.log ‖z‖ + h) - γ * ν * (-Real.log ‖z‖ + h) -
            γ ^ 2 / 2 *  -Real.log ‖z‖ ) =
           D * ‖z‖ ^ κ  * Real.exp
            (γ * Xc ω 0 (-Real.log ‖z‖ + h) - (-Real.log ‖z‖ + h) * γ ^ 2 / 2) := by
        rw [reflected_radial_first_order_tilt_identity]
        have he : Real.exp (-γ * ν * (-Real.log ‖z‖ + h) + γ ^ 2 / 2 * h) = D * ‖z‖ ^ κ := by
          rw [← reflected_log_radius_power (κ := κ) hp, ← Real.exp_add]
          grind
        grind
      have hscale : 0 ≤ D * _ ^ κ := mul_nonneg hD.le (Real.rpow_nonneg hp.le _)
      have htilt := reflected_outerMass_circle_tilt γ γ α₁ (-Real.log ‖z‖ + h) α₂ α₃ z hX hγ hγ₂ hM hXc ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1) (by
          grind [Real.log_nonpos]) hrad (by
          apply le_trans _ hr
          have he : -(-Real.log ‖z‖ + h) ≤ Real.log ‖z‖ := by linarith
          simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr he)
      calc
        _ ≤ ENNReal.ofReal (D * ‖z‖ ^ κ) * ENNReal.ofReal (C₀ * (‖z‖ ^ (1 - ξ)) ^ δ) := Eq.trans_le (Eq.trans (by
                                                                                                       apply lintegral_congr
                                                                                                       intro ω
                                                                                                       rw [heβ, ENNReal.ofReal_mul hscale, mul_assoc]) (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)) (Eq.trans_le (by grind) (mul_le_mul' le_rfl (hb z ξ hrad hzε hsep)))
        _ = _ := by
          rw [← ENNReal.ofReal_mul hscale, ← Real.rpow_mul hp.le]
          have hpow := Real.rpow_add hp κ ((1 - ξ) * δ)
          grind 
  have hδ : 0 < (α₁ + γ / 2 - Q γ) ^ 2 / 2 := div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
  apply isComplexLittleOAtZero_of_norm_le_power  (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hξ₁) hδ))
  filter_upwards [hb] with z hz
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
  rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg z) _))] at hh
  assumption

omit hξ₁

include hc hreflect hα₂ hα₃ hξ1 hData

include hp hz0 hz1 hz in
/-- All random moment and measurability hypotheses of the Pareto product estimate are proved
from the supplied field/chaos and reflection data. Its two scalar factors are the actual leading
charge-shift moment and first-order freezing moment. -/
theorem reflected_source_pareto_cut_increment_error :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := reflected_radial_scale γ ν h Xc z
    let S := fun ω => (twoSidedReflectionCutMass γ H B Z ω).toReal
    let E := fun v  => ∫ w,
       (A v.1+b v.1*S v.2*w)^(-p)- A v.1 ^(-p)  ∂paretoMeasure 1 a
    let L := (∫⁻ ω, ENNReal.ofReal ( b ω ^a)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
    let F := (∫⁻ ω, ENNReal.ofReal (b ω)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
    Integrable E (P.prod P) ∧
      |(∫ v, E v ∂P.prod P)- a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
        L*(∫⁻ ω, twoSidedReflectionCutMass γ H B Z ω ^a ∂P).toReal| ≤
       a*p/(1-a) *F*(∫⁻ ω, twoSidedReflectionCutMass γ H B Z ω ∂P).toReal := by
  let _  := hX.1
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := reflected_radial_scale γ ν h Xc z
  let S := fun ω => (twoSidedReflectionCutMass γ H B Z ω).toReal
  have ha : 0 < a := div_pos (by positivity) hγ
  have ha1 : a < 1 := by
    bound
  have h4 : 1 < 4/γ^2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
    nlinarith only [hγ,hγ₂]
  have hS1 := reflected_reflection_cut_real_moment γ H hα₁ hData zero_le_one h4
  have hSa := reflected_reflection_cut_real_moment γ H hα₁ hData ha.le (ha1.trans h4)
  have hbp ω : 0 < b ω := by
    dsimp only [b,reflected_radial_scale]
    positivity
  obtain ⟨hAp,hF0,hF1⟩ := reflected_source_pareto_weights_integrable hX hγ hγ₂ hM hξ hp hc (sub_pos.mpr hα₁) hh hξ1 hα₁ hα₂ hα₃ hz0 hz1 hz
  have hhpareto : Integrable (fun v  => ∫ w, ((A v.1+b v.1*S v.2*w)^(-p)-(A v.1)^(-p)) ∂paretoMeasure 1 a) (P.prod P) ∧ |(∫ v , (∫ w, ((A v.1+b v.1*S v.2*w)^(-p)-(A v.1)^(-p)) ∂paretoMeasure 1 a) ∂P.prod P) - (a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)* (∫ ω, (A ω)^(-p)*(b ω/A ω)^a ∂P)*(∫ v, (S v)^a ∂P)| ≤ (a*p/(1-a))*(∫ ω, (A ω)^(-p)*(b ω/A ω) ∂P)*(∫ v, S v ∂P) := by
      have hb  := (ae_of_all P hbp)
      let E := fun v : Ω × Ω => ∫ w,
        ((A v.1+b v.1*S v.2*w)^(-p)-(A v.1)^(-p)) ∂paretoMeasure 1 a
      let F0 := fun ω => (A ω)^(-p)*(b ω/A ω)^a
      let F1 := fun ω => (A ω)^(-p)*(b ω/A ω)
      let c := a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p
      let C := a*p/(1-a)
      let L := fun v : Ω × Ω => c*(F0 v.1*(S v.2)^a)
      have hL  := (hF0.mul_prod hSa.1).const_mul c
      have hdom : Integrable (fun v : Ω × Ω => C*(F1 v.1*_)) _ :=
        (hF1.mul_prod ((by simpa using hS1.1) : Integrable S P)).const_mul C
      have hbound : ∀ᵐ v  ∂P.prod P, ‖E v-L v‖ ≤ C*(F1 v.1*S v.2) := by
        filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hAp,
          measurePreserving_fst.quasiMeasurePreserving.ae hb,
          measurePreserving_snd.quasiMeasurePreserving.ae ((ae_of_all P fun x => ENNReal.toReal_nonneg) : ∀ᵐ v ∂P, 0 ≤ S v)] with v hAv hbv hSv
        by_cases hzero : S v.2 = 0
        · simp only [E,L,hzero,mul_zero,add_zero,sub_self,integral_zero,
            Real.zero_rpow ha.ne',zero_mul,norm_zero,le_refl]
        have hi := reflected_pareto_increment_error hp ha ha1 hAv (mul_pos hbv (lt_of_le_of_ne hSv (Ne.symm hzero)))
        rw [show (b v.1*S v.2)/A v.1 = (b v.1/A v.1)*S v.2 by ring, Real.mul_rpow (by positivity) hSv] at hi
        change |_| ≤ _
        grind
      have hEi : Integrable E (P.prod P) := by
        have hh := (hdom.mono' ((reflected_pareto_increment_aestronglyMeasurable p a ha (((reflected_outerMass_measure_measurable ..).comp_aemeasurable (equatorGFF_GMC_aemeasurable hX hγ hγ₂ hM)).ennreal_toReal : AEMeasurable A P) ((AEMeasurable.exp (AEMeasurable.sub (AEMeasurable.sub (AEMeasurable.const_mul (MemLp.aemeasurable (hc.right.left ..)) γ) aemeasurable_const) aemeasurable_const)) : AEMeasurable b P) ((twoSidedReflectionCutMass_aemeasurable B Z γ H (conditionedPair_aemeasurable hData.1) hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1).ennreal_toReal : AEMeasurable S P)).sub hL.aestronglyMeasurable) hbound).add hL
        change Integrable (fun v => (E v-L v)+L v) _ at hh
        simpa using hh
      refine ⟨hEi, ?_⟩
      have hi := norm_integral_le_of_norm_le hdom hbound
      rw [integral_sub hEi hL, show (∫ v, L v ∂P.prod P) = c*(∫ ω, F0 ω ∂P)*(∫ v, (S v)^a ∂P) by
          grind [integral_const_mul, integral_prod_mul, mul_assoc], integral_const_mul, integral_prod_mul] at hi
      grind [Real.norm_eq_abs]
  rw [show  ∫ ω,  A ω ^(-p)*(b ω/A ω)^a ∂P  =
      (∫⁻ ω, ENNReal.ofReal ( b ω ^a)*
        gammaHalfOuterMass γ α₁ α₂ α₃ _ z ξ ^(-(p+a)) ∂P).toReal by
      rw [integral_congr_ae (hAp.mono fun ω hω =>
        (reflected_pareto_parameter_weights p a hω (hbp ω).le).1)]
      simpa only [show -(p+a) = -p-a by ring] using (reflected_radial_scale_real_expectation hγ hγ₂ hX hM hc ν a α₁ α₂ α₃ _ hh hξ hξ1 (add_pos hp ha).le hz0 hz).2,show  ∫ ω,  A ω ^(-p)*(b ω/A ω) ∂P  =
      (∫⁻ ω, ENNReal.ofReal (b ω)*
        gammaHalfOuterMass γ α₁ α₂ α₃ _ z ξ ^(-(p+1)) ∂P).toReal by
      rw [integral_congr_ae (hAp.mono fun ω hω =>
        (reflected_pareto_parameter_weights p a hω (hbp ω).le).2)]
      simpa only [Real.rpow_one,show -(p+1) = -p-1 by ring] using (reflected_radial_scale_real_expectation hγ hγ₂ hX hM hc ν 1 α₁ α₂ α₃ (p+1) hh hξ hξ1 (by positivity) hz0 hz).2,hSa.2] at hhpareto
  have hS1eq :  ∫ ω, S ω ∂P  = (∫⁻ ω, twoSidedReflectionCutMass γ H B Z ω ∂P).toReal := by
    simpa using hS1.2
  grind

include hs in
/-- The actual independent Pareto maximum, fixed-cut reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem reflected_source_pareto_cut_increment_tendsto :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
    let D := fun z  => ∫ v ,  ∫ w,
       ((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        reflected_radial_scale γ ν h Xc z v.1*(twoSidedReflectionCutMass γ H B Z v.2).toReal*w)^(-p)-
        (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)  ∂paretoMeasure 1 a  ∂P.prod P
    Tendsto (fun z => D z/‖z‖^(γ*ν)) (𝓝[≠] 0)
      (𝓝 ( a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionCutMass γ H B Z ω ^a ∂P).toReal)) := by
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
  let κ := γ*ν
  let c := a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p
  let S := (∫⁻ ω, twoSidedReflectionCutMass γ H B Z ω ^a ∂P).toReal
  let L := fun z  => (∫⁻ ω, ENNReal.ofReal
    ( reflected_radial_scale γ ν h Xc z ω ^a)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
  have hp : 0 < p := div_pos (by linarith) hγ
  let Λ := (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃ ^(-(p+a)) ∂P).toReal
  have hsmall : ∀ᶠ z  in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ z ≠ 1 ∧ ‖z‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, ((continuous_norm.tendsto _).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
      with z hz hzn
    have hz1 : z ≠ 1 := by intro he; simp [he] at hzn
    grind
  have ht := (show Tendsto (fun z  => ((fun z  => ∫ v ,  ∫ w,
                             ((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
                              reflected_radial_scale γ ν h Xc z v.1*(twoSidedReflectionCutMass γ H B Z v.2).toReal*w)^(-p)-
                              (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)  ∂paretoMeasure 1 a  ∂P.prod P) z-c*L z*S)/‖z‖^κ) _ (𝓝 0) by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero' (Filter.Eventually.of_forall fun z => norm_nonneg _) ?_ (by simpa only [mul_zero] using (show Tendsto (fun z  => (fun z  => (∫⁻ ω, ENNReal.ofReal (reflected_radial_scale γ ν h Xc z ω)*
                         gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal) z/‖z‖^κ) (𝓝[≠] (0 : ℂ)) (𝓝 0) by
                                                                                          have ht := (isComplexLittleOAtZero_ofReal_iff (κ := γ*(Q γ-α₁)) _).mp
                                                                                            (reflected_first_order_radial_error_littleO hX hγ hγ₂ hM hα₁ hh hξ1 hξ hc hreflect hs)
                                                                                          assumption).const_mul ( a*p/(1-a) *(∫⁻ ω, twoSidedReflectionCutMass γ H B Z ω ∂P).toReal))
      filter_upwards [ by
          filter_upwards [hsmall] with z hz
          exact (reflected_source_pareto_cut_increment_error hX hγ hγ₂ hM hc H hp hα₁ hreflect hα₂ hα₃ hh hξ hξ1 hData hz.1 hz.2.1 hz.2.2).2 ] with z hz
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
      have hh := div_le_div_of_nonneg_right hz (Real.rpow_nonneg (norm_nonneg z) κ)
      grind).add (((show Tendsto (fun z  => L z/‖z‖^κ) _ (𝓝 Λ) by
      simpa only [show α₁+2*ν-γ/2 = 2*Q γ-α₁-γ/2 by ring] using reflected_leading_radial_moment_toReal_tendsto hX hγ hγ₂ hM α₁ α₂ α₃ (by positivity) hc ν hh hξ hξ1 (by linarith) hα₂ hα₃).const_mul c).mul_const S)
  grind

include hp hz0 hz1 hz in
/-- All random moment and measurability hypotheses of the Pareto product estimate are proved
from the supplied field/chaos and reflection data. Its two scalar factors are the actual leading
charge-shift moment and first-order freezing moment. -/
theorem reflected_source_pareto_increment_error :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := reflected_radial_scale γ ν h Xc z
    let S := fun ω => (twoSidedReflectionMass γ B Z ω).toReal
    let E := fun v  => ∫ w,
       (A v.1+b v.1*S v.2*w)^(-p)- A v.1 ^(-p)  ∂paretoMeasure 1 a
    let L := (∫⁻ ω, ENNReal.ofReal ( b ω ^a)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
    let F := (∫⁻ ω, ENNReal.ofReal (b ω)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
    Integrable E (P.prod P) ∧
      |(∫ v, E v ∂P.prod P)- a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
        L*(∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal| ≤
       a*p/(1-a) *F*(∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal := by
  let _  := hX.1
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := reflected_radial_scale γ ν h Xc z
  have ha : 0 < a := div_pos (by positivity) hγ
  have ha1 : a < 1 := by
    bound
  have h4 : 1 < 4/γ^2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
    nlinarith only [hγ,hγ₂]
  have hS1 := reflected_reflection_real_moment γ 1 hα₁ hData h4
  have hSa := reflected_reflection_real_moment γ a hα₁ hData (ha1.trans h4)
  have hbp ω : 0 < b ω := by
    dsimp only [b,reflected_radial_scale]
    positivity
  obtain ⟨hAp,hF0,hF1⟩ := reflected_source_pareto_weights_integrable hX hγ hγ₂ hM hξ hp hc (sub_pos.mpr hα₁) hh hξ1 hα₁ hα₂ hα₃ hz0 hz1 hz
  have hhpareto := reflected_pareto_product_increment_error p a ha hp ha1 hAp (ae_of_all P hbp) ((reflected_reflection_mass_positive_finite_ae γ hγ hγ₂ hα₁ hData).mono
                             fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne) hF0 hF1 hSa.1 (by simpa using hS1.1) ((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ z ξ).comp_aemeasurable
       (equatorGFF_GMC_aemeasurable hX hγ hγ₂ hM)).ennreal_toReal ((((hc.2.1 0 _).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp) (twoSidedReflectionMass_aemeasurable_of_lateral γ (conditionedPair_aemeasurable hData.1) hData.2.1).ennreal_toReal
  rw [show  ∫ ω,  A ω ^(-p)*(b ω/A ω)^a ∂P  =
      (∫⁻ ω, ENNReal.ofReal ( b ω ^a)*
        gammaHalfOuterMass γ α₁ α₂ α₃ _ z ξ ^(-(p+a)) ∂P).toReal by
      rw [integral_congr_ae (hAp.mono fun ω hω =>
        (reflected_pareto_parameter_weights p a hω (hbp ω).le).1)]
      simpa only [show -(p+a) = -p-a by ring] using (reflected_radial_scale_real_expectation hγ hγ₂ hX hM hc ν a α₁ α₂ α₃ _ hh hξ hξ1 (add_pos hp ha).le hz0 hz).2,show  ∫ ω,  A ω ^(-p)*(b ω/A ω) ∂P  =
      (∫⁻ ω, ENNReal.ofReal (b ω)*
        gammaHalfOuterMass γ α₁ α₂ α₃ _ z ξ ^(-(p+1)) ∂P).toReal by
      rw [integral_congr_ae (hAp.mono fun ω hω =>
        (reflected_pareto_parameter_weights p a hω (hbp ω).le).2)]
      simpa only [Real.rpow_one,show -(p+1) = -p-1 by ring] using (reflected_radial_scale_real_expectation hγ hγ₂ hX hM hc ν 1 α₁ α₂ α₃ (p+1) hh hξ hξ1 (by positivity) hz0 hz).2,hSa.2] at hhpareto
  have hS1eq :  ∫ ω, (fun ω => (twoSidedReflectionMass γ B Z ω).toReal) ω ∂P  = (∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal := by
    simpa using hS1.2
  grind

include hs

/-- The actual independent Pareto maximum, full reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem reflected_source_pareto_increment_tendsto :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
    let D := fun z  => ∫ v ,  ∫ w,
       ((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        reflected_radial_scale γ ν h Xc z v.1*(twoSidedReflectionMass γ B Z v.2).toReal*w)^(-p)-
        (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)  ∂paretoMeasure 1 a  ∂P.prod P
    Tendsto (fun z => D z/‖z‖^(γ*ν)) (𝓝[≠] 0)
      (𝓝 ( a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal)) := by
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
  let κ := γ*ν
  let c := a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p
  let S := (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal
  let L := fun z  => (∫⁻ ω, ENNReal.ofReal
    ( reflected_radial_scale γ ν h Xc z ω ^a)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
  have hp : 0 < p := div_pos (by linarith) hγ
  let Λ := (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃ ^(-(p+a)) ∂P).toReal
  have hsmall : ∀ᶠ z  in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ z ≠ 1 ∧ ‖z‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, ((continuous_norm.tendsto _).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
      with z hz hzn
    have hz1 : z ≠ 1 := by intro he; simp [he] at hzn
    grind
  have ht := (show Tendsto (fun z  => ((fun z  => ∫ v ,  ∫ w,
                             ((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
                              reflected_radial_scale γ ν h Xc z v.1*(twoSidedReflectionMass γ B Z v.2).toReal*w)^(-p)-
                              (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)  ∂paretoMeasure 1 a  ∂P.prod P) z-c*L z*S)/‖z‖^κ) _ (𝓝 0) by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero' (Filter.Eventually.of_forall fun z => norm_nonneg _) ?_ (by simpa only [mul_zero] using (show Tendsto (fun z  => (fun z  => (∫⁻ ω, ENNReal.ofReal (reflected_radial_scale γ ν h Xc z ω)*
                         gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal) z/‖z‖^κ) (𝓝[≠] (0 : ℂ)) (𝓝 0) by
                                                                                          have ht := (isComplexLittleOAtZero_ofReal_iff (κ := γ*(Q γ-α₁)) _).mp
                                                                                            (reflected_first_order_radial_error_littleO hX hγ hγ₂ hM hα₁ hh hξ1 hξ hc hreflect hs)
                                                                                          assumption).const_mul ( a*p/(1-a) *(∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal))
      filter_upwards [ by
          filter_upwards [hsmall] with z hz
          exact (reflected_source_pareto_increment_error hX hγ hγ₂ hM hc hp hα₁ hreflect hα₂ hα₃ hh hξ hξ1 hData hz.1 hz.2.1 hz.2.2).2 ] with z hz
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
      have hh := div_le_div_of_nonneg_right hz (Real.rpow_nonneg (norm_nonneg z) κ)
      grind).add (((show Tendsto (fun z  => L z/‖z‖^κ) _ (𝓝 Λ) by
      simpa only [show α₁+2*ν-γ/2 = 2*Q γ-α₁-γ/2 by ring] using reflected_leading_radial_moment_toReal_tendsto hX hγ hγ₂ hM α₁ α₂ α₃ (by positivity) hc ν hh hξ hξ1 (by linarith) hα₂ hα₃).const_mul c).mul_const S)
  grind

omit hγ₂ hX hM hα₁ hh hξ hc hreflect hα₂ hα₃ hξ1 hData hs

include hp hB₀

omit [SFinite B₀] in
/-- Independent maximum integration is exactly Pareto integration, retaining the correlated
source mass and restart scale and requiring only the retained inverse moment. -/
theorem reflected_williams_pareto_integral [IsProbabilityMeasure P] {ν : ℝ} (hν : 0 < ν) {A b : Ω → ℝ} {S : Λ → ℝ} (hA : ∀ᵐ ω ∂P, 0 < A ω) (hb : ∀ᵐ ω ∂P, 0 ≤ b ω) (hS : ∀ᵐ ω ∂R, 0 ≤ S ω) (hAm : AEMeasurable A P) (hbm : AEMeasurable b P) (hSm : AEMeasurable S R) (hInv : Integrable (fun ω =>  A ω ^(-p)) P) :
     ∫ v ,
      (A v.1+b v.1*Real.exp (γ*v.2.1)*S v.2.2)^(-p)- A v.1 ^(-p)
        ∂P.prod ((brownianMaximumReferenceLaw ν).prod R)  =
    ∫ v ,  ∫ w,
      (A v.1+b v.1*S v.2*w)^(-p)- A v.1 ^(-p) ∂paretoMeasure 1 (2*ν/γ)  ∂P.prod R := by
  let μ := brownianMaximumReferenceLaw ν
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  let Q := (P.prod R).prod μ
  let f := fun v : (Ω × Λ) × ℝ =>
    (A v.1.1+b v.1.1*S v.1.2*Real.exp (γ*v.2))^(-p)-(A v.1.1)^(-p)
  have he : MeasurePreserving (((MeasurableEquiv.refl Ω).prodCongr (MeasurableEquiv.prodComm : _ ≃ᵐ Λ × ℝ)).trans
                                 MeasurableEquiv.prodAssoc.symm) _ Q := (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc ..)).comp
                                                     ((MeasurePreserving.id P).prod (Measure.measurePreserving_swap  ))
  rw [show (∫ v ,
      (A v.1+b v.1*Real.exp _*S v.2.2)^(-p)-(A v.1)^(-p) ∂P.prod (μ.prod R)) =
      ∫ v, f v ∂Q by
      convert (he.integral_comp' f) using 1
      congr 1
      funext v
      change _ =
        (A v.1+b v.1*S v.2.2*Real.exp (γ*v.2.1))^_-(A v.1)^_
      ring_nf,integral_prod f (reflected_inverse_increment_integrable hp ((measurePreserving_fst  ).quasiMeasurePreserving.ae ((measurePreserving_fst  ).quasiMeasurePreserving.ae hA)) (by
    filter_upwards [((measurePreserving_fst  ).quasiMeasurePreserving.ae ((measurePreserving_fst  ).quasiMeasurePreserving.ae hb)),((measurePreserving_fst  ).quasiMeasurePreserving.ae ((measurePreserving_snd  ).quasiMeasurePreserving.ae hS))] with v hv hSv
    positivity) ((hAm.comp_quasiMeasurePreserving
       (measurePreserving_fst  ).quasiMeasurePreserving).comp_quasiMeasurePreserving
                                                                           (measurePreserving_fst  ).quasiMeasurePreserving) ((((hbm.comp_quasiMeasurePreserving
(measurePreserving_fst  ).quasiMeasurePreserving).comp_quasiMeasurePreserving
(measurePreserving_fst  ).quasiMeasurePreserving).mul (by fun_prop)).mul
    (by fun_prop)) (by
    simpa using (hInv.mul_prod (integrable_const (1 : ℝ))).mul_prod (integrable_const (1 : ℝ))))]
  apply integral_congr_ae
  apply ae_of_all
  intro v
  have hh := integral_map
    (show AEMeasurable (fun m  => Real.exp (γ*m)) μ from (by fun_prop : Measurable _).aemeasurable)
    (show Measurable (fun w  => (A v.1+b v.1*S v.2*w)^(-p)-(A v.1)^(-p)) by fun_prop).aestronglyMeasurable
  rw [show (brownianMaximumReferenceLaw ν).map _ = paretoMeasure 1 _ by
      rw [← brownianPath_globalMaximum_map hν hB₀,
        AEMeasurable.map_map_of_aemeasurable
          (by fun_prop)
          (aemeasurable_driftedBrownianMaximum hν hB₀)]
      exact reflected_brownian_maximum_pareto_law hγ hB₀ hν] at hh
  grind

include hγ₂ hX hM hα₁ hh hξ₁ hξ hc hα₂ hα₃ hz0 hz1 hz in
/-- The exact Williams/Pareto integral identity holds for the actual retained source
parameters. -/
theorem reflected_source_williams_pareto_integral {S : Ω → ℝ} (hS : ∀ᵐ ω ∂P, 0 ≤ S ω) (hSm : AEMeasurable S P) :
    let ν := Q γ-α₁
    let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := reflected_radial_scale γ ν h Xc z
     ∫ v ,
      (A v.1+b v.1*Real.exp (γ*v.2.1)*S v.2.2)^(-p)- A v.1 ^(-p)
        ∂P.prod ((brownianMaximumReferenceLaw ν).prod P)  =
    ∫ v ,  ∫ w,
      (A v.1+b v.1*S v.2*w)^(-p)- A v.1 ^(-p) ∂paretoMeasure 1 (2*ν/γ)  ∂P.prod P := by
  let _  := hX.1
  let ν := Q γ-α₁
  let b := reflected_radial_scale γ ν h Xc z
  obtain ⟨hAp,-,-⟩ := reflected_source_pareto_weights_integrable              hX hγ hγ₂ hM hξ hp hc (sub_pos.mpr hα₁) hh hξ₁ hα₁ hα₂ hα₃ hz0 hz1 hz
  have hInv := (reflected_radial_scale_real_expectation         hγ hγ₂ hX hM hc ν 0 α₁ α₂ α₃ p hh hξ hξ₁ hp.le hz0 hz).1
  simp at hInv
  exact reflected_williams_pareto_integral (P := P) (R := P) (B₀ := B₀) (γ := γ) (ν := ν) (p := p) (b := b) (S := S) hγ hp hB₀ (sub_pos.mpr hα₁) hAp (ae_of_all P fun _ => (Real.exp_pos _).le) hS ((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ z ξ).comp_aemeasurable
                        (equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM)).ennreal_toReal (by
      dsimp only [b]
      exact (((hc.2.1 0 _).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp) hSm hInv

omit hγ hB₀

/-- The Williams increment lies between the full-mass increment and the fixed-cut
increment, with an explicit first-order correction for a bounded maximum. -/
theorem reflected_williams_increment_squeeze {A b m J K j : ℝ} (hA : 0 < A) (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hj : 0 ≤ j) (hjJ : j ≤ J) (hK : 0 ≤ K) (hKJ : K ≤ J) (hcut : H < m → K ≤ j) :
    (A+b*Real.exp (γ*m)*J)^(-p)-A^(-p) ≤
      (A+b*Real.exp (γ*m)*j)^(-p)-A^(-p) ∧
    (A+b*Real.exp (γ*m)*j)^(-p)-A^(-p) ≤
      (A+b*Real.exp (γ*m)*K)^(-p)-A^(-p)+
        p*A^(-p-1)*b*Real.exp (γ*H)*J := by
  have hbe : 0 ≤ b*Real.exp (γ*m) := by positivity
  have hjA : 0 < A+b*Real.exp _*j :=
    add_pos_of_pos_of_nonneg hA (by positivity)
  have hJ : 0 ≤ J := hj.trans hjJ
  have hc : 0 ≤ p*A^(-p-1)*b*Real.exp (γ*H)*J := by positivity
  constructor
  · grind [sub_le_sub_right, Real.rpow_le_rpow_of_nonpos, add_le_add_right, mul_le_mul_of_nonneg_left]
  · by_cases hm : m ≤ H
    · have hjneg : (A+b*Real.exp _*j)^(-p)-A^(-p) ≤ 0 :=
        sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hA
          (le_add_of_nonneg_right (by positivity)) (neg_nonpos.mpr hp.le))
      have hkbound := reflected_bounded_maximum_increment_bound γ hp hA hb hγ hm hK hKJ
      grind
    · exact (sub_le_sub_right (Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg hA (by positivity))
(add_le_add_right (mul_le_mul_of_nonneg_left (hcut (lt_of_not_ge hm)) hbe) A)
  (neg_nonpos.mpr hp.le)) (A^(-p))).trans (le_add_of_nonneg_right hc)

/-- The actual last-cut sandwich integrates with precisely the retained inverse moment,
first-order source weight and full reflection first moment. -/
theorem reflected_williams_expectation_squeeze [IsProbabilityMeasure P] (hγ : 0 ≤ γ) {A b : Ω → ℝ} {m J K j : Λ → ℝ} (hA : ∀ᵐ ω ∂P, 0 < A ω) (hb : ∀ᵐ ω ∂P, 0 ≤ b ω) (hcut : ∀ᵐ v ∂R, 0 ≤ j v ∧ j v ≤ J v ∧ 0 ≤ K v ∧ K v ≤ J v ∧ (H < m v → K v ≤ j v)) (hAm : AEMeasurable A P) (hbm : AEMeasurable b P) (hm : AEMeasurable m R) (hJm : AEMeasurable J R) (hKm : AEMeasurable K R) (hjm : AEMeasurable j R) (hInv : Integrable (fun ω =>  A ω ^(-p)) P) (hF : Integrable (fun ω => b ω* A ω ^(-p-1)) P) (hJ : Integrable J R) :
    let D := fun S  => fun v  =>
      (A v.1+b v.1*Real.exp (γ*m v.2)*S v.2)^(-p)- A v.1 ^(-p)
    Integrable (D j) (P.prod R) ∧
     ∫ v, D J v ∂P.prod R  ≤  ∫ v, D j v ∂P.prod R  ∧
     ∫ v, D j v ∂P.prod R  ≤  ∫ v, D K v ∂P.prod R +
      p*Real.exp (γ*H)*(∫ ω, b ω* A ω ^(-p-1) ∂P)* ∫ v, J v ∂R  := by
  let D := fun S : Λ → ℝ => fun v : Ω × Λ =>
    (A v.1+b v.1*Real.exp (γ*m v.2)*S v.2)^(-p)- A v.1 ^(-p)
  have hAp := (measurePreserving_fst (μ := P) (ν := R)).quasiMeasurePreserving.ae hA
  have hbp := (measurePreserving_fst (μ := P) (ν := R)).quasiMeasurePreserving.ae hb
  have hi S (hS : ∀ᵐ v ∂R, 0 ≤ S v) (hSm : AEMeasurable S R) :
      Integrable (D S) _ := reflected_inverse_increment_integrable hp hAp (by
                                   filter_upwards [hbp, (measurePreserving_snd (μ := P) (ν := R)).quasiMeasurePreserving.ae hS ] with v hv hSv
                                   positivity) (by fun_prop) (by fun_prop) (by simpa using hInv.mul_prod (integrable_const (1 : ℝ)))
  have hiK := hi K (hcut.mono fun _ h => h.2.2.1) hKm
  have hij := hi j (hcut.mono fun _ h => h.1) hjm
  let F := fun ω => b ω* A ω ^(-p-1)
  let E := fun v : Ω × Λ =>  p*Real.exp (γ*H) *(F v.1*J v.2)
  have hiE : Integrable E _ := (hF.mul_prod hJ).const_mul _
  have hbnd : ∀ᵐ v  ∂P.prod R,
      D J v ≤ D j v ∧ D j v ≤ D K v+E v := by
    filter_upwards [hAp,hbp, (measurePreserving_snd  ).quasiMeasurePreserving.ae hcut ] with v hAv hbv hcv
    have hs := reflected_williams_increment_squeeze H hp hAv hbv hγ hcv.1 hcv.2.1 hcv.2.2.1 hcv.2.2.2.1 hcv.2.2.2.2
    grind
  refine ⟨hij,integral_mono_ae (hi J (hcut.mono fun _ h => h.1.trans h.2.1) hJm) hij (hbnd.mono fun _ h => h.1), ?_⟩
  have hh := integral_mono_ae hij (hiK.add hiE) (hbnd.mono fun _ h => h.2)
  simp at hh
  rw [integral_add hiK hiE] at hh
  have he :  ∫ v, E v ∂P.prod R  =
      p*Real.exp (γ*H)*(∫ ω, F ω ∂P)* ∫ v, J v ∂R  := by
    rw [show E =  _  from rfl,
      integral_const_mul,integral_prod_mul]
    ring
  linarith

omit hp

include hγ hγ₂ hX hM hα₁ hh hξ₁ hξ hc hα₂ hα₃ hData

include hp hz0 hz1 hz hB₀ in
/-- The actual source inverse moment and actual reflection cut supply the integrated
Williams sandwich. Its bounded-maximum error is the proved source freezing moment. -/
theorem reflected_source_williams_expectation_squeeze (H : ℝ≥0) (hH : 0 < (H : ℝ)) :
    let ν := Q γ-α₁
    let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := reflected_radial_scale γ ν h Xc z
    let R := (brownianMaximumReferenceLaw ν).prod P
    let J := fun v  => (twoSidedReflectionMass γ B Z v.2).toReal
    let K := fun v  => (twoSidedReflectionCutMass γ H B Z v.2).toReal
    let j := fun v  => (twoSidedReflectionCutMass γ v.1 B Z v.2).toReal
    let D := fun S : ℝ × Ω → ℝ => fun v  =>
      (A v.1+b v.1*Real.exp (γ*v.2.1)*S v.2)^(-p)- A v.1 ^(-p)
    Integrable (D j) (P.prod R) ∧
     ∫ v, D J v ∂P.prod R  ≤  ∫ v, D j v ∂P.prod R  ∧
     ∫ v, D j v ∂P.prod R  ≤  ∫ v, D K v ∂P.prod R +
      p*Real.exp (γ*H)*
        (∫⁻ ω, ENNReal.ofReal (b ω)*gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal := by
  let _  := hX.1
  let ν := Q γ-α₁
  let μ := brownianMaximumReferenceLaw ν
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
  let R := μ.prod P
  let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := reflected_radial_scale γ ν h Xc z
  obtain ⟨hJm,hKm,hjm,hJi,hcuts⟩ := reflected_williams_real_cut_data        hγ hγ₂ μ hα₁ hData hB₀ hH
  obtain ⟨hAp,-,-⟩ := reflected_source_pareto_weights_integrable   (γ := γ) (M := M) (Xc := Xc) (ν := ν) (h := h) (p := p) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (ξ := ξ) (z := z) hX hγ hγ₂ hM hξ hp hc (sub_pos.mpr hα₁) hh hξ₁ hα₁ hα₂ hα₃ hz0 hz1 hz
  have hInv := (reflected_radial_scale_real_expectation (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (h := h) (ξ := ξ) (z := z) hγ hγ₂ hX hM hc ν 0 α₁ α₂ α₃ p hh hξ hξ₁ hp.le hz0 hz).1
  simp at hInv
  have hF := reflected_radial_scale_real_expectation (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (h := h) (ξ := ξ) (z := z) hγ hγ₂ hX hM hc ν 1 α₁ α₂ α₃ (p+1) hh hξ hξ₁ (by positivity) hz0 hz
  have hbnd := reflected_williams_expectation_squeeze (P := P) (R := R) (p := p) (γ := γ) (A := A) (b := b) H hp hγ.le hAp (ae_of_all P fun _ => (Real.exp_pos _).le) hcuts ((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ z ξ).comp_aemeasurable
                                                  (equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM)).ennreal_toReal (by
      dsimp only [b]
      exact (((hc.2.1 0 _).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp) measurable_fst.aemeasurable hJm hKm hjm hInv (by simpa only [Real.rpow_one,show -(p+1) = -p-1 by ring] using hF.1) hJi
  have heF :  ∫ ω, b ω* A ω ^(-p-1) ∂P  =
      (∫⁻ ω, ENNReal.ofReal (b ω)*gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal := by
    simpa only [Real.rpow_one,show -(p+1) = -p-1 by ring] using hF.2
  have heJ :  ∫ v , (twoSidedReflectionMass γ B Z v.2).toReal ∂R  =
      (∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal := by
    have he := integral_prod_mul (fun _ : ℝ => (1 : ℝ))
      (fun ω => (twoSidedReflectionMass γ B Z ω).toReal) (μ := μ) (ν := P)
    simp at he
    rw [he]
    simpa using (reflected_reflection_real_moment (P := P) (α := α₁) (B := B) (Z := Z) γ 1 hα₁ hData (by
                  rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
                  nlinarith only [hγ,hγ₂])).2
  grind

include hreflect hs

/-- The actual variable-last-cut Williams increment has the reflected source coefficient.
The maximum cutoff is removed after the punctured spatial limit, with no uniform cutoff-error
assumption. -/
theorem reflected_source_williams_increment_tendsto (hB₀ : IsBrownianReal (fun t p => p t) B₀) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
    let W := fun z  => ∫ v ,
      ((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        reflected_radial_scale γ ν h Xc z v.1*Real.exp (γ*v.2.1)*
          (twoSidedReflectionCutMass γ v.2.1 B Z v.2.2).toReal)^(-p)-
        (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)
          ∂P.prod ((brownianMaximumReferenceLaw ν).prod P)
    Tendsto (fun z => W z/‖z‖^(γ*ν)) (𝓝[≠] 0)
      (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃ ^(-(p+a)) ∂P).toReal*
          reflectionBarR P γ α₁ B Z)) := by
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
  let κ := γ*ν
  let A := fun z ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := (reflected_radial_scale γ ν h Xc)
  let W := fun z  => ∫ v ,
    (A z v.1+b z v.1*Real.exp (γ*v.2.1)*
      (twoSidedReflectionCutMass γ v.2.1 B Z v.2.2).toReal)^(-p)-(A z v.1)^(-p) ∂P.prod ((brownianMaximumReferenceLaw ν).prod P)
  let K := fun H  => fun z : ℂ => ∫ v , (∫ w,
    (A z v.1+b z v.1*(twoSidedReflectionCutMass γ H B Z v.2).toReal*w)^(-p)-(A z v.1)^(-p)
      ∂paretoMeasure 1 a) ∂P.prod P
  let F := fun z : ℂ => (∫⁻ ω, ENNReal.ofReal (b z ω)*
    gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
  let J := (∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal
  let E := fun H z => p*Real.exp (γ*H)*F z*J
  have hp : 0 < p := div_pos (by linarith) hγ
  have hBm := conditionedPair_aemeasurable hData.1
  have hKm H := (twoSidedReflectionCutMass_aemeasurable B Z γ H hBm hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1).ennreal_toReal
  have hsmall : ∀ᶠ z  in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ z ≠ 1 ∧ ‖z‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,((continuous_norm.tendsto _).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
      with z hz hzn
    have hz1 : z ≠ 1 := by intro he; simp [he] at hzn
    grind
  have hsand H (hH : 0 < H) : ∀ᶠ z  in 𝓝[≠] (0 : ℂ),
      (fun z  => ∫ v , (∫ w,
(A z v.1+b z v.1*(twoSidedReflectionMass γ B Z v.2).toReal*w)^(-p)-(A z v.1)^(-p)
  ∂paretoMeasure 1 a) ∂P.prod P) z ≤ W z ∧ W z ≤ K H z+E H z := by
    filter_upwards [hsmall] with z hz
    have hbnd := (reflected_source_williams_expectation_squeeze hX hγ hγ₂ hM hc hp hα₁ hα₂ hα₃ hh hB₀ hξ₁ hξ hData hz.1 hz.2.1 hz.2.2 (Real.toNNReal H) (by positivity)).2
    have heJ := reflected_source_williams_pareto_integral hX hγ hγ₂ hM hc hp hα₁ hα₂ hα₃ hh hB₀ hξ₁ hξ hz.1 hz.2.1 hz.2.2 (by simp) (twoSidedReflectionMass_aemeasurable_of_lateral γ hBm hData.2.1).ennreal_toReal
    have heK := reflected_source_williams_pareto_integral hX hγ hγ₂ hM hc hp hα₁ hα₂ hα₃ hh hB₀ hξ₁ hξ hz.1 hz.2.1 hz.2.2 (by simp) (hKm H)
    grind [Real.coe_toNNReal]
  have hK H  := reflected_source_pareto_cut_increment_tendsto hX hγ hγ₂ hM hc H hα₁ hreflect hα₂ hα₃ hh hξ hs hξ₁ hData
  have hF : Tendsto (fun z : ℂ => F z/_^κ) (𝓝[≠] _) _ :=
    (isComplexLittleOAtZero_ofReal_iff (κ := γ*(Q γ-α₁)) _).mp
      (reflected_first_order_radial_error_littleO hX hγ hγ₂ hM hα₁ hh hξ₁ hξ hc hreflect hs)
  have hE H : Tendsto (fun z : ℂ => E H z/‖z‖^κ) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have ht := hF.const_mul (p*Real.exp (γ*H)*J)
    grind
  apply reflected_ordered_cut_squeeze (fun H z => K H z/‖z‖^κ) _ (reflected_source_pareto_increment_tendsto hX hγ hγ₂ hM hc hα₁ hreflect hα₂ hα₃ hh hξ hs hξ₁ hData) (fun H _ => hK H) (fun H _ => hE H) ((reflected_cut_moment_tendsto hγ hγ₂ hα₁ hreflect hData).const_mul _)
  · filter_upwards [hsand 1 zero_lt_one] with z hz
    bound
  · intro H hH
    filter_upwards [hsand H hH] with z hz
    have ht := div_le_div_of_nonneg_right hz.2 (Real.rpow_nonneg (norm_nonneg z) κ)
    grind

end DOZZ.Proofs
