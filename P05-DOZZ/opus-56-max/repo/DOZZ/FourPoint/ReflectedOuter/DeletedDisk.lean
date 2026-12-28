module

public import DOZZ.FourPoint.Reflected.AnnularLower
import Mathlib.Tactic
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.FourPoint.Reflected.SourceOuterMoments
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.FourPoint.ReflectedOuter.ZeroMassRelations
public import DOZZ.FourPoint.Reflected.DecorrelationError
public import DOZZ.Correlations.Tails.WilliamsSourceInputLaw
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.Lateral.LawUniqueness
public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
public import DOZZ.FourPoint.Dual.SourceRadialMoments
public import DOZZ.FourPoint.Reflected.CopiedRadialPlane
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.ReflectedOuter.ZeroMass
public import DOZZ.FourPoint.Reflected.ChargeShift
import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.FourPoint.Reflected.FreezingInput
public import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.FourPoint.Reflected.SpatialBoundary
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.GMC.Annulus.PositiveRoot

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {γ : ℝ}
  {M : Ω → Measure ℂ} (α₁ : ℝ) (hγ : 0 < γ) (α₂ : ℝ) (hγ₂ : γ < 2) (α₃ : ℝ)
  (hX : IsEquatorGFF P X) (z : ℂ) (hα₁ : α₁ < Q γ) {ξ : ℝ} (hM : IsGMCOf P X γ M) {T : ℝ≥0}
  (hreflect : Q γ - α₁ < γ / 2) (hz : ‖z‖ < ‖z‖^(1-ξ)) (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃)

/-- On an exterior region beyond the restart disk, the measurable past mass is precisely
the kernel mass of the radially reinserted lateral measure. -/
theorem dual_past_exterior_mass_reinserted {A : TwoSidedPath} {r : ℝ} (hr : Real.exp (-T) ≤ r) (N : DualLocalPlaneMeasure) :
    dualPastExteriorMass γ α₁ α₂ α₃ z r
      ((stopBrownianPath (radialPositiveHalf A) T, radialNegativeHalf A), N) =
      ∫⁻ x in reflected_outerRegion r, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)
        ∂N.val.withDensity  fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)  := by
  rw [show dualPastExteriorMass γ α₁ α₂ α₃ z r _ = ∫⁻ x in ({0} : Set ℂ)ᶜ, (reflected_outerRegion r).indicator (fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) * ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)) x ∂N.val by
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ reflected_outerRegion r
      · simp only [Set.indicator_of_mem hx]
        rw [show dualPastReinsertionWeight γ _ x = reflected_global_reinsertionWeight γ A x by
            have ht : -Real.log ‖x‖ ≤ T := by
              have hh := Real.log_le_log (Real.exp_pos _) (hr.trans hx.1.le)
              grind [Real.log_exp]
            simp [dualPastReinsertionWeight, reflected_global_reinsertionWeight, dual_past_radial_value_eq A ht]]
      simp_all]
  have hU : MeasurableSet (reflected_outerRegion r) := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (by measurability)
  rw [setLIntegral_indicator hU, inter_eq_left.mpr (by
      intro x hx hx0
      exact hx.2 (by grind))]
  have hW : Measurable  fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)  :=
    ((reflected_global_reinsertionWeight_measurable γ).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [setLIntegral_withDensity_eq_setLIntegral_mul N.val hW
    (dual_kernel_measurable ..).ennreal_ofReal hU]
  apply setLIntegral_congr_fun hU
  intro x _
  exact mul_comm ..

include hγ hγ₂ hX hM hz

/-- The supplied GMC and its exact radial removal identify the stopped-past observable
with the actual retained mass, including the removed deterministic boundary. -/
theorem dual_source_past_exterior_mass_eq {N : Ω → Measure ℂ} {A : Ω → TwoSidedPath} (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) (heq : N =ᵐ[P]  fun ω => (M ω).withDensity (lateralRadialWeight γ (A ω)) ) (hT : Real.exp (-T) ≤ ‖z‖^(1-ξ)) :
    ∀ᵐ ω ∂P, dualPastExteriorMass γ α₁ α₂ α₃ z (‖z‖^(1-ξ))
      ((stopBrownianPath (radialPositiveHalf (A ω)) T, radialNegativeHalf (A ω)),
        ⟨N ω, hfin ω⟩) = dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ := by
  let U := reflected_outerRegion (‖z‖^(1-ξ))
  have hU : MeasurableSet U := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (by measurability)
  have hU0 : U ⊆ ({0})ᶜ := fun x hx hx0 => hx.2 (by grind)
  filter_upwards [heq, dual_source_outerMass_eq_comparison_region α₁ α₂ hγ₂ α₃ hz hX hγ hM] with ω hω houter
  rw [dual_past_exterior_mass_reinserted  α₁ α₂ α₃ z hT, show (N ω).withDensity
      _ =
      (M ω).restrict _ by
      rw [hω]
      exact reflected_global_reinsertion_measure .., Measure.restrict_restrict hU, inter_eq_left.mpr hU0]
  exact houter.symm

include hα₁

/-- The actual source likelihood/exterior pair is retained in the translated restarted
polar-mass Williams law, on the same supplied reflection witness. Future independence
and the lateral translation are proved by the source restart and stationarity theorems. -/
theorem dual_source_restart_outer_williams_law {Xc : Ω → ℂ → ℝ → ℝ} (hc : IsCircleAverage P X Xc) (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) {h : ℝ} (hz0 : z ≠ 0) (hT : T = -Real.log ‖z‖+h) (hr : Real.exp (-T) ≤ ‖z‖^(1-ξ)) {Z : Ω → Measure ℝ} (hZ : IsLateralGMCOf P γ Z) (hiZ : IndepFun (originRadialPath Xc) Z P) {B : Ω → BrownianPath × BrownianPath} {Z₀ : Ω → Measure ℝ} (hData : IsReflectionData P γ α₁ B Z₀) :
    let ν := Q γ-α₁
    let D := fun ω => brownianShiftPath T (radialPositiveHalf (originRadialPath Xc ω))
    let Y := fun ω => (dual_radial_scale γ ν h Xc z ω,
      (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal)
    (P.prod P).map (fun ω  => (Y ω.1, ∫⁻ t,
       if 0 < t then ENNReal.ofReal (Real.exp
        (γ * (D ω.1 (Real.toNNReal t) - ν * t))) else 0 
          ∂(Z ω.2).map  fun s => s - (T : ℝ) )) =
      (P.map Y).prod
        (((brownianMaximumReferenceLaw ν).prod P).map  fun q =>
          ENNReal.ofReal (Real.exp (γ*q.1))*twoSidedReflectionCutMass γ q.1 B Z₀ q.2 ) := by
  let A := originRadialPath Xc
  have hA := originRadialPath_aemeasurable    hc hcont
  have hB := (originRadialPath_isBrownian (P := P) (X := X) (Xc := Xc) hX hc hcont).1
  let D := fun ω => brownianShiftPath T (radialPositiveHalf (A ω))
  have hs : Measurable  fun a => brownianShiftPath T (radialPositiveHalf a)  :=
    continuous_brownianShiftPath.measurable.comp
      (measurable_const.prodMk continuous_radialPositiveHalf.measurable)
  let Qν := P.map fun ω => (B ω).1
  have hl := reflected_copied_translated_williams_joint_law  (D := D) (γ := γ) (Z := Z) (Qν := Qν) (hs.comp_aemeasurable hA : AEMeasurable D P) (Q γ-α₁) (((((hc.2.1 0 _).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp).prodMk  ((dual_outerMass_measure_measurable γ α₁ z α₂ α₃ ξ).comp_aemeasurable
(equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM)).ennreal_toReal ) (by
      rw [reflected_restarted_radial_path_law (P := P) (A := A) hA hB T]
      apply radialPositiveHalf_map_isBrownian <;> assumption) hZ (hiZ.comp₀ hA hZ.2.2.2.1 hs.aemeasurable measurable_id.aemeasurable) (show IndepFun (fun ω => brownianShiftPath T (radialPositiveHalf (originRadialPath Xc ω))) (fun ω => (dual_radial_scale γ (Q γ-α₁) h Xc z ω, (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal)) P by
      obtain ⟨N, hNm, hi, hfin, heq, _, _⟩ := reflected_copied_radial_plane_observable      hX hc hm hcont hγ hγ₂ hM
      exact (((reflected_radial_future_indep_full_past_lateral    (by fun_prop) (originRadialPath_isBrownian    hX hc hcont).1 (originRadialPath_halves_indep    hX hc hcont) hNm.subtype_mk.aemeasurable (dual_indepFun_subtype_lift     hfin hi) T).comp measurable_id
            (show Measurable (fun p  => (dualPastRestartWeight γ (Q γ-α₁) T z p.1, dualPastExteriorMass γ α₁ α₂ α₃ z (‖z‖ ^ (1 - ξ)) p)) from (show Measurable _ by
           unfold dualPastRestartWeight
           fun_prop).prodMk (by
          unfold dualPastExteriorMass
          apply reflected_chart_parameter_mass_measurable (N := (fun μ : DualLocalPlaneMeasure => μ.val)) (F := fun p => (reflected_outerRegion _).indicator
             (fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) *
               ENNReal.ofReal (dualPastReinsertionWeight γ p.1 x)) p.2) (isClosed_singleton.isOpen_compl) measurable_subtype_coe fun μ K hK => μ.property K hK
          exact (((dual_kernel_measurable ..).comp measurable_snd).ennreal_ofReal.mul
                   (show Measurable (fun p : (BrownianPath × BrownianPath) × ℂ => dualPastReinsertionWeight γ p.1 p.2) by
              exact Measurable.ite (by measurability)
                measurable_const (Real.measurable_exp.comp ((measurable_const.mul (dual_past_radial_value_measurable.comp (measurable_fst.prodMk (show Measurable  fun p : (BrownianPath × BrownianPath) × ℂ => Real.log ‖p.2‖ by fun_prop).neg))).sub
                  (by fun_prop)))).ennreal_ofReal).indicator ((show MeasurableSet (reflected_outerRegion ((‖z‖ ^ (1 - ξ)) : ℝ)) by
              unfold reflected_outerRegion
              measurability).preimage measurable_snd)))).comp measurable_id (measurable_fst.prodMk measurable_snd.ennreal_toReal)).congr (ae_of_all _ fun _ => rfl) (by
          filter_upwards [ dual_source_past_exterior_mass_eq         α₁ hγ α₂ hγ₂ α₃ hX z hM hz hfin heq hr , dual_source_radial_scale_eq_path_ae   γ (Q γ-α₁) h z hcont ] with ω hω hβω
          refine Prod.ext ?_ (congrArg ENNReal.toReal hω)
          grind [dual_path_radial_scale_eq_past])).symm (sub_pos.mpr hα₁) hData.1.1.2 T
  rw [isLateralGMCOf_map_eq     γ hZ hData.2.1,
    williams_source_input_law     γ Qν hα₁ hData hData.1.1.2] at hl
  assumption

omit hz

include hreflect hs

/-- Uniformly for roots inside the deleted disk, the inverse moment of the actual retained
zero mass has the local freezing power. No restriction on `ξ` enters this estimate. -/
theorem reflected_retainedZero_rooted_inverse_freezing :
    ∃ C ε₀ , 0 < C ∧ 0 < ε₀ ∧ ∀ r , 0 < r → r < ε₀ →
      ∀ u , ‖u‖ ≤ r →
         ∫⁻ ω,  reflectedRetainedZeroMass γ α₁ α₂ α₃ r
          (gmcRootedMeasure γ u (M ω))  ^
            (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1)) ∂P  ≤
          ENNReal.ofReal (C * r ^ ((α₁ + γ / 2 - Q γ) ^ 2 / 2)) := by
  let q  := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1
  let c  := Real.exp (-γ ^ 2 * Real.log 2) *
    ((1 / 2) ^ (γ ^ 2 / 2) * (2 : ℝ) ^ (-|γ * α₂|))
  have hc : 0 < c := by positivity
  obtain ⟨C, ε₀, hC, hε₀, hb⟩ := reflected_freezing_local_input hγ hγ₂ hα₁ hreflect hX hs hM
  refine ⟨c ^ (-q) * C, ε₀, by positivity, hε₀, ?_⟩
  intro r hr hr₀ u hu
  have hlow ω : ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2) * ((1 / 2 : ℝ) ^ (γ ^ 2 / 2) * (2 : ℝ) ^ (-|γ * α₂|))) * freezingAnnulusMassLocal γ (α₁ + γ / 2) (M ω) 0 r (1 / 2) ≤ reflectedRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u (M ω)) := by
      let E : Set ℂ := {x | r < ‖x‖ ∧ ‖x‖ < 1 / 2}
      let d (x : ℂ) := ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x))
      let c  := Real.exp (-γ ^ 2 * Real.log 2) *
        ((1 / 2 : ℝ) ^ (γ ^ 2 / 2) * (2 : ℝ) ^ (-|γ * α₂|))
      have hd : Measurable d := ENNReal.measurable_ofReal.comp
         (measurable_const.mul (measurable_pointRootPotential.comp
          (measurable_const.prodMk measurable_id))).exp 
      have hpoint x (hx : x ∈ E) :
          ENNReal.ofReal c * ENNReal.ofReal (‖x‖ ^ (-(γ * (α₁ + γ / 2)))) ≤
            d x * coulombWeight γ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ x := by
        have hn  := hr.trans hx.1
        have hx0  := norm_pos_iff.mp hn
        have hbase := reflected_outer_annular_kernel_lower γ α₂ 0 (α₁ + γ) α₃ hn hx.2 (by simp; positivity)
        rw [show α₁ + γ - γ / 2 = α₁ + γ / 2 by ring] at hbase
        have hl : ENNReal.ofReal ((1 / 2) ^ (γ ^ 2 / 2) * (2 : ℝ) ^ (-|γ * α₂|)) *
            ENNReal.ofReal (‖x‖ ^ (-(γ * (α₁ + γ / 2)))) ≤
              coulombWeight γ ![-γ / 2, α₁ + γ, α₂] ![0, 0, 1] α₃ x := by
          rw [gammaHalfKernel_coulombWeight γ _ α₂ α₃ 0 hx0 hx0 (by
              grind [norm_one]),
            ← ENNReal.ofReal_mul (by positivity)]
          gcongr
        exact (Eq.trans_le (by rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]) (mul_le_mul' le_rfl hl)).trans (Eq.trans_le (by rw [mul_assoc, reflected_coulombWeight_charge_shift γ γ α₁ α₂ α₃ 0 hx0]) (mul_le_mul' (by
            have hu :=  hu.trans_lt hx.1 
            have hp : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left ..)
            have hl := Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr (by
                 grind))) ((norm_sub_le ..).trans (by linarith) : ‖u - x‖ ≤ 2 * ‖x‖)
            rw [Real.log_mul (by norm_num) hn.ne'] at hl
            have hpu : 0 ≤ Real.log (normPlus u) := Real.log_nonneg (le_max_left ..)
            have hg : Real.log (normPlus x) - Real.log ‖x‖ - Real.log 2 ≤ gffKernel u x := by
              unfold gffKernel
              linarith
            rw [← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [Real.rpow_def_of_pos (by positivity), Real.log_div hp.ne' hn.ne', ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            nlinarith) le_rfl))
      rw [show freezingAnnulusMassLocal .. =
          ∫⁻ x in E, ENNReal.ofReal (‖x‖ ^ (-(γ * (α₁ + γ / 2)))) ∂ M ω  by simp [freezingAnnulusMassLocal, E], ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (setLIntegral_mono' ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)) hpoint).trans ((lintegral_mono' (Measure.restrict_mono (fun _ hx => hx.1.le) le_rfl) fun _ => le_rfl).trans_eq (by
         unfold reflectedRetainedZeroMass gmcRootedMeasure
         rw [restrict_withDensity (isClosed_le continuous_const continuous_norm).measurableSet, coulombMass_eq_lintegral_coulombWeight,
           lintegral_withDensity_eq_lintegral_mul _ hd (measurable_coulombWeight ..)]
         rfl))
  have hpoint ω :
       reflectedRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u (M ω))  ^ (-q) ≤
        ENNReal.ofReal (c ^ (-q)) *  freezingAnnulusMassLocal γ (α₁ + γ / 2) (M ω) 0 r (1 / 2)  ^ (-q) := by
    have h := ennreal_rpow_antitone_of_nonpos (hlow ω) (neg_nonpos.mpr (reflected_freezing_margins hγ hα₁ hreflect hs).2.1.le)
    rw [ennreal_mul_rpow_of_ne_zero_ne_top (by positivity) ENNReal.ofReal_ne_top, ENNReal.ofReal_rpow_of_pos hc] at h
    assumption
  exact ((lintegral_mono hpoint).trans ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le (mul_le_mul' le_rfl (hb r hr hr₀)))).trans_eq (by
          rw [← ENNReal.ofReal_mul (by positivity)]
          grind)

/-- Rooting and the local freezing estimate give the full deleted-disk power `κ+δ`. -/
theorem reflected_deleted_disk_weight_bound :
    ∃ C ε₀ , 0 < C ∧ 0 < ε₀ ∧ ∀ r , 0 < r → r < ε₀ →
       ∫⁻ ω, (∫⁻ x in Metric.ball 0 r,
          ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂M ω) *
         reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω)  ^
          (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1)) ∂P  ≤
      ENNReal.ofReal (C * r ^
        (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2)) := by
  let κ  := γ * (Q γ - α₁)
  let w : ℝ := (2 : ℝ) ^ |γ * α₂|
  have hκ  := mul_pos hγ (sub_pos.mpr hα₁)
  have hw : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨Cr, εr, hCr, hεr, hb⟩ := reflected_retainedZero_rooted_inverse_freezing α₁ hγ α₂ hγ₂ α₃ hX hα₁ hM hreflect hs
  obtain ⟨Cd, hCd, hdb⟩ := planar_radial_ball_bound (a := κ - 2) (by linarith)
  refine ⟨Cr * w * Cd, min εr (1 / 2), by positivity, by positivity, ?_⟩
  intro r hr hr₀
  have hrr  := (lt_min_iff.mp hr₀).1
  have hrh  := (lt_min_iff.mp hr₀).2
  let B : Set ℂ := Metric.ball 0 r
  let f : ℂ → ℝ≥0∞ := B.indicator  fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) 
  have hB : MeasurableSet B := measurableSet_ball
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp
    (gammaHalfKernel_measurable ..)).indicator hB
  have hsp :  ∫⁻ x, f x ∂gmcReferenceMeasure  ≤ ENNReal.ofReal (w * (Cd * r ^ κ)) := by
    rw [lintegral_indicator hB, gmcReferenceMeasure_restrict_unit_chart hB (by
      grind [Metric.mem_ball, dist_zero_right])]
    exact (LE.le.trans (by
       apply setLIntegral_mono' hB
       intro x hx
       rw [← ENNReal.ofReal_mul hw.le]
       apply ENNReal.ofReal_le_ofReal
       apply  show ∀ (x : ℂ) (hx : ‖x‖ < 1 / 2), gammaHalfKernel γ α₁ α₂ α₃ 0 x ≤ (2 : ℝ) ^ |γ * α₂| * ‖x‖ ^ (γ * (Q γ - α₁) - 2) by
           intro x hx
           by_cases hx0 : x = 0
           · subst x
             simp only [gammaHalfKernel, sub_zero, norm_zero, Real.zero_rpow ((div_pos (sq_pos_of_pos hγ) (by norm_num)).ne' : γ ^ 2 / 2 ≠ 0), zero_mul, zero_div]
             positivity
           have hd1 : (2 : ℝ)⁻¹ ≤ ‖x - 1‖ := by
             have hh := norm_sub_norm_le (1 : ℂ) x
             grind [norm_one, norm_sub_rev]
           have hd  := lt_of_lt_of_le (by positivity) hd1
           rw [reflected_zero_kernel_weight γ α₁ α₂ α₃ hx0 (sub_ne_zero.mp (norm_pos_iff.mp hd))]
           unfold normPlus
           rw [max_eq_left (by linarith : ‖x‖ ≤ 1), Real.one_rpow,
             div_eq_mul_inv, one_mul, mul_inv, ← Real.rpow_neg (norm_pos_iff.mpr hx0).le, ← Real.rpow_neg hd.le, show -(γ * (α₁ - γ / 2)) = γ * (Q γ - α₁) - 2 by
               unfold Q
               grind]
           have hb := coulombWeight_rpow_le   (by norm_num) hd1 (by
               grind [norm_sub_le, norm_one]) (-γ * α₂)
           exact (mul_le_mul_of_nonneg_left (by grind) (by positivity)).trans_eq (mul_comm ..) 
       grind [Metric.mem_ball, dist_zero_right]) ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le (by
apply mul_le_mul' le_rfl
simpa using hdb 0 r hr))).trans_eq (ENNReal.ofReal_mul hw.le).symm
  exact Eq.trans_le (by
          simpa only [f, lintegral_indicator hB] using
            rooted_weight_identity hX hγ hγ₂ hM hf (by
              intro x
              by_cases hx : x ∈ B
              · simp [f, indicator_of_mem hx]
              simp [f, indicator_of_notMem hx]) ((reflected_retainedZero_measure_measurable γ α₁ α₂ α₃ r).pow_const _)) (LE.le.trans (by
     apply lintegral_mono
     intro x
     by_cases hx : x ∈ B
     · apply mul_le_mul' le_rfl
       exact hb r hr hrr x (show ‖x‖ < r by grind [Metric.mem_ball, dist_zero_right]).le
     simp [indicator_of_notMem hx]) (Eq.trans_le (by rw [lintegral_mul_const _ hf, mul_comm]) ((mul_le_mul' le_rfl hsp).trans_eq (by
rw [← ENNReal.ofReal_mul (by positivity)]
grind [Real.rpow_add]))))

end DOZZ.Proofs
