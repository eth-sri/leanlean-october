/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Williams.StoppedPreterminalCylinders
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-!
# Finite-horizon Gaussian change of drift

Completing the square proves the scalar Gaussian likelihood identity. The capped
Brownian bridge and terminal value are jointly Gaussian and uncorrelated, hence
independent as actual continuous-path and scalar random variables.

The likelihood changes only the terminal Gaussian. Reconstructing from the bridge
and terminal value proves the change of drift on the entire stopped continuous
path carrier, including the terminal horizon zero. This gives the finite-time
path-law assertion of the change of drift from Gaussian inputs.

Nonnegative stopped-path tests inherit the exact likelihood identity. In
particular, a drifted barrier probability is the likelihood-weighted integral
over the original zero-drift barrier. Both directions of absolute continuity
preserve the original null sets. The later killed-density calculation must retain
its reflection cancellation before estimating the weighted integral.
-/

/-- The scalar Gaussian likelihood used in the finite-horizon Brownian tilt. -/
def brownianGaussianLikelihood (a : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (a*x-a^2*(v : ℝ)/2))

/-- The scalar likelihood is measurable. -/
theorem measurable_brownianGaussianLikelihood (a : ℝ) (v : ℝ≥0) :
    Measurable (brownianGaussianLikelihood a v) := by
  unfold brownianGaussianLikelihood
  fun_prop

/-- The actual scalar Gaussian measure tilted by its likelihood has the shifted Gaussian law. -/
theorem gaussianReal_withDensity_brownianGaussianLikelihood (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal 0 v).withDensity (brownianGaussianLikelihood a v) = gaussianReal (a*v) v := by
  rw [gaussianReal_of_var_ne_zero 0 hv,gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul volume (measurable_gaussianPDF 0 v) (measurable_brownianGaussianLikelihood a v)]
  congr 1
  funext x
  /- Completing the square identifies the scalar Gaussian tilted density pointwise. -/
  change gaussianPDF 0 v x*brownianGaussianLikelihood a v x = _
  rw [gaussianPDF,gaussianPDF,brownianGaussianLikelihood,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal,sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  field_simp
  ring
/-- Pushing forward a likelihood depending on the pushed variable gives its actual tilted marginal. -/
theorem brownian_map_withDensity_comp {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → E) (hX : Measurable X)
    (w : E → ℝ≥0∞) (hw : Measurable w) :
    (P.withDensity (fun ω => w (X ω))).map X = (P.map X).withDensity w := by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hX hS,withDensity_apply _ (hS.preimage hX),withDensity_apply _ hS]
  exact (setLIntegral_map hS hw hX).symm

/-- Brownian bridge centered at the chosen terminal time, held constant beyond that time. -/
def brownianBridgePath (T : ℝ≥0) (p : BrownianPath) : BrownianPath :=
  ⟨fun t => p (min t T)-((min t T : ℝ≥0) : ℝ)/(T : ℝ)*p T,by fun_prop⟩

/-- At a fixed terminal time the literal bridge is continuous as a function of the input path. -/
theorem continuous_brownianBridgePath (T : ℝ≥0) : Continuous (brownianBridgePath T) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : BrownianPath × ℝ≥0 => z.1 (min z.2 T)-
    (min z.2 T : ℝ)/(T : ℝ)*z.1 T)
  fun_prop

/-- The capped bridge and terminal value form one Gaussian process. -/
theorem brownianBridge_joint_isGaussian (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (T : ℝ≥0) :
    IsGaussianProcess (Sum.elim (fun t p => brownianBridgePath T p t)
      (fun (_ : Unit) p => p T)) P := by
  classical
  apply hB.isGaussianProcess.of_isGaussianProcess
  rintro (t | ⟨⟩)
  · exact ⟨{min t T,T},
      { toFun x := x ⟨min t T,by simp⟩-min t T/T*x ⟨T,by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring },by simp [brownianBridgePath]⟩
  · exact ⟨{T},
      { toFun x := x ⟨T,by simp⟩
        map_add' x y := by simp
        map_smul' c x := by simp },by simp⟩

/-- The Brownian bridge is uncorrelated with its chosen terminal value at every time. -/
theorem brownianBridge_covariance_terminal_zero (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (T t : ℝ≥0) :
    cov[(brownianBridgePath T · t),(· T); P] = 0 := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  change cov[fun p => p (min t T)-min t T/T*p T,(· T); P] = 0
  rw [covariance_fun_sub_left
    (hB.isGaussianProcess.hasGaussianLaw_eval (min t T)).memLp_two
    ((hB.isGaussianProcess.hasGaussianLaw_eval T).memLp_two.const_mul _)
    (hB.isGaussianProcess.hasGaussianLaw_eval T).memLp_two,
    covariance_const_mul_left,hB.covariance_eval,hB.covariance_eval,min_self,
    min_eq_left (by norm_num)]
  by_cases hT : T = 0
  · simp [hT, NNReal.coe_zero]
  · field_simp
    ring

/-- Independence holds for the actual continuous bridge path, rather than only its finite projections. -/
theorem brownianBridgePath_indep_terminal (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (T : ℝ≥0) :
    IndepFun (brownianBridgePath T) (· T) P := by
  change Indep (MeasurableSpace.comap (brownianBridgePath T) inferInstance)
    (MeasurableSpace.comap (· T) inferInstance) P
  rw [brownianPath_measurableSpace_eq_comap,MeasurableSpace.comap_comp]
  /- Gaussian orthogonality makes the entire capped bridge process independent of its terminal value. -/
  exact (IsGaussianProcess.indepFun_of_covariance_eq_zero (brownianBridge_joint_isGaussian P hB T)
    (fun t => ((ContinuousMap.measurable_eval t).comp (continuous_brownianBridgePath T).measurable).aemeasurable)
    (fun (_ : Unit) => (ContinuousMap.measurable_eval T).aemeasurable)
    (fun t (_ : Unit) => brownianBridge_covariance_terminal_zero P hB T t)).comp measurable_id (measurable_pi_apply ())
/-- The actual finite-horizon Brownian exponential tilt on continuous paths. -/
def brownianFiniteTilt (P : Measure BrownianPath)
    (a : ℝ) (T : ℝ≥0) : Measure BrownianPath :=
  P.withDensity (fun p => brownianGaussianLikelihood a T (p T))

/-- Reconstruct a stopped path from its bridge and terminal value. -/
def brownianBridgeReconstruct (T : ℝ≥0) (z : BrownianPath × ℝ) : BrownianPath :=
  ⟨fun t => z.1 t+((min t T : ℝ≥0) : ℝ)/(T : ℝ)*z.2,by fun_prop⟩

/-- Reconstruction is continuous on the literal continuous-path and endpoint carriers. -/
theorem continuous_brownianBridgeReconstruct (T : ℝ≥0) : Continuous (brownianBridgeReconstruct T) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (BrownianPath × ℝ) × ℝ≥0 => z.1.1 z.2+
    (min z.2 T : ℝ)/(T : ℝ)*z.1.2)
  fun_prop

/-- The bridge plus its original terminal value reconstructs the literal stopped path. -/
theorem brownianBridgeReconstruct_original (T : ℝ≥0) (p : BrownianPath) :
    brownianBridgeReconstruct T (brownianBridgePath T p,p T) = stopBrownianPath p T := by
  apply ContinuousMap.ext
  intro t
  change (p (min t T)-min t T/T*p T)+
    min t T/T*p T = p _
  ring

/-- Translating only the terminal normal produces exactly the stopped Brownian drift translation. -/
theorem brownianBridgeReconstruct_shift (a : ℝ) (T : ℝ≥0) (hT : T ≠ 0) (p : BrownianPath) :
    brownianBridgeReconstruct T (brownianBridgePath T p,p T+a*T) =
      stopBrownianPath (driftedBrownianPath a p) T := by
  apply ContinuousMap.ext
  intro t
  change (p (min t T)-min t T/T*p T)+
    min t T/T*(p T+a*T) = p (min t T)+a*min t T
  field_simp; ring

/-- The finite-horizon Gaussian change of drift on the actual stopped continuous-path carrier. -/
theorem brownianFiniteTilt_stoppedPath_map (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (a : ℝ) (T : ℝ≥0) (hT : T ≠ 0) :
    (brownianFiniteTilt P a T).map (fun p => stopBrownianPath p T) =
      P.map (fun p => stopBrownianPath (driftedBrownianPath a p) T) := by
  /- Tilting only the terminal normal preserves the independent continuous bridge law. -/
  have brownianFiniteTilt_bridge_terminal_map :
      (brownianFiniteTilt P a T).map (fun p => (brownianBridgePath T p,p T)) =
        (P.map (brownianBridgePath T)).prod (gaussianReal (a*T) T) := by
    let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
    let J : BrownianPath → BrownianPath × ℝ := fun p => (brownianBridgePath T p,p T)
    have he := brownian_map_withDensity_comp P J ((continuous_brownianBridgePath T).measurable.prodMk (ContinuousMap.measurable_eval T))
      (brownianGaussianLikelihood a T ·.2)
      ((measurable_brownianGaussianLikelihood a T).comp measurable_snd)
    have hJlaw := (brownianBridgePath_indep_terminal P hB T).map_prod_eq_prod_map_map
      (continuous_brownianBridgePath T).measurable.aemeasurable
      (ContinuousMap.measurable_eval T).aemeasurable
    change P.map J = _ at hJlaw
    rw [hJlaw,← prod_withDensity_right (measurable_brownianGaussianLikelihood a T),
      (hB.hasLaw_eval T).map_eq,gaussianReal_withDensity_brownianGaussianLikelihood a T hT] at he
    exact he
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmH := (continuous_brownianBridgePath T).measurable
  have hmY : Measurable (fun p : BrownianPath => p T) := ContinuousMap.measurable_eval T
  have hi : IndepFun (brownianBridgePath T) (fun p => p T+a*T) P := by
    simpa only [Function.comp_def,id_eq] using
      (brownianBridgePath_indep_terminal P hB T).comp measurable_id (measurable_id.add_const _)
  have hshift := hi.map_prod_eq_prod_map_map hmH.aemeasurable (hmY.add_const _).aemeasurable
  rw [(gaussianReal_add_const (hB.hasLaw_eval T) (a*(T : ℝ))).map_eq,zero_add] at hshift
  have hout := congrArg (fun μ : Measure (BrownianPath × ℝ) => μ.map (brownianBridgeReconstruct T)) ((brownianFiniteTilt_bridge_terminal_map).trans hshift.symm)
  rw [Measure.map_map (continuous_brownianBridgeReconstruct T).measurable (hmH.prodMk hmY),
    Measure.map_map (continuous_brownianBridgeReconstruct T).measurable (hmH.prodMk (hmY.add_const _))] at hout
  simpa only [Function.comp_def,brownianBridgeReconstruct_original,
    brownianBridgeReconstruct_shift a T hT] using hout
/-- Stopping at the terminal horizon leaves the barrier event unchanged. -/
theorem stopBrownianPath_barrier_iff (p : BrownianPath) (T : ℝ≥0) (β : ℝ) :
    (∀ u : ℝ≥0, u ≤ T → stopBrownianPath p T u ≤ β) ↔
      ∀ u : ℝ≥0, u ≤ T → p u ≤ β := by
  constructor <;> intro h u hu
  · simpa [stopBrownianPath,ContinuousMap.coe_mk,min_eq_left hu] using h u hu
  · change p _ ≤ β
    rw [min_eq_left hu]
    exact h u hu

/-- The tilted probability of a barrier equals the original probability for the drifted path. -/
theorem brownianFiniteTilt_barrier_probability (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (a β : ℝ) (T : ℝ≥0) (hT : T ≠ 0) :
    (brownianFiniteTilt P a T) {p | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} =
      P {p | ∀ u : ℝ≥0, u ≤ T → p u+a*u ≤ β} := by
  let A : Set BrownianPath := {p | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}
  have hA : MeasurableSet A :=
    (brownianRawFiltration _ ContinuousMap.measurable_eval).le T _
      (measurableSet_brownianPath_barrier T β)
  have hmStop : Measurable (stopBrownianPath · T) :=
    continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  have hmDrift : Measurable (fun p => stopBrownianPath (driftedBrownianPath a p) T) :=
    hmStop.comp (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
  have he := congrArg (· A) (brownianFiniteTilt_stoppedPath_map P hB a T hT)
  rw [Measure.map_apply hmStop hA,Measure.map_apply hmDrift hA] at he
  have hleft : (stopBrownianPath · T) ⁻¹' A = A := by
    ext p
    exact stopBrownianPath_barrier_iff p T β
  rw [hleft] at he
  convert he using 2
  symm
  ext p
  change (∀ u : ℝ≥0, u ≤ T → stopBrownianPath (driftedBrownianPath a p) T u ≤ β) ↔ _
  rw [stopBrownianPath_barrier_iff]
  rfl

/-- Every finite tilt is absolutely continuous with respect to the original Brownian law. -/
theorem brownianFiniteTilt_absolutelyContinuous (P : Measure BrownianPath) (a : ℝ) (T : ℝ≥0) :
    brownianFiniteTilt P a T ≪ P := withDensity_absolutelyContinuous _ _

/-- A stopped-path test is measurable as a function of its original continuous path. -/
theorem measurable_stopBrownianPath_fixed (T : ℝ≥0) : Measurable (stopBrownianPath · T) :=
  continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)

/-- The finite-horizon likelihood identity for arbitrary nonnegative stopped-path tests, including time zero. -/
theorem brownianFiniteTilt_stoppedPath_lintegral_all (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (a : ℝ) (T : ℝ≥0)
    (F : BrownianPath → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (stopBrownianPath (driftedBrownianPath a p) T) ∂P) =
      ∫⁻ p, brownianGaussianLikelihood a T (p T)*F (stopBrownianPath p T) ∂P := by
  have hmStop := measurable_stopBrownianPath_fixed T
  calc
    _ = ∫⁻ q, F q ∂P.map (fun p => stopBrownianPath (driftedBrownianPath a p) T) :=
      (lintegral_map hF (hmStop.comp (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)))).symm
    _ = ∫⁻ q, F q ∂(brownianFiniteTilt P a T).map (stopBrownianPath · T) := by
      /- The finite-horizon path-law tilt also includes the degenerate terminal horizon. -/
      congr 1
      symm
      by_cases hT : T = 0
      · rw [hT,show brownianFiniteTilt P a 0 = P by
          have he : (fun p => brownianGaussianLikelihood a 0 (p 0)) =ᵐ[P] 1 := by
            filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
            simp only [brownianGaussianLikelihood,hp,NNReal.coe_zero,mul_zero,zero_div,sub_zero,
              Real.exp_zero,ENNReal.ofReal_one,Pi.one_apply]
          rw [brownianFiniteTilt,withDensity_congr_ae he,withDensity_one]]
        congr 1
        funext p
        apply ContinuousMap.ext
        intro t
        change p (min t 0) = p (min t 0)+a*min t 0
        simp
      · exact brownianFiniteTilt_stoppedPath_map P hB a T hT
    _ = ∫⁻ p, F (stopBrownianPath p T) ∂brownianFiniteTilt P a T := lintegral_map hF hmStop
  exact lintegral_withDensity_eq_lintegral_mul P
    ((measurable_brownianGaussianLikelihood a T).comp (ContinuousMap.measurable_eval T))
    (hF.comp hmStop)

/-!
# Weighted first-hit reflection and positive-drift barriers

Reflection after the capped first hit preserves every measurable endpoint test
on the preterminal-hit event. Applying this symmetry to an endpoint below the
barrier identifies its killed mass with the reflected Gaussian upper tail.

The running maximum has no positive atom, and the terminal Gaussian has no
atoms at a positive horizon. Consequently, survival agrees almost everywhere
with the lower endpoint event minus the preterminal first-hit event.
This yields the signed endpoint integral before any estimate is applied.

The scalar Gaussian density and Lebesgue reflection turn the signed integral
into a single killed-density difference. Finite-horizon Gaussian tilting then
supplies the exact weighted density of a drifted barrier event.

The analytic kernel bound keeps the cancellation in that difference. Its
one-sided exponential first moment gives the inverse square drift factor;
the Gaussian normalization gives the horizon to the power three halves.

The final proof of `DOZZ.brownian_positiveDrift_barrier_bound` transports the
canonical estimate to an arbitrary Brownian sample space using one common
almost-everywhere continuous-path event. No additional measurability premise
is imposed on the statement.

The endpoint expectation identity is exported separately for the later
infinite-horizon maximum calculation. All equalities here concern the actual
path events and measures, rather than a separately specified kernel model.
-/

/-- First-hit reflection preserves every measurable endpoint test on the event of a preterminal hit. -/
theorem brownianPath_firstHit_endpoint_setIntegral_symmetry (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β) (T : ℝ≥0)
    (F : ℝ → ℝ) (hF : Measurable F) :
    (∫ p in {p | cappedBrownianFirstPassage β T p < T}, F (p T) ∂P) =
      ∫ p in {p | cappedBrownianFirstPassage β T p < T}, F (2*β-p T) ∂P := by
  let τ := cappedBrownianFirstPassage β T
  have hτ := cappedBrownianFirstPassage_isStoppingTime β T
  have hmτ := measurable_finite_brownian_stoppingTime _ τ hτ
  have hmV : Measurable (fun p => brownianShiftPath (τ p) p) :=
    continuous_brownianShiftPath.measurable.comp (hmτ.prodMk measurable_id)
  let H : Set BrownianPath := {p | τ p < T}
  have hH : MeasurableSet H := measurableSet_lt hmτ measurable_const
  let S : Set (ℝ≥0 × BrownianPath) := {z | z.1 < T}
  have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_const
  let G : ℝ≥0 × BrownianPath → ℝ := S.indicator (fun z => F (β+z.2 (T-z.1)))
  have hmG : Measurable G :=
    (hF.comp (measurable_const.add (measurable_brownianPath_evaluation.comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)))).indicator hS
  rw [← integral_indicator hH,← integral_indicator hH]
  have hup : (fun p => G (τ p,brownianShiftPath (τ p) p)) =ᵐ[P] H.indicator (fun p => F (p T)) := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
    by_cases hτT : τ p < T
    · have hv := cappedBrownianFirstPassage_value β T p (hp ▸ hβ) hτT
      simp only [G,S,H,Set.indicator_apply,mem_ofPred_eq,ite_eq_left hτT]
      change F (β+(_-_)) = _
      rw [add_tsub_cancel_of_le (cappedBrownianFirstPassage_le β T p),hv]
      congr 1
      ring_nf
    · simp [G,S,H,Set.indicator_apply,mem_ofPred_eq,ite_eq_right hτT]
  have hlo : (fun p => G (τ p,-brownianShiftPath (τ p) p)) =ᵐ[P]
      H.indicator (fun p => F (2*β-p T)) := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
    by_cases hτT : τ p < T
    · simp only [G,S,H,Set.indicator_apply,mem_ofPred_eq,ite_eq_left hτT]
      conv_lhs => rhs; rhs; change -(p (τ p+(T-τ p))-p (τ p))
      rw [add_tsub_cancel_of_le (cappedBrownianFirstPassage_le β T p),cappedBrownianFirstPassage_value β T p (hp ▸ hβ) hτT]
      congr 1
      ring_nf
    · simp [G,S,H,Set.indicator_apply,mem_ofPred_eq,ite_eq_right hτT]
  refine (integral_congr_ae hup).symm.trans (Eq.trans ?_ (integral_congr_ae hlo))
  refine Eq.trans (integral_map (hmτ.prodMk hmV).aemeasurable hmG.aestronglyMeasurable).symm ?_
  rw [brownianPath_bounded_restart_joint_neg P hB τ hτ T
  (cappedBrownianFirstPassage_le β T) τ (measurable_finite_stoppingTime_stopped _ τ hτ)]
  exact integral_map
    (show Measurable (fun p => (τ p,-brownianShiftPath (τ p) p)) from hmτ.prodMk hmV.neg).aemeasurable
    hmG.aestronglyMeasurable
/-- Up to Brownian null sets, survival is the lower endpoint event minus a first hit. -/
theorem brownianPath_barrier_ae_endpoint_sdiff_firstHit (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) :
    {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} =ᵐ[P]
      {p | p T < β} \ {p | cappedBrownianFirstPassage β T p < T} := by
  have hn : ∀ᵐ p ∂P, (⨆ u : Iic T, p u) ≠ β := by
    rw [ae_iff]
    simpa only [not_not] using brownianPath_runningMaximum_atom_zero P hB β hβ T hT
  filter_upwards [hn,brownianPath_crossing_ae_firstHit P hB β hβ T hT] with p hp hc
  apply propext
  constructor
  · intro h
    have hmax :=
      lt_of_le_of_ne ((brownianPath_barrier_iff_runningMaximum p T β).mp h) hp
    refine ⟨(le_ciSup (brownianPath_Iic_bddAbove p T) ⟨T,le_rfl⟩).trans_lt hmax,?_⟩
    intro hh
    obtain ⟨u,hu,hβu⟩ := (Iff.of_eq hc).mpr hh
    exact (hβu.trans (le_ciSup (brownianPath_Iic_bddAbove p T) ⟨u,hu⟩)).not_gt hmax
  · grind

/-- Weighted survival is the lower Gaussian endpoint integral minus its reflected upper tail. -/
theorem brownianPath_barrier_endpoint_integral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) (F : ℝ → ℝ) (hF : Measurable F)
    (hInt : Integrable (fun p => F (p T)) P) :
    (∫ p in {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}, F (p T) ∂P) =
      (∫ p in {p | p T < β}, F (p T) ∂P) - ∫ p in {p | β < p T}, F (2*β-p T) ∂P := by
  /- Reflect the endpoint below the barrier onto the terminal Gaussian upper tail. -/
  have brownianPath_firstHit_endpoint_below_integral :
      (∫ p in {p | cappedBrownianFirstPassage β T p < T} ∩ {p | p T < β}, F (p T) ∂P) =
        ∫ p in {p | β < p T}, F (2*β-p T) ∂P := by
    let H : Set BrownianPath := {p | cappedBrownianFirstPassage β T p < T}
    let L : Set BrownianPath := {p | p T < β}
    let U : Set BrownianPath := {p | β < p T}
    have hs := brownianPath_firstHit_endpoint_setIntegral_symmetry P hB β hβ T
      ((Iio β).indicator F) (hF.indicator measurableSet_Iio)
    have hl : (fun p : BrownianPath => (Iio β).indicator F (p T)) = L.indicator (fun p => F (p T)) := by
      funext p
      simp only [L, Set.indicator_apply, mem_Iio, mem_ofPred_eq]
    rw [hl] at hs
    conv at hs => rhs; rhs; equals U.indicator (fun p => F (2*β-p T)) =>
      funext p
      have he : 2*β-p T < β ↔ β < p T := by constructor <;> intro h <;> linarith
      simp only [U, Set.indicator_apply, mem_Iio, mem_ofPred_eq, he]
    rw [setIntegral_indicator (measurableSet_lt (ContinuousMap.measurable_eval T) measurable_const),
      setIntegral_indicator (measurableSet_lt measurable_const (ContinuousMap.measurable_eval T))] at hs
    exact hs.trans (setIntegral_congr_set (by
      filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
      apply propext
      constructor
      · grind
      · intro h
        exact ⟨cappedBrownianFirstPassage_lt_of_terminal β T p (hp ▸ hβ) h, h⟩))
  rw [setIntegral_congr_set (brownianPath_barrier_ae_endpoint_sdiff_firstHit P hB β hβ T hT)]
  conv_lhs => arg 1; arg 2; equals {p | p T < β} \ ({p | cappedBrownianFirstPassage β T p < T} ∩ {p | p T < β}) =>
    ext p
    simp only [Set.mem_sdiff,mem_inter_iff,mem_ofPred_eq]
    tauto
  rw [setIntegral_sdiff ((measurableSet_lt (measurable_finite_brownian_stoppingTime _ _ (cappedBrownianFirstPassage_isStoppingTime β T)) (measurable_const)).inter (measurableSet_lt (ContinuousMap.measurable_eval T) measurable_const))
    hInt.integrableOn inter_subset_right,
    brownianPath_firstHit_endpoint_below_integral]
/-- A continuous Brownian terminal test over an endpoint set is its Gaussian set integral. -/
theorem brownianPath_endpoint_setIntegral (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (T : ℝ≥0)
    (S : Set ℝ) (hS : MeasurableSet S) (F : ℝ → ℝ) (hF : Measurable F) :
    (∫ p in {p | p T ∈ S}, F (p T) ∂P) = ∫ x in S, F x ∂gaussianReal 0 T := by
  exact (hB.hasLaw_eval T).map_eq.symm ▸ (setIntegral_map hS hF.aestronglyMeasurable (ContinuousMap.measurable_eval T).aemeasurable).symm

/-- Real Gaussian set integrals use the literal scalar density. -/
theorem gaussianReal_setIntegral_pdf (T : ℝ≥0) (hT : T ≠ 0)
    (S : Set ℝ) (hS : MeasurableSet S) (F : ℝ → ℝ) :
    (∫ x in S, F x ∂gaussianReal 0 T) = ∫ x in S, gaussianPDFReal 0 T x * F x := by
  rw [gaussianReal_of_var_ne_zero 0 hT,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF 0 T)
      (ae_of_all _ (fun x => gaussianPDF_lt_top (μ := 0) (v := T) (x := x))) F hS]
  simp

/-- Gaussian integrability is precisely integrability against its scalar density. -/
theorem gaussianReal_integrable_pdf (T : ℝ≥0) (hT : T ≠ 0) (F : ℝ → ℝ)
    (hF : Integrable F (gaussianReal 0 T)) : Integrable (fun x => gaussianPDFReal 0 T x*F x) := by
  rw [gaussianReal_of_var_ne_zero 0 hT] at hF
  simpa using (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 T)
    (ae_of_all _ (fun x => gaussianPDF_lt_top))).mp hF

/-- Reflection around a real level exchanges the two open endpoint half lines. -/
theorem integral_reflection_Ioi (β : ℝ) (F : ℝ → ℝ) :
    (∫ x in Ioi β, F (2*β-x)) = ∫ x in Iio β, F x := by
  have hp : (2*β-·) ⁻¹' Iio β = Ioi β := by
    ext x
    simp only [mem_preimage,mem_Iio,mem_Ioi]
    constructor <;> intro h <;> linarith
  simpa only [hp] using (volume.measurePreserving_sub_left (2*β)).setIntegral_preimage_emb
    (Homeomorph.subLeft (2*β)).measurableEmbedding F (Iio β)

/-- Reflection also transports integrability on either endpoint half line. -/
theorem integrableOn_reflection_Ioi_iff (β : ℝ) (F : ℝ → ℝ) :
    IntegrableOn (fun x => F (2*β-x)) (Ioi β) ↔ IntegrableOn F (Iio β) := by
  have hp : (2*β-·) ⁻¹' Iio β = Ioi β := by
    ext x
    simp only [mem_preimage,mem_Iio,mem_Ioi]
    constructor <;> intro h <;> linarith
  simpa only [hp,Function.comp_def] using
    (volume.measurePreserving_sub_left (2*β)).integrableOn_comp_preimage
      (Homeomorph.subLeft (2*β)).measurableEmbedding (s := Iio β)

/-- The killed Brownian endpoint integral retains the full reflected density difference. -/
theorem brownianPath_barrier_killedDensity_integral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) (F : ℝ → ℝ) (hF : Measurable F)
    (hInt : Integrable F (gaussianReal 0 T))
    (hIntR : Integrable (fun x => F (2*β-x)) (gaussianReal 0 T)) :
    (∫ p in {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}, F (p T) ∂P) =
      ∫ x in Iio β, (gaussianPDFReal 0 T x-gaussianPDFReal 0 T (2*β-x))*F x := by
  rw [brownianPath_barrier_endpoint_integral P hB β hβ T hT F hF ((hB.hasLaw_eval T).integrable_comp hInt)]
  erw [brownianPath_endpoint_setIntegral P hB.toIsPreBrownianReal T (Iio β) measurableSet_Iio F hF,
    brownianPath_endpoint_setIntegral P hB.toIsPreBrownianReal T (Ioi β) measurableSet_Ioi
      (fun x => F (2*β-x)) (hF.comp (measurable_const.sub measurable_id)),
    gaussianReal_setIntegral_pdf T hT (Iio β) measurableSet_Iio F,
    gaussianReal_setIntegral_pdf T hT (Ioi β) measurableSet_Ioi (fun x => F (2*β-x))]
  have hr : (fun x => gaussianPDFReal 0 T x*F (2*β-x)) =
      (fun x => gaussianPDFReal 0 T (2*β-x)*F x) ∘ (2*β-·) := by
    funext x
    have he : 2*β-(2*β-x) = x := by ring_nf
    simp only [Function.comp_def,he]
  have hiR := (integrableOn_reflection_Ioi_iff β (fun x => gaussianPDFReal 0 T (2*β-x)*F x)).mp
    (by simpa only [Function.comp_def] using
      (show IntegrableOn ((fun x => gaussianPDFReal 0 T (2*β-x)*F x) ∘ (2*β-·)) (Ioi β) from
        hr ▸ (gaussianReal_integrable_pdf T hT _ hIntR).integrableOn))
  rw [hr]
  conv_lhs => rhs; equals ∫ x in Iio β, gaussianPDFReal 0 T (2*β-x)*F x =>
    exact integral_reflection_Ioi β (fun x => gaussianPDFReal 0 T (2*β-x)*F x)
  rw [← integral_sub (gaussianReal_integrable_pdf T hT F hInt).integrableOn hiR]
  grind

/-- The terminal likelihood is integrable under any scalar Gaussian law. -/
theorem integrable_real_brownianGaussianLikelihood (a : ℝ) (T : ℝ≥0) :
    Integrable (fun x => Real.exp (a*x-a^2*T/2)) (gaussianReal 0 T) := by
  have he : (fun x => Real.exp (a*x-a^2*T/2)) =
      fun x => Real.exp (a*x)*Real.exp (-(a^2*T/2)) := by
    funext x
    rw [← Real.exp_add]
    congr 1
  exact he ▸ (integrable_exp_mul_gaussianReal a).mul_const _

/-!
# Drifted maxima and positive first-hit lifetimes

The finite-horizon killed endpoint formula gives an exact signed difference
of drifted Gaussian endpoint probabilities. Its reflected term has coefficient
`exp (2 * a * β)` and the opposite terminal drift.

For negative drift this term supplies the matching lower bound for the maximum.
The omitted Gaussian term is bounded by one; the remaining terminal lower tail
has an explicit Gaussian exponential bound. Letting integer horizons tend to
infinity recovers the sharp exponential maximum tail.

At level zero, positive levels decreasing to zero give probability one. Transport
through the actual continuous-path Brownian law yields the statement
`DOZZ.negativeDriftBrownian_maximum_tail` on an arbitrary sample space, without
an extra measurability premise.

Positive drift reaches every fixed real upper level almost surely: the no-hit
event is contained in every terminal lower tail, whose probability tends to zero.
A nonempty hitting set and continuity give no overshoot and positive lifetime
when the initial value is strictly below the level.

Finite-horizon drifted maximum atoms vanish by Gaussian tilting and absolute
continuity. Thus the literal first-hit lifetime tail agrees with the closed
barrier event, and inherits its exact Gaussian endpoint expression.

These lifetime assertions use the first-passage convention directly. They never
infer a hit from the infimum of an empty hitting set. The almost sure hitting
assertion removes that exceptional convention before the finite sublevel
equivalence is used.

The reversed marked-path law and Williams decomposition are separate results.
This module supplies their actual hitting and lifetime inputs; it makes no Markov
assertion at a last-exit time.
-/

/-- A scalar terminal likelihood converts Gaussian set integrals to drifted Gaussian mass. -/
theorem gaussianReal_likelihood_setIntegral (a : ℝ) (T : ℝ≥0) (hT : T ≠ 0)
    (S : Set ℝ) (hS : MeasurableSet S) :
    (∫ x in S, Real.exp (a*x-a^2*T/2) ∂gaussianReal 0 T) =
      (gaussianReal (a*T) T).real S := by
  rw [Measure.real]
  conv_rhs => rhs; equals ENNReal.ofReal (∫ x in S, Real.exp (a*x-a^2*T/2) ∂gaussianReal 0 T) =>
    rw [← gaussianReal_withDensity_brownianGaussianLikelihood a T hT,
      withDensity_apply _ hS]
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrable_real_brownianGaussianLikelihood a T).integrableOn
      (ae_of_all _ (fun x => (Real.exp_pos _).le))).symm
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun x => (Real.exp_pos _).le))]

/-- A reflected endpoint likelihood carries the exponential height factor and the opposite drift. -/
theorem gaussianReal_reflected_likelihood_setIntegral (a β : ℝ) (T : ℝ≥0) (hT : T ≠ 0)
    (S : Set ℝ) (hS : MeasurableSet S) :
    (∫ x in S, Real.exp (a*(2*β-x)-a^2*T/2) ∂gaussianReal 0 T) =
      Real.exp (2*a*β)*(gaussianReal ((-a)*T) T).real S := by
  conv_lhs => arg 2; equals fun x => Real.exp (2*a*β)*Real.exp ((-a)*x-(-a)^2*T/2) =>
    funext x
    rw [← Real.exp_add]
    congr 1
    ring_nf
  rw [integral_const_mul, gaussianReal_likelihood_setIntegral (-a) T hT S hS]

/-- The exact real probability of a finite-horizon drifted maximum exceeding a positive level. -/
theorem brownianPath_drift_finiteMaximum_real (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) :
    P.real {p | ∃ u ≤ T, β < p u+a*u} =
      1-(gaussianReal (a*T) T).real (Iio β) +
        Real.exp (2*a*β)*(gaussianReal ((-a)*T) T).real (Ioi β) := by
  /- The exact signed Gaussian endpoint difference for survival is nonnegative. -/
  have brownianPath_drift_barrier_endpoint_difference_nonneg :
      0 ≤ (gaussianReal (a*T) T).real (Iio β) -
        Real.exp (2*a*β)*(gaussianReal ((-a)*T) T).real (Ioi β) := by
    let F : ℝ → ℝ := fun x => Real.exp (a*x-a^2*T/2)
    have hmF : Measurable F := by fun_prop
    have hi := (hB.hasLaw_eval T).integrable_comp
      (integrable_real_brownianGaussianLikelihood a T)
    simp only [Function.comp_def] at hi
    have hn : 0 ≤ ∫ p in {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}, F (p T) ∂P :=
      integral_nonneg (fun p => (Real.exp_pos _).le)
    rw [brownianPath_barrier_endpoint_integral P hB β hβ T hT F hmF hi] at hn
    change 0 ≤ (∫ p in {p | p T ∈ Iio β}, F (p T) ∂P) -
      (∫ p in {p | p T ∈ Ioi β}, F (2*β-p T) ∂P) at hn
    rw [brownianPath_endpoint_setIntegral P hB.toIsPreBrownianReal T (Iio β) measurableSet_Iio F hmF,
      brownianPath_endpoint_setIntegral P hB.toIsPreBrownianReal T (Ioi β) measurableSet_Ioi
        (fun x => F (2*β-x)) (hmF.comp (measurable_const.sub measurable_id))] at hn
    simpa only [F,gaussianReal_likelihood_setIntegral a T hT _ measurableSet_Iio,
      gaussianReal_reflected_likelihood_setIntegral a β T hT _ measurableSet_Ioi] using hn
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let A : Set BrownianPath := {p | ∀ u : ℝ≥0, u ≤ T → p u+a*u ≤ β}
  have hmDrift : Measurable (brownianDriftPath a) :=
    continuous_brownianDriftPath.measurable.comp (measurable_const.prodMk measurable_id)
  have hA : MeasurableSet A := ((brownianRawFiltration _ ContinuousMap.measurable_eval).le T _
    (measurableSet_brownianPath_barrier T β)).preimage hmDrift
  conv_lhs => rhs; equals Aᶜ =>
    ext p
    simp only [A,mem_compl_iff,mem_ofPred_eq,not_forall,not_le,exists_prop]
  rw [measureReal_compl hA, probReal_univ]
  /- The two reflected endpoint integrals are the real expectation of drifted survival. -/
  have he :
      P {p | ∀ u : ℝ≥0, u ≤ T → p u+a*u ≤ β} =
        ENNReal.ofReal ((∫ x in Iio β, Real.exp (a*x-a^2*T/2) ∂gaussianReal 0 T) -
          ∫ x in Ioi β, Real.exp (a*(2*β-x)-a^2*T/2) ∂gaussianReal 0 T) := by
    let F : ℝ → ℝ := fun x => Real.exp (a*x-a^2*T/2)
    have hF : Measurable F := by fun_prop
    have hiP := (hB.hasLaw_eval T).integrable_comp
      (integrable_real_brownianGaussianLikelihood a T)
    simp only [Function.comp_def] at hiP
    rw [show P {p | ∀ u : ℝ≥0, u ≤ T → p u+a*u ≤ β} =
        ∫⁻ p in {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β},
          brownianGaussianLikelihood a T (p T) ∂P by
        rw [← brownianFiniteTilt_barrier_probability P hB.toIsPreBrownianReal a β T hT,brownianFiniteTilt,
          withDensity_apply _
            ((brownianRawFiltration _ (fun t => ContinuousMap.measurable_eval t)).le T _
              (measurableSet_brownianPath_barrier T β))]]
    change (∫⁻ p in {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}, ENNReal.ofReal (F (p T)) ∂P) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hiP.integrableOn (ae_of_all _ (fun p => (Real.exp_pos _).le)),
      brownianPath_barrier_endpoint_integral P hB β hβ T hT F hF hiP]
    congr 1
    erw [brownianPath_endpoint_setIntegral P hB.toIsPreBrownianReal T _ measurableSet_Iio F hF,
      brownianPath_endpoint_setIntegral P hB.toIsPreBrownianReal T (Ioi β) measurableSet_Ioi
        (fun x => F (2*β-x)) (hF.comp (measurable_const.sub measurable_id))]
  rw [gaussianReal_likelihood_setIntegral a T hT (Iio β) measurableSet_Iio,
    gaussianReal_reflected_likelihood_setIntegral a β T hT (Ioi β) measurableSet_Ioi] at he
  rw [Measure.real, show P A = _ from he, ENNReal.toReal_ofReal
        (brownianPath_drift_barrier_endpoint_difference_nonneg)]
  ring_nf
/-- The positive-drift Gaussian terminal lower tail has an explicit exponentially decaying bound. -/
theorem brownian_gaussian_positiveDrift_lowerTail_le (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (ν β : ℝ) (hν : 0 ≤ ν) (T : ℝ≥0) :
    gaussianReal (ν*(T : ℝ)) T (Iic β) ≤ ENNReal.ofReal (Real.exp (ν*β-ν^2*(T : ℝ)/2)) := by
  conv_lhs => equals P {p : BrownianPath | p T+ν*T ≤ β} =>
    rw [← show P.map (· T+ν*(T : ℝ)) = gaussianReal (ν*T) T by
      simpa using (gaussianReal_add_const (hB.hasLaw_eval T) _).map_eq, Measure.map_apply
      (show Measurable (fun p : BrownianPath => p T+ν*(T : ℝ)) from
        (ContinuousMap.measurable_eval T).add measurable_const) measurableSet_Iic]
    rfl
  convert brownian_terminal_event_bound hB T ν (ν*β-ν^2*(T : ℝ))
    {p : BrownianPath | p T+ν*(T : ℝ) ≤ β} (fun p hp => by
      have hm := mul_le_mul_of_nonneg_left hp hν
      linarith) using 1
  congr 2
  ring_nf

/-- The Gaussian error in the reflected finite-horizon lower bound vanishes at integer horizons. -/
theorem tendsto_brownian_negativeDrift_tail_error (ν β : ℝ) (hν : 0 < ν) :
    Tendsto (fun n : ℕ => Real.exp (ν*β-ν^2*(n+1)/2)) atTop (𝓝 0) := by
  have hp : 0 < ν^2/2 := by positivity
  conv => arg 1; equals fun n : ℕ => Real.exp (ν*β-ν^2/2)*Real.exp (-((ν^2/2)*n)) =>
    funext n
    rw [← Real.exp_add]
    congr 1
    ring_nf
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hp tendsto_natCast_atTop_atTop)).const_mul (Real.exp (ν*β-ν^2/2))

/-- The all-time negative-drift maximum has the sharp exponential tail at positive levels. -/
theorem brownianPath_negativeDrift_maximum_tail_pos (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν x : ℝ) (hν : 0 < ν) (hx : 0 < x) :
    P {p | ∃ t : ℝ≥0, x < p t-ν*t} = ENNReal.ofReal (Real.exp (-2*ν*x)) := by
  /- The all-time maximum of a negative-drift continuous Brownian path satisfies the sharp exponential upper bound. -/
  have brownianPath_negativeDrift_maximum_le :
      P {p | ∃ t : ℝ≥0, x < p t-ν*t} ≤ ENNReal.ofReal (Real.exp (-2*ν*x)) := by
    conv_lhs => rhs; equals ⋃ n : ℕ, {p | ∃ t ≤ (n : ℝ≥0), x < p t-ν*t} =>
      simpa [sub_eq_add_neg,neg_mul] using brownianPath_drift_crossing_eq_iUnion (-ν) x
    rw [(Monotone.measure_iUnion (by
      intro n m hnm p
      rintro ⟨t,ht,hx⟩
      exact ⟨t,ht.trans (Nat.cast_le.mpr hnm),hx⟩))]
    exact iSup_le (fun n => brownianPath_negativeDrift_finiteMaximum_le P hB ν x hx n)
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  apply le_antisymm (brownianPath_negativeDrift_maximum_le)
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  apply le_of_tendsto' (by
    simpa only [sub_zero,mul_one] using
      ((tendsto_const_nhds (x := 1)).sub (tendsto_brownian_negativeDrift_tail_error ν x hν)).const_mul
        (Real.exp (-2*ν*x)))
  intro n
  let T := (n : ℝ≥0)+1
  /- The reflected Gaussian term gives a quantitative matching lower bound for finite maxima. -/
  have hfinite :
      Real.exp (-2*ν*x)*(1-Real.exp (ν*x-ν^2*T/2)) ≤
        P.real {p | ∃ u ≤ T, x < p u-ν*(u : ℝ)} := by
    have he := brownianPath_drift_finiteMaximum_real P hB (-ν) x hx T (by positivity)
    simp only [neg_mul,← sub_eq_add_neg,neg_neg] at he
    rw [he]
    have hCDF := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
      (brownian_gaussian_positiveDrift_lowerTail_le P hB.toIsPreBrownianReal ν x hν.le T)
    conv_rhs => rhs; rhs; equals 1-(gaussianReal (ν*T) T).real (Iic x) =>
      simpa only [compl_Iic] using
        (probReal_compl_eq_one_sub (μ := gaussianReal (ν*T) T) measurableSet_Iic)
    have hi : (gaussianReal (-(ν*T)) T).real (Iio x) ≤ 1 := measureReal_le_one
    conv_rhs => rhs; lhs; rhs; equals -2*ν*x => ring_nf
    change (gaussianReal (ν*T) T).real _ ≤ _ at hCDF
    have hm := mul_le_mul_of_nonneg_left hCDF (Real.exp_pos (-2*ν*x)).le
    linarith
  exact hfinite.trans (measureReal_mono (by
    rintro p ⟨u,_,hu⟩
    exact ⟨u,hu⟩) (measure_ne_top _ _))

/-- The exact negative-drift maximum tail on the actual canonical continuous-path carrier. -/
theorem brownianPath_negativeDrift_maximum_tail (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν x : ℝ) (hν : 0 < ν) (hx : 0 ≤ x) :
    P {p | ∃ t : ℝ≥0, x < p t-ν*t} = ENNReal.ofReal (Real.exp (-2*ν*x)) := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]
    conv_lhs => equals 1 =>
      let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
      apply le_antisymm prob_le_one
      rw [← ENNReal.ofReal_one,ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      apply le_of_tendsto' (by
        have hz : Tendsto (fun n : ℕ => -2*ν*(1/(n+1))) atTop (𝓝 0) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (-2*ν)
        simpa only [Real.exp_zero,Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hz)
      intro n
      have hx : 0 < 1/((n : ℝ)+1) := by positivity
      rw [← ENNReal.toReal_ofReal (Real.exp_pos _).le,
        ← brownianPath_negativeDrift_maximum_tail_pos P hB ν _ hν hx, ← Measure.real]
      apply measureReal_mono _ (measure_ne_top _ _)
      gcongr
    simp
  · exact brownianPath_negativeDrift_maximum_tail_pos P hB ν x hν h

/-- Proof of `DOZZ.negativeDriftBrownian_maximum_tail`. -/
theorem negativeDriftBrownian_maximum_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : ProbabilityTheory.IsBrownianReal B P) (ν x : ℝ)
    (hν : 0 < ν) (hx : 0 ≤ x) :
    P {ω | ∃ t : ℝ≥0, x < B t ω - ν * t} = ENNReal.ofReal (Real.exp (-2 * ν * x)) := by
  let X := brownianContinuousPath B
  have hm : AEMeasurable X P := aemeasurable_brownianContinuousPath hB
  have hS : MeasurableSet {p : BrownianPath | ∃ t : ℝ≥0, x < p t-ν*t} := by
    simpa [sub_eq_add_neg,neg_mul] using measurableSet_brownianPath_drift_crossing (-ν) x
  have he : P {ω | ∃ t : ℝ≥0, x < B t ω-ν*(t : ℝ)} =
      (P.map X) {p : BrownianPath | ∃ t : ℝ≥0, x < p t-ν*(t : ℝ)} := by
    rw [Measure.map_apply_of_aemeasurable hm hS]
    apply measure_congr
    filter_upwards [brownianContinuousPath_eval_ae hB] with ω hω
    apply propext
    simp only [mem_preimage,mem_ofPred_eq,X,hω]
  exact he ▸ brownianPath_negativeDrift_maximum_tail _ (brownianContinuousPath_isBrownian hB) ν x hν hx
/-- A positive-drift Brownian path reaches every fixed real upper level almost surely. -/
theorem brownianPath_positiveDrift_hits_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν c : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, ∃ u : ℝ≥0, c ≤ driftedBrownianPath ν p u := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let E := {p | ¬∃ u : ℝ≥0, c ≤ driftedBrownianPath ν p u}
  have hle (n : ℕ) : P E ≤ ENNReal.ofReal (Real.exp (ν*c-ν^2*(n+1)/2)) := by
    let T := (n : ℝ≥0)+1
    have hl := brownian_gaussian_positiveDrift_lowerTail_le P hB.toIsPreBrownianReal ν c hν.le T
    conv at hl => lhs; equals P {p : BrownianPath | p T+ν*(T : ℝ) ≤ c} =>
      rw [← show P.map (fun p : BrownianPath => p T+ν*(T : ℝ)) = gaussianReal (ν*(T : ℝ)) T by
        simpa using (gaussianReal_add_const (hB.hasLaw_eval T) (ν*(T : ℝ))).map_eq, Measure.map_apply
        (show Measurable (fun p : BrownianPath => p T+ν*(T : ℝ)) from
          (ContinuousMap.measurable_eval T).add measurable_const) measurableSet_Iic]
      rfl
    simpa only [T,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] using (measure_mono (by
      intro p hp
      exact (not_le.mp (hp ⟨T,·⟩)).le)).trans hl
  have hz := ((ENNReal.toReal_eq_zero_iff (P E)).mp (le_antisymm (ge_of_tendsto' (tendsto_brownian_negativeDrift_tail_error ν c hν)
      (fun n => ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hle n))) ENNReal.toReal_nonneg)).resolve_right
      (measure_ne_top _ _)
  assumption

/-- For a continuous path which starts below a level, a nonempty hitting set has no overshoot. -/
theorem firstPassageTime_value_of_hit (p : BrownianPath) (c : ℝ) (hp0 : p 0 < c)
    (hh : ∃ u : ℝ≥0, c ≤ p u) : p (firstPassageTime p c) = c := by
  obtain ⟨u,hcu⟩ := hh
  let T := u+1
  have huT := lt_add_one u
  have ht : firstPassageTime p c ≤ u := csInf_le (OrderBot.bddBelow _) hcu
  have he := firstPassageTime_eq_capped_of_hit p c T ⟨u,huT.le,hcu⟩
  rw [he] at ht ⊢
  exact cappedBrownianFirstPassage_value c T p hp0 (ht.trans_lt huT)

/-- The literal first-hit lifetime is positive whenever the path starts strictly below the level. -/
theorem firstPassageTime_pos_of_hit (p : BrownianPath) (c : ℝ) (hp0 : p 0 < c)
    (hh : ∃ u : ℝ≥0, c ≤ p u) : 0 < firstPassageTime p c := by
  apply pos_iff_ne_zero.mpr
  intro he
  have hv := firstPassageTime_value_of_hit p c hp0 hh
  rw [he] at hv
  exact hp0.ne hv

/-- Positive-drift first hits have positive lifetime and hit their level exactly, almost surely. -/
theorem brownianPath_positiveDrift_firstHit_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν c : ℝ) (hν : 0 < ν) (hc : 0 < c) :
    ∀ᵐ p ∂P, 0 < firstPassageTime (driftedBrownianPath ν p) c ∧
      driftedBrownianPath ν p (firstPassageTime (driftedBrownianPath ν p) c) = c := by
  filter_upwards [hB.eval_zero_ae_eq_zero,brownianPath_positiveDrift_hits_ae P hB ν c hν] with p hp hh
  have hp0 : driftedBrownianPath ν p 0 < c := by
    change _+_ < c
    simpa only [NNReal.coe_zero,mul_zero,add_zero,hp] using hc
  exact ⟨firstPassageTime_pos_of_hit _ c hp0 hh,firstPassageTime_value_of_hit _ c hp0 hh⟩
/-- Stopping at the terminal horizon preserves the entire compact running maximum. -/
theorem brownianPath_runningMaximum_stop (p : BrownianPath) (T : ℝ≥0) :
    (⨆ u : Iic T, stopBrownianPath p T u) = ⨆ u : Iic T, p u := by
  congr 1
  funext u
  change p _ = _
  rw [min_eq_left (α := ℝ≥0) u.2]

/-- Every finite-horizon drifted running maximum has no atom at a positive level. -/
theorem brownianPath_drift_runningMaximum_atom_zero (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) :
    P {p | (⨆ u : Iic T, driftedBrownianPath a p u) = β} = 0 := by
  let E : Set BrownianPath := {p | (⨆ u : Iic T, p u) = β}
  have hmM : Measurable (fun p : BrownianPath => ⨆ u : Iic T, p u) :=
    (measurable_brownianPath_runningMaximum T).mono
      ((brownianRawFiltration _ ContinuousMap.measurable_eval).le T) le_rfl
  have hE : MeasurableSet E := measurableSet_eq_fun hmM measurable_const
  have hmStop := measurable_stopBrownianPath_fixed T
  have he : P {p | (⨆ u : Iic T, driftedBrownianPath a p u) = β} = brownianFiniteTilt P a T E := by
    trans ((brownianFiniteTilt P a T).map (stopBrownianPath · T)) E
    · trans (P.map (fun p => stopBrownianPath (driftedBrownianPath a p) T)) E
      · simp [Measure.map_apply (show Measurable (fun p => stopBrownianPath (driftedBrownianPath a p) T) from hmStop.comp (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))) hE,
          E, brownianPath_runningMaximum_stop]
      rw [brownianFiniteTilt_stoppedPath_map P hB.toIsPreBrownianReal a T hT]
    simp [Measure.map_apply hmStop hE, E, brownianPath_runningMaximum_stop]
  exact he ▸ brownianFiniteTilt_absolutelyContinuous P a T (brownianPath_runningMaximum_atom_zero P hB β hβ T hT)

/-!
# Actual killed endpoint measures

The reflected endpoint expectation identifies the pushforward of the actual
surviving Brownian paths with a Lebesgue density. Its nonnegativity and
integrability are proved before the measure identity is used.

Gaussian tilting gives the same identification with arbitrary real drift.
Reflection and translation give the killed transition kernel on the positive
half line, for either sign of drift and every positive initial state.

The resulting kernel is measurable, nonnegative and has at most unit mass.
Every measurable nonnegative endpoint test inherits the exact integral formula.
The argument also identifies strict and closed barriers almost everywhere by
excluding the positive-level finite-maximum atom.

Exchanging the two states and reversing the drift transposes the kernel. This
is the scalar cancellation used by the ceiling-grid first-hit reversal proof.
The actual multi-time killed Markov factorization and lifetime-marked reversal
are later steps; neither is inferred merely from the scalar kernel identity.
-/

/-- The reflected scalar endpoint density for survival below a positive barrier. -/
def brownianUpperKilledPDFReal (β : ℝ) (T : ℝ≥0) : ℝ → ℝ :=
  (Iio β).indicator (fun x => gaussianPDFReal 0 T x-gaussianPDFReal 0 T (2*β-x))

/-- The literal reflected density is measurable. -/
theorem measurable_brownianUpperKilledPDFReal (β : ℝ) (T : ℝ≥0) :
    Measurable (brownianUpperKilledPDFReal β T) := by
  apply Measurable.indicator _ measurableSet_Iio
  fun_prop

/-- The reflected upper-barrier density is nonnegative. -/
theorem brownianUpperKilledPDFReal_nonneg (β : ℝ) (hβ : 0 < β) (T : ℝ≥0) (hT : T ≠ 0) (x : ℝ) :
    0 ≤ brownianUpperKilledPDFReal β T x := by
  classical
  by_cases hx : x < β
  · have hd := gaussianKernelDifference_nonneg _ _ β (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)) (sub_nonneg.mpr hx.le) hβ.le
    have hsq : (β-x-β)^2 = x^2 := by ring_nf
    have hr : β-x+β = 2*β-x := by ring_nf
    simp only [hsq,hr] at hd
    simp only [brownianUpperKilledPDFReal,Set.indicator_apply,mem_Iio,ite_eq_left hx,gaussianPDFReal,sub_zero]
    simpa only [mul_sub,neg_div] using mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (2*Real.pi*(T : ℝ)))) hd
  · simp [brownianUpperKilledPDFReal, Set.indicator_apply, mem_Iio, ite_eq_right hx]

/-- The actual surviving Brownian endpoint measure is the reflected Gaussian density. -/
theorem brownianPath_barrier_endpoint_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) :
    (P.restrict {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}).map (· T) =
      volume.withDensity (fun x => ENNReal.ofReal (brownianUpperKilledPDFReal β T x)) := by
  classical
  /- The reflected endpoint difference is genuinely Lebesgue-integrable. -/
  have integrable_brownianUpperKilledPDFReal : Integrable (brownianUpperKilledPDFReal β T) := by
    apply (integrable_gaussianPDFReal 0 T).mono' (measurable_brownianUpperKilledPDFReal β T).aestronglyMeasurable
    exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (brownianUpperKilledPDFReal_nonneg β hβ T hT x)]
      /- The killed density is pointwise dominated by the original Gaussian endpoint density. -/
      classical
      by_cases hx : x < β
      · simp only [brownianUpperKilledPDFReal,Set.indicator_apply,mem_Iio,ite_eq_left hx]
        exact sub_le_self _ (gaussianPDFReal_nonneg _ _ _)
      · simp only [brownianUpperKilledPDFReal,Set.indicator_apply,mem_Iio,ite_eq_right hx]
        exact gaussianPDFReal_nonneg _ _ _)
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let A : Set BrownianPath := {p | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}
  apply Measure.ext
  intro S hS
  let F := S.indicator (fun _ => (1 : ℝ))
  have hiR : Integrable (fun x => F (2*β-x)) (gaussianReal 0 T) := by
    have he : (fun x => F (2*β-x)) = ((2*β-·) ⁻¹' S).indicator (fun _ => 1) := by
      funext x
      simp only [F,Set.indicator_apply,mem_preimage]
    exact (integrable_const (1 : ℝ)).indicator (hS.preimage (measurable_const.sub measurable_id))
  conv_lhs => equals ENNReal.ofReal (∫ p in A, F (p T) ∂P) =>
    symm
    have he : (fun p : BrownianPath => F (p T)) = ((· T) ⁻¹' S).indicator (fun _ => (1 : ℝ)) := by
      funext p
      simp only [F,Set.indicator_apply,mem_preimage]
    simp only [he, setIntegral_indicator (hS.preimage (ContinuousMap.measurable_eval T)),
      integral_const, smul_eq_mul, mul_one]
    rw [Measure.map_apply (ContinuousMap.measurable_eval T) hS,
      Measure.restrict_apply (hS.preimage (ContinuousMap.measurable_eval T)), inter_comm,
      Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [brownianPath_barrier_killedDensity_integral P hB β hβ T hT F (measurable_const.indicator hS) ((integrable_const (1 : ℝ)).indicator hS) hiR]
  conv_lhs => rhs; equals ∫ x in S, brownianUpperKilledPDFReal β T x =>
    rw [← integral_indicator measurableSet_Iio,← integral_indicator hS]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases h1 : x < β <;> by_cases h2 : x ∈ S <;>
      simp only [F,brownianUpperKilledPDFReal,Set.indicator_apply,mem_Iio,
        h1,h2,ite_true,ite_false,mul_one,mul_zero]
  rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_brownianUpperKilledPDFReal).integrableOn
    (ae_of_all _ (brownianUpperKilledPDFReal_nonneg β hβ T hT))]
/-- Drifted barrier events are measurable on the actual continuous-path carrier. -/
theorem measurableSet_brownianPath_drift_barrier (a β : ℝ) (T : ℝ≥0) :
    MeasurableSet {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u+a*u ≤ β} := by
  exact ((brownianRawFiltration _ ContinuousMap.measurable_eval).le T _
    (measurableSet_brownianPath_barrier T β)).preimage (continuous_brownianDriftPath.measurable.comp (measurable_const.prodMk measurable_id))

/-- Gaussian tilting identifies the surviving drifted endpoint measure with the original surviving tilted measure. -/
theorem brownianPath_drift_barrier_endpoint_map_eq_tilt (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (a β : ℝ)
    (T : ℝ≥0) (hT : T ≠ 0) :
    (P.restrict {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u+a*u ≤ β}).map
      (fun p => p T+a*T) =
      ((brownianFiniteTilt P a T).restrict {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}).map (· T) := by
  let A : Set BrownianPath := {p | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}
  have hmStop := measurable_stopBrownianPath_fixed T
  apply Measure.ext
  intro S hS
  let E := (· T) ⁻¹' S ∩ A
  have hE := (hS.preimage (ContinuousMap.measurable_eval T)).inter ((brownianRawFiltration _ ContinuousMap.measurable_eval).le T _
    (measurableSet_brownianPath_barrier T β))
  have hmap := congrArg (· E)
    (brownianFiniteTilt_stoppedPath_map P hB a T hT)
  rw [Measure.map_apply hmStop hE,
    Measure.map_apply (show Measurable (fun p => stopBrownianPath (driftedBrownianPath a p) T) from hmStop.comp (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))) hE] at hmap
  have hzero : (stopBrownianPath · T) ⁻¹' E = (· T) ⁻¹' S ∩ A := by
    ext p
    change stopBrownianPath p T T ∈ S ∧ (∀ u : ℝ≥0, u ≤ T → stopBrownianPath p T u ≤ β) ↔ _
    rw [stopBrownianPath_barrier_iff]
    change p _ ∈ S ∧ _ ↔ _
    rw [min_self]
    rfl
  rw [hzero] at hmap
  conv at hmap => rhs; rhs; equals (fun p => p T+a*T) ⁻¹' S ∩ {p | ∀ u : ℝ≥0, u ≤ T → p u+a*u ≤ β} =>
    ext p
    change stopBrownianPath (driftedBrownianPath a p) T T ∈ S ∧
      (∀ u : ℝ≥0, u ≤ T → stopBrownianPath (driftedBrownianPath a p) T u ≤ β) ↔ _
    rw [stopBrownianPath_barrier_iff]
    change p (min T T)+a*min T T ∈ S ∧ _ ↔ _
    rw [min_self]
    rfl
  rw [Measure.map_apply
      (show Measurable (fun p : BrownianPath => p T+a*(T : ℝ)) from (ContinuousMap.measurable_eval T).add measurable_const) hS,
    Measure.map_apply (ContinuousMap.measurable_eval T) hS,
    Measure.restrict_apply (hS.preimage (show Measurable (fun p : BrownianPath => p T+a*(T : ℝ)) from
      (ContinuousMap.measurable_eval T).add measurable_const)),
    Measure.restrict_apply (hS.preimage (ContinuousMap.measurable_eval T))]
  exact hmap.symm

/-- The actual endpoint of a surviving drifted path has the likelihood-weighted reflected density. -/
theorem brownianPath_drift_barrier_endpoint_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) :
    (P.restrict {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u+a*u ≤ β}).map
      (fun p => p T+a*T) =
      volume.withDensity (fun x => ENNReal.ofReal (brownianUpperKilledPDFReal β T x)*brownianGaussianLikelihood a T x) := by
  let A : Set BrownianPath := {p | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}
  rw [brownianPath_drift_barrier_endpoint_map_eq_tilt P hB.toIsPreBrownianReal a β T hT,
    brownianFiniteTilt,restrict_withDensity ((brownianRawFiltration _ (fun t => ContinuousMap.measurable_eval t)).le T _
      (measurableSet_brownianPath_barrier T β)),
    brownian_map_withDensity_comp (P.restrict A) _ (ContinuousMap.measurable_eval T)
      (brownianGaussianLikelihood a T) (measurable_brownianGaussianLikelihood a T),
    brownianPath_barrier_endpoint_map P hB β hβ T hT,
    ← withDensity_mul volume (measurable_brownianUpperKilledPDFReal β T).ennreal_ofReal
      (measurable_brownianGaussianLikelihood a T)]
  rfl
/-- Reflecting a scalar Lebesgue density around a level composes the density with that reflection. -/
theorem brownian_scalar_reflection_withDensity (c : ℝ) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    (volume.withDensity w).map (c-·) = volume.withDensity (fun y => w (c-y)) := by
  let f := (c-·)
  have hf : Measurable f := measurable_const.sub measurable_id
  have hmap := brownian_map_withDensity_comp volume f hf (fun y => w (f y)) (hw.comp hf)
  conv at hmap => lhs; rhs; rhs; equals w =>
    funext x
    conv_lhs => arg 1; equals x => dsimp [f]; ring_nf
  rw [(volume.measurePreserving_sub_left c).map_eq] at hmap
  exact hmap

/-- Reflecting the surviving upper endpoint measure gives the actual lower-killed drifted endpoint. -/
theorem brownianPath_lowerKilled_endpoint_map_eq_upper (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a x : ℝ) (T : ℝ≥0) :
    (P.restrict {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → 0 ≤ x+p u+a*u}).map
      (fun p => x+p T+a*T) =
      ((P.restrict {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u+(-a)*u ≤ x}).map
        (fun p => p T+(-a)*T)).map (fun y => x-y) := by
  have hUp :=
    measurableSet_brownianPath_drift_barrier (-a) x T
  have hmUp : Measurable (fun p : BrownianPath => p T+(-a)*T) :=
    (ContinuousMap.measurable_eval T).add measurable_const
  have hmLow : Measurable (fun p : BrownianPath => x+p T+a*T) :=
    (measurable_const.add (ContinuousMap.measurable_eval T)).add measurable_const
  have hf : Measurable (x-·) := measurable_const.sub measurable_id
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hmLow hS,Measure.restrict_apply (hS.preimage hmLow),
    Measure.map_map hf hmUp,Measure.map_apply (hf.comp hmUp) hS,
    Measure.restrict_apply (hS.preimage (hf.comp hmUp))]
  conv_rhs => rw [← brownianPath_neg_map P hB]
  rw [Measure.map_apply measurable_neg ((hS.preimage (hf.comp hmUp)).inter hUp)]
  congr 1
  ext p
  simp only [mem_preimage,mem_inter_iff,mem_ofPred_eq,Function.comp_def]
  conv_rhs => lhs; rhs; equals x+p T+a*T =>
    change x-(-p T+(-a)*T) = _
    ring_nf
  apply and_congr_right
  intro hSx
  apply forall_congr'
  intro u
  apply imp_congr_right
  intro hu
  change _ ↔ (-p u+_ ≤ x)
  constructor <;> intro h <;> linarith

/-- The killed transition density on the positive half line, for either sign of the Brownian drift. -/
def brownianKilledTransitionPDF (a : ℝ) (T : ℝ≥0) (x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then Real.exp (a*(y-x)-a^2*(T : ℝ)/2)*
    (gaussianPDFReal 0 T (y-x)-gaussianPDFReal 0 T (y+x)) else 0

/-- The scalar killed kernel is jointly measurable in its two states. -/
theorem measurable_brownianKilledTransitionPDF (a : ℝ) (T : ℝ≥0) :
    Measurable (fun z : ℝ × ℝ => brownianKilledTransitionPDF a T z.1 z.2) := by
  classical
  apply Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd))
    _ measurable_const
  fun_prop

/-- The centered Gaussian density is symmetric in its argument. -/
theorem brownian_gaussianPDFReal_neg (T : ℝ≥0) (z : ℝ) :
    gaussianPDFReal 0 T (-z) = gaussianPDFReal 0 T z := by
  simp [gaussianPDFReal, sub_zero]

/-- The scalar reflected tilted density is exactly the killed positive-half-line transition kernel. -/
theorem brownianKilledTransitionPDF_eq_reflected (a x : ℝ) (hx : 0 < x)
    (T : ℝ≥0) (y : ℝ) :
    ENNReal.ofReal (brownianKilledTransitionPDF a T x y) =
      ENNReal.ofReal (brownianUpperKilledPDFReal x T (x-y))*brownianGaussianLikelihood (-a) T (x-y) := by
  classical
  by_cases hy : 0 < y
  · have hxy : x-y < x := by linarith
    have hneg : x-y = -(y-x) := by ring_nf
    have hsum : 2*x-(x-y) = y+x := by ring_nf
    simp only [brownianKilledTransitionPDF, ite_eq_left (show 0 < x ∧ 0 < y from ⟨hx,hy⟩),
      brownianUpperKilledPDFReal, Set.indicator_apply, mem_Iio, ite_eq_left hxy]
    change ENNReal.ofReal (Real.exp (a*(y-x)-a^2*T/2)*
      (gaussianPDFReal 0 T (y-x)-gaussianPDFReal 0 T (y+x))) =
      ENNReal.ofReal (gaussianPDFReal 0 T (x-y)-gaussianPDFReal 0 T (2*x-(x-y)))*
        ENNReal.ofReal (Real.exp ((-a)*(x-y)-(-a)^2*T/2))
    rw [hsum]
    conv_rhs => arg 2; arg 1; arg 1; equals a*(y-x)-a^2*T/2 => ring_nf
    rw [hneg, brownian_gaussianPDFReal_neg, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ac_rfl
  · have hxy : ¬x-y < x := by linarith
    simp only [brownianKilledTransitionPDF,hy,and_false,ite_false,brownianUpperKilledPDFReal,
      Set.indicator_apply,mem_Iio,ite_eq_right hxy,ENNReal.ofReal_zero,zero_mul]

/-- The actual killed Brownian endpoint law has the source's positive-half-line kernel. -/
theorem brownianPath_lowerKilled_endpoint_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a x : ℝ) (hx : 0 < x)
    (T : ℝ≥0) (hT : T ≠ 0) :
    (P.restrict {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → 0 ≤ x+p u+a*u}).map
      (fun p => x+p T+a*T) =
      volume.withDensity (fun y => ENNReal.ofReal (brownianKilledTransitionPDF a T x y)) := by
  conv_lhs => equals volume.withDensity (fun y => ENNReal.ofReal (brownianUpperKilledPDFReal x T (x-y))*brownianGaussianLikelihood (-a) T (x-y)) =>
    rw [brownianPath_lowerKilled_endpoint_map_eq_upper P hB a x T,
      brownianPath_drift_barrier_endpoint_map P hB (-a) x hx T hT]
    exact brownian_scalar_reflection_withDensity x _
      (show Measurable (fun y => ENNReal.ofReal (brownianUpperKilledPDFReal x T y)*brownianGaussianLikelihood (-a) T y) from
        (measurable_brownianUpperKilledPDFReal x T).ennreal_ofReal.mul (measurable_brownianGaussianLikelihood _ T))
  congr 1
  funext y
  exact (brownianKilledTransitionPDF_eq_reflected a x hx T y).symm
/-- Reversing the drift and exchanging the states transposes the killed Gaussian kernel. -/
theorem brownianKilledTransitionPDF_transpose (a : ℝ) (T : ℝ≥0) (x y : ℝ) :
    brownianKilledTransitionPDF (-a) T y x = brownianKilledTransitionPDF a T x y := by
  classical
  have he : (-a)*(x-y)-(-a)^2*T/2 = a*(y-x)-a^2*T/2 := by ring_nf
  have hx : x-y = -(y-x) := by ring_nf
  simp only [brownianKilledTransitionPDF, and_comm, he]
  simp only [hx,brownian_gaussianPDFReal_neg,add_comm]

/-- The killed Gaussian transition kernel is nonnegative for positive times. -/
theorem brownianKilledTransitionPDF_nonneg (a : ℝ) (T : ℝ≥0) (hT : T ≠ 0) (x y : ℝ) :
    0 ≤ brownianKilledTransitionPDF a T x y := by
  classical
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · have hxy : x-y < x := by linarith
      have hneg : x-y = -(y-x) := by ring_nf
      have hd := brownianUpperKilledPDFReal_nonneg x hx T hT (x-y)
      simp only [brownianUpperKilledPDFReal,Set.indicator_apply,mem_Iio] at hd
      rw [ite_eq_left hxy, show 2*x-(x-y) = y+x by ring_nf, hneg, brownian_gaussianPDFReal_neg] at hd
      simp only [brownianKilledTransitionPDF,hx,hy,and_self,ite_true]
      positivity
    · simp [brownianKilledTransitionPDF, hy, and_false]
  · simp [brownianKilledTransitionPDF, hx, false_and]

end DOZZ.Proofs
