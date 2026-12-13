/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.Brownian.Williams.StoppedPaths
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace DOZZ.Proofs

noncomputable def brownianGaussianLikelihood (a : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (a * x - a ^ 2 * (v : ℝ) / 2))

theorem measurable_brownianGaussianLikelihood (a : ℝ) (v : ℝ≥0) :
    Measurable (brownianGaussianLikelihood a v) := by
  unfold brownianGaussianLikelihood; fun_prop

theorem gaussianReal_withDensity_brownianGaussianLikelihood (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal 0 v).withDensity (brownianGaussianLikelihood a v) = gaussianReal (a * (v : ℝ)) v := by
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [gaussianReal_of_var_ne_zero 0 hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul volume (measurable_gaussianPDF 0 v) (measurable_brownianGaussianLikelihood a v)]
  congr 1; funext x; dsimp only [Pi.mul_apply]
  rw [gaussianPDF, gaussianPDF, brownianGaussianLikelihood, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1; simp only [gaussianPDFReal, sub_zero]
  rw [mul_assoc, ← Real.exp_add, show -(x ^ 2) / (2 * (v : ℝ)) + (a * x - a ^ 2 * (v : ℝ) / 2) =
    -(x - a * (v : ℝ)) ^ 2 / (2 * (v : ℝ)) by grind]

theorem brownian_map_withDensity_comp {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → E) (hX : Measurable X) (w : E → ℝ≥0∞) (hw : Measurable w) :
    (P.withDensity (fun ω => w (X ω))).map X = (P.map X).withDensity w :=
  Measure.ext fun S hS => by
    rw [Measure.map_apply hX hS, withDensity_apply _ (hS.preimage hX), withDensity_apply _ hS]
    exact (setLIntegral_map hS hw hX).symm

noncomputable def brownianFiniteTilt (P : Measure BrownianPath) (a : ℝ) (T : ℝ≥0) : Measure BrownianPath :=
  P.withDensity (fun p => brownianGaussianLikelihood a T (p T))

theorem brownianFiniteTilt_stoppedPath_map (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (a : ℝ) (T : ℝ≥0) (hT : T ≠ 0) :
    (brownianFiniteTilt P a T).map (fun p => stopBrownianPath p T) =
      P.map (fun p => stopBrownianPath (driftedBrownianPath a p) T) := by
  classical
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let bridge (p : BrownianPath) : BrownianPath := ⟨fun t => p (min t T) - ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * p T, by fun_prop⟩
  have hbridge_cont : Continuous bridge := ContinuousMap.continuous_of_continuous_uncurry bridge <|
    (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.min continuous_const))).sub
      (((NNReal.continuous_coe.comp (continuous_snd.min continuous_const)).div_const _).mul
        ((continuous_eval_const T).comp continuous_fst))
  have hmH : Measurable bridge := hbridge_cont.measurable
  have hmY : Measurable (fun p : BrownianPath => p T) := ContinuousMap.measurable_eval T
  have hjoint : IsGaussianProcess (Sum.elim (fun t (p : BrownianPath) => bridge p t) (fun (_ : Unit) (p : BrownianPath) => p T)) P :=
    hB.isGaussianProcess.of_isGaussianProcess fun s => match s with
      | Sum.inl t => ⟨{min t T, T},
          { toFun x := x ⟨min t T, by simp⟩ - ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * x ⟨T, by simp⟩
            map_add' _ _ := by simp; ring
            map_smul' _ _ := by simp; ring }, by simp [bridge]⟩
      | Sum.inr () => ⟨{T},
          { toFun x := x ⟨T, by simp⟩
            map_add' _ _ := by simp
            map_smul' _ _ := by simp }, by simp⟩
  have hind : IndepFun bridge (fun p => p T) P := by
    have hi := IsGaussianProcess.indepFun_of_covariance_eq_zero hjoint
      (fun t => ((ContinuousMap.measurable_eval t).comp hmH).aemeasurable)
      (fun () => hmY.aemeasurable) fun t () => by
        change cov[fun p => p (min t T) - ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * p T, fun p => p T; P] = 0
        rw [covariance_fun_sub_left (hB.isGaussianProcess.hasGaussianLaw_eval (min t T)).memLp_two
            ((hB.isGaussianProcess.hasGaussianLaw_eval T).memLp_two.const_mul _)
            (hB.isGaussianProcess.hasGaussianLaw_eval T).memLp_two,
          covariance_const_mul_left, hB.covariance_eval, hB.covariance_eval, min_self,
          min_eq_left (by exact_mod_cast min_le_right t T)]
        have hTR : (T : ℝ) ≠ 0 := by exact_mod_cast hT
        field_simp; ring
    have hi' : IndepFun (fun p t => bridge p t) (fun p => p T) P := by
      simpa only [Function.comp_def, id_eq] using hi.comp measurable_id (measurable_pi_apply ())
    change Indep (MeasurableSpace.comap bridge inferInstance) (MeasurableSpace.comap (fun p : BrownianPath => p T) inferInstance) P
    rw [brownianPath_measurableSpace_eq_comap, MeasurableSpace.comap_comp]; exact hi'
  have hbt : (brownianFiniteTilt P a T).map (fun p => (bridge p, p T)) =
      (P.map bridge).prod (gaussianReal (a * (T : ℝ)) T) := by
    have he := brownian_map_withDensity_comp P (fun p => (bridge p, p T)) (hmH.prodMk hmY)
      (fun z => brownianGaussianLikelihood a T z.2) ((measurable_brownianGaussianLikelihood a T).comp measurable_snd)
    rw [hind.map_prod_eq_prod_map_map hmH.aemeasurable hmY.aemeasurable,
      ← prod_withDensity_right (measurable_brownianGaussianLikelihood a T),
      (hB.hasLaw_eval T).map_eq, gaussianReal_withDensity_brownianGaussianLikelihood a T hT] at he
    exact he
  have hshift := ((hind.comp measurable_id (measurable_id.add_const (a * (T : ℝ)))).map_prod_eq_prod_map_map
    hmH.aemeasurable (hmY.add_const _).aemeasurable)
  rw [(gaussianReal_add_const (hB.hasLaw_eval T) (a * (T : ℝ))).map_eq, zero_add] at hshift
  let recon (z : BrownianPath × ℝ) : BrownianPath := ⟨fun t => z.1 t + ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * z.2, by fun_prop⟩
  have hrecon_m : Measurable recon := (ContinuousMap.continuous_of_continuous_uncurry recon <|
    (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)).add
      (((NNReal.continuous_coe.comp (continuous_snd.min continuous_const)).div_const _).mul continuous_fst.snd)).measurable
  have hout := congrArg (fun μ : Measure (BrownianPath × ℝ) => μ.map recon) (hbt.trans hshift.symm)
  rw [Measure.map_map hrecon_m (hmH.prodMk hmY), Measure.map_map hrecon_m (hmH.prodMk (hmY.add_const _))] at hout
  have horig : recon ∘ (fun p => (bridge p, p T)) = fun p => stopBrownianPath p T :=
    funext fun p => ContinuousMap.ext fun t => by
      change (p (min t T) - ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * p T) + ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * p T = p (min t T); ring
  have hsh : recon ∘ (fun p => (bridge p, p T + a * (T : ℝ))) = fun p => stopBrownianPath (driftedBrownianPath a p) T :=
    funext fun p => ContinuousMap.ext fun t => by
      change (p (min t T) - ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * p T) +
        ((min t T : ℝ≥0) : ℝ) / (T : ℝ) * (p T + a * (T : ℝ)) = p (min t T) + a * ((min t T : ℝ≥0) : ℝ)
      have hTR : (T : ℝ) ≠ 0 := by exact_mod_cast hT
      field_simp; ring
  simpa only [horig, hsh] using hout

theorem measurable_stopBrownianPath_fixed (T : ℝ≥0) : Measurable (fun p : BrownianPath => stopBrownianPath p T) :=
  continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)

theorem brownianFiniteTilt_stoppedPath_lintegral_all (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (a : ℝ) (T : ℝ≥0)
    (F : BrownianPath → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (stopBrownianPath (driftedBrownianPath a p) T) ∂P) =
      ∫⁻ p, brownianGaussianLikelihood a T (p T) * F (stopBrownianPath p T) ∂P := by
  have hmap : (brownianFiniteTilt P a T).map (fun p => stopBrownianPath p T) =
      P.map (fun p => stopBrownianPath (driftedBrownianPath a p) T) := by
    by_cases hT : T = 0
    · subst hT
      have he : (fun p : BrownianPath => brownianGaussianLikelihood a 0 (p 0)) =ᵐ[P] 1 := by
        filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
        simp [brownianGaussianLikelihood, hp]
      rw [brownianFiniteTilt, withDensity_congr_ae he, withDensity_one]
      congr 1; funext p; exact ContinuousMap.ext fun t => by
        change p (min t 0) = p (min t 0) + a * ((min t 0 : ℝ≥0) : ℝ); simp
    · exact brownianFiniteTilt_stoppedPath_map P hB a T hT
  have hmStop := measurable_stopBrownianPath_fixed T
  have hmDrift : Measurable (fun p : BrownianPath => stopBrownianPath (driftedBrownianPath a p) T) :=
    hmStop.comp (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
  rw [← lintegral_map hF hmDrift, ← hmap, lintegral_map hF hmStop, brownianFiniteTilt]
  exact lintegral_withDensity_eq_lintegral_mul P
    ((measurable_brownianGaussianLikelihood a T).comp (ContinuousMap.measurable_eval T)) (hF.comp hmStop)

theorem brownianFiniteTilt_stoppedPath_lintegral (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (a : ℝ) (T : ℝ≥0) (_hT : T ≠ 0)
    (F : BrownianPath → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (stopBrownianPath (driftedBrownianPath a p) T) ∂P) =
      ∫⁻ p, brownianGaussianLikelihood a T (p T) * F (stopBrownianPath p T) ∂P :=
  brownianFiniteTilt_stoppedPath_lintegral_all P hB a T F hF

theorem stopBrownianPath_barrier_iff (p : BrownianPath) (T : ℝ≥0) (β : ℝ) :
    (∀ u : ℝ≥0, u ≤ T → stopBrownianPath p T u ≤ β) ↔ ∀ u : ℝ≥0, u ≤ T → p u ≤ β :=
  ⟨fun h u hu => by simpa only [stopBrownianPath, ContinuousMap.coe_mk, min_eq_left hu] using h u hu,
   fun h u hu => by change p (min u T) ≤ β; rw [min_eq_left hu]; exact h u hu⟩

theorem brownian_drift_barrier_probability_likelihood (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (a β : ℝ) (T : ℝ≥0) (hT : T ≠ 0) :
    P {p | ∀ u : ℝ≥0, u ≤ T → p u + a * (u : ℝ) ≤ β} =
      ∫⁻ p in {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β},
        brownianGaussianLikelihood a T (p T) ∂P := by
  let A : Set BrownianPath := {p | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}
  have hA : MeasurableSet A :=
    (brownianRawFiltration _ (fun t => ContinuousMap.measurable_eval t)).le T _ (measurableSet_brownianPath_barrier T β)
  have hmStop := measurable_stopBrownianPath_fixed T
  have hmDrift : Measurable (fun p : BrownianPath => stopBrownianPath (driftedBrownianPath a p) T) :=
    hmStop.comp (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
  have he := congrArg (fun μ : Measure BrownianPath => μ A) (brownianFiniteTilt_stoppedPath_map P hB a T hT)
  rw [Measure.map_apply hmStop hA, Measure.map_apply hmDrift hA,
    show (fun p => stopBrownianPath p T) ⁻¹' A = A from Set.ext fun p => stopBrownianPath_barrier_iff p T β,
    show (fun p => stopBrownianPath (driftedBrownianPath a p) T) ⁻¹' A =
      {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u + a * (u : ℝ) ≤ β} from
      Set.ext fun p => by change (∀ u : ℝ≥0, u ≤ T → stopBrownianPath (driftedBrownianPath a p) T u ≤ β) ↔ _; rw [stopBrownianPath_barrier_iff]; rfl] at he
  rw [← he, brownianFiniteTilt, withDensity_apply _ hA]

theorem brownianFiniteTilt_absolutelyContinuous (P : Measure BrownianPath) (a : ℝ) (T : ℝ≥0) :
    brownianFiniteTilt P a T ≪ P := withDensity_absolutelyContinuous _ _

end DOZZ.Proofs
