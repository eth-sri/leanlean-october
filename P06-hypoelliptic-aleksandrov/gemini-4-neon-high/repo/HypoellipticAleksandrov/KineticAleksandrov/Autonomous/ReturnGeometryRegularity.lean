module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.IntegratedVelocitySource
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.IntegratedVelocityMeasure
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SurvivalOccupation
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TerminalMomentBoundsKernel
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDominationLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PatchPower
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.TimeVelocityCorollaryGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnTimeMeasure
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE Real
open HypoellipticAleksandrov Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)

section
open HypoellipticAleksandrov.Parabolic MeasureTheory Filter SectionTwo
open scoped ENNReal
/-- Actual native initial state corresponding to a physical point. -/
def velocityInitialState (z : Z) : EvolutionState autonomousWholeDomain (fun _ => 0) 0 :=
  ⟨(wholeQuery 0 z).1.2.2, (wholeQuery 0 z).2.2⟩

section
variable (E : FullSpaceEvolution) (T : ℝ) (hT : 0 < T) (z : Z)
include E hT z

/-- Actual finite-horizon occupation measure. -/
def velocityGreen :
    Measure (ElapsedTime (ENNReal.ofReal T) × EvolutionAmbientState 1) :=
  greenMeasure E.2 0 (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT)
    (Measure.dirac (velocityInitialState z))

/-- Finite-horizon occupation has mass at most the elapsed horizon. -/
theorem velocityGreen_mass_le :
    velocityGreen E T hT z univ ≤ ENNReal.ofReal T := by
  have h := greenMeasure_timeMarginal_le E.2 0 (ENNReal.ofReal T)
    (Measure.dirac (velocityInitialState z)) (velocityGreen E T hT z)
    (greenMeasure_spec E.2 0 _ _ _) univ MeasurableSet.univ
  simpa only [preimage_univ, Measure.dirac_apply_of_mem (mem_univ _), one_mul,
    elapsedVolume_univ T hT] using h

end

/-- Finite-horizon occupation is a finite measure. -/
instance velocityGreen_isFiniteMeasure (E : FullSpaceEvolution) (T : ℝ)
    (hT : 0 < T) (z : Z) : IsFiniteMeasure (velocityGreen E T hT z) :=
  ⟨(velocityGreen_mass_le E T hT z).trans_lt ENNReal.ofReal_lt_top⟩

/-- Remove only the elapsed-time subtype; spatial coordinates remain native. -/
def velocityElapsedRaw {T : ℝ}
    (q : ElapsedTime (ENNReal.ofReal T) × EvolutionAmbientState 1) :
    ℝ × EvolutionAmbientState 1 := (q.1.1, q.2)

/-- The raw elapsed-coordinate map is measurable. -/
theorem velocityElapsedRaw_measurable (T : ℝ) :
    Measurable (velocityElapsedRaw (T := T)) :=
  (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd

/-- Occupation measure on the ambient finite-dimensional raw coordinates. -/
def velocityGreenRaw (E : FullSpaceEvolution) (T : ℝ) (hT : 0 < T) (z : Z) :
    Measure (ℝ × EvolutionAmbientState 1) :=
  (velocityGreen E T hT z).map velocityElapsedRaw

/-- Raw occupation is finite. -/
instance velocityGreenRaw_isFiniteMeasure (E : FullSpaceEvolution) (T : ℝ)
    (hT : 0 < T) (z : Z) : IsFiniteMeasure (velocityGreenRaw E T hT z) := by
  unfold velocityGreenRaw
  infer_instance

/-- Every raw occupation point lies strictly before the terminal time. -/
theorem velocityGreenRaw_restrict_past (E : FullSpaceEvolution) (T : ℝ)
    (hT : 0 < T) (z : Z) :
    (velocityGreenRaw E T hT z).restrict {q | q.1 < T} = velocityGreenRaw E T hT z := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff (velocityElapsedRaw_measurable T).aemeasurable
    (measurableSet_lt measurable_fst measurable_const)).2
  exact Eventually.of_forall fun q => (ENNReal.ofReal_lt_ofReal_iff hT).mp q.1.2.2

/-- The compact convex-source bound holds for its literal raw Green integral. -/
theorem velocityGreenRaw_source_integral_le (hH : HormanderHypoellipticityStatement)
    {lam Lam r T : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (hr : 0 < r) (hT : 0 < T) (z : Z)
    (f : ℝ × EvolutionAmbientState 1 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ {q | q.1 < T})
    (hf01 : ∀ q, 0 ≤ f q ∧ f q ≤ 1) :
    (∫ q, f q * (lam * velocityOccupationDensity r (q.2.1 0))
      ∂velocityGreenRaw E T hT z) ≤ sqrt (2 * Lam * T) := by
  let g := fun q : Point => f (q.time, q.position, q.velocity) *
    (lam * velocityOccupationDensity r (q.position 0))
  have hs : ContDiff ℝ (⊤ : ℕ∞) (rawLift g) := hf.mul
    (contDiff_const.mul ((velocityOccupationDensity_contDiff hr).comp
      ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.fst)))
  have hc : HasCompactSupport g :=
    (hfc.comp_homeomorph (KineticPoint.homeomorphProd 1)).mul_right
  have hg : Continuous g := hs.continuous.comp (KineticPoint.homeomorphProd 1).continuous
  have hn : ∀ q, 0 ≤ g q := fun q => mul_nonneg (hf01 _).1
    (mul_nonneg hlam.le (velocityOccupationDensity_nonneg r _))
  have hrep := duhamelPotential_eq_greenMeasure E.2 autonomousWholeDomain_measurable
    continuous_const T g hn hg hc 0 hT (velocityInitialState z)
  have hb := velocity_profile_source_bound hH hlam hLam A E hE hr T f hf hfc hfU hf01
    ⟨0, fun _ => z.2, fun _ => z.1⟩ hT
  change (∫ q, rawLift g q ∂(velocityGreen E T hT z).map velocityElapsedRaw) ≤ _
  rw [integral_map (velocityElapsedRaw_measurable T).aemeasurable
    hs.continuous.aestronglyMeasurable]
  have hI (D : ℝ) (hD : 0 < D) (hDT : D = T) :
      (∫ q : ElapsedTime (ENNReal.ofReal D) × EvolutionAmbientState 1,
        g ⟨0 + q.1.1, q.2.1, q.2.2⟩ ∂greenMeasure E.2 0 (ENNReal.ofReal D)
          (ENNReal.ofReal_pos.mpr hD) (Measure.dirac (velocityInitialState z))) =
      ∫ q, rawLift g (velocityElapsedRaw q) ∂velocityGreen E T hT z := by
    subst D
    apply integral_congr_ae
    exact Eventually.of_forall fun q => by
      change g ⟨0 + q.1.1, q.2.1, q.2.2⟩ = g ⟨q.1.1, q.2.1, q.2.2⟩
      rw [show (0 : ℝ) + q.1.1 = q.1.1 by ring]
  have hi := (hI (T - 0) (sub_pos.mpr hT) (by ring)).symm.trans hrep.symm
  exact hi.trans_le (by simpa only [velocityInitialState, wholeQuery, wholeSpaceQuery,
    sub_zero] using hb)
end

section
open MeasureTheory Filter SectionTwo
open scoped ENNReal
/-- Velocity band in raw evolution spacetime coordinates. -/
def velocityRawBand (r : ℝ) : Set (ℝ × EvolutionAmbientState 1) :=
  {q | |q.2.1 0| ≤ 3 * r}

/-- The raw velocity band is measurable. -/
theorem velocityRawBand_measurable (r : ℝ) : MeasurableSet (velocityRawBand r) := by
  apply measurableSet_le
  · exact continuous_abs.measurable.comp ((measurable_pi_apply 0).comp measurable_snd.fst)
  · exact measurable_const

/-- A unit test of restricted band occupation is bounded by its actual convex source. -/
theorem velocityGreenRaw_band_test_le (hH : HormanderHypoellipticityStatement)
    {lam Lam r T : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (hr : 0 < r) (hT : 0 < T) (z : Z)
    (f : ℝ × EvolutionAmbientState 1 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ {q | q.1 < T})
    (hf01 : ∀ q, 0 ≤ f q ∧ f q ≤ 1) :
    (∫ q in velocityRawBand r, f q ∂velocityGreenRaw E T hT z) ≤
      (64 * r / lam) * sqrt (2 * Lam * T) := by
  let mu := velocityGreenRaw E T hT z
  let g := fun q : ℝ × EvolutionAmbientState 1 =>
    f q * (lam * velocityOccupationDensity r (q.2.1 0))
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.mul
    (contDiff_const.mul ((velocityOccupationDensity_contDiff hr).comp
      ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.fst)))
  have hgc : HasCompactSupport g := hfc.mul_right
  have hi : Integrable g mu := hg.continuous.integrable_of_hasCompactSupport hgc
  have hfint : Integrable f mu := hf.continuous.integrable_of_hasCompactSupport hfc
  have hc0 : 0 ≤ 64 * r / lam := by positivity
  have hm : (∫ q in velocityRawBand r, f q ∂mu) ≤
      (64 * r / lam) * ∫ q, g q ∂mu := by
    rw [← integral_indicator (velocityRawBand_measurable r), ← integral_const_mul]
    apply integral_mono (hfint.indicator (velocityRawBand_measurable r)) (hi.const_mul _)
    intro q
    by_cases hq : q ∈ velocityRawBand r
    · rw [indicator_of_mem hq]
      have hd := velocityConvexProfile_band_lower hr hq
      have hl : 1 ≤ (64 * r / lam) *
          (lam * velocityOccupationDensity r (q.2.1 0)) := by
        have he : (64 * r / lam) * (lam * velocityOccupationDensity r (q.2.1 0)) =
            (64 * r) * velocityOccupationDensity r (q.2.1 0) := by
          field_simp
        rw [he]
        simpa only [velocityOccupationDensity, mul_comm] using
          (div_le_iff₀ (by positivity : 0 < 64 * r)).mp hd
      have hh := mul_le_mul_of_nonneg_left hl (hf01 q).1
      dsimp only [g]
      nlinarith only [hh]
    · rw [indicator_of_notMem hq]
      exact mul_nonneg hc0 (mul_nonneg (hf01 q).1
        (mul_nonneg hlam.le (velocityOccupationDensity_nonneg r _)))
  exact hm.trans (mul_le_mul_of_nonneg_left
    (velocityGreenRaw_source_integral_le hH hlam hLam A E hE hr hT z f hf hfc hfU hf01) hc0)

/-- Uniform measurable-band occupation bound, with a constant depending only on ellipticity. -/
theorem velocityGreenRaw_band_mass_le (hH : HormanderHypoellipticityStatement)
    {lam Lam r T : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (hr : 0 < r) (hT : 0 < T) (z : Z) :
    velocityGreenRaw E T hT z (velocityRawBand r) ≤
      ENNReal.ofReal ((64 * r / lam) * sqrt (2 * Lam * T)) := by
  let mu := (velocityGreenRaw E T hT z).restrict (velocityRawBand r)
  have hs : mu.restrict {q | q.1 < T} = mu := by
    dsimp only [mu]
    rw [Measure.restrict_comm, velocityGreenRaw_restrict_past]
    exact measurableSet_lt measurable_fst measurable_const
  have h := measure_mass_le_of_smooth_unit_tests mu
    (isOpen_lt continuous_fst continuous_const) hs
    ((64 * r / lam) * sqrt (2 * Lam * T))
    (fun f hf hfc hfU hf01 =>
      velocityGreenRaw_band_test_le hH hlam hLam A E hE hr hT z f hf hfc hfU hf01)
  simpa only [mu, Measure.restrict_apply MeasurableSet.univ, univ_inter] using h

/-- Velocity band on the native terminal state. -/
def velocityNativeBand (r : ℝ) : Set (EvolutionAmbientState 1) := {w | |w.1 0| ≤ 3 * r}

/-- Native terminal velocity bands are measurable. -/
theorem velocityNativeBand_measurable (r : ℝ) : MeasurableSet (velocityNativeBand r) :=
  measurableSet_le
    (continuous_abs.measurable.comp ((measurable_pi_apply 0).comp measurable_fst))
    measurable_const

/-- Actual transition probability of the velocity band, extended to negative times by time zero. -/
def velocityBandProbability (E : FullSpaceEvolution) (r : ℝ) (z : Z) (t : ℝ) : ℝ≥0∞ :=
  E.2.master (wholeQuery (toNNReal t) z) (velocityNativeBand r)

/-- The query curve for the actual transition kernel is measurable. -/
theorem velocityWholeQuery_measurable (z : Z) :
    Measurable (fun t : ℝ => wholeQuery (toNNReal t) z) := by
  unfold wholeQuery wholeSpaceQuery
  fun_prop

section
variable (E : FullSpaceEvolution)

/-- Actual band probabilities depend measurably on elapsed time. -/
theorem velocityBandProbability_measurable (r : ℝ) (z : Z) :
    Measurable (velocityBandProbability E r z) :=
  (E.2.master.measurable_coe (velocityNativeBand_measurable r)).comp
    (velocityWholeQuery_measurable z)

/-- Band transition probabilities are bounded by one. -/
theorem velocityBandProbability_le_one (r : ℝ) (z : Z) (t : ℝ) :
    velocityBandProbability E r z t ≤ 1 :=
  (measure_mono (subset_univ _)).trans (E.2.mass_le_one _)

/-- Green band mass is the unnormalized elapsed-time integral of transition probabilities. -/
theorem velocityGreenRaw_band_eq_lintegral
    {T : ℝ} (hT : 0 < T) (r : ℝ) (z : Z) :
    velocityGreenRaw E T hT z (velocityRawBand r) =
      ∫⁻ t in Ioo 0 T, velocityBandProbability E r z t := by
  let B := velocityElapsedRaw (T := T) ⁻¹' velocityRawBand r
  have hB :=
    (velocityElapsedRaw_measurable T) (velocityRawBand_measurable r)
  rw [velocityGreenRaw, Measure.map_apply (velocityElapsedRaw_measurable T)
    (velocityRawBand_measurable r), ← lintegral_indicator_one hB]
  rw [velocityGreen, greenMeasure_spec E.2 0 (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT)
    (Measure.dirac (velocityInitialState z)) _ (measurable_one.indicator hB)]
  rw [lintegral_dirac]
  have he (t : ElapsedTime (ENNReal.ofReal T)) :
      elapsedQuery 0 (velocityInitialState z) t = wholeQuery (toNNReal t.1) z := by
    apply Subtype.ext
    simp only [elapsedQuery, velocityInitialState, wholeQuery, wholeSpaceQuery,
      coe_toNNReal _ t.2.1.le, zero_add]
  have hh : (∫⁻ t : ElapsedTime (ENNReal.ofReal T),
      ∫⁻ w, B.indicator 1 (t, w) ∂E.2.master (elapsedQuery 0 (velocityInitialState z) t)
        ∂elapsedVolume (ENNReal.ofReal T)) =
      ∫⁻ t : ElapsedTime (ENNReal.ofReal T), velocityBandProbability E r z t
        ∂elapsedVolume (ENNReal.ofReal T) := by
    apply lintegral_congr
    intro t
    rw [he]
    exact lintegral_indicator_one (velocityNativeBand_measurable r)
  rw [hh]
  have hi := lintegral_subtype_comap (μ := (volume : Measure ℝ))
    (measurableSet_elapsedTime (ENNReal.ofReal T)) (velocityBandProbability E r z)
  apply hi.trans
  have hset : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ENNReal.ofReal T} = Ioo 0 T := by
    ext t
    exact and_congr_right fun _ => ENNReal.ofReal_lt_ofReal_iff hT
  rw [hset]

/-- Real band probabilities are integrable on every finite time interval. -/
theorem velocityBandProbability_toReal_integrable
    (r : ℝ) (z : Z) (T : ℝ) :
    Integrable (fun t => (velocityBandProbability E r z t).toReal)
      (volume.restrict (Ioc 0 T)) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (velocityBandProbability_measurable E r z).ennreal_toReal.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    rw [norm_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (velocityBandProbability_le_one E r z t)

/-- Ordinary real time integration is the real value of Green band mass. -/
theorem velocity_band_integral_eq_green
    {T : ℝ} (hT : 0 < T) (r : ℝ) (z : Z) :
    (∫ t in Ioc 0 T, (velocityBandProbability E r z t).toReal) =
      (velocityGreenRaw E T hT z (velocityRawBand r)).toReal := by
  rw [integral_Ioc_eq_integral_Ioo, integral_toReal
    (velocityBandProbability_measurable E r z).aemeasurable]
  · rw [velocityGreenRaw_band_eq_lintegral E hT r z]
  · exact Eventually.of_forall fun t =>
      (velocityBandProbability_le_one E r z t).trans_lt ENNReal.one_lt_top
end

end

section
open MeasureTheory SectionTwo
/-- The literal unit indicator of the physical velocity band. -/
def velocityBandDatum (r : ℝ) : BoundedBorel (EvolutionAmbientState 1) := by
  let B : Set (EvolutionAmbientState 1) := {w | |w.2 0| ≤ 3 * r}
  have hB : MeasurableSet B := measurableSet_le
    (continuous_abs.measurable.comp ((measurable_pi_apply 0).comp measurable_snd))
    measurable_const
  exact ⟨B.indicator (fun _ => 1), measurable_const.indicator hB,
    ⟨1, zero_le_one, fun w => by
      by_cases hw : |w.2 0| ≤ 3 * r <;> simp [B, indicator, hw]⟩⟩

/-- The source band test evaluated by the actual physical semigroup. -/
def velocityBandAction (E : FullSpaceEvolution) (r t : ℝ) (z : Z) : ℝ :=
  fullSpacePhysicalSemigroup E (toNNReal t) (velocityBandDatum r)
    (fun _ => z.1, fun _ => z.2)

/-- The semigroup band action is exactly the real transition probability. -/
theorem velocityBandAction_eq_probability {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (r t : ℝ) (z : Z) :
    velocityBandAction E r t z = (velocityBandProbability E r z t).toReal := by
  rw [velocityBandAction, fullSpacePhysicalSemigroup_eq_action A E hE,
    fullSpaceAction_eq_zeroTime A E hE _ _ (toNNReal t).property]
  have : IsFiniteMeasure (E.2.master (wholeQuery (toNNReal t) z)) :=
    ⟨(E.2.mass_le_one _).trans_lt ENNReal.one_lt_top⟩
  change (∫ w, (velocityNativeBand r).indicator (fun _ => (1 : ℝ)) w
    ∂E.2.master (wholeQuery (toNNReal t) z)) = _
  rw [integral_indicator (velocityNativeBand_measurable r)]
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real, velocityBandProbability,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]

/-- In physical scalar coordinates the same probability is the band mass of `kernelXV`. -/
theorem velocityBandProbability_eq_kernelXV (E : FullSpaceEvolution) (r t : ℝ) (z : Z) :
    velocityBandProbability E r z t =
      kernelXV E (toNNReal t) z {w | |w.2| ≤ 3 * r} := by
  rw [kernelXV, Measure.map_apply nativeToXV_measurable]
  · rfl
  · exact measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const

/-- The literal semigroup band test is integrable on every finite time interval. -/
theorem velocityBandAction_integrable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (r T : ℝ) (z : Z) :
    Integrable (fun t => velocityBandAction E r t z) (volume.restrict (Ioc 0 T)) := by
  have he :=
    funext fun t => velocityBandAction_eq_probability A E hE r t z
  rw [he]
  exact velocityBandProbability_toReal_integrable E r z T
end

section
open Parabolic MeasureTheory HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
/-- Embed scalar physical coordinates in the one-dimensional vector carrier. -/
def physicalState (z : Z) : EvolutionAmbientState 1 := (fun _ => z.1, fun _ => z.2)

/-- Return from the vector carrier to scalar physical coordinates. -/
def scalarState (z : EvolutionAmbientState 1) : Z := (z.1 0, z.2 0)

/-- Scalar terminal data on the existing evolution carrier. -/
def scalarTerminalDatum (F : BoundedBorel Z) : BoundedBorel (EvolutionAmbientState 1) :=
  F.pullback scalarState (by unfold scalarState; fun_prop)

/-- The scalar physical spacetime point, with order `(t,X,v)`. -/
def point (t X v : ℝ) : Point := ⟨t, fun _ => X, fun _ => v⟩

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (t : ℝ)
include hH hLE hlam hLam A t

/-- The full-space terminal measure pushed into physical scalar coordinate order. -/
def Kphysical (z : Z) : Measure Z :=
  if ht : 0 ≤ t then
    ((fullSpaceEvolution hH hLE hlam hLam A).2.master
      (wholeSpaceQuery 0 t ht (physicalState z).2 (physicalState z).1)).map
      (fun x => scalarState x.swap)
  else Measure.dirac z

/-- The literal elapsed-time action of the canonical kernel on scalar physical data. -/
def S (F : BoundedBorel Z) (z : Z) : ℝ :=
  fullSpaceAction (fullSpaceEvolution hH hLE hlam hLam A)
    (scalarTerminalDatum F) (point t z.1 z.2)

end

/-- Smooth scalar data remain smooth on the terminal-data carrier. -/
theorem scalarTerminalDatum_smooth (F : BoundedBorel Z)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (scalarTerminalDatum F) := by
  apply hF.comp
  unfold scalarState
  fun_prop
end

section
open Parabolic Holder
/-- Small nested open boxes around `(1,0,v)`, with physical Euclidean coordinate radii. -/
def returnBox (v R : ℝ) : Set Point :=
  {p | |p.time - 1| < R / 64 ∧ vecEuclideanNorm p.position < R / 64 ∧
    vecEuclideanNorm (p.velocity - fun _ => v) < R / 64}

/-- The reference boxes are open in the kinetic topology. -/
theorem returnBox_isOpen (v R : ℝ) : IsOpen (returnBox v R) :=
  (isOpen_lt ((continuous_time.sub continuous_const).abs) continuous_const).inter
    ((isOpen_lt (continuous_vecEuclideanNorm.comp continuous_position)
      continuous_const).inter (isOpen_lt
        (continuous_vecEuclideanNorm.comp (continuous_velocity.sub continuous_const))
        continuous_const))

/-- One-dimensional Euclidean norm is the absolute value of the unique coordinate. -/
theorem return_norm_one (w : Vec 1) : vecEuclideanNorm w = |w 0| := by
  simp [vecEuclideanNorm, vecNormSq, vecDot,
    ← pow_two, sqrt_sq_eq_abs]

/-- The centre lies in every positive-radius return box. -/
theorem returnBox_center (v R : ℝ) (hR : 0 < R) : point 1 0 v ∈ returnBox v R := by
  simp only [returnBox, point, mem_ofPred_eq, sub_self, abs_zero, return_norm_one,
    Pi.sub_apply]
  exact ⟨by positivity, by positivity, by positivity⟩

/-- Coordinate bounds for every point in the closure of a source backward cylinder. -/
theorem returnCylinder_bounds (z p : Point) (r : ℝ) (hr : 0 < r)
    (hp : p ∈ closure (backwardCylinder z r)) :
    |p.time - z.time| ≤ r ^ 2 ∧
      vecEuclideanNorm (p.velocity - z.velocity) ≤ r ∧
      vecEuclideanNorm (relativePosition z p) ≤ r ^ 3 := by
  have hclosed : IsClosed {q : Point | |q.time - z.time| ≤ r ^ 2 ∧
      vecEuclideanNorm (q.velocity - z.velocity) ≤ r ∧
      vecEuclideanNorm (relativePosition z q) ≤ r ^ 3} := by
    apply (isClosed_le ((continuous_time.sub continuous_const).abs) continuous_const).inter
    apply (isClosed_le
      (continuous_vecEuclideanNorm.comp (continuous_velocity.sub continuous_const))
      continuous_const).inter
    exact isClosed_le
      (continuous_vecEuclideanNorm.comp
        ((continuous_position.sub continuous_const).sub
          ((continuous_time.sub continuous_const).smul continuous_const)))
      (continuous_const : Continuous (fun _ : Point => r ^ 3))
  apply closure_minimal (s := backwardCylinder z r) ?_ hclosed hp
  intro q hq
  refine ⟨abs_le.mpr ⟨by linarith [hq.1], by nlinarith [hq.2.1, sq_nonneg r]⟩,
    ((mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hq.2.2.1).le, ?_⟩
  simpa only [sub_zero] using
    ((mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)).mp hq.2.2.2).le

/-- Every return box used in the iteration lies in the reference region. -/
theorem returnBox_subset_reference (v R : ℝ) (hv : |v| ≤ 1) (hR : R ≤ 1) :
    returnBox v R ⊆ returnReferenceRegion := by
  intro p hp
  have ht := abs_lt.mp hp.1
  have hvel := vecEuclideanNorm_add_le (p.velocity - fun _ => v) (fun _ => v)
  rw [sub_add_cancel, return_norm_one (fun _ => v)] at hvel
  exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
    by linarith [hp.2.1], by linarith [hp.2.2]⟩

/-- A radius proportional to the box gap leaves room for all surrounding cylinders. -/
theorem returnBox_cylinder_subset (v a b : ℝ) (hv : |v| ≤ 1)
    (ha : 1 / 2 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (z : Point) (hz : z ∈ returnBox v a) :
    closure (backwardCylinder z (2 * ((b - a) / 4096))) ⊆ returnBox v b := by
  let r := 2 * ((b - a) / 4096)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hrsq : r ^ 2 ≤ r := by nlinarith
  have hrcube : r ^ 3 ≤ r := by nlinarith
  have hvelz : vecEuclideanNorm z.velocity ≤ 2 :=
    ((returnBox_subset_reference v a hv (by linarith)) hz).2.2
  intro p hp
  obtain ⟨ht, hvp, hxp⟩ := returnCylinder_bounds z p r hr hp
  have htime := abs_add_le (p.time - z.time) (z.time - 1)
  have hve := vecEuclideanNorm_add_le (p.velocity - z.velocity)
    (z.velocity - fun _ => v)
  have hxe := vecEuclideanNorm_add_le (relativePosition z p)
    (z.position + (p.time - z.time) • z.velocity)
  have hxe' := vecEuclideanNorm_add_le z.position ((p.time - z.time) • z.velocity)
  rw [vecEuclideanNorm_smul] at hxe'
  have hmul := mul_le_mul ht hvelz (vecEuclideanNorm_nonneg _) (sq_nonneg r)
  have hpos : relativePosition z p +
      (z.position + (p.time - z.time) • z.velocity) = p.position := by
    unfold relativePosition
    module
  rw [hpos] at hxe
  have hvs : p.velocity - z.velocity + (z.velocity - fun _ => v) =
      p.velocity - fun _ => v := by abel
  rw [hvs] at hve
  have hts : p.time - z.time + (z.time - 1) = p.time - 1 := by ring
  rw [hts] at htime
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [r] at * <;>
    linarith [hz.1, hz.2.1, hz.2.2]

/-- A cylinder of radius `ell` has quasi-distance at most four times its radius from its top. -/
theorem returnCylinder_distance (z p : Point) (ell : ℝ) (hell : 0 < ell)
    (hp : p ∈ closure (backwardCylinder z ell)) : quasiDistance z p ≤ 4 * ell := by
  obtain ⟨ht, hv, hx⟩ := returnCylinder_bounds z p ell hell hp
  have hinv : relativePosition p z = -relativePosition z p +
      (p.time - z.time) • (p.velocity - z.velocity) := by
    unfold relativePosition
    module
  have hxi := vecEuclideanNorm_add_le (-relativePosition z p)
    ((p.time - z.time) • (p.velocity - z.velocity))
  rw [vecEuclideanNorm_neg, vecEuclideanNorm_smul, ← hinv] at hxi
  have hmul := mul_le_mul ht hv (vecEuclideanNorm_nonneg _) (sq_nonneg ell)
  have hxinv : vecEuclideanNorm (relativePosition p z) ≤ 2 * ell ^ 3 := by
    nlinarith
  have hmax : max (vecEuclideanNorm (relativePosition z p))
      (vecEuclideanNorm (relativePosition p z)) ≤ (2 * ell) ^ 3 := by
    apply max_le <;> nlinarith [pow_pos hell 3]
  have hmax0 : 0 ≤ max (vecEuclideanNorm (relativePosition z p))
      (vecEuclideanNorm (relativePosition p z)) :=
    le_max_of_le_left (vecEuclideanNorm_nonneg _)
  have hroot := rpow_le_rpow hmax0 hmax (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hcube : ((2 * ell) ^ 3) ^ (1 / 3 : ℝ) = 2 * ell := by
    rw [← rpow_natCast, ← rpow_mul (by positivity : 0 ≤ 2 * ell)]
    norm_num
  rw [hcube] at hroot
  have htime : sqrt |z.time - p.time| ≤ ell := by
    rw [abs_sub_comm]
    exact (sqrt_le_iff).mpr ⟨hell.le, ht⟩
  unfold quasiDistance
  rw [vecEuclideanNorm_sub_comm z.velocity p.velocity]
  dsimp only [relativePosition] at hroot
  exact (add_le_add (add_le_add htime hv) hroot).trans_eq (by ring)
end

section
open Parabolic MeasureTheory HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
/-- Every physical terminal measure, including the harmless negative-time extension, is finite. -/
instance instIsFiniteMeasureKphysical
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (t : ℝ) (z : Z) :
    IsFiniteMeasure (Kphysical hH hLE hlam hLam A t z) := by
  unfold Kphysical
  split
  · let : IsFiniteMeasure ((fullSpaceEvolution hH hLE hlam hLam A).2.master
        (wholeSpaceQuery 0 t ‹0 ≤ t› (physicalState z).2 (physicalState z).1)) :=
      ⟨((fullSpaceEvolution hH hLE hlam hLam A).2.mass_le_one _).trans_lt
        ENNReal.one_lt_top⟩
    infer_instance
  · infer_instance

section
variable (A : SmoothAutonomous lam Lam) (t : ℝ) (ht : 0 ≤ t)
include ht

/-- The action is exactly the integral against the physical terminal measure. -/
theorem S_eq_integral
    (F : BoundedBorel Z) (z : Z) :
    S hH hLE hlam hLam A t F z = ∫ w, F w ∂Kphysical hH hLE hlam hLam A t z := by
  unfold S Kphysical
  rw [fullSpaceAction_eq_zeroTime A _ (fullSpaceEvolution_spec hH hLE hlam hLam A)
    _ _ ht, dite_eq_left ht,
    integral_map_of_stronglyMeasurable (by unfold scalarState; fun_prop)
      F.measurable.stronglyMeasurable]
  rfl

/-- The physical terminal kernel has total mass one at nonnegative elapsed times. -/
theorem Kphysical_mass_one (z : Z) :
    Kphysical hH hLE hlam hLam A t z univ = 1 := by
  unfold Kphysical
  rw [dite_eq_left ht, Measure.map_apply (by unfold scalarState; fun_prop)
    MeasurableSet.univ, preimage_univ]
  exact fullspace_mass_one hlam A _ (fullSpaceEvolution_spec hH hLE hlam hLam A) _

end

/-- A smooth-test comparison for the actual semigroup extends to bounded Borel data. -/
theorem return_time_borel_of_smooth_tests
    (C : ℝ) (hC : 0 ≤ C) (A : SmoothAutonomous lam Lam)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (z : Z)
    (htest : ∀ F : BoundedBorel Z, (∀ w, 0 ≤ F w) →
      ContDiff ℝ (⊤ : ℕ∞) F →
      S hH hLE hlam hLam A t F z ≤ C * S hH hLE hlam hLam A s F z)
    (F : BoundedBorel Z) (hF : ∀ w, 0 ≤ F w) :
    S hH hLE hlam hLam A t F z ≤ C * S hH hLE hlam hLam A s F z := by
  rw [S_eq_integral hH hLE hlam hLam A t ht,
    S_eq_integral hH hLE hlam hLam A s hs]
  apply return_measure_comparison _ _ C hC ?_ F hF
  intro f hf hfc hfn
  obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support hfc
  let G : BoundedBorel Z := ⟨f, hf.continuous.measurable, max B 0,
    le_max_right _ _, fun w =>
      (show |f w| ≤ B by simpa only [norm_eq_abs] using hB w).trans (le_max_left _ _)⟩
  simpa only [S_eq_integral hH hLE hlam hLam A t ht,
    S_eq_integral hH hLE hlam hLam A s hs] using htest G hfn hf
end

section
open Parabolic MeasureTheory SectionTwo Evolution TheoremA
/-- Reflection preserves the smooth autonomous coefficient class. -/
def returnReflectedCoefficient {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) :
    SmoothAutonomous lam Lam :=
  ⟨reflectedAutonomous A.a, reflectedAutonomous_smooth A, reflectedAutonomous_bounds A⟩
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
