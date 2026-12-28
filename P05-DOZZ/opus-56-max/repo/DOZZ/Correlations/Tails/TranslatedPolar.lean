module

public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.GMC.SharpMoments.WeightedLocalRange
public import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Correlations.Tails.IndependentProductLaw
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.MetricSpace.Bounded
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {N : ℕ} (γ : ℝ) (z : Fin N → ℂ) (r : ℝ)

/-- A single larger-charge moment gives uniform polynomial decay for all smaller charges. -/
theorem weighted_small_ball_moment_decay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {a δ : ℝ} (hδ : 0 < δ) (ha : a + δ < Q γ) (z : ℂ) (R : ℝ) (hR : 0 < R) {m : ℝ} (hm : 0 < m) (hms : m < min (4 / γ ^ 2) (2 / γ * (Q γ - (a + δ)))) :
    ∃ C , C < ⊤ ∧ ∀ α ≤ a, ∀ ρ , 0 < ρ → ρ ≤ min R 1 →
      weightedGmcBallMoment P M γ α z ρ m ≤ ENNReal.ofReal (ρ ^ (γ * δ * m)) * C := by
  let C := weightedGmcBallMoment P M γ (a + δ) z R m
  refine ⟨C, (equatorGFF_GMC_weighted_local_moment_range hX hγ hγ2 hM ha hm z R hR).mpr hms, fun α hα ρ hρ hρR => ?_⟩
  calc
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (ρ ^ (γ * δ)) * weightedGmcBallMass γ (M ω) (a + δ) z R) ^ m ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z ] with ω hω
      apply ENNReal.rpow_le_rpow _ hm.le
      exact (weightedGmcBallMass_mono_charge _ (hρR.trans (min_le_right ..)) hγ.le z hα).trans
        (by
          have hne : ∀ᵐ x ∂ M ω , x ≠ z := by
            rw [ae_iff]
            simp_all
          calc
            _ ≤ ENNReal.ofReal (ρ ^ (γ * δ)) *
                ∫⁻ x in Metric.ball z ρ, ENNReal.ofReal ‖x - z‖ ^ (-γ * (a + δ)) ∂ M ω  := LE.le.trans_eq (by
                  apply setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet
                  filter_upwards [hne] with x hx hball
                  have hd  := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
                  rw [ENNReal.rpow_eq_pow, ENNReal.ofReal_rpow_of_pos hd,
                    ENNReal.ofReal_rpow_of_pos hd, ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]
                  apply ENNReal.ofReal_le_ofReal
                  exact Eq.trans_le (by
                          rw [← Real.rpow_add hd]
                          ring_nf) (mul_le_mul_of_nonneg_right
                 (Real.rpow_le_rpow hd.le (show ‖x - z‖ < ρ by grind [Metric.mem_ball, dist_eq_norm]).le (mul_pos hγ hδ).le) (Real.rpow_nonneg hd.le _))) (lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp (measurable_id.sub_const z).norm).pow_const _))
            _ ≤ _ := by
              have hmono :  ∫⁻ x in Metric.ball z ρ, _ ^ (-γ * _) ∂_  ≤
                  ∫⁻ x in _, ENNReal.ofReal ‖x - z‖ ^ (_ * (a + δ)) ∂ M ω  :=
                lintegral_mono_set (Metric.ball_subset_ball (LE.le.trans hρR (min_le_left R 1)))
              bound)
    _ = _ := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hm.le]
      rw [lintegral_const_mul'' _ ((gmc_weighted_mass_aemeasurable hX hγ hγ2 hM ..).pow_const m), ENNReal.ofReal_rpow_of_pos
        (by positivity), ← Real.rpow_mul hρ.le]
      rfl

/-- The retained region uses inward holes and an outward boundary at the same scale. -/
def retainedRegion {N : ℕ} (z : Fin N → ℂ) (r : ℝ) : Set ℂ :=
  {x | ‖x‖ < Real.exp r ∧ ∀ i, Real.exp (-r) < ‖x - z i‖}

theorem retainedRegion_isOpen :
    IsOpen (retainedRegion z r) := by
  rw [show retainedRegion z r =
      {x | ‖x‖ < Real.exp r} ∩ ⋂ i, {x | Real.exp (-r) < ‖x - z i‖} by
      ext x
      simp [retainedRegion]]
  exact (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (by fun_prop) )

theorem retainedRegion_isBounded :
    Bornology.IsBounded (retainedRegion z r) := by
  have hb : Bornology.IsBounded (Metric.ball (0 : ℂ) (Real.exp r)) := Metric.isBounded_ball
  apply hb.subset
  intro x hx
  exact Metric.mem_ball.mpr (by simpa using hx.1)

theorem retainedRegion_mono :
    Monotone (retainedRegion z) := fun r s hrs x hx => ⟨hx.1.trans_le (Real.exp_le_exp.mpr hrs), fun i =>
                                                   lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg hrs)) (hx.2 i)⟩

/-- Restricting any measurable weight to the retained regions converges to its full mass when
the original measure has no insertion atoms. The weight may be singular at those atoms. -/
theorem retained_weighted_mass_tendsto {μ : Measure ℂ} (hatom : ∀ i, μ {z i} = 0) {w : ℂ → ℝ≥0∞} :
    Tendsto (fun n : ℕ => ∫⁻ x in retainedRegion z n, w x ∂μ) atTop
      (𝓝 (∫⁻ x, w x ∂μ)) := by
  let ν := μ.withDensity w
  have hne : ∀ᵐ x ∂ν, ∀ i, x ≠ z i := by
    rw [ae_all_iff]
    intro i
    exact measure_eq_zero_iff_ae_notMem.mp
      ((withDensity_absolutelyContinuous ..) (hatom i))
  have hunion : ν (⋃ n : ℕ, retainedRegion z n) = ν Set.univ := by
    apply measure_congr
    filter_upwards [hne] with x hx
    have hmem := (show ∀ᶠ n : ℕ in atTop, x ∈ retainedRegion z n by
        have hin : ∀ᶠ n : ℕ in atTop, ∀ i, Real.exp (-n) < ‖x - z i‖ := by
          rw [eventually_all]
          intro i
          exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
            (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (hx i))))
        filter_upwards [ (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _ , hin] with n ho hi
        exact ⟨ho, hi⟩).exists
    simp_all
  have ht := tendsto_measure_iUnion_atTop (μ := ν)
    ((retainedRegion_mono z).comp fun n m hnm => Nat.cast_le.mpr hnm)
  simp only [Function.comp_def] at ht
  rw [hunion] at ht
  have he n : ν _ =
      _ :=
    withDensity_apply w (retainedRegion_isOpen z n).measurableSet
  grind [withDensity_apply, MeasurableSet.univ, Measure.restrict_univ]

/-- Logarithmic distance from an insertion; its value at the root is unused. -/
def translatedLogRadius (z x : ℂ) : ℝ := -Real.log ‖x - z‖

/-- Remove the inward radial Wick factor, including the off-center Gaussian origin.
The multiplier is retained on the plane before pushing to the radial coordinate. -/
def translatedPolarMeasure (γ N : ℝ) (A : TwoSidedPath)
    (M : Measure ℂ) (F : ℂ → ℝ) (z : ℂ) : Measure ℝ :=
  (M.withDensity (fun x => ENNReal.ofReal (F x) *
    (if x = z then 0 else ENNReal.ofReal
      (Real.exp (-γ * (N + A (translatedLogRadius z x)) +
        γ * Q γ * |translatedLogRadius z x|))))).map
      (translatedLogRadius z)

/-- The translated radial map is measurable on the whole plane. -/
theorem measurable_translatedLogRadius (z : ℂ) :
    Measurable (translatedLogRadius z) := by
  unfold translatedLogRadius
  fun_prop

/-- The actual singular mass is a drifted radial exponential integral against the
translated projected measure. The root is removed using atomlessness, rather than
altering the infinite insertion weight of `DOZZ.localSingularMass`. -/
theorem localSingularMass_translatedPolar (α N : ℝ) (A : TwoSidedPath) {M : Measure ℂ} {F : ℂ → ℝ} (hF : Measurable F) {z : ℂ} (hMz : M {z} = 0) :
    localSingularMass (fun _ : Unit => M) F z γ α () =
      ENNReal.ofReal (Real.exp (γ * N)) *
        ∫⁻ t,  if 0 < t then
          ENNReal.ofReal (Real.exp (γ * (A t - (Q γ - α) * t))) else 0 
          ∂translatedPolarMeasure γ N A M F z := by
  classical
  let f (t : ℝ) := if 0 < t then
ENNReal.ofReal (Real.exp (γ * (A t - (Q γ - α) * t))) else 0
  change  ∫⁻ x,  _  ∂M  =
      _ *
        ∫⁻ t, f t ∂_
  rw [show ∫⁻ t, f t ∂translatedPolarMeasure .. = ∫⁻ x,  ENNReal.ofReal _ * (if x = z then 0 else ENNReal.ofReal _)  * f _ ∂M by
      have hf : Measurable f := (by
apply Measurable.ite measurableSet_Ioi
· fun_prop
fun_prop)
      unfold translatedPolarMeasure
      rw [lintegral_map hf (measurable_translatedLogRadius z)]
      exact lintegral_withDensity_eq_lintegral_mul M
          (by
          apply (ENNReal.measurable_ofReal.comp hF).mul
          apply Measurable.ite (measurableSet_singleton z) measurable_const
          exact ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp
              ((measurable_const.mul (measurable_const.add
                (A.continuous.measurable.comp (measurable_translatedLogRadius z)))).add
                ((continuous_abs.measurable.comp
                  (measurable_translatedLogRadius z)).const_mul _))))
          (hf.comp (measurable_translatedLogRadius z)), ← lintegral_const_mul' _
    _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  have hne : ∀ᵐ x ∂M, x ≠ z := by
    rw [ae_iff]
    simp_all
  filter_upwards [hne] with x hx
  have hd : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have ht : 0 < translatedLogRadius z x ↔ x ∈ Metric.ball z 1 := by
    simp [translatedLogRadius, Real.log_neg_iff hd, dist_eq_norm]
  by_cases hb : x ∈ Metric.ball z 1
  · have htp := ht.mpr hb
    simp only [hb, hx, ite_true, ite_false, f, htp,
      abs_of_pos htp]
    have hpow : ENNReal.rpow .. =
        ENNReal.ofReal (_ ^ (-γ * α)) := ENNReal.ofReal_rpow_of_pos hd
    rw [hpow]
    symm
    calc
      _ = ENNReal.ofReal (F x) *
          (ENNReal.ofReal (Real.exp (γ * N)) *
            ENNReal.ofReal (Real.exp (-γ * (N + A (translatedLogRadius z x)) +
              γ * Q γ * translatedLogRadius z x)) *
            ENNReal.ofReal (Real.exp (γ *
              (A (translatedLogRadius z x) -
                (Q γ - α) * translatedLogRadius z x)))) := by ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos hd]
        congr 1
        unfold translatedLogRadius
        ring
  grind

end DOZZ.Proofs
