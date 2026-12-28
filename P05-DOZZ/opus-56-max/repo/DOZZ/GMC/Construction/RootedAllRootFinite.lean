module

import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.GMC.SharpMoments.ReverseJensen
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.Moments.WeightedDyadic
public import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.SharpMoments.BallScaling
import DOZZ.GMC.Moments.ExactScaleBallMoment
import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Order.Monotone
import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory Topology TopologicalSpace
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

abbrev InversionFiniteMeasure := {μ : Measure ℂ // IsFiniteMeasure μ}

abbrev InversionOpen := {U : Set ℂ // IsOpen U}

def inversionMeasureCode (μ : InversionFiniteMeasure) : InversionOpen → ℝ≥0∞ :=
  fun U => μ.1 U.1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {γ : ℝ}
  (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (u : ℂ)
  (hM : IsGMCOf P X γ M)

include hX hγ hγ2 hM

/-- Inversion chart law of the equator chaos. -/
theorem equatorGFF_GMC_inversion_law (H : Measure ℂ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ ω, H ((M ω).map  fun x => x⁻¹ ) ∂P = ∫⁻ ω, H (M ω) ∂P := by
  obtain ⟨N, hNmeas, hNfin, hMN⟩ :=
    equatorGFF_GMC_measurable_version hX hγ hγ2 hM
  have hN : IsGMCOf P X γ N := by
    obtain ⟨_, Xc, hXc, hconv⟩ := hM
    refine ⟨hNfin, Xc, hXc, fun f => ?_⟩
    exact tendstoInMeasure_integral_after_ae_measure_change _ (hMN.mono fun _ h => h.symm) (hconv f)
  let : IsProbabilityMeasure P := hX.1
  let A := fun ω => (N ω).map (fun z : ℂ => z⁻¹)
  have hAmeas : Measurable A := (Measure.measurable_map _ measurable_inv).comp hNmeas
  have hAfin : ∀ ω, IsFiniteMeasure (A ω) := by
    infer_instance
  have hlaw : ∫⁻ ω, H (A ω) ∂P = ∫⁻ ω, H (N ω) ∂P := by
    apply (show ∀ (hfdd : ∀ (ι : Type) [Fintype ι] (U : ι → Set ℂ), (∀ j, IsOpen (U j)) → P.map (fun ω j => A ω (U j)) = P.map (fun ω j => N ω (U j))) (H : Measure ℂ → ℝ≥0∞) (hH : Measurable H), ∫⁻ ω, H (A ω) ∂P = ∫⁻ ω, H (N ω) ∂P by
        intro hfdd H hH
        classical
        let C := measurableCylinders (fun _ : InversionOpen => ℝ≥0∞)
        let mOutput : MeasurableSpace InversionFiniteMeasure :=
          MeasurableSpace.pi.comap inversionMeasureCode
        let : MeasurableSpace InversionFiniteMeasure := mOutput
        let outM : Ω → InversionFiniteMeasure := fun ω => ⟨A ω, hAfin ω⟩
        let outN : Ω → InversionFiniteMeasure := fun ω => ⟨N ω, hNfin ω⟩
        let Cout := Set.preimage inversionMeasureCode '' C
        have hgen : mOutput = MeasurableSpace.generateFrom Cout := by
          simp [mOutput, Cout, C, ← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
        have hcode : Measurable inversionMeasureCode := Measurable.of_comap_le le_rfl
        have hom : Measurable outM := by
          rw [measurable_iff_comap_le]
          change mOutput.comap outM ≤ _
          rw [show mOutput = MeasurableSpace.pi.comap inversionMeasureCode by rfl,
            MeasurableSpace.comap_comp]
          exact (measurable_pi_iff.mpr fun U => (Measure.measurable_coe U.2.measurableSet).comp hAmeas).comap_le
        have hon : Measurable outN := by
          rw [measurable_iff_comap_le]
          change mOutput.comap outN ≤ _
          rw [show mOutput = MeasurableSpace.pi.comap inversionMeasureCode by rfl,
            MeasurableSpace.comap_comp]
          exact (measurable_pi_iff.mpr fun U => (Measure.measurable_coe U.2.measurableSet).comp hNmeas).comap_le
        have hforget : Measurable (fun q : InversionFiniteMeasure => q.1) := by
          let : ∀ q : InversionFiniteMeasure, IsFiniteMeasure q.1 := fun q => q.2
          apply Measurable.measure_of_isPiSystem (by rfl) isPiSystem_isOpen
          · intro s hs
            exact (measurable_pi_iff.mp hcode) ⟨s, hs⟩
          · exact (measurable_pi_iff.mp hcode) ⟨univ, isOpen_univ⟩
        have hLaw : P.map outM = P.map outN := by
          apply MeasureTheory.ext_of_generate_finite Cout hgen (by
              intro A hA B hB hAB
              rcases hA with ⟨A', hA', rfl⟩
              rcases hB with ⟨B', hB', rfl⟩
              refine ⟨A' ∩ B', isPiSystem_measurableCylinders A' hA' B' hB' ?_, ?_⟩
              · rcases hAB with ⟨q, hq⟩
                exact ⟨inversionMeasureCode q, ⟨hq.1, hq.2⟩⟩
              rfl)
          · intro S hS
            rcases hS with ⟨A, hA, rfl⟩
            rcases (mem_measurableCylinders A).1 hA with ⟨s, As, hAs, rfl⟩
            let vm := fun ω (j : s) => A ω j.1.1
            let vn := fun ω (j : s) => N ω j.1.1
            have hp : P (vm ⁻¹' As) = P (vn ⁻¹' As) := by
              have h := congrArg (fun μ => μ As) (hfdd s _ fun j => j.1.2)
              rw [Measure.map_apply (measurable_pi_iff.mpr fun j =>
            (Measure.measurable_coe j.1.2.measurableSet).comp hAmeas : Measurable vm) hAs, Measure.map_apply (measurable_pi_iff.mpr fun j =>
                                      (Measure.measurable_coe j.1.2.measurableSet).comp hNmeas : Measurable vn) hAs] at h
              assumption
            have hs : MeasurableSet (inversionMeasureCode ⁻¹' cylinder s As) := by
              apply hcode
              measurability
            rw [Measure.map_apply hom hs, Measure.map_apply hon hs]
            assumption
          simp_all
        have hh := hH.comp hforget
        calc
          _ = _ := (lintegral_map hh hom).symm.trans (by grind)
          _ = _ := lintegral_map hh hon)
    · intro ι _ U hU
      apply gmc_inversion_open_mass_fintype_law <;> assumption
    assumption
  exact Eq.trans (by
          apply lintegral_congr_ae
          filter_upwards [hMN] with ω hω
          grind) (hlaw.trans (equatorGFF_GMC_law_transport hX hX hN hM hγ hγ2 (fun _ => H) (hH.comp measurable_snd)))

omit hX hγ2 hM in
theorem rooted_density_le_local_weighted_bound {r : ℝ} (hr : 0 < r) {x : ℂ} :
    ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x)) ≤
      ENNReal.ofReal ((normPlus u * (1 + ‖u‖ + r)) ^  γ ^ 2 ) *
      (Metric.ball u r).indicator
        (fun y => ENNReal.rpow (ENNReal.ofReal ‖y - u‖) (-γ ^ 2)) x +
      ENNReal.ofReal
        ((normPlus u * (1 + (1 + ‖u‖) / r)) ^  γ ^ 2 ) := by
  let K  := normPlus u * (1 + (1 + ‖u‖) / r)
  have huPlus : 0 < normPlus u := by
    unfold normPlus
    positivity
  by_cases hxBall : x ∈ Metric.ball u r
  · rw [Set.indicator_of_mem hxBall]
    by_cases hxu : x = u
    · subst x
      simp [show -γ ^ 2 < 0 by nlinarith, Real.rpow_pos_of_pos, show 0 < normPlus u * (1 + ‖u‖ + r) by positivity]
    · have hd  := norm_pos_iff.mpr (sub_ne_zero.mpr hxu)
      have hx : normPlus x ≤ 1 + ‖u‖ + r := by
        apply max_le
        · linarith [norm_nonneg u]
        · have ht := norm_add_le (x - u) u
          rw [sub_add_cancel] at ht
          have hb : ‖x - u‖ < r := by simpa [dist_eq_norm] using hxBall
          linarith
      have hxpos : 0 < normPlus x := by unfold normPlus; positivity
      rw [show Real.exp _ =
          (normPlus u * normPlus x) ^  γ ^ 2  * ‖x - u‖ ^ (-γ ^ 2) by
          rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hd,
            ← Real.exp_add, gffKernel, Real.log_mul huPlus.ne' hxpos.ne', norm_sub_rev]
          ring_nf, ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_pos hd]
      apply le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hx huPlus.le) (sq_nonneg γ))) le_rfl)
      simp
  · have hdist : r ≤ ‖x - u‖ := by
      simp_all [dist_eq_norm]
    have hnormX : ‖x‖ ≤ ‖u‖ + ‖x - u‖ := by
      calc
        _ = ‖ x - u  + u‖ := by simp
        _ ≤ _ := (norm_add_le _ _).trans_eq (by ring)
    have hplusX : normPlus x ≤ 1 + ‖u‖ + ‖x - u‖ := by
      apply max_le
      · linarith [norm_nonneg u]
      linarith
    have hfactor : 1 + _ ≤  _ / r  * (1 + ‖u‖) := Eq.trans_le (by ring) (mul_le_mul_of_nonneg_right ((one_le_div hr).2 hdist) (by positivity))
    have hplusBound : normPlus x ≤ ‖x - u‖ * (1 + (1 + ‖u‖) / r) := by
      grind
    have hratio : normPlus u * normPlus x / ‖x - u‖ ≤ K := by
      apply (div_le_iff₀ (by linarith)).2
      nlinarith
    have hdistPos  := lt_of_lt_of_le hr hdist
    have hkernel : gffKernel u x =
        Real.log (normPlus u * normPlus x / ‖x - u‖) := by
      have hx0 : normPlus x ≠ 0 := by
        unfold normPlus
        positivity
      have hd0  := hdistPos.ne'
      rw [gffKernel, show ‖u - x‖ = ‖x - u‖ by simp [norm_sub_rev]]
      calc
        _ =
            Real.log (normPlus u) + Real.log (normPlus x) - Real.log ‖x - u‖ := by ring
        _ = _ := Eq.trans (by grind [Real.log_mul]) (Real.log_div (by positivity) hd0).symm
    have hlog  :=
      Real.log_le_log (div_pos (mul_pos huPlus (by unfold normPlus; positivity)) hdistPos) hratio
    simpa [hxBall] using ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg γ))).trans_eq (by
                                                     rw [show γ ^ 2 * Real.log K = Real.log K * γ ^ 2 by ring,
                                                       ← Real.rpow_def_of_pos (by positivity)]))

/-- Every root has a finite local insertion mass, including roots on the unit circle. -/
theorem ae_weighted_mass_finite_at_every_root :
    ∀ᵐ ω ∂P, weightedGmcBallMass γ (M ω) γ u (1 / 8) < ⊤ := by
  have hQ : 0 < 2 / γ * (Q γ - γ) := by
    unfold Q
    have : γ / 2 < 2 / γ := by rw [div_lt_div_iff₀ two_pos hγ]; nlinarith
    exact mul_pos (by positivity) (by linarith)
  obtain ⟨p, hp, hpR⟩ := exists_between (lt_min (by positivity : 0 < 4 / γ ^ 2) hQ)
  exact (ae_lt_top' ((gmc_weighted_mass_aemeasurable hX hγ hγ2 hM γ u (1 / 8)).pow_const p)
    (weightedGmcBallMoment_lt_top_of_sharp_range hX hγ hγ2 hM γ u (1 / 8) (by norm_num) hp hpR).ne).mono
    fun ω h => (ENNReal.rpow_lt_top_iff_of_pos hp).1 h

/-- The inserted chaos measure is almost surely finite for every deterministic root. -/
theorem equatorGFF_rooted_measure_finite :
    ∀ᵐ ω ∂P, IsFiniteMeasure (gmcRootedMeasure γ u (M ω)) := by
  filter_upwards [ae_weighted_mass_finite_at_every_root hX hγ hγ2 u hM] with ω hω
  have hinsertionBase : Measurable (fun x : ℂ => ENNReal.ofReal ‖x - u‖) := by
    fun_prop
  have hinsertionLocal : Measurable (fun x : ℂ =>
      (Metric.ball u ((1 / 8) : ℝ)).indicator
        (fun y => ENNReal.rpow (ENNReal.ofReal _) (-γ ^ 2)) x) :=
    (ENNReal.continuous_rpow_const.measurable.comp hinsertionBase).indicator Metric.isOpen_ball.measurableSet
  let C  := ENNReal.ofReal
    ((normPlus u * (1 + (1 + ‖u‖) / (1 / 8))) ^ (γ ^ 2))
  let A  := ENNReal.ofReal ((normPlus u * (1 + ‖u‖ + (1 / 8))) ^ (γ ^ 2))
  rw [gmcRootedMeasure]
  exact isFiniteMeasure_withDensity (lt_of_le_of_lt (by
                                       calc
                                         _ ≤ ∫⁻ x, A * (Metric.ball u (1 / 8)).indicator
                                                 (fun y => ENNReal.rpow (ENNReal.ofReal ‖y - u‖) (-γ ^ 2)) x + C ∂(M ω) :=
                                           lintegral_mono fun x => by
                                             apply rooted_density_le_local_weighted_bound <;> grind
                                         _ = A * weightedGmcBallMass γ (M ω) γ u (1 / 8) + C * (M ω) Set.univ := by
                                           rw [lintegral_add_left (by fun_prop),
                                             lintegral_const_mul _ hinsertionLocal, lintegral_indicator
                                             Metric.isOpen_ball.measurableSet, lintegral_const, weightedGmcBallMass]
                                           field_simp) (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hM.1 ω).measure_univ_lt_top⟩)).ne

end DOZZ.Proofs
