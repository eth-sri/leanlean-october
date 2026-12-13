/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFFStructure.PoissonMixture
public import Mathlib.Analysis.Complex.JensenFormula

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set
open scoped Distributions _root_.ENNReal _root_.NNReal Topology

/-!
# Actual Poisson collar L² limits in the given realization

The probability mixture transports the integrable singular physical log energy. Actual
collar covariances converge uniformly on inner disks, with independent collar indices.
Centering and the three-term variance identity prove L² Cauchy convergence. Completeness
and measurable representatives give the literal raw eLpNorm limits; Gaussian closure
constructs a jointly Gaussian Poisson family in the original probability space. Its
covariance is the genuine double Poisson boundary integral. The explicit numerator-log
formula, harmonic sample modification and Dirichlet/Markov assemblies remain separate steps.
-/

/-- The literal two-collar density on the physical plane product. -/
theorem canonicalPoissonCollarMeasure_pair_eq_withDensity (c z w : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) (k l : ℕ) :
    (canonicalPoissonCollarMeasure c z ρ ε hρ hε hz k).prod
      (canonicalPoissonCollarMeasure c w ρ ε hρ hε hw l) =
      (volume.prod volume).withDensity (fun p =>
        ENNReal.ofReal (canonicalPoissonCollarTest c z ρ ε hρ hε hz k p.1*
          canonicalPoissonCollarTest c w ρ ε hρ hε hw l p.2)) := by
  rw [canonicalPoissonCollarMeasure, canonicalPoissonCollarMeasure, prod_withDensity
    (canonicalPoissonCollarTest c z ρ ε hρ hε hz k).continuous.measurable.ennreal_ofReal
    (canonicalPoissonCollarTest c w ρ ε hρ hε hw l).continuous.measurable.ennreal_ofReal]
  congr 1
  funext p
  exact (ENNReal.ofReal_mul (canonicalPoissonCollarTest_nonneg c z ρ ε hρ hε hz k _)).symm

/-- The singular logarithm is integrable for the actual two-collar probability law. -/
theorem integrable_log_canonicalPoissonCollarMeasure_pair (c z w : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) (k l : ℕ) :
    Integrable (fun p => Real.log ‖p.1-p.2‖)
      ((canonicalPoissonCollarMeasure c z ρ ε hρ hε hz k).prod
        (canonicalPoissonCollarMeasure c w ρ ε hρ hε hw l)) := by
  rw [canonicalPoissonCollarMeasure_pair_eq_withDensity]
  apply (integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mpr
  simp only [ENNReal.toReal_ofReal (mul_nonneg (canonicalPoissonCollarTest_nonneg c z ρ ε hρ hε hz k _)
    (canonicalPoissonCollarTest_nonneg c w ρ ε hρ hε hw l _)), smul_eq_mul]
  simpa using (DOZZ.integral_complexLogKernelPair_eq_vec
    _ _
    (canonicalPoissonCollarTest c z ρ ε hρ hε hz k).continuous
    (canonicalPoissonCollarTest c w ρ ε hρ hε hw l).continuous
    (canonicalPoissonCollarTest c z ρ ε hρ hε hz k).hasCompactSupport
    (canonicalPoissonCollarTest c w ρ ε hρ hε hw l).hasCompactSupport).1.neg

/-- Fubini transports the genuine singular two-collar log energy to its radial/angular mixture. -/
theorem integral_canonicalPoissonCollar_log_eq_mixture (c z w : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) (k l : ℕ) :
    (∫ p : ℂ × ℂ, canonicalPoissonCollarTest c z ρ ε hρ hε hz k p.1*
      canonicalPoissonCollarTest c w ρ ε hρ hε hw l p.2*Real.log ‖p.1-p.2‖
      ∂volume.prod volume) =
    ∫ t : ℝ × ℝ, (∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2*
      Real.log ‖(ρ+t.1) • p.1-(ρ+t.2) • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0))
      ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l) := by
  let _ := poissonCollarRadiusMeasure_isProbability ε hε k
  let _ := poissonCollarRadiusMeasure_isProbability ε hε l
  let _ := unitPoissonMeasure_isProbability c z ρ hρ hz
  let _ := unitPoissonMeasure_isProbability c w ρ hρ hw
  let ν := ((poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)).prod
    ((unitPoissonMeasure c ρ z).prod (unitPoissonMeasure c ρ w))
  let Φ (a : (ℝ × ℝ) × (ℂ × ℂ)) := (c+(ρ+a.1.1) • a.2.1,c+(ρ+a.1.2) • a.2.2)
  have hΦ : Measurable Φ := by fun_prop
  have hf : Measurable (fun p : ℂ × ℂ => Real.log ‖p.1-p.2‖) := by fun_prop
  have hcomp := (integrable_map_measure hf.aestronglyMeasurable hΦ.aemeasurable).mp (by
    rw [← canonicalPoissonCollarMeasure_pair_eq_map c z w ρ ε hρ hε hz hw k l]
    exact integrable_log_canonicalPoissonCollarMeasure_pair c z w ρ ε hρ hε hz hw k l)
  simp only [Function.comp_def] at hcomp
  trans ∫ a, Real.log ‖(Φ a).1-(Φ a).2‖ ∂ν
  · have integral_canonicalPoissonCollarMeasure_pair (F : ℂ × ℂ → ℝ) :
        (∫ p : ℂ × ℂ, F p ∂(canonicalPoissonCollarMeasure c z ρ ε hρ hε hz k).prod
            (canonicalPoissonCollarMeasure c w ρ ε hρ hε hw l)) =
          ∫ p : ℂ × ℂ, canonicalPoissonCollarTest c z ρ ε hρ hε hz k p.1*
            canonicalPoissonCollarTest c w ρ ε hρ hε hw l p.2*F p ∂volume.prod volume := by
      rw [canonicalPoissonCollarMeasure_pair_eq_withDensity, integral_withDensity_eq_integral_toReal_smul]
      · simp only [ENNReal.toReal_ofReal (mul_nonneg (canonicalPoissonCollarTest_nonneg c z ρ ε hρ hε hz k _)
          (canonicalPoissonCollarTest_nonneg c w ρ ε hρ hε hw l _)), smul_eq_mul]
      · fun_prop
      · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
    rw [(integral_canonicalPoissonCollarMeasure_pair _).symm,
      canonicalPoissonCollarMeasure_pair_eq_map,
      integral_map_of_stronglyMeasurable hΦ hf.stronglyMeasurable]
  trans ∫ t, ∫ p, Real.log ‖(ρ+t.1) • p.1-(ρ+t.2) • p.2‖
    ∂(unitPoissonMeasure c ρ z).prod (unitPoissonMeasure c ρ w)
    ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)
  · rw [integral_prod _ hcomp]
    congr 1
    funext t
    simp [Φ]
  apply integral_congr_ae
  filter_upwards with t
  exact integral_unitPoissonMeasure_pair c z w ρ hρ hz hw _

/-- The genuine log energy remains integrable after the radial/angular measure transport. -/
theorem integrable_canonicalPoissonCollar_log_product (c z w : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) (k l : ℕ) :
    Integrable (fun a =>
      Real.log ‖(ρ+a.1.1) • a.2.1-(ρ+a.1.2) • a.2.2‖)
      (((poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)).prod
        ((unitPoissonMeasure c ρ z).prod (unitPoissonMeasure c ρ w))) := by
  let _ := poissonCollarRadiusMeasure_isProbability ε hε k
  let _ := poissonCollarRadiusMeasure_isProbability ε hε l
  let _ := unitPoissonMeasure_isProbability c z ρ hρ hz
  let _ := unitPoissonMeasure_isProbability c w ρ hρ hw
  let Φ (a : (ℝ × ℝ) × (ℂ × ℂ)) := (c+(ρ+a.1.1) • a.2.1,c+(ρ+a.1.2) • a.2.2)
  have hΦ : Measurable Φ := by fun_prop
  have hf : Measurable (fun p : ℂ × ℂ => Real.log ‖p.1-p.2‖) := by fun_prop
  apply ((integrable_map_measure hf.aestronglyMeasurable hΦ.aemeasurable).mp (by
    rw [← canonicalPoissonCollarMeasure_pair_eq_map c z w ρ ε hρ hε hz hw k l]
    exact integrable_log_canonicalPoissonCollarMeasure_pair c z w ρ ε hρ hε hz hw k l)).congr
  apply ae_of_all
  intro a
  dsimp only [Function.comp_def, Φ]
  congr 2
  abel

/-- Actual two-collar energy error is bounded by the integrated absolute angular error. -/
theorem abs_canonicalPoissonCollar_log_sub_boundary_le (c z w : ℂ) (ρ ε a : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (haρ : a < ρ) (hz : ‖z-c‖ ≤ a) (hw : ‖w-c‖ ≤ a) (k l : ℕ) :
    |(∫ p : ℂ × ℂ, canonicalPoissonCollarTest c z ρ ε hρ hε (mem_ball_iff_norm.mpr (hz.trans_lt haρ)) k p.1*
      canonicalPoissonCollarTest c w ρ ε hρ hε (mem_ball_iff_norm.mpr (hw.trans_lt haρ)) l p.2*
        Real.log ‖p.1-p.2‖ ∂volume.prod volume)-
      (∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2*
        Real.log ‖ρ • p.1-ρ • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0))| ≤
      (ρ^2/(ρ-a)^2)^2*(∫ t : ℝ × ℝ, (∫ p : ℂ × ℂ,
        |Real.log ‖(ρ+t.1) • p.1-(ρ+t.2) • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|
        ∂(circleMeasure 0 0).prod (circleMeasure 0 0))
        ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)) := by
  let _ := poissonCollarRadiusMeasure_isProbability ε hε k
  let _ := poissonCollarRadiusMeasure_isProbability ε hε l
  /- The actual Poisson-weighted angular energy is integrable in both radial collar variables. -/
  have hi :
      Integrable (fun t => ∫ p : ℂ × ℂ,
        unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2*
          Real.log ‖(ρ+t.1) • p.1-(ρ+t.2) • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0))
        ((poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)) := by
    have hz : z ∈ ball c ρ := mem_ball_iff_norm.mpr (hz.trans_lt haρ)
    have hw : w ∈ ball c ρ := mem_ball_iff_norm.mpr (hw.trans_lt haρ)
    let _ := unitPoissonMeasure_isProbability c z ρ hρ hz
    let _ := unitPoissonMeasure_isProbability c w ρ hρ hw
    let _ := poissonCollarRadiusMeasure_isProbability ε hε k
    let _ := poissonCollarRadiusMeasure_isProbability ε hε l
    apply (integrable_canonicalPoissonCollar_log_product c z w ρ ε hρ hε hz hw k l).integral_prod_left.congr
    apply ae_of_all
    intro t
    exact integral_unitPoissonMeasure_pair c z w ρ hρ hz hw _
  rw [integral_canonicalPoissonCollar_log_eq_mixture]
  conv_lhs => rhs; rhs; equals (∫ _t : ℝ × ℝ, (∫ p : ℂ × ℂ,
    unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2*Real.log ‖ρ • p.1-ρ • p.2‖
      ∂(circleMeasure 0 0).prod (circleMeasure 0 0))
      ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)) =>
    symm
    simp
  rw [← integral_sub hi (integrable_const _), ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (hi.sub (integrable_const _)).norm ((integrable_poissonCollar_angularLog_error ρ ε hρ hε k l).const_mul _)
  filter_upwards [ae_poissonCollarRadiusMeasure_pair_mem ε hε k l] with t ht
  have hbound (m : ℕ) : ε/(m+1) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact abs_poisson_radial_circleLog_sub_le c z w ρ a _ _ _ hρ haρ hz hw
    (le_add_of_nonneg_right ht.1.1.le) (le_add_of_nonneg_right ht.2.1.le)
    (add_le_add le_rfl (ht.1.2.le.trans (hbound k))) (add_le_add le_rfl (ht.2.2.le.trans (hbound l)))

/-- The genuine two-collar log energies converge uniformly in both inner-disk parameters,
with both collar indices independently large. -/
theorem eventually_canonicalPoissonCollar_log_uniform (c : ℂ) (ρ ε a : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (haρ : a < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
      ∀ z w : ℂ, ∀ (hz : ‖z-c‖ ≤ a) (hw : ‖w-c‖ ≤ a),
        |(∫ p : ℂ × ℂ,
          canonicalPoissonCollarTest c z ρ ε hρ hε (mem_ball_iff_norm.mpr (hz.trans_lt haρ)) k p.1*
          canonicalPoissonCollarTest c w ρ ε hρ hε (mem_ball_iff_norm.mpr (hw.trans_lt haρ)) l p.2*
          Real.log ‖p.1-p.2‖ ∂volume.prod volume)-
        (∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2*
          Real.log ‖ρ • p.1-ρ • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0))| < η := by
  let M := (ρ^2/(ρ-a)^2)^2
  have hM : 0 ≤ M := sq_nonneg _
  have hη' : 0 < η/(M+1) := div_pos hη (by linarith)
  obtain ⟨N,hN⟩ := eventually_poissonCollar_angularLog_error_le ρ ε hρ hε _ hη'
  refine ⟨N, fun k l hk hl z w hz hw => ?_⟩
  have he := hN k l hk hl
  rw [← integral_poissonCollarRadiusMeasure_pair] at he
  apply (abs_canonicalPoissonCollar_log_sub_boundary_le c z w ρ ε a hρ hε haρ hz hw k l).trans_lt
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) hM).trans_lt
  have heq : M*(η/(M+1)) = η-η/(M+1) := by
    field_simp
    ring
  linarith

/-- The original pinning terms cancel exactly for every test supported inside the exterior pin. -/
theorem circleCross_exterior_origin_of_support (R : ℝ) (hR : 1 < R) (f : TestFn)
    (hf : tsupport f ⊆ ball 0 R) :
    circleCross 0 (-Real.log R) f = ∫ z, f z*Real.log (normPlus z) := by
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : f z = 0
  · simp [hz, zero_mul]
  · rw [integral_gffKernel_exterior_origin R hR, max_eq_left (by
      exact (by simpa using hf (subset_tsupport f (by assumption)) : ‖z‖ < R).le)]
    ring

/-- Canonical collars stay inside the pin whenever their fixed width is below its margin. -/
theorem tsupport_canonicalPoissonCollarTest_inside_pin (c z : ℂ) (ρ ε δ R : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hεδ : ε < δ) (hc : ‖c‖+ρ+δ ≤ R) (hz : z ∈ ball c ρ) (k : ℕ) :
    tsupport (canonicalPoissonCollarTest c z ρ ε hρ hε hz k) ⊆ ball 0 R := by
  have hwidth : ε/(k+1) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact tsupport_poissonCollarTest_inside_pin c z ρ _ δ R hρ (hwidth.trans_lt hεδ)
    hc hz _ _ _

/-- The actual collar covariance approaches its boundary value uniformly in both inner points. -/
theorem eventually_exteriorPinned_canonicalPoissonCollar_covariance_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε δ a : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hεδ : ε < δ) (hpin : ‖c‖+ρ+δ ≤ R) (haρ : a < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l → ∀ z w : ℂ,
      ∀ (hz : ‖z-c‖ ≤ a) (hw : ‖w-c‖ ≤ a),
        |covariance (exteriorPinnedEvaluation X Xc R (by linarith) ·
            (canonicalPoissonCollarTest c z ρ ε hρ hε (mem_ball_iff_norm.mpr (hz.trans_lt haρ)) k))
          (exteriorPinnedEvaluation X Xc R (by linarith) ·
            (canonicalPoissonCollarTest c w ρ ε hρ hε (mem_ball_iff_norm.mpr (hw.trans_lt haρ)) l)) P-
          (Real.log R-(∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2*
            Real.log ‖ρ • p.1-ρ • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0)))| < η := by
  /- The actual exterior-pinned covariance on the pin disk is constant minus raw log energy. -/
  have exteriorPinned_covariance_of_support (f g : TestFn) (hf : tsupport f ⊆ ball 0 R)
      (hg : tsupport g ⊆ ball 0 R) :
      covariance (exteriorPinnedEvaluation X Xc R (by linarith) · f)
        (exteriorPinnedEvaluation X Xc R (by linarith) · g) P =
        (∫ z, f z)*(∫ z, g z)*Real.log R-
          (∫ p : ℂ × ℂ, f p.1*g p.2*Real.log ‖p.1-p.2‖ ∂volume.prod volume) := by
    let _ := hX.1
    rw [exteriorPinnedEvaluation_covariance_expansion X Xc hX hc R, covariance_comm,
      circleAverage_test_covariance P X Xc hX hc,
      circleCross_exterior_origin_of_support R hR f hf]
    conv_lhs => lhs; rhs; rhs; rw [circleAverage_test_covariance P X Xc hX hc, circleCross_exterior_origin_of_support R hR g hg]
    conv_lhs => rhs; rhs; rw [← covariance_self (hc.2.1 0 (-Real.log R)).aemeasurable,
      circleAverage_covariance_self X Xc hX hc, circleSelfEnergy_exterior_origin R hR]
    rw [← densityEnergy_testFn,
      densityEnergy_eq_raw f.continuous g.continuous f.hasCompactSupport g.hasCompactSupport]
    rw [show rawDensityEnergy f g =
      -(∫ p : ℂ × ℂ, f p.1*g p.2*Real.log ‖p.1-p.2‖ ∂volume.prod volume) by
      unfold rawDensityEnergy
      rw [Measure.volume_eq_prod, ← integral_neg]
      congr 1
      funext p
      ring]
    ring
  obtain ⟨N,hN⟩ := eventually_canonicalPoissonCollar_log_uniform c ρ ε a hρ hε haρ η hη
  refine ⟨N, fun k l hk hl z w hz hw => ?_⟩
  rw [exteriorPinned_covariance_of_support _ _
    (tsupport_canonicalPoissonCollarTest_inside_pin c z ρ ε δ R hρ hε hεδ hpin _ k)
    (tsupport_canonicalPoissonCollarTest_inside_pin c w ρ ε δ R hρ hε hεδ hpin _ l),
    integral_canonicalPoissonCollarTest, integral_canonicalPoissonCollarTest, one_mul, one_mul]
  have he := hN k l hk hl z w hz hw
  rw [abs_sub_comm] at he
  convert he using 1
  congr 1
  ring

/-- Exterior-pinned test evaluations remain centered in the original probability space. -/
theorem exteriorPinnedEvaluation_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) (f : TestFn) :
    (∫ ω, exteriorPinnedEvaluation X Xc R hR ω f ∂P) = 0 := by
  let _ := hX.1
  unfold exteriorPinnedEvaluation
  rw [integral_sub ((equatorGFF_test_memLp X hX f).integrable (by norm_num))
    (((hc.2.1 0 (-Real.log R)).mul_const (∫ z : ℂ, f z)).integrable (by norm_num)), integral_mul_const,
    equatorGFF_test_integral X hX f, (circleAverage_isGaussianProcess P X Xc hX hc).2, zero_mul, sub_self]

/-- The genuine exterior-pinned test coordinate as an element of the original L² space. -/
def exteriorPinnedTestL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) (f : TestFn) : Lp ℝ 2 P :=
  (exteriorPinnedEvaluation_memLp X Xc hX hc R hR f).toLp
    (fun ω => exteriorPinnedEvaluation X Xc R hR ω f)

/-- The L² representative agrees almost surely with the literal test evaluation. -/
theorem exteriorPinnedTestL2_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) (f : TestFn) :
    exteriorPinnedTestL2 P X Xc hX hc R hR f =ᵐ[P]
      fun ω => exteriorPinnedEvaluation X Xc R hR ω f := MemLp.coeFn_toLp _

/-- Centering identifies the genuine L² distance with the collar increment variance. -/
theorem exteriorPinnedTestL2_norm_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) (f g : TestFn) :
    ‖exteriorPinnedTestL2 P X Xc hX hc R hR f-exteriorPinnedTestL2 P X Xc hX hc R hR g‖^2 =
      variance (fun ω => exteriorPinnedEvaluation X Xc R hR ω f-
        exteriorPinnedEvaluation X Xc R hR ω g) P := by
  let _ := hX.1
  let D := exteriorPinnedTestL2 P X Xc hX hc R hR f-exteriorPinnedTestL2 P X Xc hX hc R hR g
  have hae : D =ᵐ[P] fun ω => exteriorPinnedEvaluation X Xc R hR ω f-
      exteriorPinnedEvaluation X Xc R hR ω g := by
    filter_upwards [Lp.coeFn_sub (exteriorPinnedTestL2 P X Xc hX hc R hR f)
      _, exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR f,
      exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR g] with ω hD hf hg
    rw [hD, Pi.sub_apply, hf, hg]
  have hm : MemLp (fun ω => exteriorPinnedEvaluation X Xc R hR ω f-
      exteriorPinnedEvaluation X Xc R hR ω g) 2 P := (exteriorPinnedEvaluation_memLp X Xc hX hc R hR f).sub
    (exteriorPinnedEvaluation_memLp X Xc hX hc R hR g)
  have hcov := covariance_L2_eq D D
  rw [integral_congr_ae hae, integral_sub
    ((exteriorPinnedEvaluation_memLp X Xc hX hc R hR f).integrable (by norm_num))
    ((exteriorPinnedEvaluation_memLp X Xc hX hc R hR g).integrable (by norm_num)),
    exteriorPinnedEvaluation_integral_zero P X Xc hX hc,
    exteriorPinnedEvaluation_integral_zero P X Xc hX hc, sub_self, zero_mul, sub_zero,
    real_inner_self_eq_norm_sq] at hcov
  rw [← covariance_self hm.aemeasurable, ← covariance_congr_ae hae hae, hcov]

/-- The three-term variance expansion makes actual collar evaluations uniformly L² Cauchy. -/
theorem eventually_exteriorPinned_canonicalPoissonCollar_variance_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε δ a : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hεδ : ε < δ) (hpin : ‖c‖+ρ+δ ≤ R) (haρ : a < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l → ∀ z : ℂ, ∀ (hz : ‖z-c‖ ≤ a),
      variance (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε (mem_ball_iff_norm.mpr (hz.trans_lt haρ)) k)-
        exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε (mem_ball_iff_norm.mpr (hz.trans_lt haρ)) l)) P ≤ η := by
  let _ := hX.1
  obtain ⟨N,hN⟩ := eventually_exteriorPinned_canonicalPoissonCollar_covariance_uniform
    P X Xc hX hc c R ρ ε δ a hR hρ hε hεδ hpin haρ (η/4) (by positivity)
  refine ⟨N, fun k l hk hl z hz => ?_⟩
  let F (m : ℕ) := (exteriorPinnedEvaluation X Xc R (by linarith) ·
    (canonicalPoissonCollarTest c z ρ ε hρ hε (mem_ball_iff_norm.mpr (hz.trans_lt haρ)) m))
  have hkL : MemLp (F k) 2 P := exteriorPinnedEvaluation_memLp X Xc hX hc R _ _
  have hlL : MemLp (F l) 2 P := exteriorPinnedEvaluation_memLp X Xc hX hc R _ _
  have hkk := abs_lt.mp (hN k k hk hk z z hz hz)
  have hll := abs_lt.mp (hN l l hl hl z z hz hz)
  have hkl := abs_lt.mp (hN k l hk hl z z hz hz)
  have hm : AEMeasurable (fun ω => F k ω-F l ω) P := (hkL.sub hlL).aemeasurable
  rw [← covariance_self hm,
    covariance_fun_sub_fun_sub hkL hlL hkL hlL, covariance_comm (F l) (F k)]
  linarith

/-- At every interior point the literal Poisson collar test evaluations form a Cauchy
sequence in the original probability space's L². -/
theorem cauchySeq_exteriorPinned_canonicalPoissonCollar_L2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c z : ℂ) (R ρ ε δ : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hεδ : ε < δ) (hpin : ‖c‖+ρ+δ ≤ R) (hz : z ∈ ball c ρ) :
    CauchySeq (fun k => exteriorPinnedTestL2 P X Xc hX hc R (by linarith)
      (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)) := by
  have hz' := mem_ball_iff_norm.mp hz
  let a := (‖z-c‖+ρ)/2
  have haρ : a < ρ := by dsimp only [a]; linarith
  have hza : ‖z-c‖ ≤ a := by dsimp only [a]; linarith
  apply Metric.cauchySeq_iff.mpr
  intro η hη
  obtain ⟨N,hN⟩ := eventually_exteriorPinned_canonicalPoissonCollar_variance_le
    P X Xc hX hc c R ρ ε δ a hR hρ hε hεδ hpin haρ (η^2/2) (by positivity)
  refine ⟨N, fun k hk l hl => ?_⟩
  rw [dist_eq_norm]
  have he := hN k l hk hl z hza
  rw [← exteriorPinnedTestL2_norm_sub_sq P X Xc hX hc] at he
  nlinarith

/-- A literal collar limit has a raw measurable centered representative with the exact `eLpNorm`
error convergence required by `DOZZ.exists_exteriorPinned_markov_uniform`. -/
theorem exists_exteriorPinned_canonicalPoissonCollar_rawLimit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c z : ℂ) (R ρ ε δ : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hεδ : ε < δ) (hpin : ‖c‖+ρ+δ ≤ R) (hz : z ∈ ball c ρ) :
    ∃ H : Ω → ℝ, Measurable H ∧ MemLp H 2 P ∧ (∫ ω, H ω ∂P) = 0 ∧
      Tendsto (fun k => eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-H ω) 2 P) atTop (𝓝 0) := by
  let _ := hX.1
  obtain ⟨H,hH⟩ := (cauchySeq_tendsto_of_complete (cauchySeq_exteriorPinned_canonicalPoissonCollar_L2
    P X Xc hX hc c z R ρ ε δ hR hρ hε hεδ hpin hz))
  let f := (Lp.memLp H).aestronglyMeasurable.mk H
  have hf := (Lp.memLp H).aestronglyMeasurable.measurable_mk
  have heq := (Lp.memLp H).aestronglyMeasurable.ae_eq_mk
  have hfL := MemLp.ae_eq heq (Lp.memLp H)
  have hto : hfL.toLp f = H := by
    apply Lp.ext
    exact hfL.coeFn_toLp.trans heq.symm
  let Z (k : ℕ) := (exteriorPinnedEvaluation X Xc R (by linarith) ·
    (canonicalPoissonCollarTest c z ρ ε hρ hε hz k))
  have hZ (k : ℕ) : MemLp (Z k) 2 P := exteriorPinnedEvaluation_memLp X Xc hX hc R _ _
  have hraw :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Z hZ f hfL).1 (by simpa [hto, exteriorPinnedTestL2, Z] using hH)
  refine ⟨f,hf,hfL,?_,hraw⟩
  have hm := tendsto_integral_of_eLpNorm_sub hZ hfL hraw
  conv at hm => arg 1; equals fun _ => 0 =>
    funext k
    exact exteriorPinnedEvaluation_integral_zero P X Xc hX hc R _ _
  exact tendsto_nhds_unique hm tendsto_const_nhds

/-- Exterior pinning is a linear operation on the jointly Gaussian original test/circle family. -/
theorem exteriorPinnedEvaluation_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) :
    IsGaussianProcess (fun f => (exteriorPinnedEvaluation X Xc R hR · f)) P := by
  classical
  have hG := circleAverage_tests_isGaussianProcess X Xc hX hc
  apply hG.of_isGaussianProcess
  intro f
  let pin : (ℂ × ℝ) ⊕ TestFn := Sum.inl (0,-Real.log R)
  let test : (ℂ × ℝ) ⊕ TestFn := Sum.inr f
  let I : Finset ((ℂ × ℝ) ⊕ TestFn) := {test,pin}
  let a : I := ⟨test,by simp [I]⟩
  let b : I := ⟨pin,by simp [I]⟩
  let L :=
    (ContinuousLinearMap.proj a : (I → ℝ) →L[ℝ] ℝ)-
      (∫ z : ℂ, f z) • ContinuousLinearMap.proj b
  refine ⟨I,L,fun ω => ?_⟩
  simp only [L, exteriorPinnedEvaluation, sub_apply,
    smul_apply, ContinuousLinearMap.proj_apply, Finset.restrict_def,
    a, b, test, pin, Sum.elim_inr, Sum.elim_inl, smul_eq_mul, mul_comm]

/-- The literal collar limits form an actual jointly Gaussian Poisson family in the given
probability space, with measurable centered coordinates and the exact raw L² limit. -/
theorem exists_exteriorPinned_poisson_gaussian_family
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε δ : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hεδ : ε < δ) (hpin : ‖c‖+ρ+δ ≤ R) :
    ∃ H : {z : ℂ // z ∈ ball c ρ} → Ω → ℝ, IsGaussianProcess H P ∧
      ∀ z, Measurable (H z) ∧ MemLp (H z) 2 P ∧ (∫ ω, H z ω ∂P) = 0 ∧
        Tendsto (fun k => eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
          (canonicalPoissonCollarTest c z.1 ρ ε hρ hε z.2 k)-H z ω) 2 P) atTop (𝓝 0) := by
  let _ := hX.1
  have hex (z : {z : ℂ // z ∈ ball c ρ}) := exists_exteriorPinned_canonicalPoissonCollar_rawLimit
    P X Xc hX hc c z.1 R ρ ε δ hR hρ hε hεδ hpin z.2
  choose H hmeas hmem hmean hlim using hex
  refine ⟨H,?_,fun z => ⟨hmeas z,hmem z,hmean z,hlim z⟩⟩
  apply isGaussianProcess_of_eLpNorm_sub
    (fun k z ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
      (canonicalPoissonCollarTest c _ ρ ε hρ hε z.2 k)) H
  · intro k
    simpa only [Function.comp_def] using
      (exteriorPinnedEvaluation_isGaussianProcess P X Xc hX hc R (by linarith)).comp_right
        (fun z => canonicalPoissonCollarTest c _ ρ ε hρ hε z.2 k)
  · exact hmem
  · exact hlim

/-!
# Exact Poisson covariance and compact continuous versions

The logarithmic boundary Poisson formula and the regular disk Green reproduction identify actual
collar-limit covariances with the numerator logarithm in the harmonic covariance formula of
`DOZZ.exists_exteriorPinned_markov_uniform`. Their increments have an explicit quadratic bound on
every compact inner disk. Gaussian eighth moments and the proved dimension-two covering estimate
construct jointly measurable continuous versions on these disks in the original probability space.
Circle-integrable boundary data admit smooth harmonic Poisson extensions. Identification and gluing
of those extensions, and the Dirichlet distribution assembly, remain separate steps.
-/

/-- Unit-circle integration of a Poisson weighted observable is its disk Poisson average. -/
theorem integral_unitPoissonWeight_mul_eq_circleAverage (c z : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (f : ℂ → ℝ) (hf : Measurable f) :
    (∫ u, unitPoissonWeight c ρ z u*f (c+ρ • u) ∂circleMeasure 0 0) =
      Real.circleAverage (poissonKernel c z*f) c ρ := by
  have hm : Measurable (fun u => unitPoissonWeight c ρ z u*f (c+ρ • u)) := (measurable_unitPoissonWeight c z ρ).mul (hf.comp (by fun_prop))
  rw [integral_circleMeasure_eq_circleAverage 0 0 _ hm]
  simp only [neg_zero, Real.exp_zero, Real.circleAverage_def]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [Pi.mul_apply,
    unitPoissonWeight_eq_poissonKernel c z (circleMap 0 1 θ) ρ hρ (by simp)]
  simp [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.real_smul]

/-- The boundary logarithm is reproduced at every interior point. -/
theorem integral_unitPoissonWeight_boundary_log (c z v : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (hv : ‖v‖ = 1) :
    (∫ u, unitPoissonWeight c ρ z u*Real.log ‖ρ • u-ρ • v‖ ∂circleMeasure 0 0) =
      Real.log ‖z-(c+ρ • v)‖ := by
  have he : (Real.log ‖ρ • ·-ρ • v‖) =
      (fun u => Real.log ‖(c+ρ • u)-(c+ρ • v)‖) := by
    funext u
    congr 2
    abel
  rw [congrArg (fun f => fun u => unitPoissonWeight c ρ z u*f u) he, integral_unitPoissonWeight_mul_eq_circleAverage c z ρ hρ
      (fun u => Real.log ‖u-(c+ρ • v)‖) (by fun_prop),
    poissonKernel_eq_re_herglotzRieszKernel]
  exact circleAverage_re_herglotzRieszKernel_mul_log (by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ, hv, mul_one]) hz

/-- With an interior pole, the boundary logarithm reproduces the regular Green numerator. -/
theorem integral_unitPoissonWeight_interior_log (c z w : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) :
    (∫ u, unitPoissonWeight c ρ z u*Real.log ‖c+ρ • u-w‖ ∂circleMeasure 0 0) =
      Real.log ‖ρ^2-(z-c)*star (w-c)‖-Real.log ρ := by
  have heq : ∀ᵐ u ∂circleMeasure 0 0,
      unitPoissonWeight c ρ z u*Real.log ‖c+ρ • u-w‖ =
        unitPoissonWeight c ρ z u*
          (Real.log ‖ρ^2-((c+ρ • u)-c)*star (w-c)‖-Real.log ρ) := by
    filter_upwards [ae_norm_sub_center_circleMeasure 0 0] with u hu
    have hu' : ‖u‖ = 1 := by simpa using hu
    have hs : c+ρ • u ∈ sphere c ρ := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρ, hu', mul_one]
    have hne : c+ρ • u ≠ w := by
      intro h
      have hn := mem_sphere_iff_norm.mp hs
      rw [h] at hn
      exact (mem_ball_iff_norm.mp hw).ne hn
    have hratio := diskGreen_ratio_eq_one_on_sphere c _ w ρ hρ hs hw
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
      div_eq_one_iff_eq (mul_ne_zero hρ.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))] at hratio
    rw [hratio, Real.log_mul hρ.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]
    ring
  rw [integral_congr_ae heq]
  have hf : Integrable (fun u => unitPoissonWeight c ρ z u*
      Real.log ‖ρ^2-((c+ρ • u)-c)*star (w-c)‖) (circleMeasure 0 0) := by
    /- All derivatives of the regular logarithmic numerator exist on the closed disk. -/
    have contDiffOn_diskGreen_regular :
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => Real.log ‖ρ^2-(z-c)*star (w-c)‖) (closedBall c ρ) := by
      intro z hz
      have hp : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z => ρ^2-(z-c)*star (w-c)) z := by fun_prop
      exact ((hp.norm ℝ (diskGreen_numerator_ne_on_closedBall c z w ρ hρ hz hw)).log
        (norm_ne_zero_iff.mpr (diskGreen_numerator_ne_on_closedBall c z w ρ hρ hz hw))).contDiffWithinAt
    let _ := circleMeasure_isProbability 0 0
    obtain ⟨M,hM⟩ := (isCompact_closedBall c ρ).exists_bound_of_continuousOn
      (contDiffOn_diskGreen_regular).continuousOn
    apply (integrable_const ((ρ^2/(ρ-‖z-c‖)^2)*M)).mono'
      ((measurable_unitPoissonWeight c z ρ).mul (by fun_prop)).aestronglyMeasurable
    filter_upwards [ae_norm_sub_center_circleMeasure 0 0] with u hu
    have hu' : ‖u‖ = 1 := by simpa using hu
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (unitPoissonWeight_nonneg c z u ρ hρ hz)]
    exact mul_le_mul (unitPoissonWeight_le c z u ρ _ hρ
      (mem_ball_iff_norm.mp hz) le_rfl hu') (hM _ (by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hρ, hu', mul_one])) (norm_nonneg _)
      (by positivity)
  simp_rw [mul_sub]
  rw [integral_sub hf ((integrable_unitPoissonWeight c z ρ hρ hz).mul_const _),
    integral_mul_const, integral_unitPoissonWeight c z ρ hρ hz, one_mul, integral_unitPoissonWeight_mul_eq_circleAverage c z ρ hρ
      (fun v : ℂ => Real.log ‖(ρ : ℂ)^2-(v-c)*star (w-c)‖) (by fun_prop)]
  exact congrArg (·-Real.log ρ)
    ((harmonicOnNhd_diskGreen_regular c w ρ hρ hw).circleAverage_poissonKernel_smul hz)

/-- The double Poisson boundary log energy is the literal regular numerator logarithm. -/
theorem integral_unitPoissonWeight_pair_log (c z w : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) :
    (∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2*
      Real.log ‖ρ • p.1-ρ • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0)) =
        Real.log ‖ρ^2-(z-c)*star (w-c)‖-Real.log ρ := by
  let a := (max ‖z-c‖ ‖w-c‖+ρ)/2
  have hi := integrable_poisson_radial_circleLog c z w ρ a ρ ρ ρ hρ (by
    have hzw := max_lt (mem_ball_iff_norm.mp hz) (mem_ball_iff_norm.mp hw)
    dsimp only [a]
    linarith) (by dsimp only [a]; linarith [le_max_left ‖z-c‖ ‖w-c‖, mem_ball_iff_norm.mp hz]) (by dsimp only [a]; linarith [le_max_right ‖z-c‖ ‖w-c‖, mem_ball_iff_norm.mp hw])
    le_rfl le_rfl le_rfl le_rfl
  rw [integral_prod_symm _ hi]
  have heq : ∀ᵐ v ∂circleMeasure 0 0,
      (∫ u, unitPoissonWeight c ρ z u*unitPoissonWeight c ρ w v*
        Real.log ‖ρ • u-ρ • v‖ ∂circleMeasure 0 0) =
          unitPoissonWeight c ρ w v*Real.log ‖c+ρ • v-z‖ := by
    filter_upwards [ae_norm_sub_center_circleMeasure 0 0] with v hv
    rw [← norm_sub_rev,
      ← integral_unitPoissonWeight_boundary_log c z v ρ hρ hz (by simpa using hv),
      ← integral_const_mul]
    congr 1
    funext u
    ring
  rw [integral_congr_ae heq, integral_unitPoissonWeight_interior_log c w z ρ hρ hw hz]
  congr 2
  rw [← norm_star _]
  simp only [Complex.star_def, map_sub, map_pow, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  congr 1
  ring

/-- The Poisson collar covariance agrees with the harmonic covariance formula of
`DOZZ.exists_exteriorPinned_markov_uniform`. -/
theorem exteriorPinned_poisson_rawLimit_covariance_closed
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c z w : ℂ) (R ρ ε δ : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hεδ : ε < δ) (hpin : ‖c‖+ρ+δ ≤ R) (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ)
    (H J : Ω → ℝ) (hH : MemLp H 2 P) (hJ : MemLp J 2 P)
    (hHl : Tendsto (fun k => eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
      (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-H ω) 2 P) atTop (𝓝 0))
    (hJl : Tendsto (fun k => eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
      (canonicalPoissonCollarTest c w ρ ε hρ hε hw k)-J ω) 2 P) atTop (𝓝 0)) :
    covariance H J P = Real.log R+Real.log ρ-
      Real.log ‖ρ^2-(z-c)*star (w-c)‖ := by
  /- Every raw Poisson collar limit has the genuine double-boundary covariance. -/
  conv_lhs => equals Real.log R-(∫ p : ℂ × ℂ,
    unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2*Real.log ‖ρ • p.1-ρ • p.2‖
    ∂(circleMeasure 0 0).prod (circleMeasure 0 0)) =>
    let _ := hX.1
    have hzw := max_lt (mem_ball_iff_norm.mp hz) (mem_ball_iff_norm.mp hw)
    let a := (max ‖z-c‖ ‖w-c‖+ρ)/2
    have haρ : a < ρ := by dsimp only [a]; linarith
    have hza : ‖z-c‖ ≤ a := by dsimp only [a]; linarith [le_max_left ‖z-c‖ ‖w-c‖]
    apply tendsto_nhds_unique (tendsto_covariance_of_eLpNorm_sub
      (fun k => exteriorPinnedEvaluation_memLp X Xc hX hc R _
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k))
      (fun k => exteriorPinnedEvaluation_memLp X Xc hX hc R _
        (canonicalPoissonCollarTest c w ρ ε hρ hε hw k)) hH hJ hHl hJl)
    apply Metric.tendsto_atTop.mpr
    intro η hη
    obtain ⟨N,hN⟩ := eventually_exteriorPinned_canonicalPoissonCollar_covariance_uniform
      P X Xc hX hc c R ρ ε δ a hR hρ hε hεδ hpin haρ η hη
    refine ⟨N,fun k hk => ?_⟩
    apply hN k k hk hk z w hza
    dsimp only [a]; linarith [le_max_right ‖z-c‖ ‖w-c‖]
  rw [integral_unitPoissonWeight_pair_log c z w ρ hρ hz hw]
  ring

/-- The diagonal regular Green numerator is the positive squared-radius gap. -/
theorem norm_diskGreen_numerator_self (c z : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) :
    ‖ρ^2-(z-c)*star (z-c)‖ = ρ^2-‖z-c‖^2 := by
  conv_lhs => arg 1; equals (ρ^2-‖z-c‖^2 : ℝ) =>
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_sub, Complex.ofReal_pow]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (poissonNumerator_pos c z ρ hρ hz)]

/-- The regular numerator's squared norm is the product of the diagonal gaps plus distance. -/
theorem norm_diskGreen_numerator_sq (c z w : ℂ) (ρ : ℝ) :
    ‖(ρ : ℂ)^2-(z-c)*star (w-c)‖^2 =
      (ρ^2-‖z-c‖^2)*(ρ^2-‖w-c‖^2)+ρ^2*‖z-w‖^2 := by
  have hi := diskGreen_norm_identity ρ (z-c) (w-c)
  conv at hi => lhs; rhs; rhs; lhs; rhs; ring
  linarith

/-- The exact harmonic covariance gives a logarithmic formula for its increment variance. -/
theorem poisson_gaussian_increment_variance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) (R ρ : ℝ) (hρ : 0 < ρ)
    (H : {z : ℂ // z ∈ ball c ρ} → Ω → ℝ)
    (hmem : ∀ z, MemLp (H z) 2 P)
    (hcov : ∀ z w, covariance (H z) (H w) P = Real.log R+Real.log ρ-
      Real.log ‖ρ^2-(z.1-c)*star (w.1-c)‖)
    (z w : {z : ℂ // z ∈ ball c ρ}) :
    variance (fun ω => H z ω-H w ω) P =
      Real.log (1+ρ^2*‖z.1-w.1‖^2/((ρ^2-‖z.1-c‖^2)*(ρ^2-‖w.1-c‖^2))) := by
  have hz := poissonNumerator_pos c _ ρ hρ z.2
  have hw := poissonNumerator_pos c _ ρ hρ w.2
  change variance (_-_) P = _
  rw [← covariance_self ((hmem z).sub (hmem w)).aestronglyMeasurable.aemeasurable]
  erw [covariance_fun_sub_fun_sub (hmem z) (hmem w) (hmem z) (hmem w)]
  rw [covariance_comm (H w) (H z)]
  simp_rw [hcov]
  rw [norm_diskGreen_numerator_self c _ ρ hρ z.2,
    norm_diskGreen_numerator_self c w.1 ρ hρ w.2]
  conv_rhs => rhs; equals ‖ρ^2-(z.1-c)*star (w.1-c)‖^2 /
    ((ρ^2-‖z.1-c‖^2)*(ρ^2-‖w.1-c‖^2)) =>
    rw [norm_diskGreen_numerator_sq]
    field_simp
  rw [Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr (diskGreen_numerator_ne c _ _ ρ hρ z.2 w.2))) (mul_ne_zero hz.ne' hw.ne'),
    Real.log_pow, Real.log_mul hz.ne' hw.ne']
  ring

/-- Compact-disk harmonic increments have a quadratic distance bound with explicit geometry. -/
theorem poisson_gaussian_increment_variance_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) (R ρ a : ℝ)
    (hρ : 0 < ρ) (ha : 0 ≤ a) (haρ : a < ρ)
    (H : {z : ℂ // z ∈ ball c ρ} → Ω → ℝ)
    (hmem : ∀ z, MemLp (H z) 2 P)
    (hcov : ∀ z w, covariance (H z) (H w) P = Real.log R+Real.log ρ-
      Real.log ‖(ρ : ℂ)^2-(z.1-c)*star (w.1-c)‖)
    (z w : {z : ℂ // z ∈ ball c ρ}) (hz : ‖z.1-c‖ ≤ a) (hw : ‖w.1-c‖ ≤ a) :
    variance (fun ω => H z ω-H w ω) P ≤ ρ^2/(ρ^2-a^2)^2*‖z.1-w.1‖^2 := by
  rw [poisson_gaussian_increment_variance P c R ρ hρ H hmem hcov]
  have hgap : 0 < ρ^2-a^2 := by nlinarith
  have hzg : ρ^2-a^2 ≤ ρ^2-‖z.1-c‖^2 := by bound
  have hwg : ρ^2-a^2 ≤ ρ^2-‖w.1-c‖^2 := by bound
  have hprod : (ρ^2-a^2)^2 ≤ (ρ^2-‖z.1-c‖^2)*(ρ^2-‖w.1-c‖^2) := by
    simpa [pow_two] using mul_le_mul hzg hwg hgap.le (hgap.le.trans hzg)
  have hzgpos := hgap.trans_le hzg
  have hwgpos := hgap.trans_le hwg
  have hq : 0 ≤ ρ^2*‖z.1-w.1‖^2/((ρ^2-‖z.1-c‖^2)*(ρ^2-‖w.1-c‖^2)) := by positivity
  have hl := Real.log_le_sub_one_of_pos (by linarith :
    0 < 1+ρ^2*‖z.1-w.1‖^2/((ρ^2-‖z.1-c‖^2)*(ρ^2-‖w.1-c‖^2)))
  have hd := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg ρ) (sq_nonneg ‖z.1-w.1‖))
    (sq_pos_of_pos hgap) hprod
  have he : ρ^2*‖z.1-w.1‖^2/(ρ^2-a^2)^2 =
      ρ^2/(ρ^2-a^2)^2*‖z.1-w.1‖^2 := by ring
  linarith

/-- Covering exponents pull back exactly along an isometric embedding. -/
theorem hasBoundedCoveringNumber_of_isometry {T U : Type*}
    [EMetricSpace T] [PseudoEMetricSpace U] (f : T → U) (hf : Isometry f)
    (A : Set T) (C : ℝ≥0∞) (d : ℝ)
    (hA : HasBoundedCoveringNumber (f '' A) C d) : HasBoundedCoveringNumber A C d := by
  constructor
  · simpa [hf.ediam_image] using hA.ediam_lt_top
  · intro ε hε
    simpa [hf.coveringNumber_image] using hA.coveringNumber_le ε (by rwa [hf.ediam_image])

/-- On every compact inner disk the actual Gaussian Poisson family has a measurable
continuous modification, constructed from its original coordinates. -/
theorem exists_continuous_poisson_gaussian_on_closedBall
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : ℂ) (R ρ a : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (haρ : a < ρ)
    (H : {z : ℂ // z ∈ ball c ρ} → Ω → ℝ) (hG : IsGaussianProcess H P)
    (hmeas : ∀ z, Measurable (H z)) (hmem : ∀ z, MemLp (H z) 2 P)
    (hmean : ∀ z, (∫ ω, H z ω ∂P) = 0)
    (hcov : ∀ z w, covariance (H z) (H w) P = Real.log R+Real.log ρ-
      Real.log ‖ρ^2-(z.1-c)*star (w.1-c)‖) :
    ∃ Z : {z : ℂ // z ∈ closedBall c a} → Ω → ℝ,
      (∀ z, Measurable (Z z)) ∧ (∀ ω, Continuous (Z · ω)) ∧
      (∀ z, Z z =ᵐ[P] H ⟨z.1,
        mem_ball_iff_norm.mpr ((mem_closedBall_iff_norm.mp z.2).trans_lt haρ)⟩) := by
  /- Gaussian harmonic coordinates restricted to a compact inner disk meet Kolmogorov's condition. -/
  have poisson_gaussian_isKolmogorovProcess_on_closedBall :
      ∃ M : ℝ≥0, IsKolmogorovProcess
        (fun z : {z : ℂ // z ∈ closedBall c a} =>
          H ⟨z.1,mem_ball_iff_norm.mpr ((mem_closedBall_iff_norm.mp z.2).trans_lt haρ)⟩)
        P 8 8 M := by
    let ι (z : {z : ℂ // z ∈ closedBall c a}) : {z : ℂ // z ∈ ball c ρ} :=
      ⟨z.1,mem_ball_iff_norm.mpr ((mem_closedBall_iff_norm.mp z.2).trans_lt haρ)⟩
    let C := ρ^2/(ρ^2-a^2)^2
    let A := ∫ x : ℝ, |x|^8 ∂gaussianReal 0 1
    have hC : 0 ≤ C := by positivity
    have hA : 0 ≤ A := integral_nonneg (fun x => pow_nonneg (abs_nonneg x) _)
    let M : ℝ≥0 := ⟨C^4*A,mul_nonneg (pow_nonneg hC _) hA⟩
    refine ⟨M,IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun z => hmeas (ι z)) ?_ (by norm_num) (by norm_num)⟩
    intro z w
    let U : Ω → ℝ := fun ω => H (ι z) ω-H (ι w) ω
    have hU := hG.hasGaussianLaw_fun_sub (s := ι z) (t := ι w)
    have hv : variance U P ≤ C*dist z w^2 := by
      simpa only [ι, Subtype.dist_eq, dist_eq_norm, C] using
        poisson_gaussian_increment_variance_le P c R ρ a hρ ha.le haρ H hmem hcov _ _
          (mem_closedBall_iff_norm.mp z.2) (mem_closedBall_iff_norm.mp w.2)
    have hm : (∫ ω, |U ω|^8 ∂P) ≤ (C^4*A)*dist z w^8 := by
      have hh := hasGaussianLaw_integral_abs_pow_le U hU (by
        rw [integral_sub ((hmem (ι z)).integrable (by norm_num))
          ((hmem (ι w)).integrable (by norm_num)), hmean, hmean, sub_self]) 4 hv
      change _ ≤ _*A at hh
      exact hh.trans_eq (by ring)
    conv_lhs => equals ENNReal.ofReal (∫ ω, |U ω|^8 ∂P) =>
      rw [ofReal_integral_eq_lintegral_ofReal (by
        simpa only [Real.norm_eq_abs] using
          (hU.memLp (by norm_num)).integrable_norm_pow')
        (Eventually.of_forall (fun ω => pow_nonneg (abs_nonneg (U ω)) 8))]
      apply lintegral_congr
      intro ω
      rw [edist_dist, Real.dist_eq]
      simpa only [ENNReal.rpow_ofNat, U] using (ENNReal.ofReal_pow (abs_nonneg _) 8).symm
    have hb := ENNReal.ofReal_le_ofReal hm
    rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hC _) hA),
      ENNReal.ofReal_pow (dist_nonneg : 0 ≤ dist z w) 8] at hb
    change _ ≤ _ at hb
    rw [edist_dist, ENNReal.rpow_ofNat, ← ENNReal.ofReal_coe_nnreal (p := M)]
    exact hb
  obtain ⟨M,hM⟩ := poisson_gaussian_isKolmogorovProcess_on_closedBall
  let aNN : ℝ≥0 := ⟨a,ha.le⟩
  have hcover := hasCoveringExponent_closedBall c aNN (by exact_mod_cast ha)
  rw [← show (Subtype.val : {z : ℂ // z ∈ closedBall c a} → ℂ) '' univ =
      Metric.closedEBall c aNN by
    rw [image_univ, Subtype.range_coe, Metric.closedEBall_coe]
    rfl,
    show Module.finrank ℝ ℂ = 2 by exact Complex.finrank_real_complex] at hcover
  obtain ⟨Z,hZm,hZe,hZh,_⟩ := exists_modification_holder'' (hasBoundedCoveringNumber_of_isometry
    _ isometry_subtype_coe univ _ _ hcover) isOpen_univ hM
    (by finiteness) (by norm_num) (by norm_num)
  refine ⟨Z,hZm,fun ω => ?_,fun z => hZe z (mem_univ z)⟩
  obtain ⟨C,hC⟩ := hZh (1/4) (by norm_num) (by norm_num) ω
  exact continuousOn_univ.mp (hC.continuousOn (by norm_num))

end DOZZ.Proofs
