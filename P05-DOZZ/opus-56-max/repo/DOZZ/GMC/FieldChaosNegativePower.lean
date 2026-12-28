module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import DOZZ.GMC.FiniteGaussianExponentialIntegrability
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.Statements.Complex.ComplexPolydisc
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace Ω] [MeasurableSpace ΩY]
  [MeasurableSpace S] [Nonempty S] {PX : Measure ΩX} {PY : Measure ΩY} {P : Measure Ω}
  (Φ : Ω → S → ℝ) {Ψ : ΩY → S → ℝ} (ν : FiniteMeasure S) (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
  (hΦ : DOZZ.IsCenteredGaussianField P Φ) (hν : ν ≠ 0) (h : S → ℝ≥0) (hh : Measurable h)
  (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (ω : Ω) (γ : ℝ)
  (hpos : 0 < ∫ x, (h x : ℝ) ∂(ν.normalize : Measure S))

include hΦ

omit [Nonempty S] in
/-- The pointwise variance of a jointly measurable centered Gaussian field is measurable in its
spatial variable. -/
theorem centeredGaussianField_variance_measurable :
    Measurable  fun x => DOZZ.gaussianVariance P  fun ω => Φ ω x   := by
  have hPprob  := (hΦ.2 0 fun i : Fin 0 => Fin.elim0 i).1
  let f (q : S × Ω) := Φ q.2 q.1
  have hf : Measurable f := hΦ.1.comp (by fun_prop : Measurable fun q : S × Ω => (q.2, q.1))
  exact (hf.mul hf).stronglyMeasurable.integral_prod_right.measurable

omit [Nonempty S] in
/-- The covariance kernel of a jointly measurable centered Gaussian field is measurable. -/
theorem centeredGaussianField_covariance_measurable :
    Measurable (fun xy : S × S =>
      DOZZ.gaussianCovariance P (fun ω => Φ ω xy.1) (fun ω => Φ ω xy.2)) := by
  have  := (hΦ.2 0 fun i : Fin 0 => Fin.elim0 i).1
  let f (q : (S × S) × Ω) := Φ q.2 q.1.1 * Φ q.2 q.1.2
  exact (show Measurable f by
apply Measurable.mul
· exact hΦ.1.comp (by fun_prop : Measurable fun q : (S × S) × Ω => (q.2, q.1.1))
· exact hΦ.1.comp (by fun_prop : Measurable fun q : (S × S) × Ω => (q.2, q.1.2))).stronglyMeasurable.integral_prod_right.measurable

include hh hhb

omit hΦ in
/-- A bounded nonnegative measurable weight is integrable under the normalized version of a
finite reference measure. -/
theorem centeredGaussianField_bounded_weight_integrable :
    Integrable (fun x => (h x : ℝ)) ν.normalize := by
  obtain ⟨c, hc⟩ := hhb
  refine (integrable_const (c : ℝ)).mono'
    (by fun_prop) ?_
  simp_all

/-- Almost every field section has an integrable weighted Wick density under a probability
reference measure. -/
theorem centeredGaussianField_ae_integrable_weighted_wick :
    ∀ᵐ ω ∂P, Integrable (fun x => (h x) *
      Real.exp (γ * Φ ω x - γ ^ 2 / 2 *
        DOZZ.gaussianVariance P (fun ω => Φ ω x))) ν.normalize := by
  have  := (hΦ.2 0 Fin.elim0).1
  have hvar_nonneg x :
      0 ≤ DOZZ.gaussianVariance P (fun ω => Φ ω x) := by
    obtain ⟨v, _, _, hvar⟩ :=
      DOZZ.Proofs.coordinate_mean_variance   (hΦ.2 1 fun _ => x) (0 : Fin 1)
    rw [hvar]
    positivity
  have hsections := ae_integrable_weighted_wick_sections (W := Φ) (v := fun x => (DOZZ.gaussianVariance P _).toNNReal) (w := fun x => (h x)) ν.normalize γ hΦ.1 (measurable_real_toNNReal.comp (centeredGaussianField_variance_measurable (P := P) Φ hΦ)) (measurable_coe_nnreal_real.comp hh) (by
      intro x
      have hZ  := hΦ.2 1 fun _ => x
      obtain ⟨v, hmap, _, hvar⟩ :=
        DOZZ.Proofs.coordinate_mean_variance (P := P) (Z := fun ω _ => Φ ..) hZ (0 : Fin 1)
      have hv : (DOZZ.gaussianVariance P fun ω => Φ ω x).toNNReal = v := by
        rw [hvar]
        simp
      refine ⟨hZ.2.1 0, ?_⟩
      grind) (fun x => NNReal.coe_nonneg _) (centeredGaussianField_bounded_weight_integrable ν h hh hhb)
  simp_all

omit hhb

omit [Nonempty S] in
/-- The finite-cutoff field chaos mass is measurable. -/
theorem centeredGaussianField_fieldChaosMass_measurable (ν : Measure S) [SFinite ν] :
    Measurable  fun ω => DOZZ.fieldChaosMass P Φ ν h γ ω  := by
  have hfield  := hΦ.1
  have hvarInt : Measurable  fun q : Ω × S => ∫ ω, Φ ω q.2 ^ 2 ∂P  :=
    (show Measurable  fun x => ∫ ω, Φ ω x ^ 2 ∂P  by simpa [DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two] using  centeredGaussianField_variance_measurable Φ hΦ ).comp measurable_snd
  unfold DOZZ.fieldChaosMass
  fun_prop

omit hΦ hh

omit [Nonempty S] in
theorem ae_empirical_average_tendsto {ν : Measure S} [IsProbabilityMeasure ν] {f : Ω → S → ℝ} (hjoint : Measurable (fun p : Ω × S => f p.1 p.2)) (hint : ∀ᵐ ω ∂P, Integrable (f ω) ν) :
    ∀ᵐ ω ∂P, ∀ᵐ q ∂Measure.infinitePi (fun _ : ℕ => ν),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f ω (q i.val))
        atTop (𝓝 (∫ x, f ω x ∂ν)) := by
  let Q  := Measure.infinitePi fun _ : ℕ => ν
  have hEvalIdent i : IdentDistrib (fun q  => q i) id Q ν := by
    refine ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, ?_⟩
    simpa using (Measure.infinitePi_map_eval ..)
  have hCoordIdent i  :=
    (hEvalIdent i).trans (hEvalIdent 0).symm
  have hInner ω (hω : Integrable (f ω) ν) :
      ∀ᵐ q ∂Q,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f ω (q i.val))
          atTop (𝓝 (∫ x, f ω x ∂ν)) := by
    have hfmeas : Measurable (f ω) :=
      hjoint.comp (by fun_prop : Measurable fun x : S => (ω, x))
    have hsampleIdent : IdentDistrib (fun q => f ..) (f ω) Q ν :=
      (hEvalIdent 0).comp hfmeas
    filter_upwards [(ProbabilityTheory.strong_law_ae (μ := Q)
          (fun i (q : ℕ → S) => f ..) (hsampleIdent.integrable_iff.mpr hω) (by
            intro i j hij
            exact ((show iIndepFun _ Q by
        simpa using
          (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ : ℕ => id)
            (by fun_prop))).comp _ fun _ => hfmeas).indepFun hij) (by
            intro i
            exact (hCoordIdent i).comp hfmeas))] with q hq
    grind [smul_eq_mul, Fin.sum_univ_eq_sum_range, hsampleIdent.integral_eq]
  filter_upwards [hint] with ω hω
  grind

theorem fieldChaosMass_eq_ofReal_normalized_integral (hint : Integrable (fun x => (h x) *
      Real.exp (γ * Φ ω x - γ ^ 2 / 2 *
        DOZZ.gaussianVariance P (fun ω => Φ ω x))) ν.normalize) :
    DOZZ.fieldChaosMass P Φ ν h γ ω =
      ENNReal.ofReal (ν.mass * ∫ x, (h x) *
        Real.exp (γ * Φ ω x - γ ^ 2 / 2 *
          DOZZ.gaussianVariance P (fun ω => Φ ω x)) ∂ν.normalize) := by
  let f (x : S) :=  h x  *
Real.exp (γ * Φ ω x - γ ^ 2 / 2 *
DOZZ.gaussianVariance P fun ω => Φ ω x)
  have hνeq : (ν : _) = (ν.mass : _) • (ν.normalize : Measure S) := congrArg _ ν.self_eq_mass_smul_normalize
  have hf_nonneg : ∀ x, 0 ≤ f x := by
    bound
  have hintegrand x :
      (h x : ℝ≥0∞) * ENNReal.ofReal (Real.exp
        (γ * Φ ω x - γ ^ 2 / 2 * ∫ ω', Φ ω' x ^ 2 ∂P)) = ENNReal.ofReal (f x) := by
    have hv : DOZZ.gaussianVariance P (fun ω => Φ ω x) =
        ∫ ω', Φ ω' x ^ 2 ∂P := by
      grind [DOZZ.gaussianVariance, DOZZ.gaussianCovariance]
    aesop
  unfold DOZZ.fieldChaosMass
  rw [funext hintegrand, hνeq, lintegral_smul_measure, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ hf_nonneg)]
  simp [ENNReal.smul_def]

include hΨ hν in
theorem centeredGaussianField_covariance_order_samples {Φ : ΩX → S → ℝ} (hΦ : DOZZ.IsCenteredGaussianField PX Φ) (hcov : ∀ᵐ xy ∂(ν : Measure S).prod ν,
      DOZZ.gaussianCovariance PX (fun ω => Φ ω xy.1) (fun ω => Φ ω xy.2) ≤
        DOZZ.gaussianCovariance PY (fun ω => Ψ ω xy.1) (fun ω => Ψ ω xy.2)) (hdiag : ∀ᵐ x ∂(ν : Measure S),
      DOZZ.gaussianVariance PX (fun ω => Φ ω x) ≤
        DOZZ.gaussianVariance PY (fun ω => Ψ ω x)) :
    ∀ n, ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => (ν.normalize : Measure S)),
      ∀ i j : Fin n,
        DOZZ.gaussianCovariance PX (fun ω => Φ ω (u i.val)) (fun ω => Φ ω (u j.val)) ≤
          DOZZ.gaussianCovariance PY (fun ω => Ψ ω (u i.val)) (fun ω => Ψ ω (u j.val)) := by
  have hρν : (ν.normalize : Measure S) ≪ (ν : Measure S) := by
    rw [congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) ν.self_eq_mass_smul_normalize]
    apply Measure.absolutelyContinuous_smul
    exact ENNReal.coe_ne_zero.mpr (ν.mass_nonzero_iff.mpr hν)
  have hcovNorm : ∀ᵐ xy ∂(ν.normalize : Measure S).prod _,
      DOZZ.gaussianCovariance .. ≤
        DOZZ.gaussianCovariance .. :=
    (hρν.prod hρν).ae_le hcov
  have hdiagNorm : ∀ᵐ x ∂_,
      DOZZ.gaussianVariance .. ≤
        DOZZ.gaussianVariance .. := hρν.ae_le hdiag
  let Q  := Measure.infinitePi fun _ : ℕ => (ν.normalize : Measure S)
  have hpair i j (hij : i ≠ j) :
      Q.map (fun u : ℕ → S => (u i, u j)) =
        (ν.normalize : Measure S).prod (ν.normalize : Measure S) := by
    exact (Measure.infinitePi_map_eval_prod
(P := fun _ : ℕ => (ν.normalize : Measure S)) hij)
  have heval i : Q.map (fun u  => u i) =
      ν.normalize := by
    exact (Measure.infinitePi_map_eval ..)
  have hpairMeas i j : Measurable (fun u : ℕ → S => (u i, u j)) := by
    fun_prop
  have hevalMeas i : Measurable (fun u : ℕ → S => u i) := by
    fun_prop
  have hcovSample i j (hij : i ≠ j) : ∀ᵐ u ∂Q,
      DOZZ.gaussianCovariance PX (fun ω => Φ ω (u i)) (fun ω => Φ ω (u j)) ≤
        DOZZ.gaussianCovariance PY (fun ω => Ψ ω (u i)) (fun ω => Ψ ω (u j)) := by
    filter_upwards [(ae_map_iff (hpairMeas i j).aemeasurable (measurableSet_le (centeredGaussianField_covariance_measurable Φ hΦ) (centeredGaussianField_covariance_measurable Ψ hΨ))).1 (by simp_all)] with u hu
    assumption
  have hdiagSample i : ∀ᵐ u ∂Q,
      DOZZ.gaussianVariance PX (fun ω => Φ ω (u i)) ≤
        DOZZ.gaussianVariance PY (fun ω => Ψ ω (u i)) := by
    filter_upwards [(ae_map_iff (hevalMeas i).aemeasurable (measurableSet_le (centeredGaussianField_variance_measurable Φ hΦ) (centeredGaussianField_variance_measurable Ψ hΨ))).1 (by simp_all)] with u hu
    assumption
  intro n
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i.val = j.val
  · aesop
  · exact hcovSample i.val j.val hij

include hh hhb

theorem centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral (hzero : ∫ x, (h x : ℝ) ∂ν.normalize = 0) :
    ∀ ω, DOZZ.fieldChaosMass P Φ ν h γ ω = 0 := by
  intro ω
  let f : S → ℝ := fun x => (h x) * Real.exp
    (γ * Φ ω x - γ ^ 2 / 2 * DOZZ.gaussianVariance P fun ω => Φ ω x)
  have hzeroF : f =ᵐ[(ν.normalize : Measure S)] 0 := by
    filter_upwards [((integral_eq_zero_iff_of_nonneg (fun x => NNReal.coe_nonneg _) (centeredGaussianField_bounded_weight_integrable ν h hh hhb)).mp hzero)] with x hx
    simp [f, hx]
  rw [fieldChaosMass_eq_ofReal_normalized_integral Φ ν h ω γ ((integrable_congr hzeroF).mpr (by fun_prop)), show ∫ x, f x ∂ν.normalize = 0 by
      rw [integral_congr_ae hzeroF]
      simp]
  simp

include hΦ hν hpos

theorem centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral :
    ∀ᵐ ω ∂P, 0 < DOZZ.fieldChaosMass P Φ ν h γ ω := by
  have hbaseSupport  :=
    (integral_pos_iff_support_of_nonneg
      (f := fun x => (h x : ℝ)) (μ := (ν.normalize : Measure S))
      (fun x => NNReal.coe_nonneg _) (centeredGaussianField_bounded_weight_integrable ν h hh hhb)).mp hpos
  filter_upwards [(centeredGaussianField_ae_integrable_weighted_wick Φ ν hΦ h hh hhb γ)] with ω hω
  let f : S → ℝ := fun x => (h x : ℝ) * Real.exp
    (γ * Φ ω x - γ ^ 2 / 2 * DOZZ.gaussianVariance P fun ω => Φ ω x)
  have hf_nonneg x : 0 ≤ f x :=
    mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _)
  have hfpos : 0 < ∫ x, f x ∂ν.normalize := by
    rw [integral_pos_iff_support_of_nonneg hf_nonneg hω, show Function.support f = Function.support fun x => (h x : ℝ) by
        ext x
        simp [f]]
    assumption
  have hmasspos : 0 < ν.mass := by
    have hmassne  := ν.mass_nonzero_iff.mpr hν
    positivity
  rw [fieldChaosMass_eq_ofReal_normalized_integral  Φ ν h ω γ (by assumption)]
  positivity

theorem fieldChaosMass_eq_ofReal_modified_toReal_ae :
    let M := fun ω => DOZZ.fieldChaosMass P Φ ν h γ ω
    let m := fun ω => if (M ω).toReal = 0 then 1 else (M ω).toReal
    ∀ᵐ ω ∂P, M ω = ENNReal.ofReal (m ω) := by
  filter_upwards [ centeredGaussianField_ae_integrable_weighted_wick Φ ν hΦ h hh hhb γ ,  centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral Φ ν hΦ hν h hh hhb γ hpos ] with ω hω hposω
  have hfinite : DOZZ.fieldChaosMass P Φ ν h γ ω ≠ ∞ := by
    grind [fieldChaosMass_eq_ofReal_normalized_integral, ENNReal.ofReal_ne_top]
  simp [ne_of_gt (ENNReal.toReal_pos hposω.ne' hfinite), hfinite]

end DOZZ.Proofs
