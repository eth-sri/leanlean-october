/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ConditionedKernelShiftedStart
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Classical ENNReal NNReal

/-!
# Cylindrical integration for three-dimensional radial tests

Use the ordinary complex-plane polar formula on the transverse plane. The remaining substitution
`y = sqrt(x² + ρ²)` and Tonelli reduce a radial exponential tilt to a one-dimensional integral.
The origin and zero-tilt endpoint are retained explicitly.
-/

/-- Radius after fixing the longitudinal coordinate and the transverse radius. -/
def cylindricalRadius (x ρ : ℝ) : ℝ := Real.sqrt (x ^ 2 + ρ ^ 2)

theorem continuous_cylindricalRadius (x : ℝ) : Continuous (cylindricalRadius x) := by
  unfold cylindricalRadius
  fun_prop

theorem cylindricalRadius_pos (x : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < cylindricalRadius x ρ := by
  apply Real.sqrt_pos.2
  positivity

theorem cylindricalRadius_sq (x ρ : ℝ) : cylindricalRadius x ρ ^ 2 = x ^ 2 + ρ ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg ρ))

theorem strictMonoOn_cylindricalRadius (x : ℝ) :
    StrictMonoOn (cylindricalRadius x) (Ioi 0) := by
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  have hsa := cylindricalRadius_sq x a
  have hsb := cylindricalRadius_sq x b
  have hpa := cylindricalRadius_pos x ha
  have hpb := cylindricalRadius_pos x hb
  nlinarith

/-- Every radius greater than the longitudinal magnitude has a unique positive transverse radius. -/
theorem cylindricalRadius_image_Ioi (x : ℝ) : cylindricalRadius x '' Ioi 0 = Ioi |x| := by
  ext y
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    change _ < cylindricalRadius x ρ
    nlinarith only [sq_abs x, sq_pos_of_pos hρ, abs_nonneg x, (cylindricalRadius_pos x hρ), (cylindricalRadius_sq x ρ)]
  · intro hy
    change _ < y at hy
    have hsq : 0 < y ^ 2 - x ^ 2 := by
      nlinarith only [hy, abs_nonneg x, sq_abs x]
    refine ⟨Real.sqrt (y ^ 2 - x ^ 2), Real.sqrt_pos.2 hsq, ?_⟩
    unfold cylindricalRadius
    rw [Real.sq_sqrt hsq.le]
    conv_lhs => arg 1; equals y ^ 2 => ring
    rw [Real.sqrt_sq ((abs_nonneg x).trans_lt hy).le]

/-- The cylindrical radial substitution has derivative `ρ / sqrt(x²+ρ²)`. -/
theorem hasDerivAt_cylindricalRadius (x : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (cylindricalRadius x) (ρ / cylindricalRadius x ρ) ρ := by
  have hder := (((hasDerivAt_id ρ).pow 2).const_add (x ^ 2)).sqrt (by
    have hpos : 0 < x ^ 2 + ρ ^ 2 := by positivity
    exact hpos.ne')
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at hder
  change HasDerivAt (cylindricalRadius x) (2 * ρ / (2 * cylindricalRadius x ρ)) ρ at hder
  convert hder using 1
  ring

/-- The one-dimensional Jacobian cancels the radial weight, including arbitrary nonnegative tests. -/
theorem lintegral_cylindricalRadius (x : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * F (cylindricalRadius x ρ)) =
      ∫⁻ y in Ioi |x|, ENNReal.ofReal y * F y := by
  have hchange := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun ρ hρ => (hasDerivAt_cylindricalRadius x hρ).hasDerivWithinAt)
    (strictMonoOn_cylindricalRadius x).injOn (fun y => ENNReal.ofReal y * F y)
  rw [cylindricalRadius_image_Ioi] at hchange
  rw [hchange]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro ρ hρ
  have hy := cylindricalRadius_pos x hρ
  simp [abs_of_pos (div_pos hρ hy), ← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg hρ.le hy.le), div_mul_cancel₀ _ hy.ne']

/-- Ordinary complex-plane polar integration contributes the transverse angular factor `2π`. -/
theorem lintegral_complex_cylindricalRadius (x : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w : ℂ, F (cylindricalRadius x ‖w‖)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * F (cylindricalRadius x ρ) := by
  calc
    _ = ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 * F (cylindricalRadius x ‖Complex.polarCoord.symm p‖) :=
      (Complex.lintegral_comp_polarCoord_symm (fun w => F (cylindricalRadius x ‖w‖))).symm
    _ = ∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * F (cylindricalRadius x p.1) := by
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      dsimp only
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    _ = ∫⁻ ρ in Ioi 0, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ρ * F (cylindricalRadius x ρ) :=
      setLIntegral_prod _ (measurable_fst.ennreal_ofReal.mul (hF.comp ((continuous_cylindricalRadius x).measurable.comp
        measurable_fst))).aemeasurable
    _ = (∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * F (cylindricalRadius x ρ)) *
        ENNReal.ofReal (2 * Real.pi) := by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      have hlength : Real.pi - -Real.pi = 2 * Real.pi := by ring
      exact hlength ▸ lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
  exact mul_comm _ _

/-- The triangular longitudinal/radial region after the positive-radius substitution. -/
def cylindricalStrip (F H : ℝ → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ :=
  if |p.1| < p.2 then ENNReal.ofReal p.2 * F p.2 * H p.1 else 0

/-- Vertical sections are exactly the radial tails `y > |x|`. -/
theorem lintegral_cylindricalStrip_right (F H : ℝ → ℝ≥0∞) (x : ℝ) :
    (∫⁻ y, cylindricalStrip F H (x, y)) =
      ∫⁻ y in Ioi |x|, ENNReal.ofReal y * F y * H x := by
  rw [← lintegral_indicator measurableSet_Ioi]
  rfl

/-- Horizontal sections are the interval `(-y,y)` of longitudinal coordinates. -/
theorem lintegral_cylindricalStrip_left (F H : ℝ → ℝ≥0∞) (hH : Measurable H) (y : ℝ) :
    (∫⁻ x, cylindricalStrip F H (x, y)) =
      (ENNReal.ofReal y * F y) * ∫⁻ x in Ioo (-y) y, H x := by
  rw [← lintegral_const_mul _ hH, ← lintegral_indicator measurableSet_Ioo _]
  apply lintegral_congr
  intro x
  simp [cylindricalStrip, indicator, mem_Ioo, abs_lt]

/-- Tonelli converts radial tails at fixed longitudinal coordinate into bounded longitudinal
intervals at fixed radius, with the positive-radius endpoint retained. -/
theorem lintegral_cylindrical_tails (F H : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hH : Measurable H) :
    (∫⁻ x, ∫⁻ y in Ioi |x|, ENNReal.ofReal y * F y * H x) =
      ∫⁻ y in Ioi 0, (ENNReal.ofReal y * F y) * ∫⁻ x in Ioo (-y) y, H x := by
  trans ∫⁻ y, ∫⁻ x, cylindricalStrip F H (x, y)
  · refine Eq.trans ?_ (lintegral_lintegral_swap (((measurable_snd.ennreal_ofReal.mul (hF.comp measurable_snd)).mul
    (hH.comp measurable_fst)).ite
      (measurableSet_lt continuous_fst.abs.measurable measurable_snd) measurable_const).aemeasurable)
    simp_rw [lintegral_cylindricalStrip_right]
  trans ∫⁻ y, (ENNReal.ofReal y * F y) * ∫⁻ x in Ioo (-y) y, H x
  · simp_rw [lintegral_cylindricalStrip_left F H hH]
  symm
  apply setLIntegral_eq_of_support_subset
  intro y hy
  by_contra hpos
  have hy0 := le_of_not_gt hpos
  have hempty : Ioo (-y) y = ∅ := Ioo_eq_empty_of_le (by linarith)
  apply hy
  simp [hempty, Measure.restrict_empty, lintegral_zero_measure, mul_zero]

/-- Cylindrical integration on `ℝ × ℂ`: an arbitrary longitudinal weight is integrated on each
radial cross-section, without spherical coordinates or an angular disintegration theorem. -/
theorem lintegral_radial_longitudinal (F H : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hH : Measurable H) :
    (∫⁻ p : ℝ × ℂ, F (cylindricalRadius p.1 ‖p.2‖) * H p.1) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ y in Ioi 0, (ENNReal.ofReal y * F y) * ∫⁻ x in Ioo (-y) y, H x := by
  have hradius : Continuous (fun p : ℝ × ℂ => cylindricalRadius p.1 ‖p.2‖) := by
    unfold cylindricalRadius
    fun_prop
  have hmeas : Measurable (fun p : ℝ × ℂ => F (cylindricalRadius p.1 ‖p.2‖) * H p.1) :=
    (hF.comp hradius.measurable).mul (hH.comp measurable_fst)
  have hsection (x : ℝ) :
      (∫⁻ w : ℂ, F (cylindricalRadius x ‖w‖) * H x) =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ y in Ioi |x|, ENNReal.ofReal y * F y * H x := by
    rw [lintegral_mul_const _ (show Measurable (fun w : ℂ => F (cylindricalRadius x ‖w‖)) from
      hF.comp ((continuous_cylindricalRadius x).comp continuous_norm).measurable)]
    conv_lhs => lhs; rw [lintegral_complex_cylindricalRadius x F hF, lintegral_cylindricalRadius]
    rw [lintegral_mul_const _ (show Measurable (fun y => ENNReal.ofReal y * F y) from
      measurable_id.ennreal_ofReal.mul hF),
      mul_assoc]
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
  simp_rw [hsection]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_cylindrical_tails F H hF hH]

/-- Explicit longitudinal exponential integral, allowing either sign of the tilt. -/
theorem integral_exp_longitudinal (c y : ℝ) (hc : c ≠ 0) (hy : 0 ≤ y) :
    (∫ x in Ioo (-y) y, Real.exp (c * x)) = 2 * Real.sinh (c * y) / c := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_mul_left Real.exp hc, integral_exp, Real.sinh_eq]
  ring

/-- The longitudinal tilt average is nonnegative for either sign of nonzero drift. -/
theorem sinh_div_nonneg_longitudinal (c y : ℝ) (hc : c ≠ 0) (hy : 0 ≤ y) :
    0 ≤ Real.sinh (c * y) / c := by
  have h : 0 ≤ ∫ x in Ioo (-y) y, Real.exp (c * x) :=
    integral_nonneg (fun x => (Real.exp_pos _).le)
  rw [integral_exp_longitudinal c y hc hy] at h
  grind

/-- Weighted radial identity in cylindrical coordinates. This is valid also for infinite tests. -/
theorem lintegral_radial_exp (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    (c : ℝ) (hc : c ≠ 0) :
    (∫⁻ p : ℝ × ℂ, F (cylindricalRadius p.1 ‖p.2‖) * ENNReal.ofReal (Real.exp (c * p.1))) =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ y in Ioi 0,
        F y * ENNReal.ofReal (y * Real.sinh (c * y) / c) := by
  have hH : Measurable (fun x => ENNReal.ofReal (Real.exp (c * x))) := by fun_prop
  rw [lintegral_radial_longitudinal F _ hF hH]
  have hsection : (∫⁻ y in Ioi 0, (ENNReal.ofReal y * F y) *
      ∫⁻ x in Ioo (-y) y, ENNReal.ofReal (Real.exp (c * x))) =
      ENNReal.ofReal 2 * ∫⁻ y in Ioi 0,
        F y * ENNReal.ofReal (y * Real.sinh (c * y) / c) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [show (∫⁻ x in Ioo (-y) y, ENNReal.ofReal (Real.exp (c * x))) =
        ENNReal.ofReal (2 * Real.sinh (c * y) / c) by
        rw [← ofReal_integral_eq_lintegral_ofReal (by
            have hcont : Continuous (fun x => Real.exp (c * x)) := by fun_prop
            exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
          (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)),
          integral_exp_longitudinal c y hc hy.le]]
    conv_lhs => rhs; rhs; equals 2 * (Real.sinh (c * y) / c) => ring
    conv_rhs => rhs; rhs; rhs; equals y * (Real.sinh (c * y) / c) => ring
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hy.le]
    ring
  rw [hsection, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
  congr 2
  ring

/-- Zero tilt gives the ordinary three-dimensional radial weight `4πy²`. -/
theorem lintegral_radial_zero (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p : ℝ × ℂ, F (cylindricalRadius p.1 ‖p.2‖)) =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ y in Ioi (0 : ℝ), F y * ENNReal.ofReal (y ^ 2) := by
  have h := lintegral_radial_longitudinal F (fun _ => 1) hF measurable_const
  simp only [mul_one, lintegral_const, one_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo] at h
  rw [h]
  conv_lhs => rhs; equals ENNReal.ofReal 2 * ∫⁻ y in Ioi 0, F y * ENNReal.ofReal (y ^ 2) =>
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [show y - -y = 2 * y by ring, ENNReal.ofReal_mul (by norm_num), pow_two,
      ENNReal.ofReal_mul hy.le]
    ring
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
  congr 2
  ring

/-- The longitudinal/transverse coordinate equivalence for the actual three-real carrier. -/
def cylindricalCoordinates : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℂ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) Complex.measurableEquivPi.symm)

/-- Cylindrical coordinates preserve three-dimensional Lebesgue volume. -/
theorem cylindricalCoordinates_measurePreserving : MeasurePreserving cylindricalCoordinates := ((MeasurePreserving.id volume).prod
    Complex.volume_preserving_equiv_pi.symm).comp
      (volume_preserving_piFinSuccAbove _ 0)

/-- The longitudinal component is the first Cartesian component. -/
theorem cylindricalCoordinates_fst (z : Fin 3 → ℝ) : (cylindricalCoordinates z).1 = z 0 := rfl

/-- Cartesian Euclidean norm equals the cylindrical radius. -/
theorem cylindricalCoordinates_radius (z : Fin 3 → ℝ) :
    cylindricalRadius (cylindricalCoordinates z).1 ‖(cylindricalCoordinates z).2‖ =
      ‖WithLp.toLp 2 z‖ := by
  rw [cylindricalRadius, cylindricalCoordinates_fst]
  conv_lhs => rhs; equals ‖WithLp.toLp 2 z‖ ^ 2 =>
    conv_lhs => arg 2; equals z 1 ^ 2 + z 2 ^ 2 =>
      change ‖Complex.measurableEquivPi.symm (Fin.tail z)‖ ^ 2 = _
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply, Fin.tail, pow_two]
    simpa [Fin.sum_univ_succ, add_assoc] using (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 z)).symm
  rw [Real.sqrt_sq (norm_nonneg _)]

/-- Nonnegative integrals transport directly to the three-real Cartesian carrier. -/
theorem lintegral_cylindricalCoordinates (f : ℝ × ℂ → ℝ≥0∞) :
    (∫⁻ z : Fin 3 → ℝ, f (cylindricalCoordinates z)) = ∫⁻ p : ℝ × ℂ, f p :=
  cylindricalCoordinates_measurePreserving.lintegral_comp_emb
    cylindricalCoordinates.measurableEmbedding f

/-- Weighted radial identity on the exact Euclidean three-coordinate carrier. -/
theorem lintegral_three_radial_exp (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    (c : ℝ) (hc : c ≠ 0) :
    (∫⁻ z : Fin 3 → ℝ, F ‖WithLp.toLp 2 z‖ * ENNReal.ofReal (Real.exp (c * z 0))) =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ y in Ioi 0,
        F y * ENNReal.ofReal (y * Real.sinh (c * y) / c) := by
  rw [← lintegral_radial_exp F hF c hc, ← lintegral_cylindricalCoordinates]
  apply lintegral_congr
  intro z
  rw [cylindricalCoordinates_radius, cylindricalCoordinates_fst]

/-- The Maxwell radial integration formula on the same Cartesian carrier. -/
theorem lintegral_three_radial_zero (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : Fin 3 → ℝ, F ‖WithLp.toLp 2 z‖) =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ y in Ioi 0, F y * ENNReal.ofReal (y ^ 2) := by
  rw [← lintegral_radial_zero F hF, ← lintegral_cylindricalCoordinates]
  apply lintegral_congr
  intro z
  rw [cylindricalCoordinates_radius]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-!
# Independent duplication of an ordered conditioned entrance family

The common one-sided family is duplicated on an ordinary two-factor probability product.
The drift-gap estimate itself supplies convergence in the compact-open path topology, so the
zero-drift continuity clause does not require a separate probabilistic continuity assumption.
This module assembles a supplied one-sided family; it does not assert its existence.
-/

/-- The negative-path form of the two drift inequalities: `F b t ≤ F a t ≤ F b t + (b - a) t`
for `0 ≤ a ≤ b`. -/
def NegativeEntranceFamilyOrder (F : ℝ → BrownianPath) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ t : ℝ≥0,
    F b t ≤ F a t ∧ F a t ≤ F b t + (b - a) * (t : ℝ)

/-- The two directed inequalities give a symmetric pointwise Lipschitz bound in the drift. -/
theorem negativeEntranceFamilyOrder_abs_sub_le {F : ℝ → BrownianPath}
    (hF : NegativeEntranceFamilyOrder F) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (t : ℝ≥0) : |F a t - F b t| ≤ |a - b| * t := by
  rcases le_total a b with hab | hba
  · have h := hF a b ha hab t
    rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith
  · have h := hF b a hb hba t
    rw [abs_of_nonpos (sub_nonpos.mpr h.1), abs_of_nonneg (sub_nonneg.mpr hba)]
    linarith

/-- Every compact time set admits one finite time bound. -/
theorem compact_nonnegative_times_bounded (K : Set ℝ≥0) (hK : IsCompact K) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ K, t ≤ T := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image continuous_subtype_val.continuousOn
  refine ⟨max M 0 + 1, by positivity, ?_⟩
  intro t ht
  exact (hM (mem_image_of_mem _ ht)).trans
    (by linarith [le_max_left M 0])

/-- The drift estimate is uniform on every compact time set. -/
theorem negativeEntranceFamilyOrder_compact_bound {F : ℝ → BrownianPath}
    (hF : NegativeEntranceFamilyOrder F) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {K : Set ℝ≥0} {T : ℝ} (hT : ∀ t ∈ K, t ≤ T) :
    ∀ t ∈ K, dist (F a t) (F b t) ≤ |a - b| * T := by
  intro t ht
  exact (negativeEntranceFamilyOrder_abs_sub_le hF ha hb t).trans
    (mul_le_mul_of_nonneg_left (hT t ht) (abs_nonneg _))

/-- Compact-time convergence is convergence in the continuous-path carrier `BrownianPath`. -/
theorem negativeEntranceFamilyOrder_tendsto
    {ι : Type*} {l : Filter ι} {F : ℝ → BrownianPath}
    (hF : NegativeEntranceFamilyOrder F) {v : ι → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hv : ∀ᶠ i in l, 0 ≤ v i) (hva : Tendsto v l (𝓝 a)) :
    Tendsto (fun i => F (v i)) l (𝓝 (F a)) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  /- A convergent sequence or net of nonnegative drifts converges uniformly on each compact time
set. This implication uses only the simultaneous drift inequality. -/
  obtain ⟨T, hTpos, hT⟩ := compact_nonnegative_times_bounded K hK
  have hlim : Tendsto (|a - v ·| * T) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := a)).sub hva).abs.mul_const T)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hv, hlim.eventually (gt_mem_nhds hε)] with i hi hεi
  intro t ht
  exact (negativeEntranceFamilyOrder_compact_bound hF ha hi hT t ht).trans_lt hεi

/-- The canonical two-copy map on the product sample space. -/
def independentEntranceCopies {Ω : Type*} (F : ℝ → Ω → BrownianPath)
    (a : ℝ) (ω : Ω × Ω) : BrownianPath × BrownianPath :=
  (F a ω.1, F a ω.2)

/-- Transporting a characterized entrance process preserves its exact path law. -/
theorem negativeConditionedBrownianProcess_comp_measurePreserving
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {G : Ξ → Ω}
    (hG : MeasurePreserving G Q P) {F : Ω → BrownianPath} {a : ℝ}
    (hF : IsNegativeConditionedBrownianProcess P F a) :
    IsNegativeConditionedBrownianProcess Q (fun ω => F (G ω)) a := by
  refine ⟨hF.1.comp_quasiMeasurePreserving hG.quasiMeasurePreserving, ?_⟩
  exact (hG.map_eq.symm ▸ (AEMeasurable.map_map_of_aemeasurable
    (by simpa [hG.map_eq] using hF.1) hG.measurable.aemeasurable).symm) ▸ hF.2

/-- The two-sided process characterization `DOZZ.IsTwoSidedConditionedBrownianProcess` from the
actual product construction. -/
theorem independentEntranceCopies_twoSided
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℝ → Ω → BrownianPath} {a : ℝ}
    (hF : IsNegativeConditionedBrownianProcess P (F a) a) :
    IsTwoSidedConditionedBrownianProcess (P.prod P) (independentEntranceCopies F a) a :=
  ⟨negativeConditionedBrownianProcess_comp_measurePreserving measurePreserving_fst hF,
    negativeConditionedBrownianProcess_comp_measurePreserving measurePreserving_snd hF, indepFun_prod₀ hF.1 hF.1⟩

/-- The closed constraint set on a countable family of path coordinates. The drift carrier
may be rational; every time is retained in the closed constraints. -/
def negativeEntranceOrderSet {J : Type*} (v : J → ℝ) : Set (J → BrownianPath) :=
  {F | ∀ i j, 0 ≤ v i → v i ≤ v j → ∀ t : ℝ≥0,
    F j t ≤ F i t ∧ F i t ≤ F j t + (v j - v i) * (t : ℝ)}

/-- The all-time constraints persist under joint weak limits because their support set is
closed in the product of compact-open path spaces. -/
theorem isClosed_negativeEntranceOrderSet {J : Type*} (v : J → ℝ) :
    IsClosed (negativeEntranceOrderSet v) := by
  classical
  simp only [negativeEntranceOrderSet, ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro t
  have hi : Continuous (fun F : J → BrownianPath => F i t) :=
    (continuous_eval_const t).comp (continuous_apply i)
  have hj : Continuous (fun F : J → BrownianPath => F j t) :=
    (continuous_eval_const t).comp (continuous_apply j)
  exact (isClosed_le hj hi).inter (isClosed_le hi (hj.add continuous_const))

/-!
# Countable-product tightness and the ordered entrance joint limit

Marginal tightness is enough for joint tightness: choose compact coordinate sets with a summable
error budget and apply the union bound. Prokhorov gives a joint subsequential limit, its coordinate
laws are preserved by continuous evaluation, and its support retains every closed order constraint.
No independence of the drift coordinates is assumed or asserted.
-/

/-- The summable probability budget used for the compact coordinate sets. -/
def couplingCompactBudget (ε : ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  ε * 2 ^ (-1 - j : ℤ)

/-- The coordinate error budget sums exactly to the requested error, even at `ε = ∞`. -/
theorem tsum_couplingCompactBudget (ε : ℝ≥0∞) :
    ∑' j, couplingCompactBudget ε j = ε := by
  simp [couplingCompactBudget, ENNReal.tsum_mul_left, ENNReal.tsum_two_zpow_neg_add_one, mul_one]

/-- Failure to lie in the product compact set is a union of coordinate failures. -/
theorem countable_compact_product_compl {E : ℕ → Type*} (K : ∀ j, Set (E j)) :
    (Set.pi univ K)ᶜ = ⋃ j, (· j) ⁻¹' (K j)ᶜ := by
  ext x
  simp

/-- Joint tightness on a countable product follows from tightness of each marginal family. -/
theorem isTightMeasureSet_countable_product_of_marginals
    {E : ℕ → Type*} [∀ j, TopologicalSpace (E j)] [∀ j, T2Space (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    (S : Set (Measure (∀ j, E j)))
    (hmarginal : ∀ j, IsTightMeasureSet ((fun μ => μ.map (fun x => x j)) '' S)) :
    IsTightMeasureSet S := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  have hchoice : ∀ j, ∃ K : Set (E j), IsCompact K ∧
      ∀ μ ∈ S, (μ.map (fun x => x j)) Kᶜ ≤ couplingCompactBudget ε j := by
    intro j
    obtain ⟨K, hK, htail⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hmarginal j)
        (couplingCompactBudget ε j) (by
            apply ENNReal.mul_pos hε.ne'
            exact (ENNReal.zpow_pos (by norm_num) (by norm_num) _).ne')
    exact ⟨K, hK, fun μ hμ => htail _ ⟨μ, hμ, rfl⟩⟩
  choose K hK htail using hchoice
  refine ⟨Set.pi univ K, ?_, ?_⟩
  · have heq : Set.pi univ K = {x | ∀ j, x j ∈ K j} := by
      ext x
      simp
    exact heq ▸ isCompact_pi_infinite hK
  intro μ hμ
  /- Coordinate marginal tail bounds give a joint tail bound outside a compact product. -/
  have measure_countable_compact_product_compl_le : μ (Set.pi univ K)ᶜ ≤
        ∑' j, μ ((· j) ⁻¹' (K j)ᶜ) := by
    rw [countable_compact_product_compl]
    exact measure_iUnion_le _
  refine le_trans (measure_countable_compact_product_compl_le) ?_
  refine le_of_le_of_eq ?_ (tsum_couplingCompactBudget ε)
  refine le_of_eq_of_le ?_ (ENNReal.tsum_le_tsum (htail · μ hμ))
  apply tsum_congr
  intro j
  exact (Measure.map_apply (measurable_pi_apply j) ((fun j => (hK j).measurableSet) j).compl).symm

/-- Prokhorov supplies a joint probability limit along one subsequence on a Polish carrier. -/
theorem coupling_subsequence_of_tight
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure E)
    (htight : IsTightMeasureSet {Q : Measure E | ∃ n, Q = (μ n : Measure E)}) :
    ∃ Q : ProbabilityMeasure E, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 Q) := by
  let _ := upgradeIsCompletelyMetrizable E
  have hcompact : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext Q
    simp only [mem_ofPred_eq, mem_range]
    constructor
    · grind
    · grind
  obtain ⟨Q, _, φ, hφ, hQ⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  grind

/-- A weak limit of probabilities supported on a closed set is supported there. -/
theorem coupling_ae_closed_of_tendsto
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hμQ : Tendsto μ atTop (𝓝 Q)) {S : Set E} (hS : IsClosed S)
    (hμS : ∀ n, ∀ᵐ x ∂(μ n : Measure E), x ∈ S) :
    ∀ᵐ x ∂(Q : Measure E), x ∈ S := by
  let _ := upgradeIsCompletelyMetrizable E
  have hmass : ∀ n, (μ n : Measure E) S = 1 := by
    intro n
    have := (ae_mem_iff_measure_eq hS.measurableSet.nullMeasurableSet).mp (hμS n)
    simpa using this
  have hone := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμQ hS
  simp [hmass, limsup_const] at hone
  apply (ae_mem_iff_measure_eq hS.measurableSet.nullMeasurableSet).mpr
  exact le_antisymm (measure_mono (subset_univ S)) (by simpa using hone)

/-- A weakly convergent sequence of probabilities has a tight range. This gives marginal
tightness when grid interpolants converge to their continuous entrance law. -/
theorem coupling_isTightMeasureSet_of_tendsto
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hμQ : Tendsto μ atTop (𝓝 Q)) :
    IsTightMeasureSet {R : Measure E | ∃ n, R = (μ n : Measure E)} := by
  let _ := upgradeIsCompletelyMetrizable E
  have htight := isTightMeasureSet_of_isCompact_closure (hμQ.isCompact_insert_range.of_isClosed_subset isClosed_closure
    (hμQ.isCompact_insert_range.isClosed.closure_subset_iff.mpr (subset_insert Q (range μ))))
  grind

/-- The countable continuous-path coupling limit. Each prescribed marginal is a
whole continuous-path probability law, and every all-time order constraint survives. -/
theorem conditioned_countable_ordered_path_limit
    (v : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (ℕ → BrownianPath))
    (R : ℕ → ProbabilityMeasure BrownianPath)
    (hmarginal : ∀ j, Tendsto (fun n => (μ n).map (· j)) atTop (𝓝 (R j)))
    (horder : ∀ n, ∀ᵐ x ∂(μ n : Measure (ℕ → BrownianPath)),
      x ∈ negativeEntranceOrderSet v) :
    ∃ Q : ProbabilityMeasure (ℕ → BrownianPath),
      (∀ j, Q.map (· j) = R j) ∧
        ∀ᵐ x ∂(Q : Measure (ℕ → BrownianPath)), x ∈ negativeEntranceOrderSet v := by
  /- The same extraction retains support in any closed subset of the product path carrier. -/
  have coupling_joint_limit_with_closed_support (S : Set (ℕ → BrownianPath)) (hS : IsClosed S)
      (hμS : ∀ n, ∀ᵐ x ∂(μ n : Measure (ℕ → BrownianPath)), x ∈ S) :
      ∃ Q : ProbabilityMeasure (ℕ → BrownianPath), ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 Q) ∧
          (∀ j, Q.map (fun x => x j) = R j) ∧
            ∀ᵐ x ∂(Q : Measure (ℕ → BrownianPath)), x ∈ S := by
    have coupling_joint_subsequence_of_coordinate_tendsto :
        ∃ Q : ProbabilityMeasure (ℕ → BrownianPath), ∃ φ : ℕ → ℕ,
          StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 Q) ∧
            ∀ j, Q.map (fun x => x j) = R j := by
      let _ := upgradeIsCompletelyMetrizable BrownianPath
      obtain ⟨Q, φ, hφ, hQ⟩ := coupling_subsequence_of_tight μ (by
        apply isTightMeasureSet_countable_product_of_marginals
        intro j
        convert coupling_isTightMeasureSet_of_tendsto (hmarginal j) using 1
        ext Q
        simp only [mem_image, mem_ofPred_eq]
        constructor
        · rintro ⟨Q, ⟨n, rfl⟩, rfl⟩
          exact ⟨n, rfl⟩
        · rintro ⟨n, rfl⟩
          simp)
      refine ⟨Q, φ, hφ, hQ, ?_⟩
      intro j
      /- A prescribed marginal limit identifies the corresponding marginal of every joint limit. -/
      let _ := upgradeIsCompletelyMetrizable BrownianPath
      exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (μ ∘ φ) Q hQ (continuous_apply j)) ((hmarginal j).comp hφ.tendsto_atTop)
    obtain ⟨Q, φ, hφ, hQ, hmarginalQ⟩ :=
      coupling_joint_subsequence_of_coordinate_tendsto
    refine ⟨Q, φ, hφ, hQ, hmarginalQ, ?_⟩
    exact coupling_ae_closed_of_tendsto hQ (hS := hS) (fun n => hμS _)
  obtain ⟨Q, _, _, _, hQR, hQorder⟩ :=
    coupling_joint_limit_with_closed_support
      _ (isClosed_negativeEntranceOrderSet v) horder
  grind

end DOZZ.Proofs
