/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Mobius.AffineMomentInf
public import DOZZ.ShiftEquations.PoleSubtracted.CutoffMoments

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# The Cameron–Martin tilt by the circle average at the origin

Tilting by `a X_m(0) - m a²/2` (the circle average at radius `e^{-m}` has variance `m`) multiplies
the chaos by `exp (γ a Cov(X(x), X_m(0)))`, and
`Cov(X(x), X_m(0)) = log |x|_+ - log max(e^{-m}, |x|)` ([KRV, Theorem 12.1]). The density is
`circleTiltDensity γ a m`.
-/

/-- The circle of radius `e^{-m}` at the origin, written as a repinning circle. -/
theorem circleMeasure_origin_repin (m : ℕ) :
    circleMeasure 0 (-Real.log ‖(Real.exp (-m) : ℂ)‖) = circleMeasure 0 m := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp, neg_neg]

/-- **The potential of the circle at the origin**:
`∫ G(x,u) dσ_{0,e^{-m}}(u) = log |x|_+ - log max(e^{-m}, |x|)`. -/
theorem repinPotential_origin (m : ℕ) (x : ℂ) :
    repinPotential (Real.exp (-m) : ℂ) 0 x =
      Real.log (normPlus x) - Real.log (max (Real.exp (-m)) ‖x‖) := by
  rw [repinPotential_eq _ 0 (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') x, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), zero_sub, norm_neg]
  rw [show repinConst (Real.exp (-m) : ℂ) 0 = 0 by
    unfold repinConst
    rw [circleMeasure_origin_repin]
    /- On the circle of radius `e^{-m} ≤ 1` the background `log |·|_+` vanishes. -/
    have hae : (fun w => Real.log (normPlus w)) =ᵐ[circleMeasure 0 m] fun _ => 0 := by
      filter_upwards [ae_norm_sub_center_circleMeasure 0 m] with w hw
      rw [sub_zero] at hw
      rw [normPlus, max_eq_left (hw ▸ Real.exp_le_one_iff.mpr (by
          linarith)), Real.log_one]
    rw [integral_congr_ae hae, integral_zero]]
  ring

/-- **Cameron–Martin tilt by the circle average at the origin.** For real `a`, `m ∈ ℕ` and every
measurable functional `H` of the chaos,
`E[e^{a X_m(0) - m a²/2} H(M)] = E[H(e^{γ a Cov(X(·), X_m(0))} M)]`. -/
theorem lintegral_circleTilt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : IsCircleAverage P X Xc) (a : ℝ) (m : ℕ) (H : Measure ℂ → ℝ≥0∞)
    (hH : Measurable H) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2)) * H (M ω) ∂P =
      ∫⁻ ω, H ((M ω).withDensity (circleTiltDensity γ a m)) ∂P := by
  set a' : ℂ := (Real.exp (-m) : ℂ) with ha'def
  have ha' : a' ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  set L : Ω → ℝ := (a * Xc · 0 m) with hLdef
  have hVar : gaussianVariance P L = a ^ 2 * m := by
    /- The circle average at the origin at radius `e^{-m}` has variance `m`. -/
    have h : gaussianVariance P (fun ω => Xc ω 0 m) = m := by
      have _ := circleMeasure_isProbability 0 m
      unfold gaussianVariance
      rw [isCircleAverage_covariance P X hX Xc hXc 0 0 m m]
      have hinner : ∀ u, ∫ v, gffKernel u v ∂circleMeasure 0 m =
          Real.log (normPlus u) - Real.log (max (Real.exp (-m)) ‖u‖) := fun u => by
        rw [← repinPotential_origin, repinPotential, circleMeasure_origin_repin]
      simp_rw [hinner]
      have hae : (fun u => Real.log (normPlus u) - Real.log (max (Real.exp (-m)) ‖u‖))
          =ᵐ[circleMeasure 0 m] fun _ => m := by
        filter_upwards [ae_norm_sub_center_circleMeasure 0 m] with u hu
        rw [sub_zero] at hu
        rw [normPlus, max_eq_left (hu ▸ Real.exp_le_one_iff.mpr (by
            linarith)), Real.log_one, hu, max_self, Real.log_exp]
        ring
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    simp only [gaussianVariance, gaussianCovariance] at h ⊢
    conv_lhs => arg 2; equals fun ω => a ^ 2 * (Xc ω 0 m * Xc ω 0 m) =>
      funext ω
      simp only [hLdef]
      ring
    rw [integral_const_mul, h]
  obtain ⟨B, hB⟩ := exists_abs_repinPotential_le a' 0 ha'
  set c : BoundedContinuousFunction ℂ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (a * repinPotential a' 0 ·) (continuous_const.mul (continuous_repinPotential a' 0 ha'))
    _ (fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      bound) with hcdef
  have hcx : ∀ x, c x = a * repinPotential a' 0 x := fun x => rfl
  have hK : ∀ r x, gaussianCovariance P (fun ω => Xc ω x r) L =
      a * repinPotentialAvg a' 0 r x := by
    intro r x
    have h := isCircleAverage_covariance P X hX Xc hXc x 0 r m
    rw [← circleMeasure_origin_repin m] at h
    simp only [gaussianCovariance] at h ⊢
    rw [show repinPotentialAvg a' 0 r x =
        ∫ u, ∫ v, gffKernel u v ∂circleMeasure 0 (-Real.log ‖a'‖) ∂circleMeasure x r from rfl,
      ← h, ← integral_const_mul]
    congr 1
    funext ω
    ring
  have hc : TendstoUniformly (fun (r : ℝ) (x : ℂ) =>
      gaussianCovariance P (fun ω => Xc ω x r) L) c atTop := by
    simp_rw [hK]
    have hu := tendstoUniformly_repinPotential a' 0 ha'
    rw [Metric.tendstoUniformly_iff] at hu ⊢
    intro ε hε
    have hpos : 0 < |a| + 1 := by positivity
    filter_upwards [hu _ (div_pos hε hpos)] with r hr x
    have h1 := hr x
    rw [Real.dist_eq] at h1 ⊢
    rw [hcx, ← mul_sub, abs_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)) ?_
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    linarith
  have hdens : (fun x => ENNReal.ofReal (Real.exp (γ * c x))) = circleTiltDensity γ a m := by
    funext x
    rw [hcx, repinPotential_origin, circleTiltDensity]
  have hexp : ∀ ω, Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2) =
      Real.exp (L ω - gaussianVariance P L / 2) := fun ω => by
    rw [hVar]
    congr 1
    ring
  simp [hexp, equatorGFF_GMC_tilt P X hX γ hγ hγ2 M hM Xc hXc L (IsGaussianL2Limit.const_mul (isCircleAverage_isGaussianL2Limit P X hX Xc hXc 0 m) a) c hc
    (fun _ μ => H μ) (hH.comp measurable_snd), hdens]

end DOZZ.Proofs

section

/-!
# The good event and the tilted domination

Almost surely the local mass is positive, the total mass at zero charge is finite and the chaos
has no atom at `0`. On this event `0 < R₁ ≤ T_{a,n} < ∞` for every charge and cutoff, so the real
masses of the cutoff integrand are those of the tilted masses. The Cameron–Martin tilt by
`a X_m(0)`, `m ≥ n`, then turns the domination of the cutoff integrand into the tilted moment
`E[(T_{a,n} - R₁)(T_{a,n}^{-a/γ} + R₁^{-a/γ})]`, finite for `a > -2η - δ`.
-/

open MeasureTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The good event of the cutoff analysis. -/
def CutoffGood (M : Ω → Measure ℂ) (γ η : ℝ) (ω : Ω) : Prop :=
  0 < poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ∧
    poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) < ⊤ ∧ M ω {0} = 0

/-- The good event has full measure. -/
theorem ae_cutoffGood (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) : ∀ᵐ ω ∂P, CutoffGood M γ η ω := by
  have hη := (window_eta_pos hW).le
  filter_upwards [ae_localMass_pos P X hX γ hγ hγ2 M hM hη (window_eta_le_two_div hγ hγ2 hW),
    ae_totalMass_lt_top P X hX γ hγ hγ2 M hM hη (by linarith [window_eta_lt_quarter hW]),
    gmc_atomless_of_isGMCOf P X hX γ hγ hγ2 M hM 0] with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem baseMassReal_eq (M : Ω → Measure ℂ) (γ η : ℝ) (n : ℕ) (ω : Ω) :
    baseMassReal M γ η n ω = (cutoffTiltedMass γ η 0 n (M ω)).toReal := by
  rw [baseMassReal, poleCutoffBaseMass_eq]

namespace CutoffGood

variable {M : Ω → Measure ℂ} {γ η : ℝ} {ω : Ω}

omit [MeasurableSpace Ω] in
theorem cutoffTiltedMass_lt_top (h : CutoffGood M γ η ω) (hγ : 0 < γ) (a : ℝ) (n : ℕ) :
    cutoffTiltedMass γ η a n (M ω) < ⊤ :=
  (cutoffTiltedMass_le_exp_mul_totalMass_zero a hγ n _).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2.1)

omit [MeasurableSpace Ω] in
theorem localMass_lt_top (h : CutoffGood M γ η ω) :
    poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) < ⊤ :=
  (localMass_le_totalMass γ η _).trans_lt h.2.1

omit [MeasurableSpace Ω] in
theorem localMassReal_pos (h : CutoffGood M γ η ω) : 0 < localMassReal M γ η ω :=
  ENNReal.toReal_pos h.1.ne' h.localMass_lt_top.ne

theorem localMassReal_le (h : CutoffGood M γ η ω) (hγ : 0 < γ) (n : ℕ) :
    localMassReal M γ η ω ≤ baseMassReal M γ η n ω := by
  rw [baseMassReal_eq]
  exact ENNReal.toReal_mono (h.cutoffTiltedMass_lt_top hγ 0 n).ne
    (localMass_le_cutoffTiltedMass γ η 0 n _)

theorem baseMassReal_le_succ (h : CutoffGood M γ η ω) (hγ : 0 < γ) (n : ℕ) :
    baseMassReal M γ η n ω ≤ baseMassReal M γ η (n + 1) ω := by
  rw [baseMassReal_eq, baseMassReal_eq]
  exact ENNReal.toReal_mono (h.cutoffTiltedMass_lt_top hγ 0 _).ne
    (monotone_cutoffTiltedMass γ η 0 (M ω) (Nat.le_succ n))

end CutoffGood

/-- The real form of `(T - L)(T^s + L^s)`. -/
theorem ofReal_sub_mul_rpow_add_rpow {T L : ℝ≥0∞} (hL : 0 < L) (hLT : L ≤ T) (hT : T ≠ ⊤)
    (s : ℝ) :
    ENNReal.ofReal ((T.toReal - L.toReal) * (T.toReal ^ s + L.toReal ^ s)) =
      (T - L) * (T ^ s + L ^ s) := by
  have hL' := ne_top_of_le_ne_top hT hLT
  rw [ENNReal.ofReal_mul (sub_nonneg.2 (ENNReal.toReal_mono hT hLT)),
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hT,
    ENNReal.ofReal_toReal hL', ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos (hL.trans_le hLT).ne' hT), ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hL.ne' hL'),
    ENNReal.ofReal_toReal hT, ENNReal.ofReal_toReal hL']

/-! ### Measurability -/

theorem measurable_circleAverage_origin {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hXc : IsCircleAverage P X Xc) (m : ℕ) : Measurable fun ω => Xc ω 0 m :=
  (hXc.1 m).comp (measurable_id.prodMk measurable_const)

theorem aemeasurable_baseMassReal (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (η : ℝ)
    (n : ℕ) : AEMeasurable (baseMassReal M γ η n) P := by
  exact (aemeasurable_measure_functional P X hX γ hγ hγ2 M hM
    (measurable_cutoffTiltedMass γ η 0 n)).ennreal_toReal.congr (Eventually.of_forall fun ω => (baseMassReal_eq M γ η n ω).symm)

theorem aemeasurable_localMassReal (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (η : ℝ) :
    AEMeasurable (localMassReal M γ η) P :=
  (aemeasurable_measure_functional P X hX γ hγ hγ2 M hM
    (measurable_poleLocalMass γ η)).ennreal_toReal

/-! ### The tilted domination -/

/-- The functional `(T_{0,n} - R₁)(T_{0,n}^s + R₁^s)` of a measure, in real form. -/
def dominationFunctional (γ η s : ℝ) (n : ℕ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (((cutoffTiltedMass γ η 0 n μ).toReal -
      (poleLocalMass γ (2 / γ + η) (2 / γ - η) μ).toReal) *
    ((cutoffTiltedMass γ η 0 n μ).toReal ^ s +
      (poleLocalMass γ (2 / γ + η) (2 / γ - η) μ).toReal ^ s))

theorem measurable_dominationFunctional (γ η s : ℝ) (n : ℕ) :
    Measurable (dominationFunctional γ η s n) := by
  have hT := (measurable_cutoffTiltedMass γ η 0 n).ennreal_toReal
  have hL := (measurable_poleLocalMass γ η).ennreal_toReal
  exact ENNReal.measurable_ofReal.comp
    ((hT.sub hL).mul ((hT.pow_const s).add (hL.pow_const s)))

/-- **Integrability of the cutoff domination**: for `a > -2η - δ` and `n ≤ m`. -/
theorem integrable_cutoffDomination (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) {a : ℝ} (ha : -2 * η - δ < a) {m n : ℕ} (hnm : n ≤ m) :
    Integrable (fun ω => (baseMassReal M γ η n ω - localMassReal M γ η ω) *
      cutoffWeight γ (Xc ω 0 m) (baseMassReal M γ η n ω) (localMassReal M γ η ω) a) P := by
  have hB := aemeasurable_baseMassReal P X hX γ hγ hγ2 M hM η n
  have hL := aemeasurable_localMassReal P X hX γ hγ hγ2 M hM η
  have hgood := ae_cutoffGood P X hX γ hγ hγ2 M hM hW
  refine ⟨((hB.sub hL).mul ((Real.measurable_exp.comp_aemeasurable ((measurable_circleAverage_origin hXc m).aemeasurable.const_mul a)).mul
    ((hB.pow_const _).add (hL.pow_const _)))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (by
    filter_upwards [hgood] with ω hω
    have hLr := hω.localMassReal_pos
    have hBr := hLr.trans_le (hω.localMassReal_le hγ n)
    exact mul_nonneg (sub_nonneg.2 (hω.localMassReal_le hγ n))
      (mul_nonneg (Real.exp_pos _).le (by positivity)))]
  -- the tilt
  have hfac : ∀ ω, ENNReal.ofReal ((baseMassReal M γ η n ω - localMassReal M γ η ω) *
      cutoffWeight γ (Xc ω 0 m) (baseMassReal M γ η n ω) (localMassReal M γ η ω) a) =
      ENNReal.ofReal (Real.exp (m * a ^ 2 / 2)) *
        (ENNReal.ofReal (Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2)) *
          dominationFunctional γ η (-a / γ) n (M ω)) := by
    intro ω
    rw [dominationFunctional, ← baseMassReal_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    unfold cutoffWeight localMassReal
    conv_lhs => rhs; lhs; equals Real.exp (m * a ^ 2 / 2) * Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2) =>
      rw [← Real.exp_add]
      congr 1
      ring
    ring
  simp_rw [hfac]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_circleTilt P X hX γ hγ hγ2 M hM Xc hXc a m _
      (measurable_dominationFunctional γ η (-a / γ) n)]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hae : ∀ᵐ ω ∂P, dominationFunctional γ η (-a / γ) n
      ((M ω).withDensity (circleTiltDensity γ a m)) =
      (cutoffTiltedMass γ η a n (M ω) - poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)) *
        (cutoffTiltedMass γ η a n (M ω) ^ (-a / γ) +
          poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ (-a / γ)) := by
    filter_upwards [hgood] with ω hω
    rw [dominationFunctional, cutoffTiltedMass_withDensity γ η a hnm,
      poleLocalMass_withDensity]
    exact ofReal_sub_mul_rpow_add_rpow hω.1 (localMass_le_cutoffTiltedMass γ η a n _)
      (hω.cutoffTiltedMass_lt_top hγ a n).ne _
  exact lintegral_congr_ae hae ▸ lintegral_cutoffDomination_lt_top P X hX γ hγ hγ2 M hM hW ha n

end DOZZ.Proofs

end

section

/-!
# Holomorphy of the cutoff family

For `n ≤ m`, `G_{m,n}(z) = E[e^{z X_m(0) - m z²/2}(B_n^{1-z/γ} - R₁^{1-z/γ})]` is holomorphic on the
half-plane `Re z > -2η - δ` ([KRV, (interpol2)]). On a closed disk in the half-plane the integrand
is dominated by the two endpoint weights of its real parts, which are integrable after the
Cameron–Martin tilt (`integrable_cutoffDomination`).
-/

open MeasureTheory Filter Topology _root_.Set _root_.Metric
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The half-plane `{Re z > -2η - δ}`. -/
def cutoffHalfPlane (η δ : ℝ) : Set ℂ := {z | -2 * η - δ < z.re}

theorem isOpen_cutoffHalfPlane (η δ : ℝ) : IsOpen (cutoffHalfPlane η δ) :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Local data of a point of the half-plane: a disk, its real range and bounds. -/
theorem cutoff_disk_bounds {γ : ℝ} (hγ : 0 < γ) {z₀ ζ : ℂ} {r : ℝ}
    (hζ : ζ ∈ closedBall z₀ r) :
    ζ.re ∈ Icc (z₀.re - r) (z₀.re + r) ∧ |ζ.im| ≤ |z₀.im| + r ∧
      ‖1 - ζ / γ‖ ≤ 1 + (‖z₀‖ + r) / γ := by
  have hd : ‖ζ - z₀‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hζ
  have hre : |ζ.re - z₀.re| ≤ r := by
    exact (Complex.abs_re_le_norm _).trans hd
  have him : |ζ.im - z₀.im| ≤ r := by
    exact (Complex.abs_im_le_norm _).trans hd
  refine ⟨⟨by grind, by grind⟩,
    ?_, ?_⟩
  · trans |z₀.im| + |ζ.im - z₀.im|
    · refine le_of_eq_of_le ?_ (abs_add_le _ _)
      ring_nf
    linarith
  · have hζn : ‖ζ‖ ≤ ‖z₀‖ + r := by
      trans ‖z₀‖ + ‖ζ - z₀‖
      · refine le_of_eq_of_le ?_ (norm_add_le _ _)
        ring_nf
      linarith
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ]
    gcongr

/-- **Holomorphy of the cutoff family** on the half-plane, with integrable sections. -/
theorem differentiableOn_cutoffFamily (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) {m n : ℕ} (hnm : n ≤ m) :
    DifferentiableOn ℂ (cutoffFamily P Xc M γ η m n) (cutoffHalfPlane η δ) ∧
      ∀ z ∈ cutoffHalfPlane η δ, Integrable (cutoffIntegrand Xc M γ η m n z) P := by
  have hgood := ae_cutoffGood P X hX γ hγ hγ2 M hM hW
  have hmeas : ∀ z ∈ cutoffHalfPlane η δ,
      AEStronglyMeasurable (cutoffIntegrand Xc M γ η m n z) P := fun z _ =>
    by
        have hB := aemeasurable_baseMassReal P X hX γ hγ hγ2 M hM η n
        have hL := aemeasurable_localMassReal P X hX γ hγ hγ2 M hM η
        have hXm : AEMeasurable (Xc · 0 m) P :=
          (measurable_circleAverage_origin hXc m).aemeasurable
        exact ((Complex.measurable_exp.comp_aemeasurable
          (((Complex.measurable_ofReal.comp_aemeasurable hXm).const_mul z).sub aemeasurable_const)).mul
          (((Complex.measurable_ofReal.comp_aemeasurable hB).pow_const _).sub ((Complex.measurable_ofReal.comp_aemeasurable hL).pow_const _))).aestronglyMeasurable
  have hdiff : ∀ᵐ ω ∂P, DifferentiableOn ℂ (fun z => cutoffIntegrand Xc M γ η m n z ω)
      (cutoffHalfPlane η δ) := by
    filter_upwards [hgood] with ω hω
    exact (differentiable_cutoffIntegrand Xc M γ η m n ω hω.localMassReal_pos
      (hω.localMassReal_le hγ n)).differentiableOn
  have hdom : ∀ z ∈ cutoffHalfPlane η δ, ∃ r > 0, closedBall z r ⊆ cutoffHalfPlane η δ ∧
      ∃ g : Ω → ℝ, Integrable g P ∧ ∀ᵐ ω ∂P, ∀ ζ ∈ closedBall z r,
        ‖cutoffIntegrand Xc M γ η m n ζ ω‖ ≤ g ω := by
    intro z₀ hz₀
    have hz₀' : -2 * η - δ < z₀.re := hz₀
    set r : ℝ := (z₀.re + 2 * η + δ) / 2 with hr
    have hr0 : 0 < r := by linarith
    refine ⟨r, hr0, fun ζ hζ => ?_, ?_⟩
    · have := (cutoff_disk_bounds hγ hζ).1.1
      change -2 * η - δ < ζ.re
      linarith
    set a₁ : ℝ := z₀.re - r
    set a₂ : ℝ := z₀.re + r
    have ha₂ : -2 * η - δ < a₂ := by linarith
    set K : ℝ := Real.exp (m * (|z₀.im| + r) ^ 2 / 2) * (1 + (‖z₀‖ + r) / γ)
    refine ⟨fun ω => K * ((baseMassReal M γ η n ω - localMassReal M γ η ω) *
        cutoffWeight γ (Xc ω 0 m) (baseMassReal M γ η n ω) (localMassReal M γ η ω) a₁ +
      (baseMassReal M γ η n ω - localMassReal M γ η ω) *
        cutoffWeight γ (Xc ω 0 m) (baseMassReal M γ η n ω) (localMassReal M γ η ω) a₂), ?_, ?_⟩
    · refine ((integrable_cutoffDomination P X hX γ hγ hγ2 M hM Xc hXc hW ?_ hnm).add
        (integrable_cutoffDomination P X hX γ hγ hγ2 M hM Xc hXc hW ha₂ hnm)).const_mul K
      linarith
    · filter_upwards [hgood] with ω hω ζ hζ
      obtain ⟨hre, him, hw⟩ := cutoff_disk_bounds hγ hζ
      refine (norm_cutoffIntegrand_le_endpoints Xc M η m n ω hω.localMassReal_pos
        (hω.localMassReal_le hγ n) hre him hw).trans (le_of_eq ?_)
      ring
  exact ⟨differentiableOn_integral_of_locally_dominated P (isOpen_cutoffHalfPlane η δ) _ hmeas
    hdiff hdom, integrable_of_locally_dominated P _ hmeas hdom⟩

end DOZZ.Proofs

end

section

/-!
# The martingale identity of the cutoff family

At a real point `x` of the half-plane the cutoff integrand is real, and the Cameron–Martin tilt by
`x X_m(0)` turns `G_{m,n}(x)` into `E[T_{x,n}^{1-x/γ} - R₁^{1-x/γ}]` for every `m ≥ n`: the tilt by
`X_m(0)` and by `X_n(0)` agree on `C_n`, and both leave the two unit balls unchanged. Hence
`G_{n+1,n} = G_{n,n}` on the real ray, and by the identity theorem on the whole half-plane. This is
the cancellation of `Z_{C_t}(0)` and `R₁` in `F_{t+1} - F_t` ([KRV, §10.2]), proved by real tilting
and holomorphy instead of independence.
-/

open MeasureTheory Filter Topology _root_.Set _root_.Metric
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_withDensity_measure {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    Measurable fun μ : Measure ℂ => μ.withDensity ρ := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  fun_prop

/-- The tilt identity for the `ofReal` of a real functional. -/
theorem lintegral_ofReal_circleTilt (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (a : ℝ) (m : ℕ)
    {Φ : Measure ℂ → ℝ} (hΦ : Measurable Φ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2) * Φ (M ω)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Φ ((M ω).withDensity (circleTiltDensity γ a m))) ∂P := by
  simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact lintegral_circleTilt P X hX γ hγ hγ2 M hM Xc hXc a m _
    (ENNReal.measurable_ofReal.comp hΦ)

/-- The tilt preserves integrability. -/
theorem integrable_circleTilt (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (a : ℝ) (m : ℕ)
    {Ψ : Measure ℂ → ℝ} (hΨ : Measurable Ψ)
    (hint : Integrable (fun ω => Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2) * Ψ (M ω)) P) :
    Integrable (fun ω => Ψ ((M ω).withDensity (circleTiltDensity γ a m))) P := by
  refine ⟨(hΨ.comp_aemeasurable ((measurable_withDensity_measure (measurable_circleTiltDensity γ a m)).comp_aemeasurable
    (gmc_measure_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm,
    ← lintegral_ofReal_circleTilt P X hX γ hγ hγ2 M hM Xc hXc a m hΨ.norm]
  have h2 := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at h2
  refine lt_of_le_of_lt (le_of_eq ?_) h2
  simp

/-- The cutoff integrand at a real point is real. -/
theorem cutoffIntegrand_ofReal (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ) (γ η : ℝ) (m n : ℕ)
    (x : ℝ) (ω : Ω) :
    cutoffIntegrand Xc M γ η m n (x : ℂ) ω =
      ((Real.exp (x * Xc ω 0 m - m * x ^ 2 / 2) *
        (baseMassReal M γ η n ω ^ (1 - x / γ) - localMassReal M γ η ω ^ (1 - x / γ)) : ℝ) :
          ℂ) := by
  have hB : 0 ≤ baseMassReal M γ η n ω := ENNReal.toReal_nonneg
  have hL : 0 ≤ localMassReal M γ η ω := ENNReal.toReal_nonneg
  unfold cutoffIntegrand
  rw [show (1 - x / γ) = ((1 - x / γ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hB,
    ← Complex.ofReal_cpow hL]
  push_cast
  ring_nf

/-- The real cutoff functional `T_{0,n}^{1-x/γ} - R₁^{1-x/γ}` of a measure. -/
def realCutoffFunctional (γ η x : ℝ) (n : ℕ) (μ : Measure ℂ) : ℝ :=
  (cutoffTiltedMass γ η 0 n μ).toReal ^ (1 - x / γ) -
    (poleLocalMass γ (2 / γ + η) (2 / γ - η) μ).toReal ^ (1 - x / γ)

theorem measurable_realCutoffFunctional (γ η x : ℝ) (n : ℕ) :
    Measurable (realCutoffFunctional γ η x n) :=
  ((measurable_cutoffTiltedMass γ η 0 n).ennreal_toReal.pow_const _).sub
    ((measurable_poleLocalMass γ η).ennreal_toReal.pow_const _)

/-- The tilted real cutoff functional is the cutoff observable at charge `x`. -/
theorem realCutoffFunctional_withDensity (γ η x : ℝ) {m n : ℕ} (hnm : n ≤ m) (μ : Measure ℂ) :
    realCutoffFunctional γ η x n (μ.withDensity (circleTiltDensity γ x m)) =
      (cutoffTiltedMass γ η x n μ).toReal ^ (1 - x / γ) -
        (poleLocalMass γ (2 / γ + η) (2 / γ - η) μ).toReal ^ (1 - x / γ) := by
  rw [realCutoffFunctional, cutoffTiltedMass_withDensity γ η x hnm,
    poleLocalMass_withDensity]

/-- At a real point the cutoff integrand is the tilt weight times the real functional. -/
theorem cutoffIntegrand_ofReal_eq (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ) (γ η : ℝ)
    (m n : ℕ) (x : ℝ) (ω : Ω) :
    cutoffIntegrand Xc M γ η m n (x : ℂ) ω =
      ((Real.exp (x * Xc ω 0 m - m * x ^ 2 / 2) * realCutoffFunctional γ η x n (M ω) : ℝ) :
        ℂ) := by
  rw [cutoffIntegrand_ofReal, realCutoffFunctional, ← baseMassReal_eq]
  rfl

/-- The real cutoff integrand is integrable at real points of the half-plane. -/
theorem integrable_cutoffReal (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) {m n : ℕ} (hnm : n ≤ m) {x : ℝ} (hx : -2 * η - δ < x) :
    Integrable (fun ω => Real.exp (x * Xc ω 0 m - m * x ^ 2 / 2) *
      realCutoffFunctional γ η x n (M ω)) P := by
  have hc := (differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW hnm).2 (x : ℂ) hx
  have hre : Integrable (fun ω => (cutoffIntegrand Xc M γ η m n (x : ℂ) ω).re) P := hc.re
  refine hre.congr (Eventually.of_forall fun ω => ?_)
  simp only [cutoffIntegrand_ofReal_eq, Complex.ofReal_re]

/-- **Real values of the cutoff family**: for real `x > -2η - δ` and `n ≤ m`,
`G_{m,n}(x) = E[T_{x,n}^{1-x/γ} - R₁^{1-x/γ}]`. -/
theorem cutoffFamily_ofReal (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) {m n : ℕ} (hnm : n ≤ m) {x : ℝ} (hx : -2 * η - δ < x) :
    cutoffFamily P Xc M γ η m n (x : ℂ) =
      ((∫ ω, ((cutoffTiltedMass γ η x n (M ω)).toReal ^ (1 - x / γ) -
        (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ (1 - x / γ)) ∂P : ℝ) :
          ℂ) := by
  /- **The real Cameron–Martin tilt** by the circle average at the origin. -/
  have integral_circleTilt :
      ∫ ω, Real.exp (x * Xc ω 0 m - m * x ^ 2 / 2) * (realCutoffFunctional γ η x n) (M ω) ∂P =
        ∫ ω, (realCutoffFunctional γ η x n) ((M ω).withDensity (circleTiltDensity γ x m)) ∂P := by
    have hΨ : Measurable (realCutoffFunctional γ η x n) := measurable_realCutoffFunctional γ η x n
    have htilt : ∀ Φ : Measure ℂ → ℝ, Measurable Φ →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (x * Xc ω 0 m - m * x ^ 2 / 2) * Φ (M ω)) ∂P =
          ∫⁻ ω, ENNReal.ofReal (Φ ((M ω).withDensity (circleTiltDensity γ x m))) ∂P :=
      fun Φ hΦ => lintegral_ofReal_circleTilt P X hX γ hγ hγ2 M hM Xc hXc x m hΦ
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_cutoffReal P X hX γ hγ hγ2 M hM Xc hXc hW hnm hx),
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_circleTilt P X hX γ hγ hγ2 M hM Xc hXc x m hΨ (integrable_cutoffReal P X hX γ hγ hγ2 M hM Xc hXc hW hnm hx)), htilt (realCutoffFunctional γ η x n) hΨ]
    congr 2
    have h := htilt (fun μ => -(realCutoffFunctional γ η x n) μ) hΨ.neg
    grind
  unfold cutoffFamily
  simp_rw [cutoffIntegrand_ofReal_eq]
  rw [integral_complex_ofReal, integral_circleTilt]
  congr 2
  funext ω
  exact realCutoffFunctional_withDensity γ η x hnm _

/-- **The martingale identity**: `G_{n+1,n} = G_{n,n}` on the half-plane. -/
theorem cutoffFamily_succ_eqOn (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) (n : ℕ) :
    EqOn (cutoffFamily P Xc M γ η (n + 1) n) (cutoffFamily P Xc M γ η n n)
      (cutoffHalfPlane η δ) := by
  have hf := ((differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW
    (Nat.le_succ n)).1).analyticOnNhd (isOpen_cutoffHalfPlane η δ)
  have hg := ((differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW
    (le_refl n)).1).analyticOnNhd (isOpen_cutoffHalfPlane η δ)
  set x₀ : ℝ := -2 * η - δ + 1 with hx₀
  have hreal : ∀ x : ℝ, -2 * η - δ < x →
      cutoffFamily P Xc M γ η (n + 1) n (x : ℂ) = cutoffFamily P Xc M γ η n n (x : ℂ) :=
    fun x hx => by
      rw [cutoffFamily_ofReal P X hX γ hγ hγ2 M hM Xc hXc hW (Nat.le_succ n) hx,
        cutoffFamily_ofReal P X hX γ hγ hγ2 M hM Xc hXc hW (le_refl n) hx]
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] x₀,
      cutoffFamily P Xc M γ η (n + 1) n (t : ℂ) = cutoffFamily P Xc M γ η n n (t : ℂ) :=
    eventually_nhdsWithin_of_eventually_nhds
      ((lt_mem_nhds (show -2 * η - δ < x₀ by linarith)).mono hreal)
  have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x₀) (𝓝[≠] ((x₀ : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by
        simpa using ht)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg ((convex_halfSpace_re_gt (-2 * η - δ)).isPreconnected) (by
    change -2 * η - δ < _
    rw [Complex.ofReal_re, hx₀]
    linarith)
    (htend.frequently hev.frequently)

end DOZZ.Proofs

end

section

/-!
# The Cauchy estimate of the cutoff family

By the martingale identity, `F_{n+1} - F_n = G_{n+1,n+1} - G_{n+1,n}` is the expectation of
`e^{z X_{n+1}(0) - (n+1) z²/2}(B_{n+1}^{1-z/γ} - B_n^{1-z/γ})`. Taking norms, the real tilt by
`a = Re z` and the increment decay give, uniformly for `Re z` in a compact subinterval,
`|F_{n+1}(z) - F_n(z)| ≤ e^{(n+1) b²/2} |1 - z/γ| C e^{-κ n}`, `b = Im z` ([KRV, (estF1)]).
-/

open MeasureTheory Filter Topology _root_.Set _root_.Metric
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

theorem cutoffIntegrand_succ_sub (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ) (γ η : ℝ)
    (m n : ℕ) (z : ℂ) (ω : Ω) :
    cutoffIntegrand Xc M γ η m (n + 1) z ω - cutoffIntegrand Xc M γ η m n z ω =
      Complex.exp (z * (Xc ω 0 m : ℂ) - (m : ℂ) * z ^ 2 / 2) *
        ((baseMassReal M γ η (n + 1) ω : ℂ) ^ (1 - z / γ) -
          (baseMassReal M γ η n ω : ℂ) ^ (1 - z / γ)) := by
  unfold cutoffIntegrand
  ring

/-- The pointwise bound of the increment integrand. -/
theorem norm_cutoffIntegrand_succ_sub_le (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ) (γ η : ℝ)
    (m n : ℕ) (z : ℂ) (ω : Ω) (hB : 0 < baseMassReal M γ η n ω)
    (hBB : baseMassReal M γ η n ω ≤ baseMassReal M γ η (n + 1) ω) :
    ‖cutoffIntegrand Xc M γ η m (n + 1) z ω - cutoffIntegrand Xc M γ η m n z ω‖ ≤
      Real.exp (m * z.im ^ 2 / 2) * ‖1 - z / γ‖ *
        (Real.exp (z.re * Xc ω 0 m - m * z.re ^ 2 / 2) *
          ((baseMassReal M γ η (n + 1) ω - baseMassReal M γ η n ω) *
            (baseMassReal M γ η (n + 1) ω ^ (-z.re / γ) +
              baseMassReal M γ η n ω ^ (-z.re / γ)))) := by
  rw [cutoffIntegrand_succ_sub]
  set B' := baseMassReal M γ η (n + 1) ω
  set B := baseMassReal M γ η n ω
  have hpow := norm_ofReal_cpow_sub_ofReal_cpow_le hB hBB (1 - z / γ)
  rw [re_one_sub_div] at hpow
  rw [show 1 - z.re / γ - 1 = -z.re / γ by ring] at hpow
  rw [norm_mul]
  conv_lhs => lhs; equals Real.exp (m * z.im ^ 2 / 2) * Real.exp (z.re * Xc ω 0 m - m * z.re ^ 2 / 2) =>
    rw [Complex.norm_exp, re_cutoffExponent, ← Real.exp_add]
    congr 1
    ring
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hpow (by positivity)) ?_
  ring

/-- The increment functional `(T_{0,n+1} - T_{0,n})(T_{0,n+1}^s + T_{0,n}^s)` in real form. -/
def incrementFunctional (γ η s : ℝ) (n : ℕ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (((cutoffTiltedMass γ η 0 (n + 1) μ).toReal -
      (cutoffTiltedMass γ η 0 n μ).toReal) *
    ((cutoffTiltedMass γ η 0 (n + 1) μ).toReal ^ s + (cutoffTiltedMass γ η 0 n μ).toReal ^ s))

theorem measurable_incrementFunctional (γ η s : ℝ) (n : ℕ) :
    Measurable (incrementFunctional γ η s n) := by
  have hT' := (measurable_cutoffTiltedMass γ η 0 (n + 1)).ennreal_toReal
  have hT := (measurable_cutoffTiltedMass γ η 0 n).ennreal_toReal
  exact ENNReal.measurable_ofReal.comp
    ((hT'.sub hT).mul ((hT'.pow_const s).add (hT.pow_const s)))

/-- **The tilted increment bound**: uniformly for `a` in a compact range,
`E[e^{a X_{n+1} - (n+1) a²/2}(B_{n+1} - B_n)(B_{n+1}^{-a/γ} + B_n^{-a/γ})] ≤ C e^{-κ n}`. -/
theorem exists_integral_cutoffIncrement_le (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) {a₁ a₂ : ℝ} (ha₁ : -2 * η - δ < a₁) (ha₂ : a₂ < 1 / γ) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ a ∈ Icc a₁ a₂, ∀ n : ℕ,
      Integrable (fun ω => Real.exp (a * Xc ω 0 ((n + 1 : ℕ) : ℝ) -
        ((n + 1 : ℕ) : ℝ) * a ^ 2 / 2) *
          ((baseMassReal M γ η (n + 1) ω - baseMassReal M γ η n ω) *
            (baseMassReal M γ η (n + 1) ω ^ (-a / γ) + baseMassReal M γ η n ω ^ (-a / γ)))) P ∧
      ∫ ω, Real.exp (a * Xc ω 0 ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * a ^ 2 / 2) *
        ((baseMassReal M γ η (n + 1) ω - baseMassReal M γ η n ω) *
          (baseMassReal M γ η (n + 1) ω ^ (-a / γ) + baseMassReal M γ η n ω ^ (-a / γ))) ∂P ≤
        C * Real.exp (-κ * n) := by
  obtain ⟨C, κ, hC, hκ, hbound⟩ :=
    exists_lintegral_cutoffIncrement_le P X hX γ hγ hγ2 M hM hW ha₁ ha₂
  refine ⟨C, κ, hC, hκ, fun a ha n => ?_⟩
  have hgood := ae_cutoffGood P X hX γ hγ hγ2 M hM hW
  have hnonneg : 0 ≤ᵐ[P] fun ω => Real.exp (a * Xc ω 0 ((n + 1 : ℕ) : ℝ) -
      ((n + 1 : ℕ) : ℝ) * a ^ 2 / 2) *
      ((baseMassReal M γ η (n + 1) ω - baseMassReal M γ η n ω) *
        (baseMassReal M γ η (n + 1) ω ^ (-a / γ) + baseMassReal M γ η n ω ^ (-a / γ))) := by
    filter_upwards [hgood] with ω hω
    have hB := hω.localMassReal_pos.trans_le (hω.localMassReal_le hγ n)
    have hB' := hB.trans_le (hω.baseMassReal_le_succ hγ n)
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (sub_nonneg.2 (hω.baseMassReal_le_succ hγ n)) (by positivity))
  have hfac : ∀ ω, ENNReal.ofReal (Real.exp (a * Xc ω 0 ((n + 1 : ℕ) : ℝ) -
      ((n + 1 : ℕ) : ℝ) * a ^ 2 / 2) *
      ((baseMassReal M γ η (n + 1) ω - baseMassReal M γ η n ω) *
        (baseMassReal M γ η (n + 1) ω ^ (-a / γ) + baseMassReal M γ η n ω ^ (-a / γ)))) =
      ENNReal.ofReal (Real.exp (a * Xc ω 0 ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * a ^ 2 / 2)) *
        incrementFunctional γ η (-a / γ) n (M ω) := by
    intro ω
    rw [incrementFunctional, ← baseMassReal_eq, ← baseMassReal_eq,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (a * Xc ω 0 ((n + 1 : ℕ) : ℝ) -
      ((n + 1 : ℕ) : ℝ) * a ^ 2 / 2) *
      ((baseMassReal M γ η (n + 1) ω - baseMassReal M γ η n ω) *
        (baseMassReal M γ η (n + 1) ω ^ (-a / γ) + baseMassReal M γ η n ω ^ (-a / γ)))) P := by
    have hB := aemeasurable_baseMassReal P X hX γ hγ hγ2 M hM η n
    have hB' := aemeasurable_baseMassReal P X hX γ hγ hγ2 M hM η (n + 1)
    exact ((Real.measurable_exp.comp_aemeasurable (((measurable_circleAverage_origin hXc (n + 1)).aemeasurable.const_mul a).sub aemeasurable_const)).mul
      ((hB'.sub hB).mul ((hB'.pow_const _).add (hB.pow_const _)))).aestronglyMeasurable
  have hlin : ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Xc ω 0 ((n + 1 : ℕ) : ℝ) -
      ((n + 1 : ℕ) : ℝ) * a ^ 2 / 2) *
      ((baseMassReal M γ η (n + 1) ω - baseMassReal M γ η n ω) *
        (baseMassReal M γ η (n + 1) ω ^ (-a / γ) + baseMassReal M γ η n ω ^ (-a / γ)))) ∂P ≤
      ENNReal.ofReal (C * Real.exp (-κ * n)) := by
    simp_rw [hfac]
    rw [lintegral_circleTilt P X hX γ hγ hγ2 M hM Xc hXc a (n + 1) _
      (measurable_incrementFunctional γ η (-a / γ) n)]
    have hae : ∀ᵐ ω ∂P, incrementFunctional γ η (-a / γ) n
        ((M ω).withDensity (circleTiltDensity γ a (n + 1))) =
        (cutoffTiltedMass γ η a (n + 1) (M ω) - cutoffTiltedMass γ η a n (M ω)) *
          (cutoffTiltedMass γ η a (n + 1) (M ω) ^ (-a / γ) +
            cutoffTiltedMass γ η a n (M ω) ^ (-a / γ)) := by
      filter_upwards [hgood] with ω hω
      rw [incrementFunctional, cutoffTiltedMass_withDensity γ η a (le_refl _),
        cutoffTiltedMass_withDensity γ η a (Nat.le_succ n)]
      exact ofReal_sub_mul_rpow_add_rpow
        (hω.1.trans_le (localMass_le_cutoffTiltedMass γ η a n _))
        (monotone_cutoffTiltedMass γ η a (M ω) (Nat.le_succ n))
        (hω.cutoffTiltedMass_lt_top hγ a _).ne _
    exact lintegral_congr_ae hae ▸ hbound a ha n
  refine ⟨⟨hmeas, (hasFiniteIntegral_iff_ofReal hnonneg).2
    (hlin.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  exact integral_eq_lintegral_of_nonneg_ae hnonneg hmeas ▸ ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

/-- **The Cauchy estimate of the cutoff family** (`estF1`): uniformly for `Re z` in a compact
subinterval of `(-2η - δ, 1/γ)`,
`|F_{n+1}(z) - F_n(z)| ≤ e^{(n+1) (Im z)²/2} |1 - z/γ| C e^{-κ n}`. -/
theorem exists_cutoff_cauchy_bound (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) {a₁ a₂ : ℝ} (ha₁ : -2 * η - δ < a₁) (ha₂ : a₂ < 1 / γ) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ z : ℂ, z.re ∈ Icc a₁ a₂ → ∀ n : ℕ,
      ‖poleSubtractedCutoff P Xc M γ η (n + 1) z -
          poleSubtractedCutoff P Xc M γ η n z‖ ≤
        Real.exp (((n + 1 : ℕ) : ℝ) * z.im ^ 2 / 2) * ‖1 - z / γ‖ * (C * Real.exp (-κ * n)) := by
  obtain ⟨C, κ, hC, hκ, hint⟩ :=
    exists_integral_cutoffIncrement_le P X hX γ hγ hγ2 M hM Xc hXc hW ha₁ ha₂
  refine ⟨C, κ, hC, hκ, fun z hz n => ?_⟩
  have hzH := lt_of_lt_of_le ha₁ hz.1
  rw [poleSubtractedCutoff_eq_cutoffFamily, poleSubtractedCutoff_eq_cutoffFamily,
    ← cutoffFamily_succ_eqOn P X hX γ hγ hγ2 M hM Xc hXc hW n hzH]
  obtain ⟨hgi, hgle⟩ := hint z.re hz n
  unfold cutoffFamily
  rw [← integral_sub ((differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW
    (le_refl (n + 1))).2 z hzH) ((differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW
    (Nat.le_succ n)).2 z hzH)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgle (by positivity))
  rw [← integral_const_mul _ _]
  exact norm_integral_le_of_norm_le (hgi.const_mul _) (by
    filter_upwards [(ae_cutoffGood P X hX γ hγ hγ2 M hM hW)] with ω hω
    exact norm_cutoffIntegrand_succ_sub_le Xc M γ η _ n z ω
      (hω.localMassReal_pos.trans_le (hω.localMassReal_le hγ n)) (hω.baseMassReal_le_succ hγ n))

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# The real limit of the cutoff family is the pole-subtracted observable

At a real charge `x ∈ (-2η - δ, 1/γ)`, `F_n(x) = E[T_{x,n}^{1-x/γ} - R₁^{1-x/γ}]`. The masses
`T_{x,n}` increase to the total mass `Z_ℂ(x)`, which is almost surely finite (it is at most the
weighted mass of the unit disk plus `Z_ℂ(0)`), so the integrands converge monotonically. If the
`F_n(x)` converge, monotone convergence identifies the limit with the pole-subtracted observable
`E[Z_ℂ(x)^{1-x/γ} - R₁^{1-x/γ}]` and proves its integrability ([KRV, §10.2]).
-/

/-! ### Monotone convergence with convergent integrals -/

/-- If integrable `φ_n` increase a.e. to `f` and `∫ φ_n → e`, then `f` is integrable with
integral `e`. -/
theorem integrable_integral_eq_of_monotone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℕ → Ω → ℝ} {f : Ω → ℝ} {e : ℝ} (hint : ∀ n, Integrable (φ n) P)
    (hmono : ∀ᵐ ω ∂P, Monotone (φ · ω))
    (hlim : ∀ᵐ ω ∂P, Tendsto (φ · ω) atTop (𝓝 (f ω)))
    (hE : Tendsto (fun n => ∫ ω, φ n ω ∂P) atTop (𝓝 e)) :
    Integrable f P ∧ ∫ ω, f ω ∂P = e := by
  set ψ : ℕ → Ω → ℝ := fun n ω => φ n ω - φ 0 ω with hψ
  have hψint : ∀ n, Integrable (ψ n) P := fun n => (hint n).sub (hint 0)
  have hψnn : ∀ n, 0 ≤ᵐ[P] ψ n := fun n => by
    filter_upwards [hmono] with ω hω
    exact sub_nonneg.2 (hω (Nat.zero_le n))
  have hglim : ∀ᵐ ω ∂P, Tendsto (ψ · ω) atTop (𝓝 (f ω - φ 0 ω)) := by
    filter_upwards [hlim] with ω hω
    exact hω.sub_const _
  have hgmeas :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hψint n).aestronglyMeasurable) hglim
  have hgnn : 0 ≤ᵐ[P] fun ω => f ω - φ 0 ω := by
    filter_upwards [hglim, hmono] with ω hω hm
    exact ge_of_tendsto' hω fun n => sub_nonneg.2 (hm (Nat.zero_le n))
  have hmct : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (ψ n ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (f ω - φ 0 ω) ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hψint n).aemeasurable) ?_ ?_
    · filter_upwards [hmono] with ω hω
      exact fun i j hij => ENNReal.ofReal_le_ofReal (sub_le_sub_right (hω hij) _)
    · filter_upwards [hglim] with ω hω
      exact (ENNReal.continuous_ofReal.tendsto _).comp hω
  have hval : ∀ n, ∫⁻ ω, ENNReal.ofReal (ψ n ω) ∂P =
      ENNReal.ofReal ((∫ ω, φ n ω ∂P) - ∫ ω, φ 0 ω ∂P) := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hψint n) (hψnn n),
      integral_sub (hint n) (hint 0)]
  have heq := tendsto_nhds_unique hmct (by
    simp_rw [hval]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hE.sub_const _))
  have hgint : Integrable (fun ω => f ω - φ 0 ω) P :=
    ⟨hgmeas, (hasFiniteIntegral_iff_ofReal hgnn).2 (heq ▸ ENNReal.ofReal_lt_top)⟩
  have hfint : Integrable f P := by
    refine (hgint.add (hint 0)).congr (Eventually.of_forall fun ω => ?_)
    simp
  refine ⟨hfint, ?_⟩
  have hg : ∫ ω, (f ω - φ 0 ω) ∂P = e - ∫ ω, φ 0 ω ∂P := by
    rw [integral_eq_lintegral_of_nonneg_ae hgnn hgmeas, heq, ENNReal.toReal_ofReal (by
      refine sub_nonneg.2 (ge_of_tendsto' hE fun n => ?_)
      exact integral_mono_ae (hint 0) (hint n) (by
        filter_upwards [hmono] with ω hω
        exact hω (Nat.zero_le n)))]
  rw [integral_sub hfint (hint 0)] at hg
  linarith

/-- The antitone version. -/
theorem integrable_integral_eq_of_antitone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℕ → Ω → ℝ} {f : Ω → ℝ} {e : ℝ} (hint : ∀ n, Integrable (φ n) P)
    (hanti : ∀ᵐ ω ∂P, Antitone (φ · ω))
    (hlim : ∀ᵐ ω ∂P, Tendsto (φ · ω) atTop (𝓝 (f ω)))
    (hE : Tendsto (fun n => ∫ ω, φ n ω ∂P) atTop (𝓝 e)) :
    Integrable f P ∧ ∫ ω, f ω ∂P = e := by
  have h := integrable_integral_eq_of_monotone (φ := fun n ω => -φ n ω) (f := fun ω => -f ω)
    (e := -e) (fun n => (hint n).neg)
    (by filter_upwards [hanti] with ω hω; exact fun i j hij => neg_le_neg (hω hij))
    (by filter_upwards [hlim] with ω hω; exact hω.neg)
    (by simpa [integral_neg] using hE.neg)
  refine ⟨by simpa using h.1.neg, ?_⟩
  have := h.2
  rw [integral_neg] at this
  linarith

/-! ### Finiteness of the total mass at charge `a < Q` -/

theorem totalMass_le_weighted_add {γ η : ℝ} (a : ℝ) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hηγ : η ≤ 2 / γ) (μ : Measure ℂ) :
    poleTotalMass γ a (2 / γ + η) (2 / γ - η) μ ≤
      weightedGmcBallMass γ μ a 0 1 + poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) μ := by
  rw [poleTotalMass_eq, poleTotalMass_eq,
    ← lintegral_add_compl _ (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).measurableSet]
  refine add_le_add ?_ ?_
  · unfold weightedGmcBallMass
    refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy => ?_
    have hy1 : ‖y‖ < 1 := by simpa using hy
    conv_lhs => lhs; equals ENNReal.rpow (ENNReal.ofReal ‖y‖) (-γ * a) =>
      have h1 : normPlus y = 1 := max_eq_left hy1.le
      simp [zeroTilt, h1, ENNReal.ofReal_one, ENNReal.rpow_eq_pow, neg_mul, ENNReal.rpow_neg,
        one_div, ENNReal.inv_rpow]
    rw [sub_zero]
    exact mul_le_of_le_one_right zero_le
      (poleWeight_le_one_of_norm_le_one hγ hη hηγ hy1.le)
  · refine (setLIntegral_mono' Metric.isOpen_ball.measurableSet.compl fun y hy => ?_).trans
      (setLIntegral_le_lintegral _ _)
    · rw [zeroTilt_of_one_le_norm γ a (by simpa using hy), zeroTilt_zero]

/-- The total mass at a charge `a < Q` is almost surely finite. -/
theorem ae_totalMass_lt_top_of_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {η δ : ℝ} (hW : TwoPoleWindow γ η δ)
    {a : ℝ} (ha : a < Q γ) :
    ∀ᵐ ω ∂P, poleTotalMass γ a (2 / γ + η) (2 / γ - η) (M ω) < ⊤ := by
  have hη := (window_eta_pos hW).le
  have hηγ := window_eta_le_two_div hγ hγ2 hW
  have hη2 : η < γ / 2 := by linarith [window_eta_lt_quarter hW]
  set p : ℝ := min (4 / γ ^ 2) (2 / γ * (Q γ - a)) / 2 with hp
  have hp0 : 0 < p := by
    rw [hp]
    have : 0 < 2 / γ * (Q γ - a) := mul_pos (by positivity) (by linarith)
    have : 0 < min (4 / γ ^ 2) (2 / γ * (Q γ - a)) := lt_min (by positivity) this
    linarith
  have hmom := (equatorGFF_GMC_weighted_local_moment_range P X hX γ hγ hγ2 M hM a ha p hp0 0 1
    one_pos).2 (by
      linarith)
  have hmeas : AEMeasurable (fun ω => weightedGmcBallMass γ (M ω) a 0 1 ^ p) P :=
    (gmc_weighted_mass_aemeasurable P X hX γ hγ hγ2 M hM a 0 1).pow_const _
  have hwfin : ∀ᵐ ω ∂P, weightedGmcBallMass γ (M ω) a 0 1 < ⊤ := by
    filter_upwards [ae_lt_top' hmeas (by finiteness)] with ω hω
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos hp0] at hω
    exact lt_irrefl _ hω
  filter_upwards [hwfin, ae_totalMass_lt_top P X hX γ hγ hγ2 M hM hη hη2] with ω h1 h2
  exact (totalMass_le_weighted_add a hγ hη hηγ _).trans_lt (ENNReal.add_lt_top.2 ⟨h1, h2⟩)

/-! ### Identification of the real limit -/

/-- **The real limit of the cutoff family is the pole-subtracted observable.** -/
theorem cutoff_real_limit_eq_observable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : IsCircleAverage P X Xc) {η δ : ℝ} (hW : TwoPoleWindow γ η δ) {x : ℝ}
    (hx₁ : -2 * η - δ < x) (hx₂ : x < 1 / γ) {e : ℂ}
    (hlim : Tendsto (fun n : ℕ => poleSubtractedCutoff P Xc M γ η n (x : ℂ)) atTop (𝓝 e)) :
    e = (poleSubtractedObservable P M γ η x : ℂ) := by
  set w : ℝ := 1 - x / γ with hw
  set E : ℕ → ℝ := fun n => ∫ ω, ((cutoffTiltedMass γ η x n (M ω)).toReal ^ w -
    (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ w) ∂P with hEdef
  have hF : ∀ n : ℕ, poleSubtractedCutoff P Xc M γ η n (x : ℂ) = (E n : ℂ) := fun n => by
    rw [poleSubtractedCutoff_eq_cutoffFamily,
      cutoffFamily_ofReal P X hX γ hγ hγ2 M hM Xc hXc hW (le_refl n) hx₁]
  simp_rw [hF] at hlim
  have hE : Tendsto E atTop (𝓝 e.re) := by
    have h := (Complex.continuous_re.tendsto e).comp hlim
    simpa [Function.comp_def] using h
  have hxQ : x < Q γ := by
    have : 1 / γ < Q γ := by
      rw [Q]
      have : 1 / γ < 2 / γ := by
        rw [div_lt_div_iff_of_pos_right hγ]
        norm_num
      linarith [half_pos hγ]
    linarith
  have hgood := ae_cutoffGood P X hX γ hγ hγ2 M hM hW
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => (cutoffTiltedMass γ η x n (M ω)).toReal ^ w -
      (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ w) atTop
      (𝓝 ((poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ w -
        (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ w)) := by
    filter_upwards [hgood, (ae_totalMass_lt_top_of_lt P X hX γ hγ hγ2 M hM hW hxQ)] with ω hω hT
    exact (((ENNReal.tendsto_toReal hT.ne).comp (tendsto_cutoffTiltedMass γ η x _ hω.2.2)).rpow_const (Or.inl (ENNReal.toReal_pos (hω.1.trans_le ((localMass_le_cutoffTiltedMass γ η x 0 _).trans
      (cutoffTiltedMass_le_totalMass γ η x 0 _))).ne' hT.ne).ne')).sub_const _
  have hint : ∀ n, Integrable (fun ω => (cutoffTiltedMass γ η x n (M ω)).toReal ^ w -
      (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ w) P :=
    fun n => by
        refine (integrable_circleTilt P X hX γ hγ hγ2 M hM Xc hXc x n
          (measurable_realCutoffFunctional γ η x n)
          (integrable_cutoffReal P X hX γ hγ hγ2 M hM Xc hXc hW (le_refl n) hx₁)).congr (Eventually.of_forall fun ω => ?_)
        exact realCutoffFunctional_withDensity γ η x (le_refl n) _
  have hmonoT : ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≤ j →
      0 < (cutoffTiltedMass γ η x i (M ω)).toReal ∧
        (cutoffTiltedMass γ η x i (M ω)).toReal ≤ (cutoffTiltedMass γ η x j (M ω)).toReal := by
    filter_upwards [hgood] with ω hω i j hij
    refine ⟨ENNReal.toReal_pos (hω.1.trans_le (localMass_le_cutoffTiltedMass γ η x i _)).ne'
      (hω.cutoffTiltedMass_lt_top hγ x i).ne, ?_⟩
    exact ENNReal.toReal_mono (hω.cutoffTiltedMass_lt_top hγ x j).ne
      (monotone_cutoffTiltedMass γ η x (M ω) hij)
  apply Complex.ext
  · rw [Complex.ofReal_re, poleSubtractedObservable]
    symm
    rcases le_or_gt 0 w with hw0 | hw0
    · refine (integrable_integral_eq_of_monotone hint ?_ hconv hE).2
      filter_upwards [hmonoT] with ω hω i j hij
      exact sub_le_sub_right (Real.rpow_le_rpow (hω i j hij).1.le (hω i j hij).2 hw0) _
    · refine (integrable_integral_eq_of_antitone hint ?_ hconv hE).2
      filter_upwards [hmonoT] with ω hω i j hij
      exact sub_le_sub_right (Real.rpow_le_rpow_of_nonpos (hω i j hij).1 (hω i j hij).2
        hw0.le) _
  · rw [Complex.ofReal_im]
    have h := (Complex.continuous_im.tendsto e).comp hlim
    simp only [Function.comp_def, Complex.ofReal_im] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# The pole-subtracted observable extends holomorphically

This is [KRV, Lemma 10.3], with a conjugate-Hölder allocation of the mixed moments on the full
window. Around each point `x₀` of the interval `(-2η - δ, 1/γ)` the Cauchy estimate of the cutoff
family holds uniformly on a rectangle `|Re z - x₀| < ρ`, `|Im z| < h`, with `h² ≤ κ/2` so that the
Gaussian growth `e^{(n+1)(Im z)²/2}` is beaten by the decay `e^{-κn}`. The union `V` of these
rectangles is open and contains the interval; the cutoff family converges geometrically, hence
locally uniformly, on `V` to a holomorphic `F`, which at real points is the pole-subtracted
observable. On a compact subset of `V` finitely many rectangles give one exponential rate.
-/

/-- **Cauchy bounds on a rectangle** around a point of the interval. -/
theorem exists_rectangle_cauchy_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : IsCircleAverage P X Xc) {η δ : ℝ} (hW : TwoPoleWindow γ η δ)
    (x₀ : Ioo (-2 * η - δ) (1 / γ)) :
    ∃ ρ h K κ : ℝ, 0 < ρ ∧ 0 < h ∧ 0 ≤ K ∧ 0 < κ ∧ -2 * η - δ < (x₀ : ℝ) - ρ ∧
      (x₀ : ℝ) + ρ < 1 / γ ∧ ∀ z : ℂ, |z.re - x₀| < ρ → |z.im| < h → ∀ n : ℕ,
        ‖poleSubtractedCutoff P Xc M γ η (n + 1) z -
            poleSubtractedCutoff P Xc M γ η n z‖ ≤ K * Real.exp (-κ * n) := by
  obtain ⟨x, hx1, hx2⟩ := x₀
  set ρ : ℝ := min (x - (-2 * η - δ)) (1 / γ - x) / 2 with hρ
  have hlo : -2 * η - δ < x - ρ := by
    have : ρ ≤ (x - (-2 * η - δ)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hhi : x + ρ < 1 / γ := by
    have : ρ ≤ (1 / γ - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  obtain ⟨C, κ, hC, hκ, hb⟩ :=
    exists_cutoff_cauchy_bound P X hX γ hγ hγ2 M hM Xc hXc hW hlo hhi
  set h : ℝ := min 1 (κ / 2) with hh
  set W : ℝ := 1 + (|x| + ρ + 1) / γ with hWdef
  refine ⟨ρ, h, W * C * Real.exp (κ / 4), 3 * κ / 4, (by
    rw [hρ]
    have : 0 < min (x - (-2 * η - δ)) (1 / γ - x) := lt_min (by linarith) (by linarith)
    linarith), lt_min one_pos (by linarith),
    by positivity, by linarith, hlo, hhi, fun z hzre hzim n => ?_⟩
  refine (hb z (by
    rw [abs_lt] at hzre
    constructor <;> linarith) n).trans ?_
  have him1 := hzim.le.trans (min_le_left _ _)
  have himsq : z.im ^ 2 ≤ κ / 2 := by
    rw [← sq_abs, sq _]
    refine le_of_le_of_eq (mul_le_mul him1 (hzim.le.trans (min_le_right _ _)) (abs_nonneg _) zero_le_one) ?_
    exact one_mul _
  have hexp : Real.exp ((n + 1 : ℕ) * z.im ^ 2 / 2) ≤
      Real.exp (κ / 4) * Real.exp (κ / 4 * n) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hn : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left himsq hn
    push_cast at this ⊢
    nlinarith
  have hnorm : ‖1 - z / γ‖ ≤ W := by
    have hzn : ‖z‖ ≤ |x| + ρ + 1 := by
      have hre : |z.re| ≤ |x| + ρ := by
        have := abs_sub_abs_le_abs_sub z.re x
        rw [abs_lt] at hzre
        rw [abs_le]
        constructor <;> cases abs_cases x <;> cases abs_cases z.re <;> linarith
      linarith [Complex.norm_le_abs_re_add_abs_im z]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ, hWdef]
    gcongr
  refine le_of_le_of_eq (b := (Real.exp (κ / 4) * Real.exp (κ / 4 * n)) * W * (C * Real.exp (-κ * n))) ?_ ?_
  · gcongr
  conv_rhs => arg 2; equals Real.exp (κ / 4 * n) * Real.exp (-κ * n) =>
    rw [← Real.exp_add]
    ring_nf
  ring

/-- After subtracting the two local masses, the real observable of [KRV, Lemma 10.3] extends
holomorphically to a neighborhood of the entire interval of that lemma. The last conjunct records
the compact-uniform Cauchy decay of the limit-chaos analytic approximants; the corrected Markov
threshold (erratum K4, see docs/ERRATA-AND-DEVIATIONS.md) is part of this assertion. -/
theorem poleSubtractedObservable_holomorphic
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ η δ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (hM : IsGMCOf P X γ M) (hWindow : TwoPoleWindow γ η δ) :
    ∃ V : Set ℂ, IsOpen V ∧
      (∀ x : ℝ, -2 * η - δ < x ∧ x < 1 / γ → (x : ℂ) ∈ V) ∧
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F V ∧
        (∀ x : ℝ, -2 * η - δ < x ∧ x < 1 / γ →
          F (x : ℂ) =
            (poleSubtractedObservable P M γ η x : ℂ)) ∧
        (∀ n : ℕ, DifferentiableOn ℂ
          (poleSubtractedCutoff P Xc M γ η n) V) ∧
        TendstoLocallyUniformlyOn (poleSubtractedCutoff P Xc M γ η) F atTop V ∧
          ∀ K : Set ℂ, IsCompact K → K ⊆ V →
            ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
              ∀ n : ℕ, ∀ z ∈ K,
                ‖poleSubtractedCutoff P Xc M γ η (n + 1) z -
                    poleSubtractedCutoff P Xc M γ η n z‖ ≤
                  C * Real.exp (-κ * n) := by
  set F : ℕ → ℂ → ℂ := poleSubtractedCutoff P Xc M γ η with hFdef
  choose ρ hgt Kb κ hρ hhgt hKb hκ hlo _ hbound using (fun x₀ : Ioo (-2 * η - δ) (1 / γ) =>
    exists_rectangle_cauchy_bound P X hX γ hγ hγ2 M hM Xc hXc hWindow x₀)
  set R : Ioo (-2 * η - δ) (1 / γ) → Set ℂ :=
    fun x₀ => {z : ℂ | |z.re - x₀| < ρ x₀ ∧ |z.im| < hgt x₀} with hRdef
  have hRopen : ∀ x₀, IsOpen (R x₀) := fun x₀ =>
    (isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const))
      continuous_const).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im)
        continuous_const)
  set V : Set ℂ := ⋃ x₀, R x₀ with hVdef
  have hVopen := isOpen_iUnion hRopen
  have hmemR : ∀ x : ℝ, ∀ hx : -2 * η - δ < x ∧ x < 1 / γ, (x : ℂ) ∈ R ⟨x, hx⟩ :=
    fun x hx => by
      simp only [hRdef, mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im, sub_self,
        abs_zero]
      grind
  have hr1 : ∀ x₀, Real.exp (-κ x₀) < 1 := fun x₀ =>
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (hκ x₀))
  have hgeom : ∀ x₀, ∀ z ∈ R x₀, ∀ n : ℕ,
      dist (F n z) (F (n + 1) z) ≤ Kb x₀ * Real.exp (-κ x₀) ^ n := by
    intro x₀ z hz n
    rw [dist_comm, dist_eq_norm, ← Real.exp_nat_mul, mul_comm (n : ℝ)]
    exact hbound x₀ z hz.1 hz.2 n
  have hconv : ∀ z ∈ V, ∃ L, Tendsto (F · z) atTop (𝓝 L) := by
    intro z hz
    obtain ⟨x₀, hz⟩ := mem_iUnion.1 hz
    exact cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric _ _ (hr1 x₀) (hgeom x₀ z hz))
  set Flim : ℂ → ℂ := fun z => limUnder atTop (F · z) with hFlim
  have hlim : ∀ z ∈ V, Tendsto (F · z) atTop (𝓝 (Flim z)) := fun z hz =>
    tendsto_nhds_limUnder (hconv z hz)
  have hFdiff : ∀ n, DifferentiableOn ℂ (F n) V := fun n => by
    have h1 := (differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hWindow
      (le_refl n)).1
    rw [← poleSubtractedCutoff_eq_cutoffFamily] at h1
    exact h1.mono (by
      intro z hz
      obtain ⟨x₀, hz⟩ := mem_iUnion.1 hz
      have h1 := hz.1
      rw [abs_lt] at h1
      change -2 * η - δ < z.re
      linarith [hlo x₀])
  have hTLU : TendstoLocallyUniformlyOn F Flim atTop V := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨x₀, hzR⟩ := mem_iUnion.1 hz
    refine ⟨R x₀, mem_nhdsWithin_of_mem_nhds ((hRopen x₀).mem_nhds hzR), ?_⟩
    have htend : Tendsto (fun n : ℕ => Kb x₀ * Real.exp (-κ x₀) ^ n /
        (1 - Real.exp (-κ x₀))) atTop (𝓝 0) := by
      have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (hr1 x₀)).const_mul (Kb x₀)).div_const (1 - Real.exp (-κ x₀))
      simpa using h1
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with n hn y hy
    rw [dist_comm]
    exact ((fun x₀ z hz => dist_le_of_le_geometric_of_tendsto _ _ (hr1 x₀) (hgeom x₀ z hz)
        (hlim z (mem_iUnion.2 ⟨x₀, hz⟩))) x₀ y hy n).trans_lt hn
  refine ⟨V, hVopen, fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hmemR x hx⟩, Flim,
    hTLU.differentiableOn (Eventually.of_forall hFdiff) hVopen, ?_, hFdiff, hTLU, ?_⟩
  · intro x hx
    exact cutoff_real_limit_eq_observable P X hX γ hγ hγ2 M hM Xc hXc hWindow hx.1 hx.2
      (hlim x (mem_iUnion.2 ⟨⟨x, hx⟩, hmemR x hx⟩))
  · intro Kc hKc hKV
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover R hRopen hKV
    have hsum : 0 ≤ ∑ i ∈ t, 1 / κ i :=
      Finset.sum_nonneg fun i _ => (one_div_pos.2 (hκ i)).le
    refine ⟨∑ i ∈ t, Kb i, 1 / (1 + ∑ i ∈ t, 1 / κ i),
      Finset.sum_nonneg fun i _ => hKb i, one_div_pos.2 (by linarith), fun n z hz => ?_⟩
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
    have hκmin : 1 / (1 + ∑ j ∈ t, 1 / κ j) ≤ κ i := by
      have h1 :=
        Finset.single_le_sum (fun j _ => (one_div_pos.2 (hκ j)).le) hi
      rw [div_le_iff₀ (by linarith)]
      have h2 := mul_one_div_cancel (hκ i).ne'
      nlinarith [hκ i]
    refine le_trans (hbound i z hzi.1 hzi.2 n) ?_
    apply mul_le_mul (Finset.single_le_sum (fun j _ => hKb j) hi) _ (Real.exp_pos _).le
      (Finset.sum_nonneg fun j _ => hKb j)
    gcongr

end DOZZ.Proofs
