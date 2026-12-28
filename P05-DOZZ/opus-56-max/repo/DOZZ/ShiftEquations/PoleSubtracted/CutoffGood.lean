module

public import DOZZ.ShiftEquations.Strip.CoulombBounds
public import DOZZ.ShiftEquations.PoleSubtracted.CutoffIncrements
public import DOZZ.ShiftEquations.PoleSubtracted.Tilt
import DOZZ.ShiftEquations.Strip.SmallPower
import DOZZ.GMC.Moments.WeightedCutoffSubunit
import DOZZ.GMC.SharpMoments.LimitWeightedFatou
import DOZZ.GMC.SharpMoments.MomentRange
import DOZZ.GMC.SharpMoments.SeibergMoment
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.ShiftEquations.PoleSubtracted.MassBounds
import DOZZ.ShiftEquations.PoleSubtracted.Masses
import DOZZ.ShiftEquations.PoleSubtracted.MomentBounds
import DOZZ.ShiftEquations.Strip.Representative
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
import Mathlib.Analysis.MeanInequalitiesPow
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.SharpMoments.SeibergPieces

@[expose] public noncomputable section

section

open MeasureTheory Filter Topology Set

open scoped ENNReal NNReal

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
  filter_upwards [ show ∀ᵐ ω ∂P, 0 < poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) by
      filter_upwards [ae_lt_top' ((aemeasurable_measure_functional hX hγ hγ2 hM (measurable_poleLocalMass γ η)).pow_const _) (lintegral_localMass_rpow_neg_lt_top hX hγ hγ2 hM hη (window_eta_le_two_div hγ hγ2 hW) one_pos).ne] with ω hω
      rw [pos_iff_ne_zero]
      intro h0
      simp_all ,
    ae_totalMass_lt_top hX hγ hγ2 hM hη (by linarith [window_eta_lt_quarter hW]),
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0] with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem baseMassReal_eq (M : Ω → Measure ℂ) (γ η : ℝ) (n : ℕ) (ω : Ω) :
    baseMassReal M γ η n ω = (cutoffTiltedMass γ η 0 n (M ω)).toReal := by
  rw [baseMassReal, show ∀ (M : Ω → Measure ℂ) (γ η : ℝ) (n : ℕ) (ω : Ω), poleCutoffBaseMass M γ η n ω = cutoffTiltedMass γ η 0 n (M ω) by
      intro M γ η n ω
      unfold poleCutoffBaseMass cutoffTiltedMass
      rw [← lintegral_indicator (measurableSet_cutoffRegion n)]
      refine lintegral_congr fun x => ?_
      by_cases hx : Real.exp (-(n : ℝ)) ≤ ‖x‖
      · grind [cutoffRegion, poleWeight, Set.indicator_of_mem, zeroTilt_zero]
      · have hx' : x ∉ cutoffRegion n := hx
        simp_all]

namespace CutoffGood

variable {M : Ω → Measure ℂ} {γ η : ℝ} {ω : Ω}

omit [MeasurableSpace Ω] in
theorem cutoffTiltedMass_lt_top (h : CutoffGood M γ η ω) (hγ : 0 < γ) (a : ℝ) (n : ℕ) :
    cutoffTiltedMass γ η a n (M ω) < ⊤ :=
  (cutoffTiltedMass_le_exp_mul_totalMass_zero  hγ n _).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2.1)

omit [MeasurableSpace Ω] in
theorem localMass_lt_top (h : CutoffGood M γ η ω) :
    poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) < ⊤ :=
  (localMass_le_totalMass   _).trans_lt h.2.1

omit [MeasurableSpace Ω] in
theorem localMassReal_pos (h : CutoffGood M γ η ω) : 0 < localMassReal M γ η ω :=
  ENNReal.toReal_pos h.1.ne' h.localMass_lt_top.ne

theorem localMassReal_le (h : CutoffGood M γ η ω) (hγ : 0 < γ) (n : ℕ) :
    localMassReal M γ η ω ≤ baseMassReal M γ η n ω := by
  rw [baseMassReal_eq]
  exact ENNReal.toReal_mono (h.cutoffTiltedMass_lt_top hγ ..).ne
    (localMass_le_cutoffTiltedMass ..)

theorem baseMassReal_le_succ (h : CutoffGood M γ η ω) (hγ : 0 < γ) (n : ℕ) :
    baseMassReal M γ η n ω ≤ baseMassReal M γ η (n + 1) ω := by
  rw [baseMassReal_eq, baseMassReal_eq]
  exact ENNReal.toReal_mono (h.cutoffTiltedMass_lt_top hγ ..).ne
    (monotone_cutoffTiltedMass γ η 0 _ (Nat.le_succ n))

end CutoffGood

/-- The real form of `(T - L)(T^s + L^s)`. -/
theorem ofReal_sub_mul_rpow_add_rpow {T L : ℝ≥0∞} (hL : 0 < L) (hLT : L ≤ T) (hT : T ≠ ⊤)
    (s : ℝ) :
    ENNReal.ofReal ((T.toReal - L.toReal) * (T.toReal ^ s + L.toReal ^ s)) =
      (T - L) * (T ^ s + L ^ s) := by
  have hL'  := ne_top_of_le_ne_top hT hLT
  rw [ENNReal.ofReal_mul (sub_nonneg.2 (ENNReal.toReal_mono hT hLT)),
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hT,
    ENNReal.ofReal_toReal hL', ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos (hL.trans_le hLT).ne' hT), ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hL.ne' hL'),
    ENNReal.ofReal_toReal hT, ENNReal.ofReal_toReal hL']

theorem measurable_circleAverage_origin {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hXc : IsCircleAverage P X Xc) (m : ℕ) : Measurable fun ω => Xc ω 0 m :=
  (hXc.1 m).comp (measurable_id.prodMk measurable_const)

theorem aemeasurable_baseMassReal (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (η : ℝ)
    (n : ℕ) : AEMeasurable (baseMassReal M γ η n) P := (aemeasurable_measure_functional hX hγ hγ2 hM (measurable_cutoffTiltedMass γ η 0 n)).ennreal_toReal.congr (Eventually.of_forall fun ω => (baseMassReal_eq M γ η n ω).symm)

theorem aemeasurable_localMassReal (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (η : ℝ) :
    AEMeasurable (localMassReal M γ η) P :=
  (aemeasurable_measure_functional hX hγ hγ2 hM (measurable_poleLocalMass γ η)).ennreal_toReal

/-- The functional `(T_{0,n} - R₁)(T_{0,n}^s + R₁^s)` of a measure, in real form. -/
def dominationFunctional (γ η s : ℝ) (n : ℕ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (((cutoffTiltedMass γ η 0 n μ).toReal -
      (poleLocalMass γ (2 / γ + η) (2 / γ - η) μ).toReal) *
    ((cutoffTiltedMass γ η 0 n μ).toReal ^ s +
      (poleLocalMass γ (2 / γ + η) (2 / γ - η) μ).toReal ^ s))

/-- **Integrability of the cutoff domination**: for `a > -2η - δ` and `n ≤ m`. -/
theorem integrable_cutoffDomination (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) {a : ℝ} (ha : -2 * η - δ < a) {m n : ℕ} (hnm : n ≤ m) :
    Integrable (fun ω => (baseMassReal M γ η n ω - localMassReal M γ η ω) *
      cutoffWeight γ (Xc ω 0 m) (baseMassReal M γ η n ω) (localMassReal M γ η ω) a) P := by
  have hB := aemeasurable_baseMassReal P X hX γ hγ hγ2 M hM η n
  have hL := aemeasurable_localMassReal P X hX γ hγ hγ2 M hM η
  have hXm : AEMeasurable _ P :=
    (measurable_circleAverage_origin hXc m).aemeasurable
  have hgood := ae_cutoffGood P X hX γ hγ hγ2 M hM hW
  refine ⟨(show AEMeasurable _ P by
      unfold cutoffWeight
      fun_prop).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (by
      filter_upwards [hgood] with ω hω
      have hLr := hω.localMassReal_pos
      have hBr := hLr.trans_le (hω.localMassReal_le hγ n)
      exact mul_nonneg (sub_nonneg.2 (hω.localMassReal_le hγ n))
        (mul_nonneg (by positivity) (by positivity)))]
  -- the tilt
  have hfac ω : ENNReal.ofReal ((baseMassReal M γ η n ω - localMassReal M γ η ω) *
      cutoffWeight γ (Xc ω 0 m) (baseMassReal M γ η n ω) (localMassReal M γ η ω) a) =
      ENNReal.ofReal (Real.exp (m * a ^ 2 / 2)) *
        (ENNReal.ofReal (Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2)) *
          dominationFunctional γ η (-a / γ) n (M ω)) := by
    rw [dominationFunctional, ← baseMassReal_eq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold cutoffWeight localMassReal
    have he : Real.exp (a * Xc ω 0 m) =
        Real.exp (m * a ^ 2 / 2) * Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2) := by
      rw [← Real.exp_add]
      simp
    grind
  simp_rw [hfac]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_circleTilt m hX hγ hγ2 hM hXc a (by
      have hT := (measurable_cutoffTiltedMass γ η 0 n).ennreal_toReal
      have hL := (measurable_poleLocalMass γ η).ennreal_toReal
      apply ENNReal.measurable_ofReal.comp <;> fun_prop)]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hae : ∀ᵐ ω ∂P, dominationFunctional γ η (-a / γ) n
      ((M ω).withDensity (circleTiltDensity γ a m)) =
      (cutoffTiltedMass γ η a n (M ω) - poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)) *
        (cutoffTiltedMass γ η a n (M ω) ^ (-a / γ) +
          poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ (-a / γ)) := by
    filter_upwards [hgood] with ω hω
    rw [dominationFunctional, cutoffTiltedMass_withDensity γ η _ a hnm,
      poleLocalMass_withDensity]
    exact ofReal_sub_mul_rpow_add_rpow hω.1 (localMass_le_cutoffTiltedMass ..)
      (hω.cutoffTiltedMass_lt_top hγ ..).ne _
  rw [lintegral_congr_ae hae]
  have _ := hX.1
  have hη := (window_eta_pos hW).le
  have hηγ := window_eta_le_two_div hγ hγ2 hW
  have hκ : 1 < 4 / γ ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hUmeas  :=
    aemeasurable_measure_functional hX hγ hγ2 hM (Measure.measurable_coe MeasurableSet.univ)
  have hreg ω : cutoffTiltedMass γ η a n (M ω) -
      poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ≤
      81 * ENNReal.ofReal (Real.exp (γ * max a 0 * n)) * M ω univ := by
    rw [tsub_le_iff_left, cutoffTiltedMass_eq_localMass_add ..]
    exact add_le_add le_rfl (by
        refine (setLIntegral_mul_le_aux _
        ((measurableSet_cutoffRegion n).diff measurableSet_poleBalls)
        (fun x hx => zeroTilt_le_exp_max (a := a) hγ _ hx.1)
        fun x hx => (show poleWeight .. ≤ 81 by
            have h1 : 1 ≤ ‖x - 2‖ := by
              by_contra h
              exact hx.2 (Or.inl (mem_ball_two_iff.mpr (not_le.mp h)))
            have h2 : 1 ≤ ‖x + 2‖ := by
              by_contra h
              exact hx.2 (Or.inr (mem_ball_neg_two_iff.mpr (not_le.mp h)))
            have hγη := mul_le_two _ _ hγ hηγ
            have hγη0 : 0 ≤ γ * η := mul_nonneg hγ.le hη
            unfold poleWeight
            simp only [ENNReal.rpow_eq_pow, exponent_add _ _ hγ, exponent_sub _ _ hγ]
            exact ((mul_le_mul' (ENNReal.rpow_le_rpow (ratio_le_three (by linarith) (max_le (by linarith) (by linarith [(show ‖x‖ ≤ ‖x - 2‖ + 2 by
                                                                                                                  have h := norm_add_le (x - 2) 2
                                                                                                                  simp_all)]))) (by linarith))
          (ENNReal.rpow_le_rpow (ratio_le_three (by linarith) (max_le (by linarith) (by linarith [(show ‖x‖ ≤ ‖x + 2‖ + 2 by
                                                                                            have h := norm_sub_le (x + 2) 2
                                                                                            simp_all)]))) (by linarith))).trans_eq (ENNReal.rpow_add _ _ (by norm_num) (by norm_num)).symm).trans_eq (by norm_num))).trans ?_
        grind [mul_comm, mul_le_mul', measure_mono])
  rcases le_or_gt a 0 with ha0 | ha0
  · -- a nonpositive charge: positive powers of the total mass at zero charge
    set s : ℝ := -a / γ with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hγ.le
    obtain ⟨r, hr1, hr4, hrs⟩ := exists_holder_exponent hs0 hκ (by
        have : 1 / (4 / γ ^ 2) = γ ^ 2 / 4 := by field_simp
        rw [this]
        refine lt_of_le_of_lt ?_ (window_holder_room hγ hγ2 hW)
        rw [hs, div_le_div_iff_of_pos_right hγ]
        linarith)
    have hpt ω : (cutoffTiltedMass γ η a n (M ω) -
          poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)) *
        (cutoffTiltedMass γ η a n (M ω) ^ s +
          poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ s) ≤
        162 * (M ω univ * poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) ^ s) := by
      have h2  :=
        ENNReal.rpow_le_rpow (localMass_le_totalMass (γ := γ) (η := η) (M ω)) hs0
      have h3 := hreg ω
      rw [max_eq_right ha0, mul_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] at h3
      exact (mul_le_mul' h3 (add_le_add (ENNReal.rpow_le_rpow (cutoffTiltedMass_le_totalMass_zero hγ n _ ha0) hs0) h2)).trans_eq (by ring)
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_const_mul' _ _ (by simp)]
    refine ENNReal.mul_lt_top (by simp) ?_
    refine lintegral_mul_lt_top_of_holder hr1 hUmeas ((aemeasurable_measure_functional hX hγ hγ2 hM (measurable_poleTotalMass γ η 0)).pow_const _) (lintegral_mass_univ_rpow_lt_top hX hγ hγ2 hM (by linarith) hr4) ?_
    simp_rw [← ENNReal.rpow_mul]
    rcases eq_or_lt_of_le hs0 with hs00 | hs00
    · simp [← hs00]
    · exact lintegral_totalMass_rpow_lt_top hX hγ hγ2 hM hη (by positivity) hrs
  · -- a positive charge: negative powers of the local mass
    set s : ℝ := -a / γ with hs
    have hs0 : s < 0 := div_neg_of_neg_of_pos (by linarith) hγ
    set r : ℝ := (1 + 4 / γ ^ 2) / 2 with hrdef
    have hpt ω : (cutoffTiltedMass .. -
          poleLocalMass ..) *
        (cutoffTiltedMass γ η a n _ ^ s +
          poleLocalMass .. ^ s) ≤
         162 * ENNReal.ofReal _  *
          (M ω univ * poleLocalMass γ _ _ (M ω) ^ s) := (mul_le_mul' (hreg ω) (add_le_add (ennreal_rpow_antitone_of_nonpos (localMass_le_cutoffTiltedMass ..) hs0.le) le_rfl)).trans_eq (by ring)
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) ?_
    refine lintegral_mul_lt_top_of_holder (by linarith) hUmeas ((aemeasurable_measure_functional hX hγ hγ2 hM (measurable_poleLocalMass ..)).pow_const _) (lintegral_mass_univ_rpow_lt_top hX hγ hγ2 hM (by linarith) (by linarith)) ?_
    simp_rw [← ENNReal.rpow_mul]
    have hq : 0 < -(s * (r / (r - 1))) := by
      have : 0 < r / (r - 1) := div_pos (by linarith) (by linarith)
      nlinarith
    have h := lintegral_localMass_rpow_neg_lt_top hX hγ hγ2 hM hη hηγ hq
    grind

end DOZZ.Proofs

end
