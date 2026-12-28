module

public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The two-pole weight `(|x|_+/|x-2|)^{γα₂} (|x|_+/|x+2|)^{γα₃}`. -/
def poleWeight (γ η : ℝ) (x : ℂ) : ℝ≥0∞ :=
  ENNReal.rpow (ENNReal.ofReal (normPlus x) / ENNReal.ofReal ‖x - (2 : ℂ)‖) (γ * (2 / γ + η)) *
    ENNReal.rpow (ENNReal.ofReal (normPlus x) / ENNReal.ofReal ‖x + (2 : ℂ)‖) (γ * (2 / γ - η))

/-- The zero tilt `(|x|_+/|x|)^{γ a}`. -/
def zeroTilt (γ a : ℝ) (x : ℂ) : ℝ≥0∞ :=
  ENNReal.rpow (ENNReal.ofReal (normPlus x) / ENNReal.ofReal ‖x‖) (γ * a)

/-- The cutoff region `C_n = {|x| ≥ e^{-n}}`. -/
def cutoffRegion (n : ℕ) : Set ℂ := {x | Real.exp (-(n : ℝ)) ≤ ‖x‖}

/-- The two unit balls around the poles. -/
def poleBalls : Set ℂ := Metric.ball (2 : ℂ) 1 ∪ Metric.ball (-2 : ℂ) 1

/-- The cutoff tilted mass `T_{a,n} = ∫_{C_n} (|x|_+/|x|)^{γa} w(x) μ(dx)`. -/
def cutoffTiltedMass (γ η a : ℝ) (n : ℕ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x in cutoffRegion n, zeroTilt γ a x * poleWeight γ η x ∂μ

/-- The density of the Cameron–Martin tilt by `a X_m(0)`:
`exp (γ a (log |x|_+ - log max(e^{-m}, |x|)))`. -/
def circleTiltDensity (γ a : ℝ) (m : ℕ) (x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ * (a * (Real.log (normPlus x) -
    Real.log (max (Real.exp (-(m : ℝ))) ‖x‖)))))

theorem measurable_setLIntegral_measure {s : Set ℂ} (hs : MeasurableSet s)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun μ : Measure ℂ => ∫⁻ x in s, f x ∂μ := by
  rw [show (fun μ  => ∫⁻ x in s, f x ∂μ) =
      fun μ  => ∫⁻ x, s.indicator f x ∂μ by simp_all]
  fun_prop

variable (γ : ℝ) {t : ℝ} {x : ℂ} {u : ℝ} (η : ℝ) (n : ℕ) (a : ℝ) {r : ℝ} (hγ : 0 < γ) {m : ℕ}
  {μ : Measure ℂ}

theorem measurable_poleWeight : Measurable (poleWeight γ η) := by
  have h := measurable_normPlus
  unfold poleWeight
  simp only [ENNReal.rpow_eq_pow]
  fun_prop

theorem measurable_zeroTilt : Measurable (zeroTilt γ a) := by
  have h := measurable_normPlus
  unfold zeroTilt
  simp only [ENNReal.rpow_eq_pow]
  fun_prop

theorem measurable_circleTiltDensity :
    Measurable (circleTiltDensity γ a m) := by
  have h := measurable_normPlus
  unfold circleTiltDensity
  fun_prop

theorem measurableSet_cutoffRegion : MeasurableSet (cutoffRegion n) :=
  (isClosed_le continuous_const continuous_norm).measurableSet

theorem measurableSet_poleBalls : MeasurableSet poleBalls :=
  Metric.isOpen_ball.measurableSet.union Metric.isOpen_ball.measurableSet

theorem measurable_cutoffTiltedMass (γ η a : ℝ) (n : ℕ) :
    Measurable fun μ  => cutoffTiltedMass γ η a n μ :=
  measurable_setLIntegral_measure (measurableSet_cutoffRegion n)
    ((measurable_zeroTilt γ a).mul (measurable_poleWeight γ η))

theorem measurable_poleLocalMass :
    Measurable fun μ  => poleLocalMass γ (2 / γ + η) (2 / γ - η) μ := Measure.measurable_lintegral
                                                                             (Measurable.ite measurableSet_poleBalls (measurable_poleWeight γ η) measurable_const)

theorem measurable_poleTotalMass :
    Measurable fun μ  => poleTotalMass γ a (2 / γ + η) (2 / γ - η) μ := by
  have h := measurable_normPlus
  refine Measure.measurable_lintegral ?_
  simp only [ENNReal.rpow_eq_pow]
  fun_prop

theorem mem_ball_two_iff :
    x ∈ Metric.ball 2 r ↔ ‖x - 2‖ < r := by
  rw [Metric.mem_ball, dist_eq_norm]

theorem mem_ball_neg_two_iff :
    x ∈ Metric.ball (-2) r ↔ ‖x + 2‖ < r := by
  simp [dist_eq_norm]

theorem two_le_norm_add_norm_sub : 2 ≤ ‖x‖ + ‖x - 2‖ := by
  have h := norm_sub_le x (x - 2)
  simp_all

theorem norm_add_le_norm_sub_add : ‖x + 2‖ ≤ ‖x - 2‖ + 4 := by
  have h := norm_add_le (x - 2) 4
  have e : x - 2 + 4 = x + 2 := by ring
  simp_all

theorem exp_neg_natCast_le_one : Real.exp (-n) ≤ 1 := by
  simp

theorem norm_pos_of_mem_cutoffRegion (hx : x ∈ cutoffRegion n) :
    0 < ‖x‖ :=
  lt_of_lt_of_le (Real.exp_pos _) hx

theorem one_lt_norm_of_mem_poleBalls (hx : x ∈ poleBalls) : 1 < ‖x‖ := by
  rcases hx with h | h
  · linarith [mem_ball_two_iff.mp h, two_le_norm_add_norm_sub (x := x)]
  · linarith [mem_ball_neg_two_iff.mp h,  by
        have h := norm_sub_le (x + 2) x
        rwa [add_sub_cancel_left, show ‖(2 : ℂ)‖ = 2 by simp, add_comm] at h ]

theorem cutoffRegion_mono : Monotone cutoffRegion := fun n m hnm x => (show Real.exp _ ≤ Real.exp _ by gcongr).trans

theorem zeroTilt_zero : zeroTilt γ 0 x = 1 := by
  unfold zeroTilt
  simp

theorem zeroTilt_of_one_le_norm (hx : 1 ≤ ‖x‖) : zeroTilt γ a x = 1 := by
  have h1 : normPlus x = _ := max_eq_right hx
  unfold zeroTilt
  rw [h1, ENNReal.div_self (by positivity) ENNReal.ofReal_ne_top, ENNReal.rpow_eq_pow, ENNReal.one_rpow]

theorem poleLocalMass_eq :
    poleLocalMass γ (2 / γ + η) (2 / γ - η) μ = ∫⁻ x in poleBalls, poleWeight γ η x ∂μ := by
  unfold poleLocalMass
  rw [← lintegral_indicator measurableSet_poleBalls]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ poleBalls
  · have hx' : x ∈ Metric.ball (2 : ℂ) 1 ∨ x ∈ Metric.ball (-2 : ℂ) 1 := hx
    rw [Set.indicator_of_mem hx, ite_eq_left hx']
    rfl
  · have hx' : ¬ (x ∈ Metric.ball (2 : ℂ) 1 ∨ x ∈ Metric.ball (-2 : ℂ) 1) := hx
    simp_all

theorem poleTotalMass_eq :
    poleTotalMass γ a (2 / γ + η) (2 / γ - η) μ =
      ∫⁻ x, zeroTilt γ a x * poleWeight γ η x ∂μ := by
  unfold poleTotalMass
  refine lintegral_congr fun x => ?_
  unfold zeroTilt poleWeight
  ring

theorem cutoffTiltedMass_eq_localMass_add :
    cutoffTiltedMass γ η a n μ = poleLocalMass γ (2 / γ + η) (2 / γ - η) μ +
      ∫⁻ x in cutoffRegion n \ poleBalls, zeroTilt γ a x * poleWeight γ η x ∂μ := by
  rw [poleLocalMass_eq, show ∫⁻ x in poleBalls, poleWeight .. ∂μ =
      ∫⁻ x in poleBalls, zeroTilt .. * poleWeight .. ∂μ by
      refine setLIntegral_congr_fun measurableSet_poleBalls fun x hx => ?_
      rw [zeroTilt_of_one_le_norm γ a (one_lt_norm_of_mem_poleBalls hx).le, one_mul], ← lintegral_union
    ((measurableSet_cutoffRegion n).diff measurableSet_poleBalls) Set.disjoint_sdiff_right,
    Set.union_sdiff_cancel (show poleBalls ⊆ cutoffRegion n from fun _ hx =>
(exp_neg_natCast_le_one n).trans (one_lt_norm_of_mem_poleBalls hx).le)]
  rfl

theorem localMass_le_cutoffTiltedMass :
    poleLocalMass γ (2 / γ + η) (2 / γ - η) μ ≤ cutoffTiltedMass γ η a n μ := by
  rw [cutoffTiltedMass_eq_localMass_add]
  simp

theorem monotone_cutoffTiltedMass (γ η a : ℝ) (μ : Measure ℂ) :
    Monotone fun n => cutoffTiltedMass γ η a n μ :=
  fun _ _ hnm => lintegral_mono_set (cutoffRegion_mono hnm)

theorem cutoffTiltedMass_le_totalMass :
    cutoffTiltedMass γ η a n μ ≤ poleTotalMass γ a (2 / γ + η) (2 / γ - η) μ := by
  rw [poleTotalMass_eq]
  exact setLIntegral_le_lintegral ..

theorem cutoffTiltedMass_withDensity (hnm : n ≤ m) :
    cutoffTiltedMass γ η 0 n (μ.withDensity (circleTiltDensity γ a m)) =
      cutoffTiltedMass γ η a n μ := by
  have hg : Measurable fun x => _ * poleWeight γ η x :=
    (measurable_zeroTilt γ 0).mul (measurable_poleWeight ..)
  unfold cutoffTiltedMass
  rw [setLIntegral_withDensity_eq_setLIntegral_mul μ (measurable_circleTiltDensity (m := m) ..)
    hg (measurableSet_cutoffRegion n)]
  refine setLIntegral_congr_fun (measurableSet_cutoffRegion n) fun x hx => ?_
  simp
  rw [show circleTiltDensity γ a m x = zeroTilt γ a x by
      have hpos  := norm_pos_of_mem_cutoffRegion _ hx
      have hnp : 0 < normPlus x := lt_of_lt_of_le one_pos (le_max_left ..)
      unfold circleTiltDensity zeroTilt
      rw [max_eq_right (cutoffRegion_mono hnm hx), ← ENNReal.ofReal_div_of_pos hpos, ENNReal.rpow_eq_pow,
        ENNReal.ofReal_rpow_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
        Real.log_div hnp.ne' hpos.ne']
      ring_nf, zeroTilt_zero, one_mul]

theorem poleLocalMass_withDensity :
    poleLocalMass γ (2 / γ + η) (2 / γ - η) (μ.withDensity (circleTiltDensity γ a m)) =
      poleLocalMass γ (2 / γ + η) (2 / γ - η) μ := by
  rw [poleLocalMass_eq, poleLocalMass_eq,
    setLIntegral_withDensity_eq_setLIntegral_mul μ (measurable_circleTiltDensity  ..)
      (measurable_poleWeight ..) measurableSet_poleBalls]
  refine setLIntegral_congr_fun measurableSet_poleBalls fun x hx => ?_
  simp
  rw [show circleTiltDensity .. = 1 by
      have hx := (one_lt_norm_of_mem_poleBalls hx).le
      unfold circleTiltDensity
      rw [max_eq_right ((exp_neg_natCast_le_one m).trans hx), show normPlus x = _ from max_eq_right hx]
      simp, one_mul]

theorem ratio_le_three (hu : 0 < u) (h : t ≤ 3 * u) :
    ENNReal.ofReal t / ENNReal.ofReal u ≤ 3 := by
  rw [← ENNReal.ofReal_div_of_pos hu]
  exact (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hu).mpr h)).trans_eq (by simp)

theorem one_le_ratio (ht : 0 < t) (h : u ≤ t) :
    1 ≤ ENNReal.ofReal t / ENNReal.ofReal u := by
  rw [ENNReal.le_div_iff_mul_le (Or.inr (by positivity))
    (Or.inl ENNReal.ofReal_ne_top), one_mul]
  gcongr

include hγ

theorem exponent_add : γ * (2 / γ + η) = 2 + γ * η := by
  field_simp

theorem exponent_sub : γ * (2 / γ - η) = 2 - γ * η := by
  field_simp

theorem mul_le_two (hηγ : η ≤ 2 / γ) : γ * η ≤ 2 := (mul_le_mul_of_nonneg_left hηγ hγ.le).trans_eq (by field_simp)

/-- A nonpositive zero charge gives a tilt at most `1`. -/
theorem zeroTilt_le_one (ha : a ≤ 0) : zeroTilt γ a x ≤ 1 := by
  unfold zeroTilt
  rw [ENNReal.rpow_eq_pow]
  rcases (show γ * a ≤ 0 by nlinarith).lt_or_eq with h | h
  · exact ENNReal.rpow_le_one_of_one_le_of_neg (one_le_ratio (lt_of_lt_of_le one_pos (le_max_left _ _)) (le_max_right _ _)) h
  simp [h]

end DOZZ.Proofs
