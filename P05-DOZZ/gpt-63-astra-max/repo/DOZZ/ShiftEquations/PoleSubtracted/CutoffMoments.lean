/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.BallAnnulus.Ball
public import DOZZ.GMC.SharpMoments.WeightedLocalRange
public import DOZZ.ShiftEquations.Mobius.RepinField
public import Mathlib.Analysis.Complex.Liouville

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# The pole-subtracted masses

Deterministic bookkeeping for [KRV, Lemma 10.3]. The two separated insertions `α₂ = 2/γ + η` at `2`
and `α₃ = 2/γ - η` at `-2` give the pole weight; the insertion `a` at `0` gives the zero tilt
`(|x|_+/|x|)^{γ a}`. The cutoff tilted mass `T_{a,n}` integrates their product over
`C_n = {|x| ≥ e^{-n}}`:

* `T_{0,n}` is the base mass `Z_{C_n}(0)` and the two unit balls carry the local mass;
* `T_{a,n}` increases to the total mass `Z_ℂ(a)` when the measure has no atom at `0`;
* the Cameron–Martin tilt by `a X_m(0)` multiplies the measure by `circleTiltDensity γ a m`,
  which is the zero tilt on `C_n` for `n ≤ m` and is `1` on `{|x| ≥ 1}`.
-/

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

/-! ### Measurability -/

private theorem measurable_normPlus_aux : Measurable normPlus :=
  measurable_const.max measurable_norm

private theorem measurable_setLIntegral_measure {s : Set ℂ} (hs : MeasurableSet s)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun μ : Measure ℂ => ∫⁻ x in s, f x ∂μ := by
  conv => rhs; equals fun μ => ∫⁻ x, s.indicator f x ∂μ =>
    funext μ
    exact (lintegral_indicator hs f).symm
  fun_prop

theorem measurable_poleWeight (γ η : ℝ) : Measurable (poleWeight γ η) := by
  have h := measurable_normPlus_aux
  unfold poleWeight
  simp only [ENNReal.rpow_eq_pow]
  fun_prop

theorem measurable_zeroTilt (γ a : ℝ) : Measurable (zeroTilt γ a) := by
  have h := measurable_normPlus_aux
  unfold zeroTilt
  simp only [ENNReal.rpow_eq_pow]
  fun_prop

theorem measurable_circleTiltDensity (γ a : ℝ) (m : ℕ) :
    Measurable (circleTiltDensity γ a m) := by
  have h := measurable_normPlus_aux
  unfold circleTiltDensity
  fun_prop

theorem measurableSet_cutoffRegion (n : ℕ) : MeasurableSet (cutoffRegion n) :=
  (isClosed_le continuous_const continuous_norm).measurableSet

theorem measurableSet_poleBalls : MeasurableSet poleBalls :=
  Metric.isOpen_ball.measurableSet.union Metric.isOpen_ball.measurableSet

theorem measurable_cutoffTiltedMass (γ η a : ℝ) (n : ℕ) :
    Measurable (cutoffTiltedMass γ η a n) :=
  measurable_setLIntegral_measure (measurableSet_cutoffRegion n)
    ((measurable_zeroTilt γ a).mul (measurable_poleWeight γ η))

theorem measurable_poleLocalMass (γ η : ℝ) :
    Measurable (poleLocalMass γ (2 / γ + η) (2 / γ - η)) := by
  exact Measure.measurable_lintegral
    (Measurable.ite measurableSet_poleBalls (measurable_poleWeight γ η) measurable_const)

theorem measurable_poleTotalMass (γ η a : ℝ) :
    Measurable (poleTotalMass γ a (2 / γ + η) (2 / γ - η)) := by
  have h := measurable_normPlus_aux
  unfold poleTotalMass
  measurability

/-! ### Regions -/

private theorem norm_two_aux : ‖(2 : ℂ)‖ = 2 := by simp

private theorem mem_ball_two_iff {x : ℂ} {r : ℝ} :
    x ∈ Metric.ball 2 r ↔ ‖x - 2‖ < r := by
  rw [Metric.mem_ball, dist_eq_norm]

private theorem mem_ball_neg_two_iff {x : ℂ} {r : ℝ} :
    x ∈ Metric.ball (-2) r ↔ ‖x + 2‖ < r := by
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]

private theorem two_le_norm_add_norm_sub (x : ℂ) : 2 ≤ ‖x‖ + ‖x - 2‖ := by
  have h := norm_sub_le x (x - 2)
  rwa [sub_sub_cancel, norm_two_aux] at h

private theorem four_le_norm_add_add_norm_sub (x : ℂ) : 4 ≤ ‖x + 2‖ + ‖x - 2‖ := by
  have h := norm_sub_le (x + 2) (x - 2)
  have e : x + 2 - (x - 2) = 4 := by ring
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rwa [e, h4] at h

private theorem norm_add_le_norm_sub_add (x : ℂ) : ‖x + 2‖ ≤ ‖x - 2‖ + 4 := by
  have h := norm_add_le (x - 2) 4
  have e : x - 2 + 4 = x + 2 := by ring
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rwa [e, h4] at h

private theorem exp_neg_natCast_le_one (n : ℕ) : Real.exp (-n) ≤ 1 := by
  simp

private theorem norm_pos_of_mem_cutoffRegion {n : ℕ} {x : ℂ} (hx : x ∈ cutoffRegion n) :
    0 < ‖x‖ :=
  lt_of_lt_of_le (Real.exp_pos _) hx

theorem one_lt_norm_of_mem_poleBalls {x : ℂ} (hx : x ∈ poleBalls) : 1 < ‖x‖ := by
  rcases hx with h | h
  · linarith [mem_ball_two_iff.mp h, two_le_norm_add_norm_sub x]
  · linarith [mem_ball_neg_two_iff.mp h, (by
      have h := norm_sub_le (x + 2) x
      rwa [add_sub_cancel_left, norm_two_aux, add_comm] at h)]

theorem poleBalls_subset_cutoffRegion (n : ℕ) : poleBalls ⊆ cutoffRegion n := fun _ hx =>
  (exp_neg_natCast_le_one n).trans (one_lt_norm_of_mem_poleBalls hx).le

theorem cutoffRegion_mono : Monotone cutoffRegion := by
  intro n m hnm x hx
  have h : Real.exp (-m) ≤ Real.exp (-n) := by
    apply Real.exp_le_exp.mpr
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    linarith
  exact h.trans hx

theorem iUnion_cutoffRegion : ⋃ n, cutoffRegion n = {0}ᶜ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn⟩ hx0
    exact (norm_pos_iff.mp (norm_pos_of_mem_cutoffRegion hn)) hx0
  · intro hx0
    obtain ⟨n, hn⟩ := exists_nat_ge (-Real.log ‖x‖)
    refine ⟨n, ?_⟩
    change _ ≤ _
    rw [← Real.le_log_iff_exp_le (norm_pos_iff.mpr hx0)]
    linarith

/-! ### The masses defined in the statements -/

theorem zeroTilt_zero (γ : ℝ) (x : ℂ) : zeroTilt γ 0 x = 1 := by
  unfold zeroTilt
  simp

theorem zeroTilt_of_one_le_norm (γ a : ℝ) {x : ℂ} (hx : 1 ≤ ‖x‖) : zeroTilt γ a x = 1 := by
  have h1 : normPlus x = ‖x‖ := max_eq_right hx
  have h0 : ENNReal.ofReal ‖x‖ ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  unfold zeroTilt
  rw [h1, ENNReal.div_self h0 ENNReal.ofReal_ne_top, ENNReal.rpow_eq_pow, ENNReal.one_rpow]

theorem poleCutoffBaseMass_eq {Ω : Type*} [MeasurableSpace Ω] (M : Ω → Measure ℂ)
    (γ η : ℝ) (n : ℕ) (ω : Ω) :
    poleCutoffBaseMass M γ η n ω = cutoffTiltedMass γ η 0 n (M ω) := by
  unfold poleCutoffBaseMass cutoffTiltedMass
  rw [← lintegral_indicator (measurableSet_cutoffRegion n)]
  refine lintegral_congr fun x => ?_
  by_cases hx : Real.exp (-n) ≤ ‖x‖
  · have hx' : x ∈ cutoffRegion n := hx
    simp [Set.indicator_of_mem hx', hx, zeroTilt_zero, poleWeight]
  · have hx' : x ∉ cutoffRegion n := hx
    simp [Set.indicator_of_notMem hx', hx]

theorem poleLocalMass_eq (γ η : ℝ) (μ : Measure ℂ) :
    poleLocalMass γ (2 / γ + η) (2 / γ - η) μ = ∫⁻ x in poleBalls, poleWeight γ η x ∂μ := by
  unfold poleLocalMass
  rw [← lintegral_indicator measurableSet_poleBalls]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ poleBalls
  · have hx' : x ∈ Metric.ball 2 1 ∨ x ∈ Metric.ball (-2) 1 := hx
    rw [Set.indicator_of_mem hx, ite_eq_left hx']
    rfl
  · have hx' : ¬ (x ∈ Metric.ball 2 1 ∨ x ∈ Metric.ball (-2) 1) := hx
    rw [Set.indicator_of_notMem hx, ite_eq_right hx']

theorem poleTotalMass_eq (γ η a : ℝ) (μ : Measure ℂ) :
    poleTotalMass γ a (2 / γ + η) (2 / γ - η) μ =
      ∫⁻ x, zeroTilt γ a x * poleWeight γ η x ∂μ := by
  unfold poleTotalMass
  refine lintegral_congr fun x => ?_
  unfold zeroTilt poleWeight
  ac_rfl

/-! ### Monotonicity, splitting and the limit -/

theorem cutoffTiltedMass_eq_localMass_add (γ η a : ℝ) (n : ℕ) (μ : Measure ℂ) :
    cutoffTiltedMass γ η a n μ = poleLocalMass γ (2 / γ + η) (2 / γ - η) μ +
      ∫⁻ x in cutoffRegion n \ poleBalls, zeroTilt γ a x * poleWeight γ η x ∂μ := by
  rw [poleLocalMass_eq]
  conv_rhs => lhs; equals ∫⁻ x in poleBalls, zeroTilt γ a x * poleWeight γ η x ∂μ =>
    refine setLIntegral_congr_fun measurableSet_poleBalls (fun x hx => ?_)
    rw [zeroTilt_of_one_le_norm γ a (one_lt_norm_of_mem_poleBalls hx).le, one_mul]
  rw [← lintegral_union
    ((measurableSet_cutoffRegion n).diff measurableSet_poleBalls) Set.disjoint_sdiff_right,
    Set.union_sdiff_cancel (poleBalls_subset_cutoffRegion n)]
  rfl

theorem localMass_le_cutoffTiltedMass (γ η a : ℝ) (n : ℕ) (μ : Measure ℂ) :
    poleLocalMass γ (2 / γ + η) (2 / γ - η) μ ≤ cutoffTiltedMass γ η a n μ := by
  rw [cutoffTiltedMass_eq_localMass_add]
  exact le_self_add

theorem cutoffTiltedMass_succ (γ η a : ℝ) (n : ℕ) (μ : Measure ℂ) :
    cutoffTiltedMass γ η a (n + 1) μ = cutoffTiltedMass γ η a n μ +
      ∫⁻ x in cutoffRegion (n + 1) \ cutoffRegion n, zeroTilt γ a x * poleWeight γ η x ∂μ := by
  unfold cutoffTiltedMass
  rw [← lintegral_union
    ((measurableSet_cutoffRegion (n + 1)).diff (measurableSet_cutoffRegion n))
    Set.disjoint_sdiff_right, Set.union_sdiff_cancel (cutoffRegion_mono (Nat.le_succ n))]

theorem monotone_cutoffTiltedMass (γ η a : ℝ) (μ : Measure ℂ) :
    Monotone (cutoffTiltedMass γ η a · μ) :=
  fun _ _ hnm => lintegral_mono_set (cutoffRegion_mono hnm)

theorem cutoffTiltedMass_le_totalMass (γ η a : ℝ) (n : ℕ) (μ : Measure ℂ) :
    cutoffTiltedMass γ η a n μ ≤ poleTotalMass γ a (2 / γ + η) (2 / γ - η) μ := by
  rw [poleTotalMass_eq]
  exact setLIntegral_le_lintegral _ _

theorem tendsto_cutoffTiltedMass (γ η a : ℝ) (μ : Measure ℂ) (h0 : μ {0} = 0) :
    Tendsto (cutoffTiltedMass γ η a · μ) atTop
      (𝓝 (poleTotalMass γ a (2 / γ + η) (2 / γ - η) μ)) := by
  have hFm : Measurable fun x => zeroTilt γ a x * poleWeight γ η x :=
    (measurable_zeroTilt γ a).mul (measurable_poleWeight γ η)
  have hae : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]
    simpa using h0
  have hsup : poleTotalMass γ a (2 / γ + η) (2 / γ - η) μ =
      ⨆ n, cutoffTiltedMass γ η a n μ := by
    have h1 : ∀ n, cutoffTiltedMass γ η a n μ = ∫⁻ x, (cutoffRegion n).indicator
        (fun x => zeroTilt γ a x * poleWeight γ η x) x ∂μ := fun n =>
      (lintegral_indicator (measurableSet_cutoffRegion n) _).symm
    simp_rw [h1]
    rw [← lintegral_iSup (fun n => hFm.indicator (measurableSet_cutoffRegion n)) (fun n m hnm => Set.indicator_le_indicator_of_subset (cutoffRegion_mono hnm) (fun _ => zero_le)),
      poleTotalMass_eq]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    obtain ⟨N, hN⟩ : ∃ N, x ∈ cutoffRegion N := by
      have : x ∈ ⋃ n, cutoffRegion n := iUnion_cutoffRegion ▸ hx
      simpa using this
    refine le_antisymm (le_iSup_of_le N ?_) (iSup_le fun n => Set.indicator_le_self' ?_ x)
    · rw [Set.indicator_of_mem hN]
    · exact fun _ _ => zero_le
  exact hsup ▸ tendsto_atTop_iSup (monotone_cutoffTiltedMass γ η a μ)

/-! ### The circle tilt -/

theorem cutoffTiltedMass_withDensity (γ η a : ℝ) {n m : ℕ} (hnm : n ≤ m) (μ : Measure ℂ) :
    cutoffTiltedMass γ η 0 n (μ.withDensity (circleTiltDensity γ a m)) =
      cutoffTiltedMass γ η a n μ := by
  have hg : Measurable fun x => zeroTilt γ 0 x * poleWeight γ η x :=
    (measurable_zeroTilt γ 0).mul (measurable_poleWeight γ η)
  unfold cutoffTiltedMass
  rw [setLIntegral_withDensity_eq_setLIntegral_mul μ (measurable_circleTiltDensity γ a m)
    hg (measurableSet_cutoffRegion n)]
  refine setLIntegral_congr_fun (measurableSet_cutoffRegion n) (fun x hx => ?_)
  simp [Pi.mul_apply, show circleTiltDensity γ a m x = zeroTilt γ a x by
      have hmn := cutoffRegion_mono hnm hx
      have hpos := norm_pos_of_mem_cutoffRegion hx
      have hnp : 0 < normPlus x := lt_of_lt_of_le one_pos (le_max_left _ _)
      unfold circleTiltDensity zeroTilt
      rw [max_eq_right hmn, ← ENNReal.ofReal_div_of_pos hpos, ENNReal.rpow_eq_pow,
        ENNReal.ofReal_rpow_of_pos (div_pos hnp hpos), Real.rpow_def_of_pos (div_pos hnp hpos),
        Real.log_div hnp.ne' hpos.ne']
      congr 2
      ring, zeroTilt_zero, one_mul]

theorem poleLocalMass_withDensity (γ η a : ℝ) (m : ℕ) (μ : Measure ℂ) :
    poleLocalMass γ (2 / γ + η) (2 / γ - η) (μ.withDensity (circleTiltDensity γ a m)) =
      poleLocalMass γ (2 / γ + η) (2 / γ - η) μ := by
  rw [poleLocalMass_eq, poleLocalMass_eq,
    setLIntegral_withDensity_eq_setLIntegral_mul μ (measurable_circleTiltDensity γ a m)
      (measurable_poleWeight γ η) measurableSet_poleBalls]
  refine setLIntegral_congr_fun measurableSet_poleBalls (fun x hx => ?_)
  simp [Pi.mul_apply,
    show circleTiltDensity γ a m x = 1 by
        unfold circleTiltDensity
        simp [max_eq_right ((exp_neg_natCast_le_one m).trans (one_lt_norm_of_mem_poleBalls hx).le),
          show normPlus x = ‖x‖ from max_eq_right (one_lt_norm_of_mem_poleBalls hx).le], one_mul]

/-! ### Pointwise bounds -/

private theorem ratio_le_three {t u : ℝ} (hu : 0 < u) (h : t ≤ 3 * u) :
    ENNReal.ofReal t / ENNReal.ofReal u ≤ 3 := by
  rw [← ENNReal.ofReal_div_of_pos hu]
  refine le_of_le_of_eq (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hu).mpr h)) ?_
  simp

private theorem one_le_ratio {t u : ℝ} (ht : 0 < t) (h : u ≤ t) :
    1 ≤ ENNReal.ofReal t / ENNReal.ofReal u := by
  rw [ENNReal.le_div_iff_mul_le (Or.inr (ENNReal.ofReal_pos.mpr ht).ne')
    (Or.inl ENNReal.ofReal_ne_top), one_mul]
  gcongr

private theorem exponent_add {γ η : ℝ} (hγ : 0 < γ) : γ * (2 / γ + η) = 2 + γ * η := by
  field_simp

private theorem exponent_sub {γ η : ℝ} (hγ : 0 < γ) : γ * (2 / γ - η) = 2 - γ * η := by
  field_simp

private theorem mul_le_two {γ η : ℝ} (hγ : 0 < γ) (hηγ : η ≤ 2 / γ) : γ * η ≤ 2 := by
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hηγ hγ.le) ?_
  field_simp

/-- Off the two balls the pole weight is at most `3^{γα₂} 3^{γα₃} = 81`. -/
theorem poleWeight_le_of_notMem_poleBalls {γ η : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η)
    (hηγ : η ≤ 2 / γ) {x : ℂ} (hx : x ∉ poleBalls) : poleWeight γ η x ≤ 81 := by
  have h1 : 1 ≤ ‖x - 2‖ := by
    by_contra h
    exact hx (Or.inl (mem_ball_two_iff.mpr (not_le.mp h)))
  have h2 : 1 ≤ ‖x + 2‖ := by
    by_contra h
    exact hx (Or.inr (mem_ball_neg_two_iff.mpr (not_le.mp h)))
  have hγη := mul_le_two hγ hηγ
  have hγη0 := mul_nonneg hγ.le hη
  unfold poleWeight
  simp only [ENNReal.rpow_eq_pow, exponent_add hγ, exponent_sub hγ]
  refine le_of_le_of_eq (mul_le_mul' (ENNReal.rpow_le_rpow (ratio_le_three (by linarith) (max_le (by linarith) (by linarith [(by
      have h := norm_add_le (x - 2) 2
      rwa [sub_add_cancel, norm_two_aux] at h)]))) (by linarith))
    (ENNReal.rpow_le_rpow (ratio_le_three (by linarith) (max_le (by linarith) (by linarith [(by
        have h := norm_sub_le (x + 2) 2
        rwa [add_sub_cancel_right, norm_two_aux] at h)]))) (by linarith))) ?_
  rw [(ENNReal.rpow_add _ _ (by norm_num) (by norm_num)).symm]
  norm_num

/-- On `B(2, 1/2)` the pole weight is at least `3^{-2}`. -/
theorem poleWeight_ge_of_mem_ball_two {γ η : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η)
    (hηγ : η ≤ 2 / γ) {x : ℂ} (hx : x ∈ Metric.ball 2 (1 / 2)) :
    (1 / 9) ≤ poleWeight γ η x := by
  have hx1 : ‖x - 2‖ < 1 / 2 := mem_ball_two_iff.mp hx
  have h3 : 3 / 2 ≤ ‖x‖ := by linarith [two_le_norm_add_norm_sub x]
  have hnp : normPlus x = ‖x‖ := max_eq_right (by linarith)
  have hu : 0 < ‖x + 2‖ := by linarith [four_le_norm_add_add_norm_sub x]
  have hup : ‖x + 2‖ ≤ 9 / 2 := by linarith [norm_add_le_norm_sub_add x]
  have hγη := mul_le_two hγ hηγ
  have hγη0 := mul_nonneg hγ.le hη
  unfold poleWeight
  simp only [ENNReal.rpow_eq_pow, exponent_add hγ, exponent_sub hγ]
  refine le_of_eq_of_le (b := 1 ^ (2 + γ * η) * ENNReal.ofReal (1 / 3) ^ (2 : ℝ)) ?_ ?_
  · rw [ENNReal.one_rpow]
    conv_rhs => arg 2; equals 1 / 9 =>
      rw [ENNReal.ofReal_rpow_of_pos (by norm_num), Real.rpow_two]
      conv_lhs => rhs; norm_num
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    rw [one_mul]
  exact mul_le_mul' (ENNReal.rpow_le_rpow (one_le_ratio (by linarith) (by linarith)) (by linarith))
    ((ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.mpr (by norm_num))
      (by linarith)).trans (ENNReal.rpow_le_rpow (by
          exact (ENNReal.ofReal_div_of_pos hu).symm ▸ ENNReal.ofReal_le_ofReal ((le_div_iff₀ hu).mpr (by linarith))) (by linarith)))

/-- A nonpositive zero charge gives a tilt at most `1`. -/
theorem zeroTilt_le_one {γ a : ℝ} (hγ : 0 < γ) (ha : a ≤ 0) (x : ℂ) : zeroTilt γ a x ≤ 1 := by
  have hz : γ * a ≤ 0 := by nlinarith
  unfold zeroTilt
  rw [ENNReal.rpow_eq_pow]
  rcases hz.lt_or_eq with h | h
  · exact ENNReal.rpow_le_one_of_one_le_of_neg (one_le_ratio (lt_of_lt_of_le one_pos (le_max_left _ _)) (le_max_right _ _)) h
  · rw [h, ENNReal.rpow_zero]

/-!
# Pointwise bounds on the pole-subtracted masses

Deterministic comparisons used by the moment estimates of [KRV, §10.2]: off the poles the pole
weight is the two-point Coulomb weight; it is bounded off the two balls and on the unit disk; the
zero tilt is at most `e^{γ a⁺ n}` on `C_n`; the regular part and the annular increment of the cutoff
tilted mass are controlled by the total mass and by the mass of `B(0, e^{-n})`.
-/

/-! ### Elementary helpers -/

private theorem ofReal_div_le_one_aux {t u : ℝ} (hu : 0 < u) (h : t ≤ u) :
    ENNReal.ofReal t / ENNReal.ofReal u ≤ 1 := by
  exact (ENNReal.ofReal_div_of_pos hu).symm ▸ ENNReal.ofReal_le_one.mpr ((div_le_one₀ hu).mpr h)

/-- A set integral of a product of two pointwise-bounded factors is at most the product of the
bounds times the measure of the set. -/
private theorem setLIntegral_mul_le_aux {s : Set ℂ} {f g : ℂ → ℝ≥0∞} {c d : ℝ≥0∞}
    (μ : Measure ℂ) (hs : MeasurableSet s) (hf : ∀ x ∈ s, f x ≤ c) (hg : ∀ x ∈ s, g x ≤ d) :
    ∫⁻ x in s, f x * g x ∂μ ≤ c * d * μ s := by
  exact le_of_le_of_eq (setLIntegral_mono' hs fun x hx => mul_le_mul' (hf x hx) (hg x hx)) (setLIntegral_const _ _)

/-- The integral of the pole weight over any set is at most the total mass at zero charge. -/
private theorem setLIntegral_poleWeight_le_aux (γ η : ℝ) (s : Set ℂ) (μ : Measure ℂ) :
    ∫⁻ x in s, poleWeight γ η x ∂μ ≤
      poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) μ := by
  rw [poleTotalMass_eq]
  simp_rw [zeroTilt_zero, one_mul]
  exact setLIntegral_le_lintegral _ _

/-- A uniform bound `c` for the zero tilt on `C_n` bounds the cutoff tilted mass by `c` times the
total mass at zero charge. -/
private theorem cutoffTiltedMass_le_mul_total_aux {γ η a : ℝ} {c : ℝ≥0∞} (n : ℕ)
    (μ : Measure ℂ) (h : ∀ x ∈ cutoffRegion n, zeroTilt γ a x ≤ c) :
    cutoffTiltedMass γ η a n μ ≤
      c * poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) μ := by
  refine le_trans (setLIntegral_mono' (measurableSet_cutoffRegion n) fun x hx => mul_le_mul' (h x hx) le_rfl) ?_
  exact lintegral_const_mul _ (measurable_poleWeight γ η) ▸ mul_le_mul' le_rfl (setLIntegral_poleWeight_le_aux γ η _ μ)

/-- On the closed unit disk the pole weight is at most `1`. -/
theorem poleWeight_le_one_of_norm_le_one {γ η : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η)
    (hηγ : η ≤ 2 / γ) {x : ℂ} (hx : ‖x‖ ≤ 1) : poleWeight γ η x ≤ 1 := by
  have hnp : normPlus x = 1 := max_eq_left hx
  have h1 : 1 ≤ ‖x - 2‖ := by
    have h := norm_sub_le x (x - 2)
    rw [sub_sub_cancel] at h
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    linarith
  have h2 : 1 ≤ ‖x + 2‖ := by
    have h := norm_sub_le (x + 2) x
    rw [add_sub_cancel_left] at h
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    linarith
  have he1 : 0 ≤ γ * (2 / γ + η) :=
    mul_nonneg hγ.le (add_nonneg (div_nonneg two_pos.le hγ.le) hη)
  have he2 : 0 ≤ γ * (2 / γ - η) := mul_nonneg hγ.le (sub_nonneg.mpr hηγ)
  exact le_of_le_of_eq (mul_le_mul' (ENNReal.rpow_le_one (ofReal_div_le_one_aux (by linarith) (by linarith)) he1) (ENNReal.rpow_le_one (ofReal_div_le_one_aux (by linarith) (by rw [hnp]; exact h2)) he2)) (mul_one 1)

/-- On `C_n` the zero tilt is at most `e^{γ a⁺ n}`. -/
theorem zeroTilt_le_exp_max {γ a : ℝ} (hγ : 0 < γ) {n : ℕ} {x : ℂ}
    (hx : x ∈ cutoffRegion n) : zeroTilt γ a x ≤ ENNReal.ofReal (Real.exp (γ * max a 0 * n)) := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha]
    refine (zeroTilt_le_one hγ ha x).trans ?_
    simp
  · rw [max_eq_left ha]
    /- On `C_n` a nonnegative zero charge gives a tilt at most `e^{γ a n}`. -/
    have hpos := norm_pos_of_mem_cutoffRegion hx
    have hn1 := Real.one_le_exp (Nat.cast_nonneg n)
    have hratio : ENNReal.ofReal (normPlus x) / ENNReal.ofReal ‖x‖ ≤
        ENNReal.ofReal (Real.exp n) := by
      rw [← ENNReal.ofReal_div_of_pos hpos]
      refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpos).mpr (max_le ?_ ?_))
      · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
        simp [← Real.exp_add]
      · nlinarith
    unfold zeroTilt
    refine le_of_le_of_eq (ENNReal.rpow_le_rpow hratio (mul_nonneg hγ.le ha)) ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    ring_nf

/-- Off the poles the pole weight is the two-point Coulomb weight. -/
theorem poleWeight_eq_coulombWeight (γ η : ℝ) {x : ℂ} (hx2 : x ≠ 2) (hx2' : x ≠ -2) :
    poleWeight γ η x = coulombWeight γ ![2 / γ + η, 2 / γ - η] ![2, -2] 0 x := by
  unfold poleWeight coulombWeight
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add, mul_zero,
    ENNReal.rpow_eq_pow, ENNReal.rpow_zero, mul_one, ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx2)),
    ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr fun h => hx2' (add_eq_zero_iff_eq_neg.mp h))]

/-- Without atoms at the poles, the total mass at zero charge is a Coulomb mass. -/
theorem totalMass_zero_eq_coulombMass (γ η : ℝ) (μ : Measure ℂ) (h2 : μ {2} = 0)
    (h2' : μ {-2} = 0) :
    poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) μ =
      coulombMass γ μ ![2 / γ + η, 2 / γ - η] ![2, -2] 0 := by
  rw [poleTotalMass_eq, coulombMass_eq_lintegral_coulombWeight]
  have e1 : ∀ᵐ x ∂μ, x ≠ 2 := by
    rw [ae_iff]
    simpa using h2
  have e2 : ∀ᵐ x ∂μ, x ≠ -2 := by
    rw [ae_iff]
    simpa using h2'
  refine lintegral_congr_ae ?_
  filter_upwards [e1, e2] with x hx1 hx2
  rw [zeroTilt_zero, one_mul]
  exact poleWeight_eq_coulombWeight γ η hx1 hx2

/-- The total mass of a measure is the Coulomb mass with no roots. -/
theorem measure_univ_eq_coulombMass (γ : ℝ) (μ : Measure ℂ) :
    μ univ = coulombMass γ μ (![]) (![]) 0 := by
  rw [coulombMass_eq_lintegral_coulombWeight, ← lintegral_one]
  refine lintegral_congr fun x => ?_
  unfold coulombWeight
  simp

/-- The local mass is at most the total mass at zero charge. -/
theorem localMass_le_totalMass (γ η : ℝ) (μ : Measure ℂ) :
    poleLocalMass γ (2 / γ + η) (2 / γ - η) μ ≤
      poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) μ := by
  rw [poleLocalMass_eq]
  exact setLIntegral_poleWeight_le_aux γ η _ μ

/-- A nonpositive zero charge does not increase the mass. -/
theorem cutoffTiltedMass_le_totalMass_zero {γ η a : ℝ} (hγ : 0 < γ) (ha : a ≤ 0) (n : ℕ)
    (μ : Measure ℂ) :
    cutoffTiltedMass γ η a n μ ≤ poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) μ := by
  have h := cutoffTiltedMass_le_mul_total_aux (η := η) n μ
    (fun x _ => zeroTilt_le_one hγ ha x)
  rwa [one_mul] at h

/-- Every cutoff tilted mass is at most `e^{γ a⁺ n}` times the total mass at zero charge. -/
theorem cutoffTiltedMass_le_exp_mul_totalMass_zero {γ η : ℝ} (a : ℝ) (hγ : 0 < γ) (n : ℕ)
    (μ : Measure ℂ) :
    cutoffTiltedMass γ η a n μ ≤
      ENNReal.ofReal (Real.exp (γ * max a 0 * n)) *
        poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) μ :=
  cutoffTiltedMass_le_mul_total_aux n μ fun _ hx => zeroTilt_le_exp_max hγ hx

/-!
# The two-pole window leaves Hölder room

For the window of [KRV, (def:delta)] (`TwoPoleWindow`), put `p = 1 - 2η/γ`, the moment
threshold of the pole of charge `2/γ + η`, and `c* = (2η + δ)/γ`, the largest positive power
produced by a negative charge at the origin. The double-tail ceiling clause of the window forces
`c* < p (1 - γ²/4)`. This is exactly the room needed by the conjugate-Hölder allocation of the mixed
moments, with the full window and no shrinking of `η, δ`.
-/

/-- The moment threshold of the pole of charge `2/γ + η`. -/
theorem reflectionExponent_pole {γ : ℝ} (hγ : 0 < γ) (η : ℝ) :
    reflectionExponent γ (2 / γ + η) = 1 - 2 * η / γ := by
  rw [reflectionExponent, Q]
  field_simp
  ring

theorem window_eta_pos {γ η δ : ℝ} (hW : TwoPoleWindow γ η δ) : 0 < η := hW.1

theorem window_eta_lt_quarter {γ η δ : ℝ} (hW : TwoPoleWindow γ η δ) : η < γ / 4 :=
  lt_of_lt_of_le hW.2.1 ((min_le_right _ _).trans (min_le_left _ _))

theorem window_eta_le_two_div {γ η δ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hW : TwoPoleWindow γ η δ) : η ≤ 2 / γ := by
  have h := window_eta_lt_quarter hW
  have : γ / 4 ≤ 2 / γ := by
    rw [div_le_div_iff₀ (by norm_num) hγ]
    nlinarith
  linarith

/-- The pole threshold `p = 1 - 2η/γ` is positive on the window. -/
theorem window_threshold_pos {γ η δ : ℝ} (hγ : 0 < γ) (hW : TwoPoleWindow γ η δ) :
    0 < 1 - 2 * η / γ := by
  have h := window_eta_lt_quarter hW
  have : 2 * η / γ < 1 / 2 := by
    rw [div_lt_iff₀ hγ]
    linarith
  linarith

/-- **The window leaves Hölder room**: `(2η + δ)/γ < (1 - 2η/γ)(1 - γ²/4)`. -/
theorem window_holder_room {γ η δ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hW : TwoPoleWindow γ η δ) :
    (2 * η + δ) / γ < (1 - 2 * η / γ) * (1 - γ ^ 2 / 4) := by
  have hp0 := window_threshold_pos hγ hW
  have hceil := hW.2.2.2.2.2
  set p : ℝ := 1 - 2 * η / γ with hp
  set a : ℝ := 4 / γ ^ 2 with ha
  have hrefl : reflectionExponent γ (2 / γ + η) = p := reflectionExponent_pole hγ η
  have hp1 : p ≤ 1 := by
    have : 0 ≤ 2 * η / γ := div_nonneg (by linarith [window_eta_pos hW]) hγ.le
    linarith
  have ha1 : 1 < a := by
    rw [ha, lt_div_iff₀ (by positivity)]
    nlinarith
  have hMc : oneInsertionMomentCeiling γ (2 / γ + η) ≤ a := by
    exact min_le_right _ _
  have hMc0 : 0 ≤ oneInsertionMomentCeiling γ (2 / γ + η) := by
    rw [oneInsertionMomentCeiling, hrefl]
    exact le_min (by positivity) (by positivity)
  have herr : oneInsertionErrorCeiling γ (2 / γ + η) ≤ (a - p) / (1 + a) := by
    rw [oneInsertionErrorCeiling, hrefl, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hceil' : twoInsertionTailCeiling γ (2 / γ + η) (Q γ - η - γ / 2) ≤
      p + (a - p) / (1 + a) := by
    refine (min_le_left _ _).trans ?_
    rw [hrefl, twoInsertionPointLoss]
    have := min_le_left (oneInsertionErrorCeiling γ (2 / γ + η))
      (min ((Q γ - (Q γ - η - γ / 2)) / γ) (1 / 2 : ℝ))
    linarith
  have hid : p + (a - p) / (1 + a) - 1 = (p * a - 1) / (1 + a) := by
    field_simp
    ring
  have hc : (2 * η + δ) / γ < (p * a - 1) / (1 + a) := by linarith
  refine hc.trans_le ?_
  conv_rhs => arg 2; arg 2; equals 1 / a =>
    rw [ha]
    field_simp
  rw [div_le_iff₀ (by linarith)]
  conv_rhs => equals p * a - p / a =>
    field_simp
    ring
  bound

/-!
# Power bounds for the pole-subtracted observable

Elementary estimates that control the powers occurring in the pole-subtracted observable:

* `rpow_le_add_of_mem_Icc`: for `t ∈ [L, B]` with `0 < L`, `t ^ s ≤ B ^ s + L ^ s` for every real
  exponent `s` (the power is monotone for `s ≥ 0` and antitone for `s ≤ 0`);
* `exp_mul_le_add_of_mem_Icc`: for `a ∈ [a₁, a₂]`, `exp (a u) ≤ exp (a₁ u) + exp (a₂ u)`;
* `norm_ofReal_cpow_sub_ofReal_cpow_le`: for `0 < L ≤ B` and `w : ℂ`, the mean value inequality
  `‖B ^ w - L ^ w‖ ≤ ‖w‖ (B - L) (B ^ (Re w - 1) + L ^ (Re w - 1))`;
* `abs_rpow_sub_rpow_le`: the same bound for a real exponent.
-/

/-- Real powers on a positive interval are bounded by the sum of the endpoint values. -/
theorem rpow_le_add_of_mem_Icc {L B t : ℝ} (hL : 0 < L) (ht : t ∈ Icc L B) (s : ℝ) :
    t ^ s ≤ B ^ s + L ^ s := by
  have hBs := Real.rpow_pos_of_pos (hL.trans_le (ht.1.trans ht.2)) s
  have hLs := Real.rpow_pos_of_pos hL s
  rcases le_total 0 s with hs | hs
  · have h := Real.rpow_le_rpow (hL.le.trans ht.1) ht.2 hs
    linarith
  · have h := Real.rpow_le_rpow_of_nonpos hL ht.1 hs
    linarith

/-- `exp (a u)` on `[a₁, a₂]` is bounded by its endpoint values. -/
theorem exp_mul_le_add_of_mem_Icc {a a₁ a₂ : ℝ} (ha : a ∈ Icc a₁ a₂) (u : ℝ) :
    Real.exp (a * u) ≤ Real.exp (a₁ * u) + Real.exp (a₂ * u) := by
  have h₁ : 0 < Real.exp (a₁ * u) := Real.exp_pos _
  have h₂ : 0 < Real.exp (a₂ * u) := Real.exp_pos _
  rcases le_total 0 u with hu | hu
  · have h := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ha.2 hu)
    linarith
  · have h := Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right ha.1 hu)
    linarith

/-- **Complex powers of two positive reals** differ by at most `‖w‖ (B - L)` times the sum of
the endpoint values of `t ^ (Re w - 1)`. -/
theorem norm_ofReal_cpow_sub_ofReal_cpow_le {L B : ℝ} (hL : 0 < L) (hLB : L ≤ B) (w : ℂ) :
    ‖(B : ℂ) ^ w - L ^ w‖ ≤ ‖w‖ * (B - L) * (B ^ (w.re - 1) + L ^ (w.re - 1)) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (hasDerivAt_ofReal_cpow_const (hL.trans_le ht.1).ne' hw).hasDerivWithinAt)
    (fun t ht => by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hL.trans_le (Ico_subset_Icc_self ht).1), Complex.sub_re, Complex.one_re]
        exact mul_le_mul_of_nonneg_left (rpow_le_add_of_mem_Icc hL (Ico_subset_Icc_self ht) _) (norm_nonneg w)) B ⟨hLB, le_rfl⟩
  linarith

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.Set Topology

/-!
# Holomorphy of parametric integrals

If `f : ℂ → Ω → ℂ` is such that almost every section `z ↦ f z ω` is holomorphic on an open set
`U`, and `‖f ζ ω‖` is dominated, uniformly for `ζ` in a closed disc around each point of `U`, by an
integrable function of `ω`, then every section `f z` is integrable and
`z ↦ ∫ f z ω ∂P` is holomorphic on `U`.

The proof applies the Cauchy estimate on a disc of half the radius to bound the `z`-derivative of
the integrand by `2 g ω / r`, and then differentiates under the integral sign
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`). The measurability of the derivative in `ω` is
obtained as an almost everywhere limit of difference quotients.
-/

/-- Under the same local domination every section is integrable. -/
theorem integrable_of_locally_dominated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {U : Set ℂ} (f : ℂ → Ω → ℂ)
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (f z) P)
    (hdom : ∀ z ∈ U, ∃ r > 0, closedBall z r ⊆ U ∧ ∃ g : Ω → ℝ, Integrable g P ∧
      ∀ᵐ ω ∂P, ∀ ζ ∈ closedBall z r, ‖f ζ ω‖ ≤ g ω) :
    ∀ z ∈ U, Integrable (f z) P := by
  intro z hz
  obtain ⟨r, hr, -, g, hg, hbound⟩ := hdom z hz
  refine hg.mono' (hmeas z hz) ?_
  filter_upwards [hbound] with ω hω using hω z (mem_closedBall_self hr.le)

/-- The `z`-derivative at `z₀` of a family which is measurable in `ω` for `z` near `z₀`, and
almost surely differentiable at `z₀`, is almost everywhere strongly measurable: it is the limit
of the difference quotients along the sequence `z₀ + r / (2 (n + 1))`. -/
theorem aestronglyMeasurable_deriv_of_ae_differentiableAt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℂ → Ω → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hmeas : ∀ z ∈ ball z₀ r, AEStronglyMeasurable (f z) P)
    (hdiff : ∀ᵐ ω ∂P, DifferentiableAt ℂ (f · ω) z₀) :
    AEStronglyMeasurable (fun ω => deriv (fun z => f z ω) z₀) P := by
  obtain ⟨t, ht_pos, ht_le, ht_zero⟩ : ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ (∀ n, t n ≤ r / 2) ∧
      Tendsto t atTop (𝓝 0) := by
    refine ⟨fun n => r / 2 / ((n : ℝ) + 1), fun n => by positivity, fun n => ?_, ?_⟩
    · bound
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (r / 2)
      rw [mul_zero] at h
      exact h.congr fun n => mul_one_div _ _
  have hh_mem : ∀ n, z₀ + t n ∈ ball z₀ r := fun n => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (ht_pos n).le]
    grind
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n ω => ((t n : ℂ))⁻¹ • (f (z₀ + (t n : ℂ)) ω - f z₀ ω)) (fun n => ?_) ?_
  · measurability
  · filter_upwards [hdiff] with ω hω
    apply hω.hasDerivAt.tendsto_slope_zero.comp
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp ht_zero
    · simpa using (ht_pos n).ne'

/-- **Holomorphy of a parametric integral** under local uniform domination: if almost every
section `z ↦ f z ω` is holomorphic on the open set `U` and `‖f‖` is dominated near each point of
`U` by an integrable function, then `z ↦ ∫ f z ω ∂P` is holomorphic on `U`. -/
theorem differentiableOn_integral_of_locally_dominated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {U : Set ℂ} (hU : IsOpen U) (f : ℂ → Ω → ℂ)
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (f z) P)
    (hdiff : ∀ᵐ ω ∂P, DifferentiableOn ℂ (f · ω) U)
    (hdom : ∀ z ∈ U, ∃ r > 0, closedBall z r ⊆ U ∧ ∃ g : Ω → ℝ, Integrable g P ∧
      ∀ᵐ ω ∂P, ∀ ζ ∈ closedBall z r, ‖f ζ ω‖ ≤ g ω) :
    DifferentiableOn ℂ (fun z => ∫ ω, f z ω ∂P) U := by
  intro z₀ hz₀
  obtain ⟨r, hr, hrU, g, hg, hbound⟩ := hdom z₀ hz₀
  have hhalf := half_pos hr
  have hderiv_bound : ∀ᵐ ω ∂P, ∀ ζ ∈ ball z₀ (r / 2),
      ‖deriv (f · ω) ζ‖ ≤ g ω / (r / 2) := by
    filter_upwards [hdiff, hbound] with ω hω hωg ζ hζ
    have hsub : closedBall ζ (r / 2) ⊆ closedBall z₀ r :=
      closedBall_subset_closedBall' (by rw [mem_ball] at hζ; linarith)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hhalf
      (hω.diffContOnCl_ball (hsub.trans hrU))
      fun w hw => hωg w (hsub (sphere_subset_closedBall hw))
  have hderiv_diff : ∀ᵐ ω ∂P, ∀ ζ ∈ ball z₀ (r / 2),
      HasDerivAt (f · ω) (deriv (f · ω) ζ) ζ := by
    filter_upwards [hdiff] with ω hω ζ hζ
    exact (hω.differentiableAt (hU.mem_nhds ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hrU) hζ))).hasDerivAt
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (F := f) (x₀ := z₀)
    (s := ball z₀ (r / 2)) (bound := (g · / (r / 2))) (ball_mem_nhds z₀ hhalf)
    (eventually_of_mem (hU.mem_nhds hz₀) hmeas)
    (integrable_of_locally_dominated P f hmeas hdom z₀ hz₀)
    (F' := fun z ω => deriv (f · ω) z) (aestronglyMeasurable_deriv_of_ae_differentiableAt hr
      (fun z hz => hmeas z (hrU (ball_subset_closedBall hz)))
      (hdiff.mono fun ω hω => hω.differentiableAt (hU.mem_nhds hz₀))) hderiv_bound (hg.div_const _) hderiv_diff
  exact key.2.differentiableAt.differentiableWithinAt

end DOZZ.Proofs

section

/-!
# The cutoff integrand

For the tilt index `m` and the domain index `n`, the cutoff integrand is
`e^{z X_m(0) - m z²/2} (B_n^{1-z/γ} - R₁^{1-z/γ})` with the real base mass `B_n = Z_{C_n}(0)` and
the real local mass `R₁` ([KRV, §10.2]); its expectation `G_{m,n}` is the source's `F_t` for
`m = n`. When `0 < R₁ ≤ B_n` the integrand is entire in `z`, and with `z = a + ib`
`|·| ≤ e^{m b²/2} |1 - z/γ| e^{a X_m - m a²/2} (B_n - R₁)(B_n^{-a/γ} + R₁^{-a/γ})`; on a range
`a ∈ [a₁, a₂]` the `a`-dependence is dominated by the two endpoints.
-/

open MeasureTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The real base mass `B_n(ω) = Z_{C_n}(0)`. -/
def baseMassReal (M : Ω → Measure ℂ) (γ η : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (poleCutoffBaseMass M γ η n ω).toReal

/-- The real local mass `R₁(ω)`. -/
def localMassReal (M : Ω → Measure ℂ) (γ η : ℝ) (ω : Ω) : ℝ :=
  (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal

/-- The cutoff integrand `e^{z X_m(0) - m z²/2} (B_n^{1-z/γ} - R₁^{1-z/γ})`. -/
def cutoffIntegrand (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ) (γ η : ℝ)
    (m n : ℕ) (z : ℂ) (ω : Ω) : ℂ :=
  Complex.exp (z * (Xc ω 0 m : ℂ) - (m : ℂ) * z ^ 2 / 2) *
    ((baseMassReal M γ η n ω : ℂ) ^ (1 - z / γ) - (localMassReal M γ η ω : ℂ) ^ (1 - z / γ))

/-- `G_{m,n}(z)`, the expectation of the cutoff integrand. -/
def cutoffFamily (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ)
    (γ η : ℝ) (m n : ℕ) (z : ℂ) : ℂ :=
  ∫ ω, cutoffIntegrand Xc M γ η m n z ω ∂P

/-- The cutoff observable `poleSubtractedCutoff` is the diagonal `G_{n,n}`. -/
theorem poleSubtractedCutoff_eq_cutoffFamily (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ)
    (M : Ω → Measure ℂ) (γ η : ℝ) (n : ℕ) :
    poleSubtractedCutoff P Xc M γ η n = cutoffFamily P Xc M γ η n n := rfl

/-- The `a`-dependent factor `e^{a X} (B^{-a/γ} + R^{-a/γ})` of the bound. -/
def cutoffWeight (γ X B L a : ℝ) : ℝ :=
  Real.exp (a * X) * (B ^ (-a / γ) + L ^ (-a / γ))

/-- The real part of the Gaussian exponent. -/
theorem re_cutoffExponent (z : ℂ) (X : ℝ) (m : ℕ) :
    (z * X - m * z ^ 2 / 2).re = z.re * X - m * (z.re ^ 2 - z.im ^ 2) / 2 := by
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_ofNat_re, Complex.natCast_re, Complex.natCast_im, sq]
  ring

theorem re_one_sub_div (z : ℂ) (γ : ℝ) : (1 - z / γ).re = 1 - z.re / γ := by
  simp

/-- Two-endpoint domination of the `a`-dependent factor. -/
theorem cutoffWeight_le_endpoints {γ X B L a a₁ a₂ : ℝ} (hB : 0 < B) (hL : 0 < L)
    (ha : a ∈ Icc a₁ a₂) :
    cutoffWeight γ X B L a ≤ cutoffWeight γ X B L a₁ + cutoffWeight γ X B L a₂ := by
  have key : ∀ (C : ℝ), 0 < C → ∀ b : ℝ,
      Real.exp (b * X) * C ^ (-b / γ) = Real.exp (b * (X - Real.log C / γ)) := by
    intro C hC b
    rw [Real.rpow_def_of_pos hC, ← Real.exp_add]
    congr 1
    ring
  have h1 := exp_mul_le_add_of_mem_Icc ha (X - Real.log B / γ)
  have h2 := exp_mul_le_add_of_mem_Icc ha (X - Real.log L / γ)
  unfold cutoffWeight
  grind

/-- **Domination on a parameter box**: for `Re z ∈ [a₁, a₂]`, `|Im z| ≤ b₀` and
`|1 - z/γ| ≤ W`, the cutoff integrand is dominated by the two endpoint weights. -/
theorem norm_cutoffIntegrand_le_endpoints (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ) {γ : ℝ}
    (η : ℝ) (m n : ℕ) {z : ℂ} (ω : Ω) (hL : 0 < localMassReal M γ η ω)
    (hLB : localMassReal M γ η ω ≤ baseMassReal M γ η n ω) {a₁ a₂ b₀ W : ℝ}
    (hz : z.re ∈ Icc a₁ a₂) (hb : |z.im| ≤ b₀) (hW : ‖1 - z / γ‖ ≤ W) :
    ‖cutoffIntegrand Xc M γ η m n z ω‖ ≤
      Real.exp (m * b₀ ^ 2 / 2) * W *
        ((baseMassReal M γ η n ω - localMassReal M γ η ω) *
          (cutoffWeight γ (Xc ω 0 m) (baseMassReal M γ η n ω) (localMassReal M γ η ω) a₁ +
            cutoffWeight γ (Xc ω 0 m) (baseMassReal M γ η n ω) (localMassReal M γ η ω) a₂)) := by
  /- **The pointwise bound** of the cutoff integrand. -/
  have norm_cutoffIntegrand_le :
      ‖cutoffIntegrand Xc M γ η m n z ω‖ ≤
        Real.exp (m * z.im ^ 2 / 2) * ‖1 - z / γ‖ *
          (Real.exp (z.re * Xc ω 0 m - m * z.re ^ 2 / 2) *
            ((baseMassReal M γ η n ω - localMassReal M γ η ω) *
              (baseMassReal M γ η n ω ^ (-z.re / γ) + localMassReal M γ η ω ^ (-z.re / γ)))) := by
    set B := baseMassReal M γ η n ω
    set L := localMassReal M γ η ω
    have hpow := norm_ofReal_cpow_sub_ofReal_cpow_le hL hLB (1 - z / γ)
    rw [re_one_sub_div] at hpow
    rw [show 1 - z.re / γ - 1 = -z.re / γ by ring] at hpow
    unfold cutoffIntegrand
    rw [norm_mul]
    conv_lhs => lhs; equals Real.exp (m * z.im ^ 2 / 2) * Real.exp (z.re * Xc ω 0 m - m * z.re ^ 2 / 2) =>
      rw [Complex.norm_exp, re_cutoffExponent, ← Real.exp_add]
      congr 1
      ring
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hpow (by positivity)) ?_
    ring
  set B := baseMassReal M γ η n ω
  set L := localMassReal M γ η ω
  have hB := hL.trans_le hLB
  have hBL := sub_nonneg.2 hLB
  refine (norm_cutoffIntegrand_le).trans ?_
  have him : Real.exp (m * z.im ^ 2 / 2) ≤ Real.exp (m * b₀ ^ 2 / 2) := by
    apply Real.exp_le_exp.2
    have : z.im ^ 2 ≤ b₀ ^ 2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hgauss : Real.exp (z.re * Xc ω 0 m - m * z.re ^ 2 / 2) ≤ Real.exp (z.re * Xc ω 0 m) := by
    apply Real.exp_le_exp.2
    have : 0 ≤ m * z.re ^ 2 / 2 := by positivity
    linarith
  have hW0 := hW
  apply mul_le_mul (mul_le_mul him hW0 (norm_nonneg _) (Real.exp_pos _).le) (by
    refine le_trans (mul_le_mul_of_nonneg_right hgauss (by positivity)) ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (cutoffWeight_le_endpoints hB hL hz) hBL)
    unfold cutoffWeight
    ring)
    (by positivity)
  exact mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans hW0)

/-- For `0 < R₁ ≤ B_n` the cutoff integrand is entire in `z`. -/
theorem differentiable_cutoffIntegrand (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ) (γ η : ℝ)
    (m n : ℕ) (ω : Ω) (hL : 0 < localMassReal M γ η ω)
    (hLB : localMassReal M γ η ω ≤ baseMassReal M γ η n ω) :
    Differentiable ℂ fun z => cutoffIntegrand Xc M γ η m n z ω := by
  intro z
  apply DifferentiableAt.mul
  · fun_prop
  · apply DifferentiableAt.sub
    · exact (differentiableAt_const _).sub ((differentiableAt_id).div_const _) |>.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.2 (hL.trans_le hLB).ne'))
    · exact (differentiableAt_const _).sub ((differentiableAt_id).div_const _) |>.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.2 hL.ne'))

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# Moments of the pole-subtracted masses

The probabilistic inputs of [KRV, §10.2] for the limit chaos `M`:

* the total mass has moments of every order below `4/γ²`, and the total mass at zero charge has
  moments of every order below the pole threshold `p = 1 - 2η/γ` ([DKRV] moment bounds);
* the local mass has negative moments of all orders (it dominates a fixed disk mass);
* the mass of `B(0, e^{-n})` has `r`-th moment `O(e^{-n ζ(r)})`, `ζ(r) = γ Q r - γ² r²/2`;
* Hölder's inequality with conjugate exponents `r`, `r/(r-1)`.
-/

/-! ### Hölder -/

/-- Hölder's inequality with conjugate exponents `r` and `r/(r-1)`. -/
theorem lintegral_mul_le_holder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ≥0∞} (hU : AEMeasurable U P) (hV : AEMeasurable V P) {r : ℝ} (hr : 1 < r) :
    ∫⁻ ω, U ω * V ω ∂P ≤
      (∫⁻ ω, U ω ^ r ∂P) ^ (1 / r) * (∫⁻ ω, V ω ^ (r / (r - 1)) ∂P) ^ (1 / (r / (r - 1))) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq P ((Real.holderConjugate_iff_eq_conjExponent hr).2 rfl)
    hU hV

/-- Finite moments of conjugate orders give a finite mixed moment. -/
theorem lintegral_mul_lt_top_of_holder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ≥0∞} (hU : AEMeasurable U P) (hV : AEMeasurable V P) {r : ℝ} (hr : 1 < r)
    (hUr : ∫⁻ ω, U ω ^ r ∂P < ⊤) (hVr : ∫⁻ ω, V ω ^ (r / (r - 1)) ∂P < ⊤) :
    ∫⁻ ω, U ω * V ω ∂P < ⊤ := by
  refine (lintegral_mul_le_holder hU hV hr).trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · finiteness
  · finiteness

/-- For `0 ≤ c < p (1 - 1/κ)` and `1 < κ` there is a Hölder exponent `1 < r < κ` with
`c r/(r-1) < p`. -/
theorem exists_holder_exponent {p c κ : ℝ} (hc : 0 ≤ c) (hκ : 1 < κ)
    (hcp : c < p * (1 - 1 / κ)) : ∃ r : ℝ, 1 < r ∧ r < κ ∧ c * (r / (r - 1)) < p := by
  have hp : 0 < p := by
    by_contra h
    push Not at h
    have : 0 < 1 - 1 / κ := by
      have : 1 / κ < 1 := by rw [div_lt_one (by linarith)]; exact hκ
      linarith
    nlinarith
  have hpc : 0 < p - c := by
    have : p * (1 - 1 / κ) ≤ p := by
      have : 0 ≤ 1 / κ := by positivity
      nlinarith
    linarith
  set r₀ : ℝ := p / (p - c) with hr₀
  have hr₀1 : 1 ≤ r₀ := by rw [hr₀, le_div_iff₀ hpc]; linarith
  have hr₀κ : r₀ < κ := by
    rw [hr₀, div_lt_iff₀ hpc]
    have : κ * (1 - 1 / κ) = κ - 1 := by field_simp
    nlinarith
  refine ⟨(r₀ + κ) / 2, by linarith, by linarith, ?_⟩
  set r : ℝ := (r₀ + κ) / 2 with hr
  have hr1 : 0 < r - 1 := by linarith
  rw [mul_div_assoc', div_lt_iff₀ hr1]
  have hrr₀ : r₀ < r := by linarith
  have : p < r * (p - c) := by
    rw [hr₀, div_lt_iff₀ hpc] at hrr₀
    linarith
  linarith

/-! ### Moments of the masses -/

/-- The total mass has moments of every positive order below `4/γ²`. -/
theorem lintegral_mass_univ_rpow_lt_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {t : ℝ} (ht : 0 < t) (ht4 : t < 4 / γ ^ 2) :
    ∫⁻ ω, M ω univ ^ t ∂P < ⊤ := by
  have h := coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM (![] : Fin 0 → ℂ)
    (Function.injective_of_subsingleton _) (![] : Fin 0 → ℝ) 0 t ht ht4 (fun k => k.elim0) (by
      have : 2 / γ * (Q γ - 0) = 4 / γ ^ 2 + 1 := by
        rw [sub_zero, Q]
        field_simp
        ring
      linarith)
  simp_rw [measure_univ_eq_coulombMass γ]
  assumption

/-- The two poles are distinct. -/
theorem injective_twoPoles : Function.Injective (![2, -2] : Fin 2 → ℂ) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h

/-- The total mass at zero charge has moments of every positive order below `1 - 2η/γ`. -/
theorem lintegral_totalMass_rpow_lt_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {η : ℝ} (hη : 0 ≤ η) {t : ℝ} (ht : 0 < t)
    (htp : t < 1 - 2 * η / γ) :
    ∫⁻ ω, poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) ^ t ∂P < ⊤ := by
  have hηγ : 0 ≤ 2 * η / γ := div_nonneg (by linarith) hγ.le
  have h4 : t < 4 / γ ^ 2 := by
    have : 1 < 4 / γ ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hk : ∀ k, t < 2 / γ * (Q γ - (![2 / γ + η, 2 / γ - η]) k) := by
    intro k
    fin_cases k
    · have : 2 / γ * (Q γ - (2 / γ + η)) = 1 - 2 * η / γ := by
        rw [Q]
        field_simp
        ring
      simpa [this] using htp
    · have : 2 / γ * (Q γ - (2 / γ - η)) = 1 + 2 * η / γ := by
        rw [Q]
        field_simp
        ring
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  have hinf : t < 2 / γ * (Q γ - 0) := by
    have : 2 / γ * (Q γ - 0) = 4 / γ ^ 2 + 1 := by
      rw [sub_zero, Q]
      field_simp
      ring
    linarith
  refine lintegral_congr_ae ?_ ▸ coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM _ injective_twoPoles
    _ 0 t ht h4 hk hinf
  filter_upwards [gmc_atomless_of_isGMCOf P X hX γ hγ hγ2 M hM 2,
    gmc_atomless_of_isGMCOf P X hX γ hγ hγ2 M hM (-2)] with ω h2 h2'
  rw [totalMass_zero_eq_coulombMass γ η _ h2 h2', ENNReal.rpow_eq_pow]

/-- The local mass has negative moments of all orders. -/
theorem lintegral_localMass_rpow_neg_lt_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {η : ℝ} (hη : 0 ≤ η) (hηγ : η ≤ 2 / γ)
    {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ (-q) ∂P < ⊤ := by
  have hpt : ∀ ω, poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ (-q) ≤
      9 ^ q * ENNReal.rpow (M ω (Metric.ball 2 (1 / 2))) (-q) := by
    intro ω
    have _ := hM.1 ω
    /- The local mass dominates a ninth of the mass of `B(2, 1/2)`. -/
    have hle :
        (1 / 9) * (M ω) (Metric.ball 2 (1 / 2)) ≤
          poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) := by
      rw [poleLocalMass_eq]
      exact (setLIntegral_const _ _).symm ▸ le_trans (setLIntegral_mono (measurable_poleWeight γ η) fun x => poleWeight_ge_of_mem_ball_two hγ hη hηγ) (lintegral_mono_set (fun x hx =>
        Or.inl (Metric.ball_subset_ball (by norm_num) hx)))
    refine le_of_le_of_eq (b := ((1 / 9) * M ω (Metric.ball 2 (1 / 2))) ^ (-q)) ?_ ?_
    · rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      gcongr
    rw [ENNReal.mul_rpow_of_ne_top (by simp) (measure_ne_top _ _), ENNReal.rpow_eq_pow,
      one_div, ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_neg]
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le (by simp))]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le (by simp)) ((equatorGFF_GMC_moment_range P X hX γ hγ hγ2 M hM (Metric.ball 2 (1 / 2))
    Metric.isOpen_ball Metric.isBounded_ball (Metric.nonempty_ball.2 (by norm_num)) (-q)).2
    (by have : 0 < 4 / γ ^ 2 := by positivity
        linarith))

/-- The mass of `B(0, e^{-n})` has `r`-th moment `O(e^{-n ζ(r)})`. -/
theorem exists_lintegral_ball_rpow_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {r : ℝ} (hr : r < 4 / γ ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ∫⁻ ω, M ω (Metric.ball 0 (Real.exp (-n))) ^ r ∂P ≤
        ENNReal.ofReal (C * Real.exp (-(n : ℝ) * (γ * Q γ * r - γ ^ 2 * r ^ 2 / 2))) := by
  obtain ⟨C, hC, hb⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ2 M hM r hr {0}
    isCompact_singleton
  refine ⟨C, hC, fun n => ?_⟩
  have h := (hb 0 rfl (Real.exp (-(n : ℝ))) (Real.exp_pos _)
    (Real.exp_le_one_iff.2 (by simp))).2
  simp only [gmcMassMoment, ENNReal.rpow_eq_pow] at h
  have hrp : Real.rpow (Real.exp (-n)) (γ * Q γ * r - γ ^ 2 * r ^ 2 / 2) =
      Real.exp (-n * (γ * Q γ * r - γ ^ 2 * r ^ 2 / 2)) := by
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  rwa [hrp] at h

/-! ### Almost-sure facts -/

theorem aemeasurable_measure_functional {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {β : Type*} [MeasurableSpace β]
    {H : Measure ℂ → β} (hH : Measurable H) : AEMeasurable (fun ω => H (M ω)) P :=
  hH.comp_aemeasurable (gmc_measure_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM)

/-- The local mass is almost surely positive. -/
theorem ae_localMass_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {η : ℝ} (hη : 0 ≤ η) (hηγ : η ≤ 2 / γ) :
    ∀ᵐ ω ∂P, 0 < poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) := by
  filter_upwards [ae_lt_top' ((aemeasurable_measure_functional P X hX γ hγ hγ2 M hM
    (measurable_poleLocalMass γ η)).pow_const _) (lintegral_localMass_rpow_neg_lt_top P X hX γ hγ hγ2 M hM hη hηγ one_pos).ne] with ω hω
  rw [pos_iff_ne_zero]
  intro h0
  rw [h0, ENNReal.zero_rpow_of_neg (by norm_num)] at hω
  exact lt_irrefl _ hω

/-- The total mass at zero charge is almost surely finite. -/
theorem ae_totalMass_lt_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {η : ℝ} (hη : 0 ≤ η) (hηγ : η < γ / 2) :
    ∀ᵐ ω ∂P, poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) < ⊤ := by
  have hp : 0 < 1 - 2 * η / γ := by
    have : 2 * η / γ < 1 := by
      rw [div_lt_one hγ]
      linarith
    linarith
  filter_upwards [ae_lt_top' ((aemeasurable_measure_functional P X hX γ hγ hγ2 M hM
    (measurable_poleTotalMass γ η 0)).pow_const _) (lintegral_totalMass_rpow_lt_top P X hX γ hγ hγ2 M hM hη (half_pos hp)
    (half_lt_self hp)).ne] with ω hω
  rw [lt_top_iff_ne_top]
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (half_pos hp)] at hω
  exact lt_irrefl _ hω

/-!
# The cutoff moment estimates

The two estimates behind the argument of [KRV, §10.2], after the Cameron–Martin tilt by `a X_m(0)`
has turned the base mass `B_n` into the tilted mass `T_{a,n}`:

* **domination** ([KRV, (interpol2)]): for `a > -2η - δ` and fixed `n`,
  `E[(T_{a,n} - R₁)(T_{a,n}^{-a/γ} + R₁^{-a/γ})] < ∞`. For `a ≤ 0` the regular part is at most
  `81 M(ℂ)` and both powers are at most `Z_ℂ(0)^{-a/γ}`; Hölder with `M(ℂ) ∈ L^r`, `r < 4/γ²`, and
  `Z_ℂ(0)^{-a/γ} ∈ L^{r/(r-1)}` needs `-a/γ < p(1 - γ²/4)`, which is the window room
  (`window_holder_room`, without shrinking the window). For `a > 0` the powers are at most
  `R₁^{-a/γ}`, which has all moments.
* **increments** ([KRV, (estF)]): uniformly for `a` in a compact subinterval,
  `E[(T_{a,n+1} - T_{a,n})(T_{a,n+1}^{-a/γ} + T_{a,n}^{-a/γ})] = O(e^{-κ n})`, since the annular
  increment is at most `e^{γ a⁺ (n+1)} M(B(0, e^{-n}))` and `E[M(B(0,e^{-n}))^r] = O(e^{-n ζ(r)})`.
-/

/-! ### Power comparisons in `ℝ≥0∞` -/

theorem ennrpow_le_one_add_rpow {x : ℝ≥0∞} {s c : ℝ} (hs : 0 ≤ s) (hsc : s ≤ c) :
    x ^ s ≤ 1 + x ^ c := by
  rcases le_or_gt x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx hs).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx.le hsc).trans le_add_self

theorem ennrpow_le_one_add_rpow_neg {x : ℝ≥0∞} {s c : ℝ} (hs : s ≤ 0) (hcs : -c ≤ s) :
    x ^ s ≤ 1 + x ^ (-c) := by
  rcases le_or_gt 1 x with hx | hx
  · refine le_trans (ENNReal.rpow_le_rpow_of_exponent_le hx hs) ?_
    exact le_of_eq_of_le ENNReal.rpow_zero le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_ge hx.le hcs).trans le_add_self

theorem ennrpow_le_of_le_of_nonpos {x y : ℝ≥0∞} (hxy : x ≤ y) {s : ℝ} (hs : s ≤ 0) :
    y ^ s ≤ x ^ s := by
  have h := ENNReal.rpow_le_rpow hxy (neg_nonneg.2 hs)
  rw [← neg_neg s, ENNReal.rpow_neg, ENNReal.rpow_neg x]
  gcongr

/-! ### A Hölder step with decay -/

/-- Hölder with a decaying `r`-th moment and a fixed finite conjugate moment. -/
theorem holder_decay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → ℝ≥0∞}
    {V : Ω → ℝ≥0∞} (hU : ∀ n, AEMeasurable (U n) P) (hV : AEMeasurable V P) {r : ℝ}
    (hr : 1 < r) {C ζ : ℝ}
    (hUr : ∀ n : ℕ, ∫⁻ ω, U n ω ^ r ∂P ≤ ENNReal.ofReal (C * Real.exp (-n * ζ)))
    (hVr : ∫⁻ ω, V ω ^ (r / (r - 1)) ∂P < ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      ∫⁻ ω, U n ω * V ω ∂P ≤ ENNReal.ofReal (K * Real.exp (-(ζ / r) * n)) := by
  set q : ℝ := r / (r - 1) with hqdef
  have hr0 : 0 < r := by linarith
  set I : ℝ := (∫⁻ ω, V ω ^ q ∂P).toReal with hI
  refine ⟨max C 0 ^ (1 / r) * I ^ (1 / q), by positivity, fun n => ?_⟩
  refine (lintegral_mul_le_holder (hU n) hV hr).trans ?_
  conv_lhs => rhs; equals ENNReal.ofReal (I ^ (1 / q)) =>
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hVr.ne]
  refine le_of_le_of_eq (b := ENNReal.ofReal ((max C 0 * Real.exp (-(n : ℝ) * ζ)) ^ (1 / r)) *
    ENNReal.ofReal (I ^ (1 / q))) ?_ ?_
  · exact mul_le_mul_left (by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      refine ENNReal.rpow_le_rpow ((hUr n).trans (ENNReal.ofReal_le_ofReal ?_)) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (le_max_right _ _) (Real.exp_pos _).le, ← Real.exp_mul]
  ring

/-! ### Fixed-cutoff domination -/

/-- **Domination of the cutoff integrand** after the tilt (`interpol2`). -/
theorem lintegral_cutoffDomination_lt_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {η δ : ℝ} (hW : TwoPoleWindow γ η δ)
    {a : ℝ} (ha : -2 * η - δ < a) (n : ℕ) :
    ∫⁻ ω, (cutoffTiltedMass γ η a n (M ω) -
        poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)) *
      (cutoffTiltedMass γ η a n (M ω) ^ (-a / γ) +
        poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ (-a / γ)) ∂P < ⊤ := by
  have _ := hX.1
  have hη := (window_eta_pos hW).le
  have hηγ := window_eta_le_two_div hγ hγ2 hW
  have hκ : 1 < 4 / γ ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hUmeas :=
    aemeasurable_measure_functional P X hX γ hγ hγ2 M hM (Measure.measurable_coe MeasurableSet.univ)
  have hreg : ∀ ω, cutoffTiltedMass γ η a n (M ω) -
      poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ≤
      81 * ENNReal.ofReal (Real.exp (γ * max a 0 * n)) * M ω univ := by
    /- The regular part of the cutoff tilted mass is at most `81 e^{γ a⁺ n} μ(ℂ)`. -/
    have regularMass_le (μ : Measure ℂ) :
        ∫⁻ x in cutoffRegion n \ poleBalls, zeroTilt γ a x * poleWeight γ η x ∂μ ≤
          81 * ENNReal.ofReal (Real.exp (γ * max a 0 * n)) * μ univ := by
      refine (setLIntegral_mul_le_aux μ
        ((measurableSet_cutoffRegion n).diff measurableSet_poleBalls)
        (fun x hx => zeroTilt_le_exp_max (a := a) hγ hx.1)
        (fun x hx => poleWeight_le_of_notMem_poleBalls hγ hη hηγ hx.2)).trans ?_
      exact mul_comm (ENNReal.ofReal _) 81 ▸ mul_le_mul' le_rfl (measure_mono (Set.subset_univ _))
    intro ω
    rw [tsub_le_iff_left, cutoffTiltedMass_eq_localMass_add γ η a n (M ω)]
    exact add_le_add le_rfl (regularMass_le _)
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
    have hpt : ∀ ω, (cutoffTiltedMass γ η a n (M ω) -
          poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)) *
        (cutoffTiltedMass γ η a n (M ω) ^ s +
          poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ s) ≤
        162 * (M ω univ * poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) ^ s) := by
      intro ω
      have h3 := hreg ω
      rw [max_eq_right ha0, mul_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] at h3
      refine le_of_le_of_eq (mul_le_mul' h3 (add_le_add (ENNReal.rpow_le_rpow (cutoffTiltedMass_le_totalMass_zero hγ ha0 n _) hs0) (ENNReal.rpow_le_rpow (localMass_le_totalMass γ η _) hs0))) ?_
      ring
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_const_mul' _ _ (by simp)]
    refine ENNReal.mul_lt_top (by simp) ?_
    refine lintegral_mul_lt_top_of_holder hUmeas ((aemeasurable_measure_functional P X hX γ hγ hγ2 M hM
      (measurable_poleTotalMass γ η 0)).pow_const _) hr1
      (lintegral_mass_univ_rpow_lt_top P X hX γ hγ hγ2 M hM (by linarith) hr4) ?_
    simp_rw [← ENNReal.rpow_mul]
    rcases eq_or_lt_of_le hs0 with hs00 | hs00
    · simp [← hs00, zero_mul]
    · exact lintegral_totalMass_rpow_lt_top P X hX γ hγ hγ2 M hM hη
        (mul_pos hs00 (div_pos (by linarith) (by linarith))) hrs
  · -- a positive charge: negative powers of the local mass
    set s : ℝ := -a / γ with hs
    have hs0 : s < 0 := div_neg_of_neg_of_pos (by linarith) hγ
    set r : ℝ := (1 + 4 / γ ^ 2) / 2 with hrdef
    have hr1 : 1 < r := by linarith
    have hr4 : r < 4 / γ ^ 2 := by linarith
    have hpt : ∀ ω, (cutoffTiltedMass γ η a n (M ω) -
          poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)) *
        (cutoffTiltedMass γ η a n (M ω) ^ s +
          poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ s) ≤
        (162 * ENNReal.ofReal (Real.exp (γ * max a 0 * n))) *
          (M ω univ * poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ s) := by
      intro ω
      refine le_of_le_of_eq (mul_le_mul' (hreg ω) (add_le_add (ennrpow_le_of_le_of_nonpos (localMass_le_cutoffTiltedMass γ η a n _) hs0.le) le_rfl)) ?_
      ring
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) ?_
    refine lintegral_mul_lt_top_of_holder hUmeas ((aemeasurable_measure_functional P X hX γ hγ hγ2 M hM
      (measurable_poleLocalMass γ η)).pow_const _) hr1
      (lintegral_mass_univ_rpow_lt_top P X hX γ hγ hγ2 M hM (by linarith) hr4) ?_
    simp_rw [← ENNReal.rpow_mul]
    have hq : 0 < -(s * (r / (r - 1))) := by
      have : 0 < r / (r - 1) := div_pos (by linarith) (by linarith)
      nlinarith
    have h := lintegral_localMass_rpow_neg_lt_top P X hX γ hγ hγ2 M hM hη hηγ hq
    rwa [neg_neg] at h

/-!
# Exponential decay of the cutoff increments

After the tilt, the successive differences of the cutoff family are controlled by
`E[(T_{a,n+1} - T_{a,n})(T_{a,n+1}^{-a/γ} + T_{a,n}^{-a/γ})]` ([KRV, (estF)]). The annular increment
is at most `e^{γ a⁺ (n+1)} M(B(0, e^{-n}))`. For `a ≤ 0` the powers are at most `1 + Z_ℂ(0)^{c₁}`
and Hölder with `r₁ < 4/γ²` uses the window room; for `a > 0` they are at most `1 + R₁^{-a₂/γ}` and
Hölder with `r₂` close to `1` beats `e^{γ a₂ n}` because `γ a₂ < 1`. Both give `O(e^{-κ n})`
uniformly on a compact range `a ∈ [a₁, a₂]`.
-/

/-- The `r`-th moment exponent of a small ball, divided by `r`. -/
theorem ballExponent_div {γ r : ℝ} (hr : r ≠ 0) :
    (γ * Q γ * r - γ ^ 2 * r ^ 2 / 2) / r = γ * Q γ - γ ^ 2 * r / 2 := by
  field_simp

/-- Two exponential decays combine into one. -/
theorem ofReal_add_exp_le {C₁ C₂ κ₁ κ₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (n : ℕ) :
    ENNReal.ofReal (C₁ * Real.exp (-κ₁ * n)) + ENNReal.ofReal (C₂ * Real.exp (-κ₂ * n)) ≤
      ENNReal.ofReal ((C₁ + C₂) * Real.exp (-min κ₁ κ₂ * n)) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : Real.exp (-κ₁ * n) ≤ Real.exp (-min κ₁ κ₂ * n) :=
    Real.exp_le_exp.2 (by bound)
  have h2 : Real.exp (-κ₂ * n) ≤ Real.exp (-min κ₁ κ₂ * n) :=
    Real.exp_le_exp.2 (by bound)
  linarith only [mul_le_mul_of_nonneg_left h1 hC₁, mul_le_mul_of_nonneg_left h2 hC₂]

/-- **Pointwise control of the increment** on a charge range `[a₁, a₂]`. -/
theorem cutoffIncrement_le {γ η a a₁ a₂ : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η) (hηγ : η ≤ 2 / γ)
    (ha : a ∈ Icc a₁ a₂) (n : ℕ) (μ : Measure ℂ) :
    (cutoffTiltedMass γ η a (n + 1) μ - cutoffTiltedMass γ η a n μ) *
        (cutoffTiltedMass γ η a (n + 1) μ ^ (-a / γ) + cutoffTiltedMass γ η a n μ ^ (-a / γ)) ≤
      2 * (μ (Metric.ball 0 (Real.exp (-n))) *
          (1 + poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) μ ^ max (-a₁ / γ) 0)) +
        2 * ENNReal.ofReal (Real.exp (γ * max a₂ 0 * (n + 1))) *
          (μ (Metric.ball 0 (Real.exp (-n))) *
            (1 + poleLocalMass γ (2 / γ + η) (2 / γ - η) μ ^ (-(max a₂ 0 / γ)))) := by
  /- The annular increment is at most `e^{γ a⁺ (n+1)} μ(B(0, e^{-n}))`. -/
  have annulusMass_le :
      ∫⁻ x in cutoffRegion (n + 1) \ cutoffRegion n, zeroTilt γ a x * poleWeight γ η x ∂μ ≤
        ENNReal.ofReal (Real.exp (γ * max a 0 * (n + 1))) *
          μ (Metric.ball 0 (Real.exp (-(n : ℝ)))) := by
    have h := setLIntegral_mul_le_aux μ
      ((measurableSet_cutoffRegion (n + 1)).diff (measurableSet_cutoffRegion n)) (by
        intro x hx
        have h := zeroTilt_le_exp_max (a := a) hγ hx.1
        push_cast at h
        exact h) (by
        intro x hx
        exact poleWeight_le_one_of_norm_le_one hγ hη hηγ
          ((not_le.mp hx.2).le.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n)))))
    refine h.trans ?_
    rw [mul_one]
    refine mul_le_mul' le_rfl (measure_mono fun x hx => ?_)
    simpa using not_le.mp hx.2
  set T' := cutoffTiltedMass γ η a (n + 1) μ
  set T := cutoffTiltedMass γ η a n μ
  set T0 := poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) μ
  set L := poleLocalMass γ (2 / γ + η) (2 / γ - η) μ
  set B := μ (Metric.ball 0 (Real.exp (-n)))
  have hann := le_of_eq_of_le (cutoffTiltedMass_succ γ η a n μ) (add_le_add le_rfl (annulusMass_le))
  rw [← tsub_le_iff_left] at hann
  rcases le_or_gt a 0 with ha0 | ha0
  · have hs0 : 0 ≤ -a / γ := div_nonneg (by linarith) hγ.le
    have hsc : -a / γ ≤ max (-a₁ / γ) 0 :=
      le_max_of_le_left (div_le_div_of_nonneg_right (by linarith [ha.1]) hγ.le)
    calc _
        ≤ B * ((1 + T0 ^ max (-a₁ / γ) 0) + (1 + T0 ^ max (-a₁ / γ) 0)) :=
          mul_le_mul' (by
            have := hann
            rwa [max_eq_right, mul_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
              one_mul] at this) (add_le_add ((ENNReal.rpow_le_rpow (cutoffTiltedMass_le_totalMass_zero hγ ha0 _ μ) hs0).trans
                (ennrpow_le_one_add_rpow hs0 hsc)) ((ENNReal.rpow_le_rpow (cutoffTiltedMass_le_totalMass_zero hγ ha0 n μ) hs0).trans
                (ennrpow_le_one_add_rpow hs0 hsc)))
      _ = 2 * (B * (1 + T0 ^ max (-a₁ / γ) 0)) := by
          ring
      _ ≤ _ := le_self_add
  · have hs0 : -a / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
    have hsc : -(max a₂ 0 / γ) ≤ -a / γ := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (le_max_of_le_left ha.2) hγ.le
    refine le_trans (mul_le_mul' (hann.trans (mul_le_mul_left (by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      have : max a 0 ≤ max a₂ 0 := max_le_max ha.2 le_rfl
      have hn : (0 : ℝ) ≤ n + 1 := by positivity
      have := mul_le_mul_of_nonneg_left this hγ.le
      exact mul_le_mul_of_nonneg_right this hn) _)) (add_le_add ((ennrpow_le_of_le_of_nonpos (localMass_le_cutoffTiltedMass γ η a (n + 1) μ) hs0).trans (ennrpow_le_one_add_rpow_neg hs0 hsc)) ((ennrpow_le_of_le_of_nonpos (localMass_le_cutoffTiltedMass γ η a n μ) hs0).trans (ennrpow_le_one_add_rpow_neg hs0 hsc)))) ?_
    refine le_of_eq_of_le ?_ le_add_self
    ring

/-- A finite conjugate moment of `1 + Y^c`. -/
theorem lintegral_one_add_rpow_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ≥0∞} {c q : ℝ} (hq : 1 ≤ q)
    (hY : ∫⁻ ω, Y ω ^ (c * q) ∂P < ⊤) :
    ∫⁻ ω, (1 + Y ω ^ c) ^ q ∂P < ⊤ := by
  calc ∫⁻ ω, (1 + Y ω ^ c) ^ q ∂P ≤ ∫⁻ ω, 2 ^ q * (1 + Y ω ^ (c * q)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [ENNReal.rpow_mul]
        /- `(1 + x)^q ≤ 2^q (1 + x^q)` for `q ≥ 1`. -/
        refine le_trans (ENNReal.rpow_add_le_mul_rpow_add_rpow 1 (Y ω ^ c) hq) ?_
        simpa using mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) _
    _ = 2 ^ q * (1 + ∫⁻ ω, Y ω ^ (c * q) ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp))
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hY⟩)

/-- **Uniform exponential decay of the cutoff increments** (`estF1`). -/
theorem exists_lintegral_cutoffIncrement_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {η δ : ℝ} (hW : TwoPoleWindow γ η δ)
    {a₁ a₂ : ℝ} (ha₁ : -2 * η - δ < a₁) (ha₂ : a₂ < 1 / γ) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ a ∈ Icc a₁ a₂, ∀ n : ℕ,
      ∫⁻ ω, (cutoffTiltedMass γ η a (n + 1) (M ω) - cutoffTiltedMass γ η a n (M ω)) *
        (cutoffTiltedMass γ η a (n + 1) (M ω) ^ (-a / γ) +
          cutoffTiltedMass γ η a n (M ω) ^ (-a / γ)) ∂P ≤
        ENNReal.ofReal (C * Real.exp (-κ * n)) := by
  have _ := hX.1
  have hη := (window_eta_pos hW).le
  have hηγ := window_eta_le_two_div hγ hγ2 hW
  have hp := window_threshold_pos hγ hW
  have hroom := window_holder_room hγ hγ2 hW
  have hκ4 : 1 < 4 / γ ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul'' hγ2 hγ2 hγ.le hγ.le]
  have hγQ : γ * Q γ = 2 + γ ^ 2 / 2 := by
    rw [Q]
    field_simp
  set c₁ : ℝ := max (-a₁ / γ) 0 with hc₁
  set b₂ : ℝ := max a₂ 0 with hb₂
  have hc₁0 : 0 ≤ c₁ := le_max_right _ _
  have hb₂0 : 0 ≤ b₂ := le_max_right _ _
  have hγb₂ : γ * b₂ < 1 := by
    rcases le_or_gt a₂ 0 with h | h
    · rw [hb₂, max_eq_right h, mul_zero]
      norm_num
    · rw [hb₂, max_eq_left h.le, mul_comm]
      exact (lt_div_iff₀ hγ).1 ha₂
  have hc₁p : c₁ < (1 - 2 * η / γ) * (1 - 1 / (4 / γ ^ 2)) := by
    rcases le_or_gt (-a₁ / γ) 0 with h | h
    · rw [hc₁, max_eq_right h]
      apply mul_pos hp
      have : 1 / (4 / γ ^ 2) < 1 := by rw [div_lt_one (by linarith)]; exact hκ4
      linarith
    · rw [hc₁, max_eq_left h.le]
      conv_rhs => rhs; rhs; equals γ ^ 2 / 4 => field_simp
      refine lt_of_le_of_lt ?_ hroom
      exact div_le_div_of_nonneg_right (by linarith) hγ.le
  -- the measurable pieces
  have hB : ∀ n : ℕ, AEMeasurable (fun ω => M ω (Metric.ball 0 (Real.exp (-n)))) P :=
    fun n => aemeasurable_measure_functional P X hX γ hγ hγ2 M hM
      (Measure.measurable_coe Metric.isOpen_ball.measurableSet)
  have hT0 :=
    aemeasurable_measure_functional P X hX γ hγ hγ2 M hM (measurable_poleTotalMass γ η 0)
  have hL :=
    aemeasurable_measure_functional P X hX γ hγ hγ2 M hM (measurable_poleLocalMass γ η)
  have hV1 : AEMeasurable (fun ω =>
      1 + poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) ^ c₁) P :=
    aemeasurable_const.add (hT0.pow_const _)
  have hV2 : AEMeasurable (fun ω =>
      1 + poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ (-(b₂ / γ))) P :=
    aemeasurable_const.add (hL.pow_const _)
  -- term 1: a nonpositive charge
  obtain ⟨r₁, hr₁1, hr₁4, hr₁c⟩ := exists_holder_exponent hc₁0 hκ4 hc₁p
  obtain ⟨Cb₁, -, hCb₁⟩ := exists_lintegral_ball_rpow_le P X hX γ hγ hγ2 M hM hr₁4
  have hq₁ : 1 ≤ r₁ / (r₁ - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨K₁, hK₁0, hK₁⟩ := holder_decay hB hV1 hr₁1 hCb₁ (by
    refine lintegral_one_add_rpow_lt_top hq₁ ?_
    rcases eq_or_lt_of_le hc₁0 with h0 | h0
    · simp [← h0, zero_mul]
    · exact lintegral_totalMass_rpow_lt_top P X hX γ hγ hγ2 M hM hη
        (mul_pos h0 (by linarith)) hr₁c)
  -- term 2: a positive charge
  set r₂ : ℝ := min ((1 + 4 / γ ^ 2) / 2) (1 + (1 - γ * b₂) / γ ^ 2) with hr₂
  have hr₂1 : 1 < r₂ := by
    refine lt_min (by linarith) ?_
    have : 0 < (1 - γ * b₂) / γ ^ 2 := div_pos (by linarith) (by positivity)
    linarith
  have hr₂4 : r₂ < 4 / γ ^ 2 := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨Cb₂, -, hCb₂⟩ := exists_lintegral_ball_rpow_le P X hX γ hγ hγ2 M hM hr₂4
  have hq₂ : 1 ≤ r₂ / (r₂ - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨K₂, hK₂0, hK₂⟩ := holder_decay hB hV2 hr₂1 hCb₂ (by
    refine lintegral_one_add_rpow_lt_top hq₂ ?_
    have hs : 0 ≤ b₂ / γ := div_nonneg hb₂0 hγ.le
    rcases eq_or_lt_of_le hs with h0 | h0
    · simp [← h0, neg_zero, zero_mul]
    · have hq : 0 < b₂ / γ * (r₂ / (r₂ - 1)) := mul_pos h0 (by linarith)
      have h := lintegral_localMass_rpow_neg_lt_top P X hX γ hγ hγ2 M hM hη hηγ hq
      rwa [neg_mul])
  -- the rates
  set κ₁ : ℝ := (γ * Q γ * r₁ - γ ^ 2 * r₁ ^ 2 / 2) / r₁ with hκ₁
  set κ₂ : ℝ := (γ * Q γ * r₂ - γ ^ 2 * r₂ ^ 2 / 2) / r₂ - γ * b₂ with hκ₂
  have hκ₁0 : 0 < κ₁ := by
    rw [hκ₁, ballExponent_div (by linarith), hγQ]
    have : γ ^ 2 * r₁ < 4 := by
      have := (lt_div_iff₀ (by positivity)).1 hr₁4
      linarith
    linarith only [this, sq_nonneg γ]
  have hκ₂0 : 0 < κ₂ := by
    rw [hκ₂, ballExponent_div (by linarith), hγQ]
    have h1 : r₂ ≤ 1 + (1 - γ * b₂) / γ ^ 2 := min_le_right _ _
    have h2 : γ ^ 2 * r₂ ≤ γ ^ 2 + (1 - γ * b₂) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ γ ^ 2)
      rwa [mul_add, mul_one, mul_div_cancel₀ _ (by positivity)] at this
    linarith only [h2, hγb₂]
  refine ⟨2 * K₁ + 2 * K₂ * Real.exp (γ * b₂), min κ₁ κ₂, by positivity, lt_min hκ₁0 hκ₂0,
    fun a ha n => ?_⟩
  have hA : AEMeasurable (fun ω => 2 * (M ω (Metric.ball 0 (Real.exp (-n))) *
      (1 + poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) ^ c₁))) P :=
    ((hB n).mul hV1).const_mul _
  refine (lintegral_mono (fun ω => cutoffIncrement_le hγ hη hηγ ha n _)).trans ?_
  rw [lintegral_add_left' hA,
    lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
  refine le_trans (add_le_add (mul_le_mul_right (hK₁ n) _) (mul_le_mul_right (hK₂ n) _)) ?_
  refine le_of_eq_of_le ?_ (ofReal_add_exp_le (by positivity) (by positivity) n)
  rw [show 2 = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  · ring
  · rw [hκ₂, mul_assoc (2 * K₂), ← Real.exp_add]
    conv_lhs => equals 2 * K₂ * (Real.exp (γ * b₂ * (n + 1)) *
      Real.exp (-((γ * Q γ * r₂ - γ ^ 2 * r₂ ^ 2 / 2) / r₂) * n)) =>
      ring
    rw [← Real.exp_add]
    congr 2
    ring

end DOZZ.Proofs
