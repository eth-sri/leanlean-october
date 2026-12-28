module

public import OAI.NumberTheory.DirichletL.Hecke.Boundary
public import OAI.NumberTheory.DirichletL.LogarithmicControl
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public noncomputable section

namespace OAI

open Set Metric Filter Complex ActualEisensteinCubic SevenEighths.IdealEuler

open SmoothMobiusCorrection (PrimeIdeal)

namespace SevenEighths.HeckeEulerLog

def eulerLog (a) (s)  :=
  ∑' P : PrimeIdeal, -Complex.log (1 - weighted a s P.val)

def majorant (σ : ℝ) (P : PrimeIdeal)  :=
  3 / 2 * (Ideal.absNorm P.val : ℝ) ^ (-σ)

theorem majorant_summable {σ } (hσ : 1 < σ) : Summable (majorant σ) := by
  convert (SmoothMobiusCorrection.prime_norm_series_summable (σ - 1)
        (by linarith)).mul_left (3 / 2) using 1
  ext P
  unfold majorant
  congr 2
  ring

section
variable (a : Ideal O →*₀ ℂ)

section
variable (ha : ∀ I, ‖a I‖ ≤ 1) (P : PrimeIdeal) {s : ℂ} {σ : ℝ}
include ha

theorem weighted_norm_le (hs : σ ≤ s.re) :
    ‖weighted a s P.val‖ ≤ Ideal.absNorm P.val ^ (-σ) := by
  change ‖a P.val * CubicEisenstein.fullIdealWeight s P.val‖ ≤ _
  simp only [CubicEisenstein.fullIdealWeight, P.property.ne_zero, ite_false, norm_mul]
  change ‖a P.val‖ * ‖SmoothMobiusCorrection.primeNormPower P s‖ ≤ _
  rw [SmoothMobiusCorrection.norm_primeNormPower]
  exact (mul_le_of_le_one_left (by positivity) (ha _)).trans
    (Real.rpow_le_rpow_of_exponent_le (by
        exact_mod_cast by have := SmoothMobiusCorrection.prime_norm_two_le P; omega) (neg_le_neg hs))

theorem log_factor_norm_le (hσ : 1 ≤ σ) (hs : σ ≤ s.re) :
    ‖-Complex.log (1 - weighted a s P.val)‖ ≤ majorant σ P := by
  have h := Complex.norm_log_one_add_half_le_self
    (z := -weighted a s P.val) (by simpa using (by
        refine (weighted_norm_le a ha P (hσ.trans hs)).trans ?_
        rw [Real.rpow_neg_one]
        have hn : (2 : ℝ) ≤ Ideal.absNorm P.val := by
          exact_mod_cast SmoothMobiusCorrection.prime_norm_two_le P
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)))
  simp only [norm_neg, ← sub_eq_add_neg] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_left (weighted_norm_le a ha P hs) (by norm_num))

end

theorem weighted_differentiable (P : PrimeIdeal) :
    Differentiable ℂ (fun s ↦ weighted a s P.val) := by
  change Differentiable ℂ (fun s ↦ a P.val * CubicEisenstein.fullIdealWeight s P.val)
  simp only [CubicEisenstein.fullIdealWeight, P.property.ne_zero, ite_false]
  exact (differentiable_id.neg.const_cpow (Or.inl (by exact_mod_cast (SmoothMobiusCorrection.prime_norm_pos P).ne'))).const_mul _

section
variable (ha : ∀ I, ‖a I‖ ≤ 1)
include ha

theorem eulerLog_differentiableOn_halfplane
    {σ } (hσ : 1 < σ) : DifferentiableOn ℂ (eulerLog a) {s : ℂ | σ < s.re} := by
  apply Complex.differentiableOn_tsum_of_summable_norm (majorant_summable hσ)
  · intro P
    exact (show DifferentiableOn ℂ (fun s ↦ -Complex.log (1 - weighted a s P.val)) {s : ℂ | 1 < s.re} by
        intro s hs
        change 1 < s.re at hs
        have hn := prime_norm_lt_one a ha s (by linarith) P
        exact ((Complex.differentiableAt_log (show 1 - weighted a s P.val ∈ Complex.slitPlane by
            simpa only [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one
              (z := -weighted a s P.val) (by simpa using hn))).comp s
          ((differentiableAt_const 1).sub (weighted_differentiable a P s))).neg.differentiableWithinAt).mono (fun s hs ↦ hσ.trans hs)
  · exact isOpen_lt continuous_const Complex.continuous_re
  · intro P s hs
    exact log_factor_norm_le a ha P hσ.le hs.le

theorem eulerLog_differentiableOn :
    DifferentiableOn ℂ (eulerLog a) {s : ℂ | 1 < s.re} := by
  intro s hs
  change 1 < s.re at hs
  have hmem : s ∈ {w : ℂ | (1 + s.re) / 2 < w.re} := by dsimp; linarith
  exact ((eulerLog_differentiableOn_halfplane a ha (by linarith) s hmem).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem)).differentiableWithinAt

theorem exp_eulerLog_eq_series
    (s) (hs : 1 < s.re) : Complex.exp (eulerLog a s) = series a s :=
  SevenEighths.HeckeBoundary.exp_log_euler_eq_series a ha s hs

end

end

def eulerLogBound  := 1 + ∑' P : PrimeIdeal, majorant (3 / 2) P

theorem eulerLogBound_ge_one : 1 ≤ eulerLogBound := by
  unfold eulerLogBound
  have h : 0 ≤ ∑' P : PrimeIdeal, majorant (3 / 2) P :=
    tsum_nonneg (fun P ↦ by unfold majorant; positivity)
  linarith

theorem eulerLog_norm_le (a) (ha : ∀ I, ‖a I‖ ≤ 1)
    {s } (hs : 3 / 2 ≤ s.re) : ‖eulerLog a s‖ ≤ eulerLogBound := by
  have hb : ∀ P : PrimeIdeal, ‖-Complex.log (1 - weighted a s P.val)‖ ≤ majorant (3 / 2) P :=
    fun P ↦ log_factor_norm_le a ha P (by norm_num) hs
  have hsum := majorant_summable (by norm_num : (1 : ℝ) < 3 / 2)
  have hnorm := hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  calc
    _ ≤ _ :=
      norm_tsum_le_tsum_norm hnorm
    _ ≤ _ := hnorm.tsum_le_tsum hb hsum
    _ ≤ eulerLogBound := by unfold eulerLogBound; linarith

theorem inner_disk_re {t : ℝ} {s }
    (hs : s ∈ closedBall (2 + (t : ℂ) * Complex.I) (1 / 2)) : 3 / 2 ≤ s.re := by
  have hn : ‖ 2 + (t : ℂ) * Complex.I - s‖ ≤ 1 / 2 := by
    simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hs
  have hr := Complex.re_le_norm (2 + t * Complex.I - s)
  norm_num at hr
  linarith

def principalLog (s)  := Complex.log (1 - 2 / (s + 1))

theorem norm_two_div_add_one_lt_one {s : ℂ} (hs : 1 < s.re) :
    ‖(2 : ℂ) / (s + 1)‖ < 1 := by
  have hr := Complex.re_le_norm (s + 1)
  norm_num at hr
  rw [norm_div]
  norm_num only [Complex.norm_ofNat]
  exact (div_lt_one (by linarith)).mpr (by linarith)

theorem principalLog_differentiableOn :
    DifferentiableOn ℂ principalLog {s : ℂ | 1 < s.re} := by
  intro s hs
  change 1 < s.re at hs
  have hnorm := norm_two_div_add_one_lt_one hs
  exact ((Complex.differentiableAt_log (show 1 - (2 : ℂ) / (s + 1) ∈ Complex.slitPlane by
      simpa only [sub_eq_add_neg, neg_div] using Complex.mem_slitPlane_of_norm_lt_one
        (z := -(2 : ℂ) / (s + 1)) (by simpa using hnorm))).comp s
    ((differentiableAt_const 1).sub ((differentiableAt_const 2).div
      (differentiableAt_id.add_const 1) (by
          intro h
          have hre := congrArg Complex.re h
          norm_num at hre
          linarith)))).differentiableWithinAt

variable (a : Ideal O →*₀ ℂ)

def principalEulerLog (s)  := principalLog s + eulerLog a s

variable (ha : ∀ I, ‖a I‖ ≤ 1) {s : ℂ}
include ha

theorem exp_principalEulerLog (hs : 1 < s.re) :
    Complex.exp (principalEulerLog a s) = (s - 1) / (s + 1) * series a s := by
  rw [principalEulerLog, Complex.exp_add, show Complex.exp (principalLog s) = (s - 1) / (s + 1) by
      have hs1 : s + 1 ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        norm_num at hre
        linarith
      rw [principalLog, Complex.exp_log (SmoothMobiusCorrection.one_sub_ne_zero
        (norm_two_div_add_one_lt_one hs))]
      field_simp
      ring, exp_eulerLog_eq_series a ha s hs]

theorem principalEulerLog_norm_le (hs : 3 / 2 ≤ s.re) : ‖principalEulerLog a s‖ ≤ 3 + eulerLogBound :=
  (norm_add_le _ _).trans (add_le_add (by
      have hb := show ‖(2 : ℂ) / (s + 1)‖ ≤ 4 / 5 by
          have hr := Complex.re_le_norm (s + 1)
          norm_num at hr
          rw [norm_div]
          norm_num only [Complex.norm_ofNat]
          exact (div_le_iff₀ (by linarith)).mpr (by linarith)
      have h := Complex.norm_log_one_add_le (show ‖-2 / (s + 1)‖ < 1 by simpa using hb.trans_lt (by norm_num : (4 : ℝ) / 5 < 1))
      rw [show ‖-2 / (s + 1)‖ = ‖2 / (s + 1)‖ by simp, show 1 + -2 / (s + 1) = 1 - 2 / (s + 1) by ring] at h
      change ‖principalLog s‖ ≤ _ at h
      have hinv : (1 - ‖2 / (s + 1)‖)⁻¹ ≤ 5 := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
        linarith
      nlinarith [norm_nonneg (2 / (s + 1))]) (eulerLog_norm_le a ha hs))
