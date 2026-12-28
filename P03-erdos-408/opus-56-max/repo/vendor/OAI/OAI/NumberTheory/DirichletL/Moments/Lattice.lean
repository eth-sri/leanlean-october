module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.Moments.Basic
public import Mathlib.Analysis.Normed.Ring.Finite

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap ContDiff

local notation "O" => ActualEisensteinCubic.O

namespace SevenEighths.CenteredMomentLattice

open ConcreteTraceCRT EisensteinSchwartzPoisson QuadraticInitialBound

section
variable (W : 𝓢(ℝ, ℂ))

theorem radial_zero_mode_error (t) (ht : 0 < t)
    (A : O → ℂ) (B) (hB : 0 ≤ B) (hA : ∀ h, ‖A h‖ ≤ B) :
    ‖t • ∑' h : O, A h * paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2) -
      t • (A 0 * paperRadialFourier W 0)‖ ≤ B * pvControl W := by
  let F : O → ℂ := fun h => A h * paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2)
  have hs := paperRadialFourier_lattice_summable_norm W t ht
  have hF (h : O) : ‖F h‖ ≤ B * ‖paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA h) (norm_nonneg _)
  have hFs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF (hs.mul_left B)
  have hsplit := hFs.of_norm.tsum_eq_add_tsum_ite 0
  have htail : (∑' h : O, if h = 0 then 0 else F h) =
      ∑' h : {h : O // h ≠ 0}, F h := by
    rw [← tsum_subtype_eq_of_support_subset (s := {h : O | h ≠ 0}) (by
      intro h hh hz
      subst h
      exact hh (by simp))]
    apply tsum_congr
    grind
  rw [← show F 0 = A 0 * paperRadialFourier W 0 by simp only [F, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero], ← smul_sub, show ∑' h : O, F h - F 0 = ∑' h : {h : O // h ≠ 0}, F h by grind, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (by
          calc
            _ ≤ _ := norm_tsum_le_tsum_norm (hFs.subtype _)
            _ ≤ ∑' h : {h : O // h ≠ 0}, B *
                ‖paperRadialFourier W (t * ‖eisEmbedding h.val‖ ^ 2)‖ :=
              (hFs.subtype _).tsum_le_tsum (fun h => hF h) ((hs.subtype _).mul_left B)
            _ = _ := tsum_mul_left) ht.le
    _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pv_lattice_bound W t ht) hB

theorem periodic_lattice_volume_error (X) (hX : 0 < X)
    (c : O) (hc : c ≠ 0) (P : O ⧸ Ideal.span {c} → ℂ) :
    letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
    letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
    ‖ ∑' z : O, P (Ideal.Quotient.mk (Ideal.span {c}) z) *
        W (‖eisEmbedding z‖ ^ 2 / X) -
      (X / ‖eisEmbedding c‖ ^ 2 : ℝ) •
        ((∑ r : O ⧸ Ideal.span {c}, P r) * paperRadialFourier W 0)‖ ≤
      (∑ r : O ⧸ Ideal.span {c}, ‖P r‖) * pvControl W := by
  classical
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hc
  let A : O → ℂ := fun h => ∑ r : O ⧸ Ideal.span {c},
    P r * ψ (Ideal.Quotient.mk (Ideal.span {c}) h * r)
  let B : ℝ := ∑ r : O ⧸ Ideal.span {c}, ‖P r‖
  have hA (h : O) : ‖A h‖ ≤ B := by
    apply (norm_sum_le _ _).trans
    dsimp only [B]
    simp
  have hA0 : A 0 = ∑ r : O ⧸ Ideal.span {c}, P r := by
    simp only [A, map_zero, zero_mul, AddChar.map_zero_eq_one, mul_one]
  have h := radial_zero_mode_error W _
    (div_pos hX (sq_pos_of_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero hc)))) A B (by positivity) hA
  rw [actual_radial_paper_poisson_trace W X hX c hc P]
  grind

end

theorem logPhase_eq_normPower (t x) (hx : 0 < x) :
    FourierBridge.logPhase (t / (2 * Real.pi)) (Real.log x) =
      x ^ (Complex.I * t) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))]
  unfold FourierBridge.logPhase
  rw [← Complex.ofReal_log hx.le]
  congr 1
  push_cast
  field_simp

variable (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) (t : ℝ)

def normPowerProfile  :=
  CompletedHeight.uniformTwistedSchwartz W a b ha hs hW (t / (2 * Real.pi))

theorem normPowerProfile_apply (x) :
    normPowerProfile W a b ha hs hW t x = x ^ (Complex.I * t) * W x := by
  rw [normPowerProfile, CompletedHeight.uniformTwistedSchwartz_apply]
  unfold CompletedHeight.normTwistedSource
  by_cases hx : W x = 0
  · grind
  · rw [logPhase_eq_normPower t x (lt_of_lt_of_le ha (hs hx).1)]
