module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Erdos821.P5.MomentNumerics

@[expose] public noncomputable section

namespace Erdos821.P5Mellin
open scoped ContDiff
open Erdos821.Blueprint.Analytic

def coordinateEval : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

section
variable (hi : ℝ) (bounds : ℕ → ℝ)

def expCompDerivativeConstant (n : ℕ) : ℝ :=
  ∑ c : OrderedFinpartition n, bounds c.length * max 1 hi ^ n

def piExpCompDerivativeConstant (n : ℕ) : ℝ :=
  expCompDerivativeConstant hi bounds n * ‖coordinateEval‖ ^ n

variable (hbounds : ∀ j, 0 ≤ bounds j) (n : ℕ)
include hbounds

theorem expCompDerivativeConstant_nonneg :
    0 ≤ expCompDerivativeConstant hi bounds n := by
  apply Finset.sum_nonneg
  intro c hc
  bound

theorem piExpCompDerivativeConstant_nonneg :
    0 ≤ piExpCompDerivativeConstant hi bounds n := mul_nonneg (expCompDerivativeConstant_nonneg hi bounds hbounds n)
    <| pow_nonneg (norm_nonneg coordinateEval) _

end

section
variable (x C lo hi : ℝ) (bounds : ℕ → ℝ) (Ψ : ℝ → ℂ) (hC : 0 < C) (hbounds : ∀ j, 0 ≤ bounds j)
  (hcut : CutoffBound x C lo hi Ψ bounds) (hL : 1 ≤ L x)
include hC hbounds hcut hL

theorem exp_comp_iteratedDeriv_bound :
    ∀ n r, ‖iteratedDeriv n (fun u : ℝ => Ψ <| Real.exp u) r‖ ≤
      expCompDerivativeConstant hi bounds n * L x ^ (C * ((n : ℝ) + 1)) := by
  intro n r
  let H := max 1 hi
  have hH1 := le_max_left 1 hi
  have hHhi := le_max_right 1 hi
  have hLpos := lt_of_lt_of_le zero_lt_one hL
  have hΨtsupport : tsupport Ψ ⊆ Set.Icc lo hi := by
    change closure (Function.support Ψ) ⊆ Set.Icc lo hi
    exact closure_minimal hcut.2.1 isClosed_Icc
  have hformula := iteratedDeriv_scomp_eq_sum_orderedFinpartition
    (g := Ψ) (f := Real.exp) (x := r) (i := n)
    hcut.1.contDiffAt Real.contDiff_exp.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞)
  change ‖iteratedDeriv n (Ψ ∘ Real.exp) r‖ ≤ _
  rw [hformula]
  calc
    _ ≤ ∑ c : OrderedFinpartition n,
        bounds c.length * H ^ n * L x ^ (C * ((n : ℝ) + 1)) := le_trans (norm_sum_le _ _) (by
          apply Finset.sum_le_sum
          intro c hc
          have hExpDeriv (k : ℕ) : iteratedDeriv k Real.exp r = Real.exp r := by
            simpa using congrFun (iteratedDeriv_exp_const_mul k 1) r
          have hTermBound :
              ‖(∏ j : Fin c.length, iteratedDeriv (c.partSize j) Real.exp r) •
                  iteratedDeriv c.length Ψ (Real.exp r)‖ ≤
                bounds c.length * H ^ n * L x ^ (C * ((n : ℝ) + 1)) := by
            by_cases hzero : iteratedDeriv c.length Ψ (Real.exp r) = 0
            · simpa [hzero] using (mul_nonneg (mul_nonneg (hbounds c.length)
                    <| pow_nonneg (le_trans (by norm_num) hH1) _)
                    <| Real.rpow_nonneg hLpos.le _)
            · have hExpLeH : Real.exp r ≤ H := by
                by_contra hnot
                have hgtHi : hi < Real.exp r := lt_of_le_of_lt hHhi <| lt_of_not_ge hnot
                have hts : Real.exp r ∈ tsupport Ψ :=
                  support_iteratedFDeriv_subset c.length <| Function.mem_support.mpr <| by
                    intro hfd
                    apply hzero
                    apply norm_eq_zero.mp
                    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hfd]
                    simp
                exact not_le_of_gt hgtHi (hΨtsupport hts).2
              have hFactor :
                  ‖∏ j : Fin c.length, iteratedDeriv (c.partSize j) Real.exp r‖ ≤ H ^ n := by
                rw [show (∏ j : Fin c.length, iteratedDeriv (c.partSize j) Real.exp r) =
                  Real.exp r ^ c.length by simp [hExpDeriv],
                  Real.norm_eq_abs, abs_of_nonneg <| pow_nonneg (Real.exp_pos r).le _]
                exact le_trans (pow_le_pow_left₀ (Real.exp_pos r).le hExpLeH _) <| by
                    apply pow_le_pow_right₀ hH1
                    exact OrderedFinpartition.length_le c
              have hLogPow :
                  L x ^ (C * ((c.length : ℝ) + 1)) ≤ L x ^ (C * ((n : ℝ) + 1)) := by
                apply Real.rpow_le_rpow_of_exponent_le hL
                have hlen : (c.length : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast OrderedFinpartition.length_le c
                nlinarith
              exact le_trans
                (le_of_eq_of_le
                  (norm_smul _ _)
                  <| mul_le_mul hFactor (hcut.2.2 c.length <| Real.exp r) (norm_nonneg _)
                    <| pow_nonneg (le_trans (by norm_num) hH1) _)
                <| le_of_le_of_eq
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hLogPow <| hbounds c.length)
                    <| pow_nonneg (le_trans (by norm_num) hH1) _)
                  <| by ring
          exact hTermBound)
    _ = _ := by
      simp only [expCompDerivativeConstant, H]
      rw [Finset.sum_mul]

theorem pi_exp_comp_iteratedFDeriv_bound :
    ∀ j y, ‖iteratedFDeriv ℝ j
        ((Ψ ∘ Real.exp) ∘ coordinateEval) y‖ ≤
      piExpCompDerivativeConstant hi bounds j * L x ^ (C * ((j : ℝ) + 1)) := by
  intro j y
  have hscalar := exp_comp_iteratedDeriv_bound x C lo hi bounds Ψ hC hbounds hcut hL j
    <| coordinateEval y
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (Ψ ∘ Real.exp) <| coordinateEval y‖ *
          ∏ _ : Fin j, ‖coordinateEval‖ :=
      le_of_eq_of_le (by rw [coordinateEval.iteratedFDeriv_comp_right
            (hcut.1.comp Real.contDiff_exp) y (i := j) <| by simp]) <| ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedDeriv j (Ψ ∘ Real.exp) <| coordinateEval y‖ *
          ‖coordinateEval‖ ^ j := by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    _ ≤ piExpCompDerivativeConstant hi bounds j * L x ^ (C * ((j : ℝ) + 1)) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right hscalar <| pow_nonneg (norm_nonneg _) _) <| by
        simp only [piExpCompDerivativeConstant]
        ring

end

theorem mellinCharacter_eq_fourier (ξ : Fin 1 → ℝ) (t : ℝ) :
    e (∑ i, ξ i * Real.log t) = mellin t (2 * Real.pi * ξ 0) := by
  rw [Erdos821.Blueprint.Analytic.e, Erdos821.Blueprint.Analytic.mellin]
  congr 1
  simp
  ring

open MeasureTheory Filter

theorem mellinCutoffTask_proof : Erdos821.P5Core.MellinCutoffTask := by
  intro hFourier C lo hi bounds hC hlo hlohi hbounds
  let R := |Real.log lo| + |Real.log hi| + 1
  have hR : 0 < R := by
    dsimp [R]
    positivity
  let bounds₁ := piExpCompDerivativeConstant hi bounds
  obtain ⟨Cf, K, hCf, hK, hFourierA⟩ :=
    hFourier 1 C R hC hR bounds₁ <| by
      intro j
      exact piExpCompDerivativeConstant_nonneg hi bounds hbounds j
  refine ⟨Cf, K, (lt_trans hC hCf), hK, ?_⟩
  intro A hA
  obtain ⟨KA, hKA, hEvent⟩ := hFourierA A hA
  refine ⟨KA, hKA, ?_⟩
  have hLlarge : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := by
    apply Filter.eventually_atTop.2
    refine ⟨Real.exp 1, ?_⟩
    intro x hx
    change 1 ≤ Real.log x
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos 1) hx
  filter_upwards [hEvent, hLlarge] with x hx hL
  intro Ψ hcut
  let F := (Ψ ∘ Real.exp) ∘ coordinateEval
  have hFsmooth : ContDiff ℝ ∞ F := by
    dsimp [F]
    exact hcut.1.comp Real.contDiff_exp |>.comp_continuousLinearMap
      (g := coordinateEval)
  have hFsupport : Function.support F ⊆ Metric.closedBall 0 R := by
    intro y hy
    have hFne : F y ≠ 0 := Function.mem_support.mp hy
    have hinterval := hcut.2.1 <| Function.mem_support.mpr <| by
      simpa [F, coordinateEval] using hFne
    have hloglo : Real.log lo ≤ y 0 := le_of_le_of_eq (Real.log_le_log hlo hinterval.1) <| Real.log_exp _
    have hloghi : y 0 ≤ Real.log hi := le_of_eq_of_le (Real.log_exp _).symm <| Real.log_le_log (Real.exp_pos _) hinterval.2
    have habs : |y 0| ≤ R := by
      apply abs_le.mpr
      constructor <;> dsimp [R] <;>
        nlinarith [neg_abs_le (Real.log lo), le_abs_self (Real.log hi),
          abs_nonneg (Real.log lo), abs_nonneg (Real.log hi)]
    have hyNorm : ‖y‖ ≤ R := by
      apply pi_norm_le_iff_of_nonneg (x := y) (r := R) hR.le |>.2
      intro i
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst i
      change |y 0| ≤ R
      exact habs
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact hyNorm
  obtain ⟨a, ha, hMass, hRepresentation, hTail⟩ :=
    hx  F hFsmooth hFsupport <| by
      intro j y
      change ‖iteratedFDeriv ℝ j ((Ψ ∘ Real.exp) ∘ coordinateEval) y‖ ≤ _
      exact pi_exp_comp_iteratedFDeriv_bound x C lo hi bounds Ψ hC hbounds hcut hL j y
  refine ⟨a, ha, hMass, ?_, hTail⟩
  intro t ht
  let y : Fin 1 → ℝ := fun _ => Real.log t
  calc
    _ = _ := by
      simp [F, y, coordinateEval, Real.exp_log ht]
    _ = _ := hRepresentation y
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [show e (∑ i, ξ i * y i) = mellin t (2 * Real.pi * ξ 0) by
        exact mellinCharacter_eq_fourier ξ t]

end Erdos821.P5Mellin
