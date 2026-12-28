module

public import OAI.NumberTheory.DirichletL.CubicSieve.Smoothed
public import OAI.NumberTheory.DirichletL.CubicSieve.Majorant
public import OAI.NumberTheory.DirichletL.CubicSieve.ZeroMode

public section

namespace OAI.SevenEighths.CubicSieve

open EisensteinSchwartzPoisson

open scoped Classical SchwartzMap

noncomputable section

local notation "O" => ActualEisensteinCubic.O

theorem cubic_smoothed_frequency_recurrence_all (W) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n : Type*} [Fintype n] [DecidableEq n]
        (ε : ℝ) (hε : 0 < ε) (M N : ℝ) (_hM : 0 < M) (_hN : 1 ≤ N)
        (cols : n → Ideal O) (_hc : Function.Injective cols)
        (_hcols : ∀ j, Admissible (cols j) ∧ N / 2 ≤ Ideal.absNorm (cols j) ∧
          Ideal.absNorm (cols j) ≤ N)
        (a : n → ℂ),
        ‖cubicSmoothedCoprime cols a W M‖ ≤
          M * ((2 / N * ∑ j, ‖a j‖^2) * ‖paperRadialFourier W 0‖ + C * (IdealCoprimeSieveOperator.supportConstant ε hε * N^ε) *
            (2 / N * ∑ j, ‖a j‖^2) * ∑' l : ℕ, frequencyMajorant M N l) := by
  obtain ⟨C, hC, hshell⟩ := cubic_dual_shell_bound W 3
  refine ⟨C, hC, ?_⟩
  intro n _ _ ε hε M N hM hN cols hc hcols a
  have hN0 : 0 < N := by linarith
  let f : O → ℂ := cubicDualRow cols (fun j => (hcols j).1) a W M
  let B : ℝ := C * (IdealCoprimeSieveOperator.supportConstant ε hε * N^ε) *
    (2 / N * ∑ j, ‖a j‖^2)
  have hblock (l : ℕ) : ‖∑ h : frequencyDyad l, f h.val‖ ≤ B * frequencyMajorant M N l := by
    have hp := hshell ε hε M _ N hM (by positivity) hN0
      _ cols Subtype.val_injective hc
      (fun h => (frequencyDyad_bounds l h.val h.property).2) hcols a
    exact (norm_sum_le _ _).trans (by
        rw [show B * frequencyMajorant M N l = C * (elementSieveNorm (2^l) N * (IdealCoprimeSieveOperator.supportConstant ε hε * N^ε) * (2 / N * ∑ j, ‖a j‖^2)) / (1 + M * 2^l / N^2)^3 by
            dsimp only [B, frequencyMajorant]
            ring]
        apply (le_div_iff₀ (by positivity)).mpr
        grind)
  have hg := (frequencyMajorant_summable M N hM hN).mul_left B
  have hb := (hg.of_norm_bounded hblock).hasSum.norm_le_of_bounded hg.hasSum hblock
  rw [tsum_mul_left] at hb
  rw [cubicSmoothedCoprime_poisson cols (fun j => (hcols j).1) a W M hM, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  rw [show ∑' h : O, f h = f 0 + ∑' j : ℕ, ∑ h : frequencyDyad j, f h.val by
      have hf := (cubicDualRow_summable cols (fun j => (hcols j).1) a W M hM)
      rw [show ∑' h : O, f h = f 0 + ∑' h : {h : O // h ≠ 0}, f h.val by
          have hs := (hf.sum_add_tsum_compl (s := {0})).symm
          rw [show (↑({0} : Finset O))ᶜ = {h : O | h ≠ 0} by
              ext h
              simp] at hs
          simpa only [Finset.sum_singleton, Set.coe_ofPred] using hs]
      congr 1
      let g := (fun h => f h.val) ∘ frequencyDyadicEquiv.symm
      calc
        _ = _ := (frequencyDyadicEquiv.symm.tsum_eq _).symm
        _ = _ := Summable.tsum_sigma' (fun _ => (hasSum_fintype _).summable) (frequencyDyadicEquiv.symm.summable_iff.mpr (hf.subtype _))
        _ = _ := by
          apply tsum_congr
          intro j
          rw [tsum_fintype]
          rfl]
  apply mul_le_mul_of_nonneg_left _ hM.le
  exact (norm_add_le _ _).trans (add_le_add
    (cubicDualRow_zero_bound cols (fun j => (hcols j).1) hc a W M N hN0
      (fun j => (hcols j).2.1)) hb)
