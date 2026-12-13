/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DualMu
import DOZZ.Upsilon.Continuation
import DOZZ.Upsilon.FullShifts
import DOZZ.Upsilon.Uniqueness
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.Real.Irrational

/-! # Zero structure of the entire Upsilon function -/

@[expose] public section

open Complex Filter Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

private noncomputable def uLeftF (γ : ℝ) (z : ℂ) : ℂ :=
  ((γ / 2 : ℝ) : ℂ) ^ ((γ : ℂ) * z - 1) * Complex.Gamma (1 - ((γ / 2 : ℝ) : ℂ) * z) *
    (Complex.Gamma (((γ / 2 : ℝ) : ℂ) * z))⁻¹

/-- The derivative at zero is the value one half-period to the right. -/
theorem IsUpsilon.deriv_zero {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) : deriv U 0 = U (γ / 2) := by
  set b : ℂ := ((γ / 2 : ℝ) : ℂ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hbC : b = (γ : ℂ) / 2 := by dsimp [b]; push_cast; ring
  have hRecip0 : HasDerivAt (fun z : ℂ => (Complex.Gamma z)⁻¹) 1 0 := by
    have hG := Complex.tendsto_self_mul_Gamma_nhds_zero
    have hInv : Tendsto (fun z : ℂ => (z * Complex.Gamma z)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
      simpa using hG.inv₀ one_ne_zero
    have hEq : (fun z : ℂ => (z * Complex.Gamma z)⁻¹) =ᶠ[𝓝[≠] 0] fun z => z⁻¹ * (Complex.Gamma z)⁻¹ := by
      filter_upwards [hG.eventually (isOpen_ne.mem_nhds one_ne_zero)] with z hz
      have h1 : z ≠ 0 := fun h => by simp [h] at hz
      field_simp [h1, (mul_ne_zero_iff.1 hz).2]
    exact hasDerivAt_iff_tendsto_slope_zero.2 (by simpa [Complex.Gamma_zero] using (tendsto_congr' hEq).1 hInv)
  have hRecip : HasDerivAt (fun z : ℂ => (Complex.Gamma (b * z))⁻¹) b 0 := by
    have h0 : HasDerivAt (fun z : ℂ => (Complex.Gamma z)⁻¹) 1 (b * 0) := by simpa using hRecip0
    simpa [Function.comp_def] using h0.comp 0 (show HasDerivAt (fun z : ℂ => b * z) b 0 by simpa using hasDerivAt_const_mul b)
  have hUnit : DifferentiableAt ℂ (fun z : ℂ => b ^ ((γ : ℂ) * z - 1) * Complex.Gamma (1 - b * z)) 0 :=
    (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hb)).mul
      ((show DifferentiableAt ℂ Complex.Gamma (1 - b * 0) by simpa using Complex.differentiableAt_Gamma_one).fun_comp' 0 (by fun_prop))
  have hLF : HasDerivAt (uLeftF γ) 1 0 := by
    have hA : HasDerivAt (uLeftF γ) _ 0 := hUnit.hasDerivAt.mul hRecip
    simpa [Complex.Gamma_zero, Complex.Gamma_one, Complex.cpow_neg, hb] using hA
  have hUs : DifferentiableAt ℂ (fun z : ℂ => U (z + b)) 0 := (hU.1 (0 + b)).fun_comp' 0 (by fun_prop)
  have hProd : HasDerivAt (fun z => uLeftF γ z * U (z + b)) (U b) 0 := by
    have hB := hLF.mul hUs.hasDerivAt
    simpa [Pi.mul_def, uLeftF, Complex.Gamma_zero] using hB
  have hLoc : U =ᶠ[𝓝 (0 : ℂ)] fun z => uLeftF γ z * U (z + b) := by
    filter_upwards [(Complex.isOpen_re_lt (2 / γ)).mem_nhds (show (0 : ℂ).re < 2 / γ by simp; positivity)] with z hz
    have hS := IsUpsilon.shift_b_reciprocal hγ hγ2 hU z hz
    simpa [uLeftF, b, hbC, mul_assoc] using hS.symm
  simpa [hbC] using (hProd.congr_of_eventuallyEq hLoc).deriv

private theorem IsUpsilon.zero_left_iff {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) (z : ℂ) (hz : z.re ≤ 0) :
    U z = 0 ↔ ∃ m n : ℕ, z = -((m : ℝ) * (γ / 2) + (n : ℝ) * (2 / γ) : ℝ) := by
  set b : ℂ := ((γ / 2 : ℝ) : ℂ)
  have hbR : 0 < γ / 2 := by positivity
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.2 hbR.ne'
  have hbC : b = (γ : ℂ) / 2 := by dsimp [b]; push_cast; ring
  have hprod : ∀ (N : ℕ) (w : ℂ), (∀ j ∈ Finset.range N, (w + (j : ℂ) * b).re < 2 / γ) →
      U w = U (w + (N : ℂ) * b) * ∏ j ∈ Finset.range N, uLeftF γ (w + (j : ℂ) * b) := by
    intro N; induction N with
    | zero => intro w _; simp
    | succ N ih =>
      intro w hw
      have h0 : w.re < 2 / γ := by simpa using hw 0 (Finset.mem_range.2 (Nat.succ_pos N))
      have h1 : uLeftF γ w * U (w + b) = U w := by
        simpa [uLeftF, b, hbC, mul_assoc] using IsUpsilon.shift_b_reciprocal hγ hγ2 hU w h0
      have htl := ih (w + b) fun j hj => by
        rw [show w + b + (j : ℂ) * b = w + ((j + 1 : ℕ) : ℂ) * b by push_cast; ring]
        exact hw (j + 1) (Finset.mem_range.2 (Nat.succ_lt_succ (Finset.mem_range.1 hj)))
      rw [← h1, htl, Finset.prod_range_succ']
      have hcongr : (∏ j ∈ Finset.range N, uLeftF γ (w + b + (j : ℂ) * b)) =
          ∏ j ∈ Finset.range N, uLeftF γ (w + ((j + 1 : ℕ) : ℂ) * b) :=
        Finset.prod_congr rfl fun j _ => by congr 1; push_cast; ring
      rw [hcongr, show w + b + (N : ℂ) * b = w + ((N + 1 : ℕ) : ℂ) * b by push_cast; ring]
      simp only [Nat.cast_zero, zero_mul, add_zero]; ring
  set y : ℝ := -z.re / (γ / 2)
  set N : ℕ := Nat.floor y + 1
  have hy0 : 0 ≤ y := div_nonneg (neg_nonneg.2 hz) hbR.le
  have hzy : z.re = -(y * (γ / 2)) := by dsimp [y]; field_simp [hbR.ne']
  have hN1 : y < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one y
  have hN2 : (N : ℝ) ≤ y + 1 := by dsimp [N]; push_cast; linarith [Nat.floor_le hy0]
  have hEnd0 : 0 < (z + (N : ℂ) * b).re := by simp [b, Complex.mul_re]; nlinarith
  have hEndB : (z + (N : ℂ) * b).re ≤ γ / 2 := by simp [b, Complex.mul_re]; nlinarith
  have hEndQ : (z + (N : ℂ) * b).re < Q γ := hEndB.trans_lt (by unfold Q; linarith [div_pos two_pos hγ])
  have hStageLe : ∀ j ∈ Finset.range N, (z + (j : ℂ) * b).re ≤ 0 := fun j hj => by
    have : (j : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)
    simp [b, Complex.mul_re] at hEndB ⊢; nlinarith
  have hform := hprod N z fun j hj => (hStageLe j hj).trans_lt (by positivity)
  have hEndNe : U (z + (N : ℂ) * b) ≠ 0 := by rw [hU.2 _ hEnd0 hEndQ]; exact Complex.exp_ne_zero _
  have hLF0 : ∀ {w : ℂ}, w.re ≤ 0 → (uLeftF γ w = 0 ↔ ∃ n : ℕ, b * w = -(n : ℂ)) := fun {w} hw => by
    have hre : 0 < (1 - b * w).re := by simp [b, Complex.mul_re]; nlinarith
    have hout : b ^ ((γ : ℂ) * w - 1) * Complex.Gamma (1 - b * w) ≠ 0 :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl hb)) (Complex.Gamma_ne_zero_of_re_pos hre)
    rw [uLeftF, mul_eq_zero, or_iff_right_of_imp (fun h => (hout h).elim), inv_eq_zero, Complex.Gamma_eq_zero_iff]
  have hLat : ∀ j n : ℕ, b * (z + (j : ℂ) * b) = -(n : ℂ) ↔ z = -((j : ℝ) * (γ / 2) + (n : ℝ) * (2 / γ) : ℝ) := fun j n => by
    constructor
    · intro h
      have : z = -(n : ℂ) / b - (j : ℂ) * b := by field_simp [hb]; linear_combination h
      rw [this, hbC]; push_cast; field_simp [show (γ : ℂ) ≠ 0 by exact_mod_cast hγ.ne']; ring
    · intro h; rw [h, hbC]; push_cast; field_simp [show (γ : ℂ) ≠ 0 by exact_mod_cast hγ.ne']; ring
  rw [hform, mul_eq_zero, or_iff_right_of_imp (fun h => (hEndNe h).elim), Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, hj, hf⟩
    obtain ⟨n, hn⟩ := (hLF0 (hStageLe j hj)).1 hf
    exact ⟨j, n, (hLat j n).1 hn⟩
  · rintro ⟨m, n, hrep⟩
    have hmle : (m : ℝ) ≤ y := by
      have hre : z.re = -((m : ℝ) * (γ / 2) + (n : ℝ) * (2 / γ)) := by simpa using congrArg Complex.re hrep
      dsimp [y]; rw [le_div_iff₀ hbR, hre]; linarith [show 0 ≤ (n : ℝ) * (2 / γ) by positivity]
    have hmN : m < N := by exact_mod_cast hmle.trans_lt hN1
    exact ⟨m, Finset.mem_range.2 hmN, (hLF0 (hStageLe m (Finset.mem_range.2 hmN))).2 ⟨n, (hLat m n).2 hrep⟩⟩

/-- The zeros are the two reflected negative reciprocal-Gamma lattices. -/
theorem IsUpsilon.eq_zero_iff {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) (z : ℂ) :
    U z = 0 ↔ ∃ m n : ℕ, z = -(m * (γ / 2) + n * (2 / γ) : ℝ) ∨
      z = (Q γ + m * (γ / 2) + n * (2 / γ) : ℝ) := by
  constructor
  · intro hz
    by_cases hl : z.re ≤ 0
    · obtain ⟨m, n, h⟩ := (IsUpsilon.zero_left_iff hγ hγ2 hU z hl).1 hz; exact ⟨m, n, Or.inl h⟩
    · by_cases hm : z.re < Q γ
      · exact (Complex.exp_ne_zero _ (by rw [← hU.2 z (lt_of_not_ge hl) hm, hz])).elim
      · obtain ⟨m, n, h⟩ := (IsUpsilon.zero_left_iff hγ hγ2 hU ((Q γ : ℂ) - z) (by simp; linarith)).1
          (by rw [IsUpsilon.reflect hγ hγ2 hU z, hz])
        refine ⟨m, n, Or.inr ?_⟩
        calc z = (Q γ : ℂ) - ((Q γ : ℂ) - z) := by ring
          _ = _ := by rw [h]; push_cast; ring
  · rintro ⟨m, n, rfl | rfl⟩
    · exact (IsUpsilon.zero_left_iff hγ hγ2 hU _ (by simp; linarith [show 0 ≤ (m : ℝ) * (γ / 2) + (n : ℝ) * (2 / γ) by positivity])).2 ⟨m, n, rfl⟩
    · have hrep : (Q γ : ℂ) - (Q γ + m * (γ / 2) + n * (2 / γ) : ℝ) = -((m : ℝ) * (γ / 2) + (n : ℝ) * (2 / γ) : ℝ) := by
        push_cast; ring
      rw [← IsUpsilon.reflect hγ hγ2 hU, hrep]
      exact (IsUpsilon.zero_left_iff hγ hγ2 hU _ (by simp; linarith [show 0 ≤ (m : ℝ) * (γ / 2) + (n : ℝ) * (2 / γ) by positivity])).2 ⟨m, n, rfl⟩

end DOZZ.Proofs
