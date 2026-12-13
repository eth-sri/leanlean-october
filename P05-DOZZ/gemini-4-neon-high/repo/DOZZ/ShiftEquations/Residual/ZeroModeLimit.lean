/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DozzFormula
public import DOZZ.Statements.Defs.IsUpsilon
public import DOZZ.Statements.Defs.SExp
import DOZZ.DOZZAlgebra.GenericLocus
import DOZZ.Upsilon.Uniqueness
import DOZZ.Upsilon.ZeroStructure
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The zero-mode limit of the DOZZ formula -/

@[expose] public section

open Filter Topology

namespace DOZZ.Proofs

/-- **The DOZZ companion at the zero mode.** As `α₁ → 2Q - α₂ - α₃` (so `s → 0`),
`μ^s Γ(s)⁻¹ D(α₁, α₂, α₃) → 2/γ`. -/
theorem dozzFormula_zeroMode_limit {γ μ : ℝ} {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hU : IsUpsilon γ U) {α₂ α₃ : ℝ} (h₂ : 0 < α₂) (h₂' : α₂ < Q γ) (h₃ : 0 < α₃)
    (h₃' : α₃ < Q γ) (h₁ : 0 < 2 * Q γ - α₂ - α₃) (h₁' : 2 * Q γ - α₂ - α₃ < Q γ) :
    Tendsto (fun t : ℝ => ((μ : ℂ) ^ (sExp γ t α₂ α₃ : ℂ) / Complex.Gamma (sExp γ t α₂ α₃)) *
        dozzFormula γ μ U t α₂ α₃) (𝓝[≠] (2 * Q γ - α₂ - α₃)) (𝓝 (2 / γ)) := by
  set t₀ : ℝ := 2 * Q γ - α₂ - α₃
  have ht₀ : t₀ + α₂ + α₃ = 2 * Q γ := by dsimp [t₀]; ring
  have hUne {x : ℝ} (hx : 0 < x) (hx' : x < Q γ) : U (x : ℂ) ≠ 0 := by
    rw [hU.2 (x : ℂ) (by simpa using hx) (by simpa using hx')]; exact Complex.exp_ne_zero _
  have hU0 : U 0 = 0 := (IsUpsilon.eq_zero_iff hγ hγ2 hU 0).2 ⟨0, 0, Or.inl (by simp)⟩
  have hD : deriv U 0 ≠ 0 := by
    rw [IsUpsilon.deriv_zero hγ hγ2 hU]
    have h2 : 0 < 2 / γ := by positivity
    simpa using hUne (x := γ / 2) (by positivity) (by unfold Q; linarith)
  have hs : Tendsto (fun t : ℝ => (sExp γ t α₂ α₃ : ℂ)) (𝓝[≠] t₀) (𝓝 0) := by
    have h := (show Continuous (fun t : ℝ => (sExp γ t α₂ α₃ : ℂ)) by unfold sExp; fun_prop).tendsto t₀
    rw [show sExp γ t₀ α₂ α₃ = 0 by unfold sExp; rw [ht₀]; simp, Complex.ofReal_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hP : Tendsto (fun t : ℝ => (μ : ℂ) ^ (sExp γ t α₂ α₃ : ℂ) *
      ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ^ (-(sExp γ t α₂ α₃ : ℂ))) (𝓝[≠] t₀) (𝓝 1) := by
    have h1 := (continuousAt_const_cpow (a := (μ : ℂ)) (b := 0) (Complex.ofReal_ne_zero.mpr hμ.ne')).tendsto.comp hs
    have hBc : ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos (dozzBase_pos hγ hγ2 hμ) (Real.rpow_pos_of_pos (by positivity) _)).ne'
    have h2 := (continuousAt_const_cpow (a := _) (b := 0) hBc).tendsto.comp (by simpa using hs.neg)
    simpa [Function.comp_def] using h1.mul h2
  have hI : Tendsto (fun t : ℝ => (Complex.Gamma ((sExp γ t α₂ α₃ : ℂ) + 1))⁻¹) (𝓝[≠] t₀) (𝓝 1) := by
    have h2 := Complex.continuousAt_Gamma_one.tendsto.comp (by simpa using hs.add_const 1)
    rw [Complex.Gamma_one] at h2; simpa [Function.comp_def] using h2.inv₀ one_ne_zero
  have hR : Tendsto (fun t : ℝ => U (((t - t₀) / 2 : ℝ) : ℂ) / (((t - t₀) / 2 : ℝ) : ℂ)) (𝓝[≠] t₀) (𝓝 (deriv U 0)) := by
    have hd : HasDerivAt (fun x : ℝ => U (x : ℂ)) (deriv U 0) 0 :=
      HasDerivAt.comp_ofReal (z := 0) (by simpa using (hU.1 0).hasDerivAt)
    have hslope : Tendsto (fun x : ℝ => U (x : ℂ) / (x : ℂ)) (𝓝[≠] 0) (𝓝 (deriv U 0)) :=
      hd.tendsto_slope_zero.congr fun x => by simp [hU0, Complex.real_smul, div_eq_inv_mul]
    refine hslope.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h := (by fun_prop : Continuous fun t : ℝ => (t - t₀) / 2).tendsto t₀
      rw [sub_self, zero_div] at h; exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht; simpa using sub_ne_zero.mpr ht
  have hBr : Tendsto (fun t : ℝ => U t * U α₂ * U α₃ /
      (U (((t : ℂ) + α₂ + α₃) / 2 - t) * U (((t : ℂ) + α₂ + α₃) / 2 - α₂) * U (((t : ℂ) + α₂ + α₃) / 2 - α₃)))
      (𝓝[≠] t₀) (𝓝 1) := by
    have hUc : Continuous U := hU.1.continuous
    have hhalf : ((t₀ : ℂ) + α₂ + α₃) / 2 = (Q γ : ℂ) := by
      rw [show (t₀ : ℂ) + α₂ + α₃ = ((t₀ + α₂ + α₃ : ℝ) : ℂ) by push_cast; ring, ht₀]; push_cast; ring
    have hDt₀ : U (((t₀ : ℂ) + α₂ + α₃) / 2 - t₀) * U (((t₀ : ℂ) + α₂ + α₃) / 2 - α₂) *
        U (((t₀ : ℂ) + α₂ + α₃) / 2 - α₃) = U t₀ * U α₂ * U α₃ := by
      rw [hhalf, IsUpsilon.reflect hγ hγ2 hU, IsUpsilon.reflect hγ hγ2 hU, IsUpsilon.reflect hγ hγ2 hU]
    have hne := mul_ne_zero (mul_ne_zero (hUne h₁ h₁') (hUne h₂ h₂')) (hUne h₃ h₃')
    have hlim := ((by fun_prop : Continuous fun t : ℝ => U t * U α₂ * U α₃).tendsto t₀).div
      ((by fun_prop : Continuous fun t : ℝ => U (((t : ℂ) + α₂ + α₃) / 2 - t) *
        U (((t : ℂ) + α₂ + α₃) / 2 - α₂) * U (((t : ℂ) + α₂ + α₃) / 2 - α₃)).tendsto t₀) (by rw [hDt₀]; exact hne)
    rw [hDt₀, div_self hne] at hlim; exact hlim.mono_left nhdsWithin_le_nhds
  have hmain := (((hP.mul hI).mul (tendsto_const_nhds (x := (2 / (γ : ℂ))))).mul
    ((tendsto_const_nhds (x := deriv U 0)).div hR hD)).mul hBr
  rw [div_self hD] at hmain; simp only [one_mul, mul_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hQ : (2 * (Q γ : ℂ)) = (t₀ : ℂ) + α₂ + α₃ := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) ht₀; push_cast at h; exact h.symm
  have hst : sExp γ t α₂ α₃ = (t - t₀) / γ := by unfold sExp; congr 1; linarith
  have hsne : (sExp γ t α₂ α₃ : ℂ) ≠ 0 := by rw [hst]; exact Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr ht) hγ.ne')
  have hG := Complex.Gamma_add_one _ hsne
  have hv : ((t : ℂ) + α₂ + α₃ - 2 * (Q γ : ℂ)) / 2 = (((t - t₀) / 2 : ℝ) : ℂ) := by
    push_cast; rw [hQ]; ring
  have h1 : (sExp γ t α₂ α₃ : ℂ)⁻¹ * (2 / (γ : ℂ)) * (((t - t₀) / 2 : ℝ) : ℂ) = 1 := by
    have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    have hne : (t : ℂ) - t₀ ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne ht)
    rw [hst]; push_cast; field_simp [hγc, hne]
  dsimp only [Pi.div_apply]
  unfold dozzFormula
  rw [show (2 * (Q γ : ℂ) - ((t : ℂ) + α₂ + α₃)) / (γ : ℂ) = -(sExp γ t α₂ α₃ : ℂ) by rw [hst]; push_cast; rw [hQ]; ring,
    hG, hv, div_div_eq_mul_div, mul_inv]
  linear_combination ((μ : ℂ) ^ (sExp γ t α₂ α₃ : ℂ) * ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ^ (-(sExp γ t α₂ α₃ : ℂ)) *
    (Complex.Gamma (sExp γ t α₂ α₃ : ℂ))⁻¹ * (deriv U 0 / U ↑((t - t₀) / 2)) *
    (U ↑t * U ↑α₂ * U ↑α₃ / (U ((↑t + ↑α₂ + ↑α₃) / 2 - ↑t) * U ((↑t + ↑α₂ + ↑α₃) / 2 - ↑α₂) * U ((↑t + ↑α₂ + ↑α₃) / 2 - ↑α₃)))) * h1

end DOZZ.Proofs
