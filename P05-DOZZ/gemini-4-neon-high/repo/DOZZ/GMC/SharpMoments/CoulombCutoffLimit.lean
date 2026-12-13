/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.Moments.InfinityChart

/-! # Convergence of the single-chart regularized Coulomb weight -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Uniform convergence of the single-chart weight to the Coulomb weight on sets away from the
roots and from infinity. -/
theorem coulombCutoffWeight_sub_coulombWeight_le (partition : GMCChartPartition) (N : ℕ)
    {Zs E ρ : ℝ} (hZs : 0 ≤ Zs) (hE : 0 ≤ E) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) (x : ℂ),
      0 ≤ r → ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E →
      ‖x‖ ≤ 1 / ρ → (∀ k, ρ ≤ ‖x - z k‖) → x ≠ 0 →
      coulombCutoffWeight partition γ α z αinf r x ≤ ENNReal.ofReal L ∧
      coulombWeight γ α z αinf x ≤ ENNReal.ofReal L ∧
      |(coulombCutoffWeight partition γ α z αinf r x).toReal -
          (coulombWeight γ α z αinf x).toReal| ≤ L * Real.exp (-r) := by
  have hfac {n d δ ρ2 : ℝ} (e : ℝ) (hn : 0 < n) (hρ2 : 0 < ρ2) (hd : ρ2 ≤ d) (hδ : 0 < δ) :
      ∃ w : ℝ, |w| ≤ |e| * (δ / ρ2) ∧
        ENNReal.rpow (ENNReal.ofReal (n / (d + δ))) e =
          ENNReal.rpow (ENNReal.ofReal (n / d)) e * ENNReal.ofReal (Real.exp w) := by
    have hd0 : 0 < d := hρ2.trans_le hd
    refine ⟨-(e * Real.log (1 + δ / d)), ?_, ?_⟩
    · rw [abs_neg, abs_mul, abs_of_nonneg (Real.log_nonneg (by positivity))]
      exact mul_le_mul_of_nonneg_left
        (((Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)).trans
          (div_le_div_of_nonneg_left hδ.le hρ2 hd)) (abs_nonneg e)
    · have h1 : 0 < n / (d + δ) := by positivity
      have h2 : 0 < n / d := by positivity
      rw [coulombWeight_rpow_ofReal h1, coulombWeight_rpow_ofReal h2, ← ENNReal.ofReal_mul (Real.rpow_nonneg h2.le e)]
      congr 1
      rw [show n / (d + δ) = n / d * (d / (d + δ)) by field_simp, Real.mul_rpow h2.le (by positivity),
        show d / (d + δ) = (1 + δ / d)⁻¹ by field_simp, Real.rpow_def_of_pos (by positivity), Real.log_inv]
      congr 2; ring
  have hprod {n δ ρ2 : ℝ} (d e : Fin N → ℝ) (hn : 0 < n) (hρ2 : 0 < ρ2) (hd : ∀ k, ρ2 ≤ d k)
      (hδ : 0 < δ) (he : ∀ k, |e k| ≤ E) :
      ∃ w : ℝ, |w| ≤ N * E * (δ / ρ2) ∧
        ∏ k, ENNReal.rpow (ENNReal.ofReal (n / (d k + δ))) (e k) =
          (∏ k, ENNReal.rpow (ENNReal.ofReal (n / d k)) (e k)) * ENNReal.ofReal (Real.exp w) := by
    choose w hw hp using fun k => hfac (e k) hn hρ2 (hd k) hδ
    refine ⟨∑ k, w k, (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun k _ => (hw k).trans (mul_le_mul_of_nonneg_right (he k) (by positivity))).trans_eq <| by
        simp [mul_assoc], ?_⟩
    rw [Finset.prod_congr rfl fun k _ => hp k, Finset.prod_mul_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  set S : ℝ := (N + 1) * E; set c : ℝ := S / ρ ^ 2; set L₀ : ℝ := (1 + 1 / ρ + Zs) / ρ
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hL₀1 : 1 ≤ L₀ := (le_div_iff₀ hρ).mpr (by have : 0 ≤ 1 / ρ := by positivity; linarith)
  have hL₀0 : 0 ≤ L₀ ^ S := by positivity
  refine ⟨L₀ ^ S * (Real.exp c + c * Real.exp c), by positivity, fun γ α z αinf r x hr hz hα hαinf hxρ hxz hx0 => ?_⟩
  have hδ : 0 < Real.exp (-r) := Real.exp_pos _
  have hδ1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hW : coulombWeight γ α z αinf x ≤ ENNReal.ofReal (L₀ ^ S) :=
    (coulombWeight_le_bulk γ α z αinf hρ hρ1 (by positivity : (0 : ℝ) ≤ 1 / ρ) hxρ hxz).trans <|
      ENNReal.ofReal_le_ofReal <|
        (Real.rpow_le_rpow (by positivity) (by dsimp [L₀]; gcongr) (by positivity)).trans <|
          Real.rpow_le_rpow_of_exponent_le hL₀1 <|
            (add_le_add (Finset.sum_le_sum fun j _ => hα j) hαinf).trans_eq (by simp [S]; ring)
  have hρρ : ρ ^ 2 ≤ ρ := pow_le_of_le_one hρ.le hρ1 two_ne_zero
  obtain ⟨wF, hwF, hF⟩ := hprod (fun k => ‖x - z k‖) (fun k => γ * α k)
    (one_pos.trans_le (le_max_left _ _)) hρ2 (fun k => hρρ.trans (hxz k)) hδ hα
  have hF' : coulombCutoffFiniteWeight γ α z αinf r x = coulombWeight γ α z αinf x * ENNReal.ofReal (Real.exp wF) := by
    unfold coulombCutoffFiniteWeight coulombWeight; rw [hF, mul_right_comm]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hρx : ρ * ‖x‖ ≤ 1 := (mul_le_mul_of_nonneg_left hxρ hρ.le).trans_eq (by field_simp)
  have hnormInv (w : ℂ) : ‖1 - w * x⁻¹‖ = ‖x - w‖ / ‖x‖ := by rw [show 1 - w * x⁻¹ = (x - w) / x by field_simp [hx0], norm_div]
  have hnInv : 0 < normPlus x⁻¹ := one_pos.trans_le (le_max_left _ _)
  obtain ⟨w₁, hw₁, hp1⟩ := hprod (fun k => ‖1 - z k * x⁻¹‖) (fun k => γ * α k) hnInv hρ2
    (fun k => by rw [hnormInv, le_div_iff₀ hxpos]; nlinarith [hxz k]) hδ hα
  obtain ⟨w₂, hw₂, hp2⟩ := hfac (γ * αinf) hnInv hρ2
    (by rw [norm_inv, ← one_div, le_div_iff₀ hxpos]; nlinarith) hδ
  set wG := w₁ + w₂
  have hG' : coulombCutoffInfinityWeight γ α z αinf r x⁻¹ = coulombWeight γ α z αinf x * ENNReal.ofReal (Real.exp wG) := by
    have hinvW : (∏ k, ENNReal.rpow (ENNReal.ofReal (normPlus x⁻¹ / ‖1 - z k * x⁻¹‖)) (γ * α k)) *
        ENNReal.rpow (ENNReal.ofReal (normPlus x⁻¹ / ‖x⁻¹‖)) (γ * αinf) = coulombWeight γ α z αinf x := by
      unfold coulombWeight
      have h1 (k : Fin N) : normPlus x⁻¹ / ‖1 - z k * x⁻¹‖ = normPlus x / ‖x - z k‖ := by
        rw [hnormInv, normPlus_inv_identity hx0]; exact div_div_div_cancel_right₀ hxpos.ne' _ _
      have h2 : normPlus x⁻¹ / ‖x⁻¹‖ = normPlus x := by rw [normPlus_inv_identity hx0, norm_inv]; field_simp
      simp only [h1, h2]
    unfold coulombCutoffInfinityWeight
    rw [hp1, hp2, ← hinvW, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
  have hwF' : |wF| ≤ c * Real.exp (-r) := hwF.trans <| by
    dsimp [c, S]; rw [mul_div_assoc', ← div_mul_eq_mul_div]; gcongr; linarith
  have hwG' : |wG| ≤ c * Real.exp (-r) := (abs_add_le w₁ w₂).trans <|
    (add_le_add hw₁ (hw₂.trans (mul_le_mul_of_nonneg_right hαinf (by positivity)))).trans_eq (by dsimp [c, S]; ring)
  set fw := partition.finiteWeight x; set iw := partition.infinityWeight x⁻¹
  have hfi : fw + iw = 1 := partition.sum_one x hx0
  have hfi' : (fw : ℝ) + iw = 1 := by exact_mod_cast hfi
  have hWc : coulombCutoffWeight partition γ α z αinf r x =
      (fw : ℝ≥0∞) * (coulombWeight γ α z αinf x * ENNReal.ofReal (Real.exp wF)) +
      (iw : ℝ≥0∞) * (coulombWeight γ α z αinf x * ENNReal.ofReal (Real.exp wG)) := by
    unfold coulombCutoffWeight; rw [hF', hG']
  have hcδ : c * Real.exp (-r) ≤ c := mul_le_of_le_one_right hc0 hδ1
  have h1 : coulombCutoffWeight partition γ α z αinf r x ≤ ENNReal.ofReal (L₀ ^ S * Real.exp c) := by
    rw [hWc]
    calc _ ≤ (fw : ℝ≥0∞) * (coulombWeight γ α z αinf x * ENNReal.ofReal (Real.exp c)) +
            (iw : ℝ≥0∞) * (coulombWeight γ α z αinf x * ENNReal.ofReal (Real.exp c)) := by
          gcongr
          · exact (le_abs_self wF).trans (hwF'.trans hcδ)
          · exact (le_abs_self wG).trans (hwG'.trans hcδ)
      _ = coulombWeight γ α z αinf x * ENNReal.ofReal (Real.exp c) := by
          rw [← add_mul, ← ENNReal.coe_add, hfi, ENNReal.coe_one, one_mul]
      _ ≤ ENNReal.ofReal (L₀ ^ S) * ENNReal.ofReal (Real.exp c) := by gcongr
      _ = _ := (ENNReal.ofReal_mul hL₀0).symm
  have h2 : |(coulombCutoffWeight partition γ α z αinf r x).toReal - (coulombWeight γ α z αinf x).toReal| ≤
      L₀ ^ S * (c * Real.exp c) * Real.exp (-r) := by
    have hWtop : coulombWeight γ α z αinf x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
    have hkey (w : ℝ) (hw : |w| ≤ c * Real.exp (-r)) : |Real.exp w - 1| ≤ c * Real.exp (-r) * Real.exp c := by
      have hab : |Real.exp w - 1| ≤ |w| * Real.exp |w| := by
        rcases le_total 0 w with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp h))]
          have : (-w + 1) * Real.exp w ≤ 1 :=
            (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-w)) (Real.exp_pos w).le).trans_eq (by rw [← Real.exp_add]; simp)
          linarith
        · rw [abs_of_nonpos h, abs_of_nonpos (sub_nonpos.2 (Real.exp_le_one_iff.2 h))]
          linarith [Real.add_one_le_exp w, mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 (Real.one_le_exp (neg_nonneg.2 h)))]
      exact hab.trans (mul_le_mul hw (Real.exp_le_exp.mpr (hw.trans hcδ)) (Real.exp_pos _).le ((abs_nonneg _).trans hw))
    rw [hWc, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hWtop ENNReal.ofReal_ne_top))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hWtop ENNReal.ofReal_ne_top)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    set Wt := (coulombWeight γ α z αinf x).toReal
    rw [show (fw : ℝ) * (Wt * Real.exp wF) + (iw : ℝ) * (Wt * Real.exp wG) - Wt =
        (fw : ℝ) * Wt * (Real.exp wF - 1) + (iw : ℝ) * Wt * (Real.exp wG - 1) by linear_combination Wt * hfi']
    calc _ ≤ |(fw : ℝ) * Wt * (Real.exp wF - 1)| + |(iw : ℝ) * Wt * (Real.exp wG - 1)| := abs_add_le _ _
      _ = (fw : ℝ) * Wt * |Real.exp wF - 1| + (iw : ℝ) * Wt * |Real.exp wG - 1| := by
          simp only [abs_mul, abs_of_nonneg fw.coe_nonneg, abs_of_nonneg iw.coe_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ (fw : ℝ) * Wt * (c * Real.exp (-r) * Real.exp c) + (iw : ℝ) * Wt * (c * Real.exp (-r) * Real.exp c) := by
          gcongr; exact hkey _ hwF'; exact hkey _ hwG'
      _ = Wt * (c * Real.exp (-r) * Real.exp c) := by linear_combination (Wt * (c * Real.exp (-r) * Real.exp c)) * hfi'
      _ ≤ L₀ ^ S * (c * Real.exp (-r) * Real.exp c) := mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hL₀0 hW) (by positivity)
      _ = _ := by ring
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith [mul_nonneg hc0 (Real.exp_pos c).le])),
    hW.trans (ENNReal.ofReal_le_ofReal (by nlinarith [Real.one_le_exp hc0, mul_nonneg hc0 (Real.exp_pos c).le])),
    h2.trans (mul_le_mul_of_nonneg_right (by gcongr; linarith [Real.exp_pos c]) hδ.le)⟩

end DOZZ.Proofs
