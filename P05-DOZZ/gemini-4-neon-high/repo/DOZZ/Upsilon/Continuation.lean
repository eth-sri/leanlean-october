/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DualMu
public import DOZZ.Upsilon.IntegralHolomorphy
public import DOZZ.Upsilon.StripShifts
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.HalfPlane

/-! # Entire continuation of the Upsilon strip function -/

@[expose] public section

open Complex Filter Topology

noncomputable section

namespace DOZZ.Proofs

variable {γ : ℝ}

private def uBase (γ : ℝ) (z : ℂ) : ℂ := Complex.exp (upsilonLog γ z)
private def uB (γ : ℝ) : ℂ := ((γ / 2 : ℝ) : ℂ)
private def uRF (γ : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma (uB γ * z) * (Complex.Gamma (1 - uB γ * z))⁻¹ * uB γ ^ (1 - (γ : ℂ) * z)
private def uLF (γ : ℝ) (z : ℂ) : ℂ :=
  uB γ ^ ((γ : ℂ) * z - 1) * Complex.Gamma (1 - uB γ * z) * (Complex.Gamma (uB γ * z))⁻¹
private def uDom (γ : ℝ) (k : ℤ) : Set ℂ :=
  {z | 0 < (z - (k : ℂ) * uB γ).re ∧ (z - (k : ℂ) * uB γ).re < Q γ}
private def uChart (γ : ℝ) : ℤ → ℂ → ℂ
  | .ofNat n, z => uBase γ (z - (n : ℂ) * uB γ) * ∏ j ∈ Finset.range n, uRF γ (z - ((j + 1 : ℕ) : ℂ) * uB γ)
  | .negSucc n, z => uBase γ (z + ((n + 1 : ℕ) : ℂ) * uB γ) * ∏ j ∈ Finset.range (n + 1), uLF γ (z + (j : ℂ) * uB γ)

private lemma uDom_re (γ : ℝ) (k : ℤ) (z : ℂ) :
    (z - (k : ℂ) * uB γ).re = z.re - (k : ℝ) * (γ / 2) := by
  simp [uB, Complex.mul_re]

private lemma uChart_succ (hγ : 0 < γ) (hγ2 : γ < 2) (k : ℤ) {z : ℂ}
    (hk : z ∈ uDom γ k) (hk1 : z ∈ uDom γ (k + 1)) :
    uChart γ (k + 1) z = uChart γ k z := by
  have hb : uB γ ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hQ : Q γ - γ / 2 = 2 / γ := by unfold Q; ring
  have hsh : ∀ v : ℂ, 0 < v.re → v.re < 2 / γ → uBase γ (v + uB γ) = uRF γ v * uBase γ v := fun v h0 h2 => by
    simpa [uBase, uB, uRF, lFun, div_eq_mul_inv, mul_assoc] using exp_upsilonLog_shift_b hγ hγ2 h0 h2
  have hcan : ∀ v : ℂ, 0 < v.re → v.re < 2 / γ → uLF γ v * uRF γ v = 1 := fun v h0 h2 => by
    have hre : (uB γ * v).re = (γ / 2) * v.re := by simp [uB, Complex.mul_re]
    have h1 : Complex.Gamma (uB γ * v) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [hre]; exact mul_pos (by positivity) h0)
    have h2' : Complex.Gamma (1 - uB γ * v) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
      rw [Complex.sub_re, Complex.one_re, hre]
      have := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < γ / 2 by positivity)
      rw [show γ / 2 * (2 / γ) = 1 by field_simp [hγ.ne']] at this; linarith)
    have hp : uB γ ^ (1 - (γ : ℂ) * v) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hb)
    dsimp [uLF, uRF]
    rw [show (γ : ℂ) * v - 1 = -(1 - (γ : ℂ) * v) by ring, Complex.cpow_neg]
    have h1' : Complex.Gamma (v * uB γ) ≠ 0 := by rwa [mul_comm]
    have h2'' : Complex.Gamma (1 - v * uB γ) ≠ 0 := by rwa [mul_comm]
    field_simp [h1', h2'', hp]
  rw [uDom, Set.mem_ofPred_eq, uDom_re] at hk hk1
  cases k with
  | ofNat n =>
    set v := z - ((n + 1 : ℕ) : ℂ) * uB γ
    have hre_v : v.re = z.re - ((n : ℝ) + 1) * (γ / 2) := by
      dsimp [v]; simp [uB, Complex.mul_re]
    have hv0 : 0 < v.re := by
      rw [hre_v]; have := hk1.1; simp [Int.ofNat_eq_natCast] at this; linarith
    have hv2 : v.re < 2 / γ := by
      rw [hre_v]; have := hk.2; simp [Int.ofNat_eq_natCast] at this; linarith
    have htr : z - (n : ℂ) * uB γ = v + uB γ := by dsimp [v]; push_cast; ring
    change uBase γ v * (∏ j ∈ Finset.range (n + 1), uRF γ (z - ((j + 1 : ℕ) : ℂ) * uB γ)) =
      uBase γ (z - (n : ℂ) * uB γ) * ∏ j ∈ Finset.range n, uRF γ (z - ((j + 1 : ℕ) : ℂ) * uB γ)
    rw [Finset.prod_range_succ, htr, hsh v hv0 hv2]; ring
  | negSucc n =>
    cases n with
    | zero =>
      have hv0 : 0 < z.re := by simpa using hk1.1
      have hv2 : z.re < 2 / γ := by
        have := hk.2; simp at this; linarith
      change uChart γ (Int.ofNat 0) z = uChart γ (Int.negSucc 0) z
      simp only [uChart, Nat.cast_zero, zero_mul, sub_zero, Finset.range_zero, Finset.prod_empty, mul_one,
        zero_add, Finset.range_one, Finset.prod_singleton, add_zero, Nat.cast_one, one_mul]
      rw [hsh z hv0 hv2]; linear_combination -uBase γ z * hcan z hv0 hv2
    | succ m =>
      set v := z + ((m + 1 : ℕ) : ℂ) * uB γ
      have hre_v : v.re = z.re + ((m : ℝ) + 1) * (γ / 2) := by dsimp [v]; simp [uB, Complex.mul_re]
      have hv0 : 0 < v.re := by
        rw [hre_v]; have h1 := hk1.1
        rw [show ((Int.negSucc (m + 1) + 1 : ℤ) : ℝ) = -((m : ℝ) + 1) by push_cast [Int.negSucc_eq]; ring] at h1
        linarith
      have hv2 : v.re < 2 / γ := by
        rw [hre_v]; have h2 := hk.2
        rw [show ((Int.negSucc (m + 1) : ℤ) : ℝ) = -((m : ℝ) + 2) by push_cast [Int.negSucc_eq]; ring] at h2
        linarith
      have htr : z + ((m + 2 : ℕ) : ℂ) * uB γ = v + uB γ := by dsimp [v]; push_cast; ring
      change uBase γ v * (∏ j ∈ Finset.range (m + 1), uLF γ (z + (j : ℂ) * uB γ)) =
        uBase γ (z + ((m + 2 : ℕ) : ℂ) * uB γ) * ∏ j ∈ Finset.range (m + 2), uLF γ (z + (j : ℂ) * uB γ)
      rw [Finset.prod_range_succ (n := m + 1), htr, hsh v hv0 hv2]
      calc uBase γ v * ∏ j ∈ Finset.range (m + 1), uLF γ (z + (j : ℂ) * uB γ)
          = (uLF γ v * uRF γ v) * uBase γ v * ∏ j ∈ Finset.range (m + 1), uLF γ (z + (j : ℂ) * uB γ) := by
            rw [hcan v hv0 hv2, one_mul]
        _ = uRF γ v * uBase γ v * ((∏ j ∈ Finset.range (m + 1), uLF γ (z + (j : ℂ) * uB γ)) * uLF γ v) := by ring

/-- Existence of an entire Upsilon function from the defining strip integral and its first shift. -/
theorem exists_IsUpsilon (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ U : ℂ → ℂ, IsUpsilon γ U := by
  have hbR : 0 < γ / 2 := by positivity
  have hb : uB γ ≠ 0 := Complex.ofReal_ne_zero.2 hbR.ne'
  have hQ : Q γ - γ / 2 = 2 / γ := by unfold Q; ring
  have hQb : γ / 2 < Q γ := by unfold Q; linarith [div_pos two_pos hγ]
  have hBaseDiff : DifferentiableOn ℂ (uBase γ) {z | 0 < z.re ∧ z.re < Q γ} := fun z hz =>
    differentiable_exp.differentiableAt.comp_differentiableWithinAt z (upsilonLog_differentiableOn hγ hγ2 z hz)
  have hStripOpen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < Q γ} :=
    (Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt (Q γ))
  have hDomOpen : ∀ k : ℤ, IsOpen (uDom γ k) := fun k =>
    isOpen_Ioo.preimage (show Continuous fun z : ℂ => (z - (k : ℂ) * uB γ).re by fun_prop)
  have hcov : ∀ z : ℂ, ∃ k : ℤ, z ∈ uDom γ k := fun z => by
    refine ⟨⌈z.re / (γ / 2)⌉ - 1, ?_⟩
    rw [uDom, Set.mem_ofPred_eq, uDom_re]; push_cast
    have h1 : z.re / (γ / 2) ≤ ⌈z.re / (γ / 2)⌉ := Int.le_ceil _
    have h2 : (⌈z.re / (γ / 2)⌉ : ℝ) < z.re / (γ / 2) + 1 := Int.ceil_lt_add_one _
    have hm1 := mul_le_mul_of_nonneg_right h1 hbR.le
    have hm2 := mul_lt_mul_of_pos_right h2 hbR
    rw [div_mul_cancel₀ _ hbR.ne'] at hm1
    rw [add_mul, div_mul_cancel₀ _ hbR.ne', one_mul] at hm2
    exact ⟨by linarith, by linarith⟩
  have hagree : ∀ m n : ℤ, ∀ {z}, z ∈ uDom γ m → z ∈ uDom γ n → uChart γ m z = uChart γ n z := by
    have hle : ∀ (d : ℕ) (m : ℤ) {z}, z ∈ uDom γ m → z ∈ uDom γ (m + d) → uChart γ m z = uChart γ (m + d) z := by
      intro d; induction d with
      | zero => intro m z _ _; simp
      | succ d ih =>
        intro m z hm hd1
        have hd : z ∈ uDom γ (m + d) := by
          rw [uDom, Set.mem_ofPred_eq, uDom_re] at hm hd1 ⊢; push_cast at hd1 ⊢
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          exact ⟨by nlinarith, by nlinarith⟩
        rw [ih m hm hd, show m + (d + 1 : ℕ) = (m + d) + 1 by push_cast; ring]
        exact (uChart_succ hγ hγ2 (m + d) hd (by simpa [add_assoc] using hd1)).symm
    intro m n z hm hn
    rcases le_total m n with hmn | hnm
    · lift (n - m) to ℕ using sub_nonneg.2 hmn with d hd
      have hnm' : n = m + d := by omega
      subst hnm'; exact hle d m hm hn
    · lift (m - n) to ℕ using sub_nonneg.2 hnm with d hd
      have hmn' : m = n + d := by omega
      subst hmn'; exact (hle d n hn hm).symm
  let idx (z : ℂ) : ℤ := (hcov z).choose
  have hidx (z : ℂ) : z ∈ uDom γ (idx z) := (hcov z).choose_spec
  let U (z : ℂ) : ℂ := uChart γ (idx z) z
  have hUeq : ∀ k z, z ∈ uDom γ k → U z = uChart γ k z := fun k z hk => hagree _ _ (hidx z) hk
  have hRFd : ∀ {w : ℂ}, 0 < w.re → DifferentiableAt ℂ (uRF γ) w := fun {w} hw => by
    have hre : 0 < (uB γ * w).re := by simp [uB, Complex.mul_re]; positivity
    have hG : DifferentiableAt ℂ (fun v => Complex.Gamma (uB γ * v)) w :=
      (Complex.differentiableAt_Gamma _ fun n hn => Complex.Gamma_ne_zero_of_re_pos hre (by rw [hn]; exact Complex.Gamma_neg_nat_eq_zero n)).fun_comp' w (by fun_prop)
    have hGi : DifferentiableAt ℂ (fun v => (Complex.Gamma (1 - uB γ * v))⁻¹) w :=
      Complex.differentiable_one_div_Gamma.differentiableAt.fun_comp' w (by fun_prop)
    exact (hG.mul hGi).mul (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hb))
  have hLFd : ∀ {w : ℂ}, w.re < 2 / γ → DifferentiableAt ℂ (uLF γ) w := fun {w} hw => by
    have hre : 0 < (1 - uB γ * w).re := by
      simp [uB, Complex.mul_re]
      have := mul_lt_mul_of_pos_left hw hbR
      rw [show γ / 2 * (2 / γ) = 1 by field_simp [hγ.ne']] at this; linarith
    have hG : DifferentiableAt ℂ (fun v => Complex.Gamma (1 - uB γ * v)) w :=
      (Complex.differentiableAt_Gamma _ fun n hn => Complex.Gamma_ne_zero_of_re_pos hre (by rw [hn]; exact Complex.Gamma_neg_nat_eq_zero n)).fun_comp' w (by fun_prop)
    have hGi : DifferentiableAt ℂ (fun v => (Complex.Gamma (uB γ * v))⁻¹) w :=
      Complex.differentiable_one_div_Gamma.differentiableAt.fun_comp' w (by fun_prop)
    exact ((DifferentiableAt.const_cpow (by fun_prop) (Or.inl hb)).mul hG).mul hGi
  have hCD : ∀ k z, z ∈ uDom γ k → DifferentiableAt ℂ (uChart γ k) z := fun k z hz => by
    cases k with
    | ofNat n =>
      have hB : DifferentiableAt ℂ (fun w => uBase γ (w - (n : ℂ) * uB γ)) z :=
        (hBaseDiff.differentiableAt (hStripOpen.mem_nhds hz)).fun_comp' z (by fun_prop)
      have hP : DifferentiableAt ℂ (fun w => ∏ j ∈ Finset.range n, uRF γ (w - ((j + 1 : ℕ) : ℂ) * uB γ)) z := by
        simpa only [Finset.prod_apply] using DifferentiableAt.fun_finsetProd (u := Finset.range n)
          (f := fun j w => uRF γ (w - ((j + 1 : ℕ) : ℂ) * uB γ)) fun j hj => by
            have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)
            rw [uDom, Set.mem_ofPred_eq, uDom_re] at hz
            simp [Int.ofNat_eq_natCast] at hz
            exact (hRFd (by simp [uB, Complex.mul_re]; nlinarith)).fun_comp' z (by fun_prop)
      exact hB.mul hP
    | negSucc n =>
      have hmem : z + ((n + 1 : ℕ) : ℂ) * uB γ ∈ {w : ℂ | 0 < w.re ∧ w.re < Q γ} := by
        have h1 : z - ((Int.negSucc n : ℤ) : ℂ) * uB γ = z + ((n + 1 : ℕ) : ℂ) * uB γ := by
          push_cast [Int.negSucc_eq]; ring
        rwa [uDom, Set.mem_ofPred_eq, h1] at hz
      have hB : DifferentiableAt ℂ (fun w => uBase γ (w + ((n + 1 : ℕ) : ℂ) * uB γ)) z :=
        (hBaseDiff.differentiableAt (hStripOpen.mem_nhds hmem)).fun_comp' z (by fun_prop)
      have hP : DifferentiableAt ℂ (fun w => ∏ j ∈ Finset.range (n + 1), uLF γ (w + (j : ℂ) * uB γ)) z := by
        simpa only [Finset.prod_apply] using DifferentiableAt.fun_finsetProd (u := Finset.range (n + 1))
          (f := fun j w => uLF γ (w + (j : ℂ) * uB γ)) fun j hj => by
            have hjn : (j : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)
            have h2 := hmem.2
            simp [uB, Complex.mul_re] at h2
            exact (hLFd (by simp [uB, Complex.mul_re]; nlinarith)).fun_comp' z (by fun_prop)
      exact hB.mul hP
  refine ⟨U, fun z => (hCD (idx z) z (hidx z)).congr_of_eventuallyEq ?_, fun z h0 hQ' => ?_⟩
  · filter_upwards [(hDomOpen (idx z)).mem_nhds (hidx z)] with w hw; exact hUeq _ _ hw
  · rw [hUeq 0 z (by simpa [uDom] using And.intro h0 hQ')]; simp [uChart, uBase]

end DOZZ.Proofs
