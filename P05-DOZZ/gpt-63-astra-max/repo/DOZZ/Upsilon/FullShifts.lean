/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Upsilon.StripShiftsProof
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public noncomputable section

section

/-!
# Entire continuation of the Upsilon strip function

The continuation is defined by compatible charts on the translates of the defining strip.
-/

open Complex Filter Topology

noncomputable section

namespace DOZZ.Proofs

variable {γ : ℝ}

private def upsilonBase (γ : ℝ) (z : ℂ) : ℂ := Complex.exp (upsilonLog γ z)

private def upsilonStrip (γ : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < Q γ}

private theorem upsilonStrip_isOpen (γ : ℝ) : IsOpen (upsilonStrip γ) := by
  exact (Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt _)

private def upsilonB (γ : ℝ) : ℂ := ((γ / 2 : ℝ) : ℂ)

private def upsilonShiftN (γ : ℝ) (n : ℕ) : ℂ := ((n : ℝ) * (γ / 2) : ℂ)

private def upsilonRightFactor (γ : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma (upsilonB γ * z) * (Complex.Gamma (1 - upsilonB γ * z))⁻¹ *
    upsilonB γ ^ (1 - (γ : ℂ) * z)

private def upsilonLeftFactor (γ : ℝ) (z : ℂ) : ℂ :=
  upsilonB γ ^ ((γ : ℂ) * z - 1) * Complex.Gamma (1 - upsilonB γ * z) *
    (Complex.Gamma (upsilonB γ * z))⁻¹

private def upsilonRightChart (γ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  upsilonBase γ (z - upsilonShiftN γ n) *
    ∏ j ∈ Finset.range n,
      upsilonRightFactor γ (z - upsilonShiftN γ (j + 1))

private def upsilonLeftChart (γ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  upsilonBase γ (z + upsilonShiftN γ n) *
    ∏ j ∈ Finset.range n,
      upsilonLeftFactor γ (z + upsilonShiftN γ j)

private def upsilonRightDomain (γ : ℝ) (n : ℕ) : Set ℂ :=
  {z | 0 < (z - upsilonShiftN γ n).re ∧ (z - upsilonShiftN γ n).re < Q γ}

private def upsilonLeftDomain (γ : ℝ) (n : ℕ) : Set ℂ :=
  {z | 0 < (z + upsilonShiftN γ n).re ∧ (z + upsilonShiftN γ n).re < Q γ}

private inductive UpsilonChartIndex where
  | left : ℕ → UpsilonChartIndex
  | right : ℕ → UpsilonChartIndex

private def upsilonChartDomain (γ : ℝ) : UpsilonChartIndex → Set ℂ
  | .left n => upsilonLeftDomain γ n
  | .right n => upsilonRightDomain γ n

private def upsilonChart (γ : ℝ) : UpsilonChartIndex → ℂ → ℂ
  | .left n => upsilonLeftChart γ n
  | .right n => upsilonRightChart γ n

private theorem upsilonShiftN_re (γ : ℝ) (n : ℕ) :
    (upsilonShiftN γ n).re = n * (γ / 2) := by
  simp [upsilonShiftN]

private theorem upsilonShiftN_succ (γ : ℝ) (n : ℕ) :
    upsilonShiftN γ (n + 1) = upsilonShiftN γ n + upsilonB γ := by
  simp [upsilonShiftN, upsilonB, Nat.cast_add]
  ring

private theorem upsilonRightArg_re (γ : ℝ) (n : ℕ) (z : ℂ) :
    (z - upsilonShiftN γ n).re = z.re - n * (γ / 2) := by
  simp [Complex.sub_re, upsilonShiftN_re]

private theorem upsilonLeftArg_re (γ : ℝ) (n : ℕ) (z : ℂ) :
    (z + upsilonShiftN γ n).re = z.re + n * (γ / 2) := by
  simp [Complex.add_re, upsilonShiftN_re]

private theorem upsilonShiftN_mono {γ : ℝ} (hγ : 0 < γ) {m n : ℕ} (hmn : m ≤ n) :
    (upsilonShiftN γ m).re ≤ (upsilonShiftN γ n).re := by
  rw [upsilonShiftN_re, upsilonShiftN_re]
  gcongr

private theorem upsilon_Q_sub_B (γ : ℝ) : Q γ - γ / 2 = 2 / γ := by
  unfold Q
  ring

private theorem upsilon_Q_gt_B (hγ : 0 < γ) : γ / 2 < Q γ := by
  unfold Q
  have : 0 < 2 / γ := by positivity
  linarith

private theorem upsilonB_ne_zero (hγ : 0 < γ) : upsilonB γ ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  positivity

private theorem differentiableAt_upsilonRightFactor
    (hγ : 0 < γ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (upsilonRightFactor γ) z := by
  have hbR : 0 < γ / 2 := by positivity
  have hbzre : (upsilonB γ * z).re = (γ / 2) * z.re := by
    simp [upsilonB, Complex.mul_re]
  have hlin : DifferentiableAt ℂ (upsilonB γ * ·) z := by fun_prop
  have hOneMinus : DifferentiableAt ℂ
      (1 - upsilonB γ * ·) z := by fun_prop
  have hGammaComp :=
    DifferentiableAt.fun_comp' z
      (Complex.differentiableAt_Gamma _ (by
        intro n hn
        apply (Complex.Gamma_ne_zero_of_re_pos (by
          exact hbzre ▸ mul_pos hbR hz))
        exact hn ▸ Complex.Gamma_neg_nat_eq_zero n)) hlin
  have hInvGammaComp := DifferentiableAt.fun_comp' z (f := (1 - upsilonB γ * ·))
    
    Complex.differentiable_one_div_Gamma.differentiableAt hOneMinus
  have hpow : DifferentiableAt ℂ
      (fun w : ℂ => upsilonB γ ^ (1 - γ * w)) z := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    · exact Or.inl (upsilonB_ne_zero hγ)
  change DifferentiableAt ℂ
    (fun w => Complex.Gamma (upsilonB γ * w) *
      (Complex.Gamma (1 - upsilonB γ * w))⁻¹ *
      upsilonB γ ^ (1 - γ * w)) z
  fun_prop

private theorem differentiableAt_upsilonLeftFactor
    (hγ : 0 < γ) {z : ℂ} (hz : z.re < 2 / γ) :
    DifferentiableAt ℂ (upsilonLeftFactor γ) z := by
  have hbR : 0 < γ / 2 := by positivity
  have hscale : (γ / 2) * z.re < 1 := by
    have hmul := mul_lt_mul_of_pos_left hz hbR
    convert hmul using 1
    symm
    field_simp
  have hArgRe : 0 < (1 - upsilonB γ * z).re := by
    rw [Complex.sub_re, Complex.one_re]
    conv_rhs => rhs; simp [upsilonB, Complex.mul_re]
    linarith
  have hlin : DifferentiableAt ℂ (upsilonB γ * ·) z := by fun_prop
  have hOneMinus : DifferentiableAt ℂ
      (1 - upsilonB γ * ·) z := by fun_prop
  have hGammaComp :=
    DifferentiableAt.fun_comp' z
      (Complex.differentiableAt_Gamma _ (by
        intro n hn
        apply (Complex.Gamma_ne_zero_of_re_pos hArgRe)
        exact hn ▸ Complex.Gamma_neg_nat_eq_zero n)) hOneMinus
  have hInvGammaComp := DifferentiableAt.fun_comp' z (f := (upsilonB γ * ·))
    
    Complex.differentiable_one_div_Gamma.differentiableAt hlin
  have hpow : DifferentiableAt ℂ
      (fun w : ℂ => upsilonB γ ^ ((γ : ℂ) * w - 1)) z := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    · exact Or.inl (upsilonB_ne_zero hγ)
  change DifferentiableAt ℂ
    (fun w => upsilonB γ ^ ((γ : ℂ) * w - 1) *
      Complex.Gamma (1 - upsilonB γ * w) *
      (Complex.Gamma (upsilonB γ * w))⁻¹) z
  fun_prop

private theorem upsilonLeftRight_cancel
    (hγ : 0 < γ) {z : ℂ} (hz0 : 0 < z.re) (hzQ : z.re < 2 / γ) :
    upsilonLeftFactor γ z * upsilonRightFactor γ z = 1 := by
  have hb : upsilonB γ ≠ 0 := upsilonB_ne_zero hγ
  have hbzre : (upsilonB γ * z).re = (γ / 2) * z.re := by
    simp [upsilonB, Complex.mul_re]
  have hGamma : Complex.Gamma (upsilonB γ * z) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      rw [hbzre]
      positivity)
  have hscale : (γ / 2) * z.re < 1 := by
    have hmul := mul_lt_mul_of_pos_left hzQ (by positivity : 0 < γ / 2)
    convert hmul using 1
    symm
    field_simp
  have hGamma1 : Complex.Gamma (1 - upsilonB γ * z) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      rw [Complex.sub_re, Complex.one_re, hbzre]
      linarith)
  have hGamma' : Complex.Gamma (z * upsilonB γ) ≠ 0 := by
    have heq : z * upsilonB γ = upsilonB γ * z := mul_comm _ _
    exact heq ▸ hGamma
  have hGamma1' : Complex.Gamma (1 - z * upsilonB γ) ≠ 0 := by
    have heq : 1 - z * upsilonB γ = 1 - upsilonB γ * z := by ring
    exact heq ▸ hGamma1
  have hpow : upsilonB γ ^ (1 - γ * z) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hb)
  change
    (upsilonB γ ^ (γ * z - 1) *
      Complex.Gamma (1 - upsilonB γ * z) *
      (Complex.Gamma (upsilonB γ * z))⁻¹) *
    (Complex.Gamma (upsilonB γ * z) *
      (Complex.Gamma (1 - upsilonB γ * z))⁻¹ *
      upsilonB γ ^ (1 - γ * z)) = 1
  rw [show γ * z - 1 = -(1 - γ * z) by ring, Complex.cpow_neg]
  field_simp

private theorem differentiableAt_upsilonChart
    (hγ : 0 < γ) {i : UpsilonChartIndex} {z : ℂ}
    (hbase : DifferentiableOn ℂ (upsilonBase γ) (upsilonStrip γ))
    (hz : z ∈ upsilonChartDomain γ i) :
    DifferentiableAt ℂ (upsilonChart γ i) z := by
  cases i with
  | left n =>
    have hBaseAt :=
      hbase.differentiableAt ((upsilonStrip_isOpen γ).mem_nhds hz)
    have hShiftDiff : DifferentiableAt ℂ
        (· + upsilonShiftN γ n) z := by fun_prop
    have hBaseComp :=
      DifferentiableAt.fun_comp' z
        (g := upsilonBase γ) hBaseAt hShiftDiff
    have hProd : DifferentiableAt ℂ
        (fun w : ℂ => ∏ j ∈ Finset.range n,
          upsilonLeftFactor γ (w + upsilonShiftN γ j)) z := by
      have hprod := DifferentiableAt.fun_finsetProd
        (u := Finset.range n)
        (f := fun j (w : ℂ) => upsilonLeftFactor γ (w + upsilonShiftN γ j))
        (by
          intro j hj
          have hjcast : (j : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_iff.mpr (Finset.mem_range.mp hj))
          have hshift : j * (γ / 2) + γ / 2 ≤ n * (γ / 2) := by
            linarith only [(mul_le_mul_of_nonneg_right hjcast (by positivity))]
          have harg : (z + upsilonShiftN γ j).re < 2 / γ := by
            rw [upsilonLeftArg_re]
            have hzn := hz.2
            rw [upsilonLeftArg_re] at hzn
            linarith only [hshift, hzn, (upsilon_Q_sub_B γ)]
          have hArgDiff := differentiableAt_upsilonLeftFactor hγ harg
          have hlin : DifferentiableAt ℂ (· + upsilonShiftN γ j) z := by
            fun_prop
          fun_prop)
      simpa only [Finset.prod_apply] using hprod
    change DifferentiableAt ℂ
      (fun w => upsilonBase γ (w + upsilonShiftN γ n) *
        ∏ j ∈ Finset.range n,
          upsilonLeftFactor γ (w + upsilonShiftN γ j)) z
    fun_prop
  | right n =>
    have hBaseComp :=
      DifferentiableAt.fun_comp' z (f := fun w : ℂ => w - upsilonShiftN γ n)
        (g := upsilonBase γ) (hbase.differentiableAt ((upsilonStrip_isOpen γ).mem_nhds hz)) (by fun_prop)
    have hProd : DifferentiableAt ℂ
        (fun w : ℂ => ∏ j ∈ Finset.range n,
          upsilonRightFactor γ (w - upsilonShiftN γ (j + 1))) z := by
      have hprod := DifferentiableAt.fun_finsetProd
        (u := Finset.range n)
        (f := fun j (w : ℂ) =>
          upsilonRightFactor γ (w - upsilonShiftN γ (j + 1)))
        (by
          intro j hj
          change (z - upsilonShiftN γ n).re > 0 ∧
            (z - upsilonShiftN γ n).re < Q γ at hz
          have harg : 0 < (z - upsilonShiftN γ (j + 1)).re := by
            rw [upsilonRightArg_re] at hz
            rw [upsilonRightArg_re]
            exact lt_of_lt_of_le hz.1 (by
              have hshift' : (j + 1 : ℕ) * (γ / 2) ≤
                  n * (γ / 2) := by
                simpa [upsilonShiftN_re] using upsilonShiftN_mono hγ (Nat.succ_le_iff.mpr (Finset.mem_range.mp hj))
              linarith)
          have hArgDiff := differentiableAt_upsilonRightFactor hγ harg
          fun_prop)
      simpa only [Finset.prod_apply] using hprod
    change DifferentiableAt ℂ
      (fun w => upsilonBase γ (w - upsilonShiftN γ n) *
        ∏ j ∈ Finset.range n,
          upsilonRightFactor γ (w - upsilonShiftN γ (j + 1))) z
    fun_prop

private theorem upsilonChartDomain_isOpen (γ : ℝ) (i : UpsilonChartIndex) :
    IsOpen (upsilonChartDomain γ i) := by
  cases i with
  | left n =>
    exact isOpen_Ioo.preimage (by fun_prop)
  | right n =>
    exact isOpen_Ioo.preimage (by fun_prop)

private theorem upsilonLeftChart_succ_eq
    (hγ : 0 < γ) {n : ℕ} {z : ℂ}
    (hshift : ∀ v : ℂ, 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    (hzₙ : z ∈ upsilonLeftDomain γ n)
    (hzₙ₁ : z ∈ upsilonLeftDomain γ (n + 1)) :
    upsilonLeftChart γ (n + 1) z = upsilonLeftChart γ n z := by
  let v := z + upsilonShiftN γ n
  have hv0 := hzₙ.1
  have htranslate : z + upsilonShiftN γ (n + 1) = v + upsilonB γ := by
    simp [v, upsilonShiftN_succ]
    ring
  have hvQ : v.re < 2 / γ := by
    have hupper := hzₙ₁.2
    rw [htranslate] at hupper
    rw [Complex.add_re, show (upsilonB γ).re = γ / 2 by rfl] at hupper
    have hQ := upsilon_Q_sub_B γ
    linarith
  have hrec :
      upsilonLeftFactor γ (z + upsilonShiftN γ n) * upsilonBase γ ((z + upsilonShiftN γ n) + upsilonB γ) = upsilonBase γ (z + upsilonShiftN γ n) := by
    rw [(hshift v hv0 hvQ), ← mul_assoc, upsilonLeftRight_cancel hγ hv0 hvQ, one_mul]
  unfold upsilonLeftChart
  rw [Finset.prod_range_succ, htranslate]
  grind

private theorem upsilonRightChart_succ_eq
    {n : ℕ} {z : ℂ}
    (hshift : ∀ v : ℂ, 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    (hzₙ : z ∈ upsilonRightDomain γ n)
    (hzₙ₁ : z ∈ upsilonRightDomain γ (n + 1)) :
    upsilonRightChart γ (n + 1) z = upsilonRightChart γ n z := by
  let v := z - upsilonShiftN γ (n + 1)
  have htranslate : z - upsilonShiftN γ n = v + upsilonB γ := by
    simp [v, upsilonShiftN_succ]
    ring
  have hstripShift := hshift v hzₙ₁.1 (by
    have hupper := hzₙ.2
    rw [htranslate] at hupper
    rw [Complex.add_re, show (upsilonB γ).re = γ / 2 by rfl] at hupper
    have hQ := upsilon_Q_sub_B γ
    linarith)
  unfold upsilonRightChart
  rw [Finset.prod_range_succ, htranslate]
  grind

private theorem upsilonLeftDomain_intermediate
    (hγ : 0 < γ) {m k n : ℕ} {z : ℂ}
    (hmk : m ≤ k) (hkn : k ≤ n)
    (hm : z ∈ upsilonLeftDomain γ m) (hn : z ∈ upsilonLeftDomain γ n) :
    z ∈ upsilonLeftDomain γ k := by
  change _ ∧
    _ at hm
  change _ ∧
    _ at hn
  change _ ∧
    _
  have hmkR := upsilonShiftN_mono hγ hmk
  simp [upsilonShiftN_re] at hmkR
  have hknR := upsilonShiftN_mono hγ hkn
  simp [upsilonShiftN_re] at hknR
  rw [upsilonLeftArg_re] at hm hn ⊢
  constructor
  · linarith
  · linarith

private theorem upsilonRightDomain_intermediate
    (hγ : 0 < γ) {m k n : ℕ} {z : ℂ}
    (hmk : m ≤ k) (hkn : k ≤ n)
    (hm : z ∈ upsilonRightDomain γ m) (hn : z ∈ upsilonRightDomain γ n) :
    z ∈ upsilonRightDomain γ k := by
  change _ ∧
    _ at hm
  change _ ∧
    _ at hn
  change _ ∧
    _
  have hmkR := upsilonShiftN_mono hγ hmk
  simp [upsilonShiftN_re] at hmkR
  have hknR := upsilonShiftN_mono hγ hkn
  simp [upsilonShiftN_re] at hknR
  rw [upsilonRightArg_re] at hm hn ⊢
  constructor
  · linarith
  · linarith

private theorem upsilonLeftChart_eq_of_overlap_of_le
    (hγ : 0 < γ) {m n : ℕ} {z : ℂ}
    (hmn : m ≤ n)
    (hshift : ∀ v : ℂ, 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    (hm : z ∈ upsilonLeftDomain γ m) (hn : z ∈ upsilonLeftDomain γ n) :
    upsilonLeftChart γ m z = upsilonLeftChart γ n z := by
  have hchain : ∀ k, ∀ m : ℕ, m ≤ k →
        z ∈ upsilonLeftDomain γ m → z ∈ upsilonLeftDomain γ k →
        upsilonLeftChart γ m z = upsilonLeftChart γ k z := by
      intro k
      induction k with
      | zero =>
          simp
      | succ k ih =>
          intro m hmle hmDom hkDom
          by_cases hmk : m = k + 1
          · subst m
            rfl
          · have hmle' : m ≤ k := by omega
            have hDomK := upsilonLeftDomain_intermediate hγ hmle' (Nat.le_succ k)
              hmDom hkDom
            exact Eq.trans (ih m hmle' hmDom hDomK) (upsilonLeftChart_succ_eq hγ hshift hDomK hkDom).symm
  exact hchain n m hmn hm hn

private theorem upsilonLeftChart_eq_of_overlap
    (hγ : 0 < γ) {m n : ℕ} {z : ℂ}
    (hshift : ∀ v : ℂ, 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    (hm : z ∈ upsilonLeftDomain γ m) (hn : z ∈ upsilonLeftDomain γ n) :
    upsilonLeftChart γ m z = upsilonLeftChart γ n z := by
  rcases le_total m n with hmn | hnm
  · exact upsilonLeftChart_eq_of_overlap_of_le hγ hmn hshift hm hn
  · exact (upsilonLeftChart_eq_of_overlap_of_le hγ hnm hshift hn hm).symm

private theorem upsilonRightChart_eq_of_overlap_of_le
    (hγ : 0 < γ) {m n : ℕ} {z : ℂ}
    (hmn : m ≤ n)
    (hshift : ∀ v : ℂ, 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    (hm : z ∈ upsilonRightDomain γ m) (hn : z ∈ upsilonRightDomain γ n) :
    upsilonRightChart γ m z = upsilonRightChart γ n z := by
  have hchain : ∀ k, ∀ m : ℕ, m ≤ k →
        z ∈ upsilonRightDomain γ m → z ∈ upsilonRightDomain γ k →
        upsilonRightChart γ m z = upsilonRightChart γ k z := by
      intro k
      induction k with
      | zero =>
          simp
      | succ k ih =>
          intro m hmle hmDom hkDom
          by_cases hmk : m = k + 1
          · subst m
            rfl
          · have hmle' : m ≤ k := by omega
            have hDomK := upsilonRightDomain_intermediate hγ hmle' (Nat.le_succ k)
              hmDom hkDom
            exact Eq.trans (ih m hmle' hmDom hDomK) (upsilonRightChart_succ_eq hshift hDomK hkDom).symm
  exact hchain n m hmn hm hn

private theorem upsilonRightChart_eq_of_overlap
    (hγ : 0 < γ) {m n : ℕ} {z : ℂ}
    (hshift : ∀ v : ℂ, 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    (hm : z ∈ upsilonRightDomain γ m) (hn : z ∈ upsilonRightDomain γ n) :
    upsilonRightChart γ m z = upsilonRightChart γ n z := by
  rcases le_total m n with hmn | hnm
  · exact upsilonRightChart_eq_of_overlap_of_le hγ hmn hshift hm hn
  · exact (upsilonRightChart_eq_of_overlap_of_le hγ hnm hshift hn hm).symm

private theorem upsilonLeftRightChart_eq_of_mem
    (hγ : 0 < γ) {z : ℂ} {m n : ℕ}
    (hshift : ∀ v : ℂ, 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    (hi : z ∈ upsilonLeftDomain γ m) (hj : z ∈ upsilonRightDomain γ n) :
    upsilonLeftChart γ m z = upsilonRightChart γ n z := by
  have hbase : z ∈ upsilonStrip γ := ⟨(by
    change _ ∧ _ at hj
    rw [upsilonRightArg_re] at hj
    have hnonneg : 0 ≤ n * (γ / 2) := by positivity
    linarith), (by
    change _ ∧
      _ at hi
    rw [upsilonLeftArg_re] at hi
    have hnonneg : 0 ≤ m * (γ / 2) := by positivity
    linarith)⟩
  have hleft0 : z ∈ upsilonLeftDomain γ 0 := by
    simpa [upsilonLeftDomain, upsilonShiftN, upsilonStrip] using hbase
  have hright0 : z ∈ upsilonRightDomain γ 0 := by
    simpa [upsilonRightDomain, upsilonShiftN, upsilonStrip] using hbase
  refine Eq.trans (upsilonLeftChart_eq_of_overlap hγ hshift hi hleft0) ?_
  simp [upsilonLeftChart, upsilonShiftN, upsilonBase]
  refine Eq.trans ?_ (upsilonRightChart_eq_of_overlap hγ hshift hright0 hj)
  simp [upsilonRightChart, upsilonShiftN, upsilonBase]

private theorem upsilonChart_eq_of_mem
    (hγ : 0 < γ) {z : ℂ} {i j : UpsilonChartIndex}
    (hshift : ∀ v : ℂ, 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    (hi : z ∈ upsilonChartDomain γ i) (hj : z ∈ upsilonChartDomain γ j) :
    upsilonChart γ i z = upsilonChart γ j z := by
  cases i with
  | left m =>
    cases j with
    | left n =>
      exact upsilonLeftChart_eq_of_overlap hγ hshift hi hj
    | right n =>
      exact upsilonLeftRightChart_eq_of_mem hγ hshift hi hj
  | right m =>
    cases j with
    | left n =>
      change z ∈ upsilonRightDomain γ m at hi
      change z ∈ upsilonLeftDomain γ n at hj
      exact (upsilonLeftRightChart_eq_of_mem hγ hshift hj hi).symm
    | right n =>
      exact upsilonRightChart_eq_of_overlap hγ hshift hi hj

private theorem exists_upsilonChartDomain
    {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (z : ℂ) :
    ∃ i : UpsilonChartIndex, z ∈ upsilonChartDomain γ i := by
  have hb : 0 < γ / 2 := by positivity
  have hQb := upsilon_Q_gt_B hγ
  by_cases hzpos : 0 < z.re
  · let y : ℝ := z.re / (γ / 2)
    have hy0 : 0 ≤ y := by positivity
    by_cases hylt : y < 1
    · refine ⟨.right 0, ?_⟩
      change _ ∧
        _
      rw [upsilonRightArg_re]
      constructor
      · simpa using hzpos
      · have hylt' := hylt
        have hzlt : z.re < γ / 2 := by
          simpa using (div_lt_iff₀ hb).mp hylt'
        simpa using hzlt.trans hQb
    · let N : ℕ := Nat.floor y
      let n : ℕ := N - 1
      have hfloor := Nat.floor_le hy0
      have hfloorlt := Nat.lt_floor_add_one y
      have hncast : (n : ℝ) = N - 1 := by
        simp [n, Nat.cast_sub (by
          by_contra hnot
          have hNlt : N < 1 := Nat.lt_of_not_ge hnot
          have hNlt' : Nat.floor y < 1 := hNlt
          have hylt' : y < 1 := by
            simpa using (Nat.floor_lt hy0).mp hNlt'
          exact (not_lt_of_ge (le_of_not_gt hylt)) hylt')]
      have hxy : z.re = y * (γ / 2) := by
        dsimp [y]
        field_simp [ne_of_gt hb]
      have hlow : N - 1 < y := by linarith
      have hscaledLow : (N - 1) * (γ / 2) < z.re := by
        have h := mul_lt_mul_of_pos_right hlow hb
        simpa [hxy] using h
      have hscaledHigh : z.re < (N + 1) * (γ / 2) := by
        have h := mul_lt_mul_of_pos_right hfloorlt hb
        simpa [hxy] using h
      refine ⟨.right n, ?_⟩
      change _ ∧
        _
      rw [upsilonRightArg_re, hncast]
      constructor
      · linarith
      · have hQ2 : 2 * (γ / 2) < Q γ := by
          have upsilon_Q_gt_twoB : γ < Q γ := by
            unfold Q
            have hsq : γ ^ 2 < 4 := by
              linarith only [mul_lt_mul'' hγ2 hγ2 hγ.le hγ.le]
            have hb : γ / 2 < 2 / γ := by
              rw [lt_div_iff₀ hγ]
              linarith only [hsq]
            linarith
          linarith only [upsilon_Q_gt_twoB]
        linarith
  · let y : ℝ := -z.re / (γ / 2)
    let N : ℕ := Nat.floor y
    let n : ℕ := N + 1
    have hfloor : N ≤ y := Nat.floor_le (div_nonneg (neg_nonneg.mpr (le_of_not_gt hzpos)) hb.le)
    have hfloorlt : y < N + 1 := Nat.lt_floor_add_one y
    have hncast : (n : ℝ) = N + 1 := by simp [n]
    have hxy : z.re = -(y * (γ / 2)) := by
      dsimp [y]
      field_simp [ne_of_gt hb]
    have hscaledLow : -z.re < n * (γ / 2) := by
      have h := mul_lt_mul_of_pos_right hfloorlt hb
      rw [hxy, hncast]
      linarith only [h]
    have hscaledLow' : -z.re < (N + 1) * (γ / 2) := by
      simpa [hncast] using hscaledLow
    have hscaledHigh : n * (γ / 2) ≤ y * (γ / 2) + γ / 2 := by
      have hle : N + 1 ≤ y + 1 := by linarith
      have h := mul_le_mul_of_nonneg_right hle (le_of_lt hb)
      rw [hncast]
      linarith only [h]
    have hscaledHigh' := hscaledHigh
    simp [hncast] at hscaledHigh'
    refine ⟨.left n, ?_⟩
    change 0 < (z + upsilonShiftN γ n).re ∧
      (z + upsilonShiftN γ n).re < Q γ
    rw [upsilonLeftArg_re, hncast]
    grind

private def upsilonIndexAt
    {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (z : ℂ) : UpsilonChartIndex :=
  Classical.choose (exists_upsilonChartDomain (γ := γ) hγ hγ2 z)

private theorem upsilonIndexAt_mem
    {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (z : ℂ) :
    z ∈ upsilonChartDomain γ (upsilonIndexAt hγ hγ2 z) :=
  Classical.choose_spec (exists_upsilonChartDomain hγ hγ2 z)

private def upsilonContinuationFunction
    {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (z : ℂ) : ℂ :=
  upsilonChart γ (upsilonIndexAt (γ := γ) hγ hγ2 z) z

private theorem upsilonContinuation_eq_chart_of_mem
    {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2)
    (hshift : ∀ v : ℂ, 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    {z : ℂ} {i : UpsilonChartIndex} (hi : z ∈ upsilonChartDomain γ i) :
    upsilonContinuationFunction (γ := γ) hγ hγ2 z = upsilonChart γ i z := upsilonChart_eq_of_mem hγ hshift
    (upsilonIndexAt_mem hγ hγ2 z) hi

private theorem exists_IsUpsilon_of_strip_data
    {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2)
    (hbase : DifferentiableOn ℂ (upsilonBase γ) (upsilonStrip γ))
    (hshift : ∀ z : ℂ, 0 < z.re → z.re < 2 / γ →
      upsilonBase γ (z + upsilonB γ) =
        upsilonRightFactor γ z * upsilonBase γ z) :
    ∃ U : ℂ → ℂ, IsUpsilon γ U := by
  let U := upsilonContinuationFunction hγ hγ2
  refine ⟨U, (by
    intro z
    have hi := upsilonIndexAt_mem hγ hγ2 z
    exact (differentiableAt_upsilonChart hγ hbase hi).congr_of_eventuallyEq (by
      filter_upwards [(upsilonChartDomain_isOpen γ (upsilonIndexAt hγ hγ2 z)).mem_nhds hi] with w hw
      exact upsilonContinuation_eq_chart_of_mem hγ hγ2 hshift hw)), ?_⟩
  intro z hz0 hzQ
  have hleft0 : z ∈ upsilonLeftDomain γ 0 := by
    simpa [upsilonLeftDomain, upsilonShiftN, upsilonStrip] using ⟨hz0, hzQ⟩
  calc
    U z = upsilonContinuationFunction hγ hγ2 z := rfl
    _ = upsilonChart γ (.left 0) z :=
      upsilonContinuation_eq_chart_of_mem hγ hγ2 hshift hleft0
  simp [upsilonChart, upsilonLeftChart, upsilonShiftN, upsilonBase]

/-- Existence of an entire Upsilon function from the defining strip integral and its first shift.
The continuation charts use the reciprocal-Gamma multiplier on the left half-plane. -/
theorem exists_IsUpsilon (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ U : ℂ → ℂ, IsUpsilon γ U := by
  apply exists_IsUpsilon_of_strip_data hγ hγ2
  · intro z hz
    exact differentiable_exp.differentiableAt.comp_differentiableWithinAt z ((upsilonLog_differentiableOn hγ hγ2) z hz)
  · intro z hz0 hzQ
    simpa [upsilonBase, upsilonB, upsilonRightFactor, lFun,
      div_eq_mul_inv, mul_assoc] using exp_upsilonLog_shift_b hγ hγ2 hz0 hzQ

end DOZZ.Proofs

end

end

namespace DOZZ.Proofs

open Complex MeasureTheory Set

/-!
# Dual strip shift from the parameter symmetry of the defining integral
-/

private theorem dual_Q {γ : ℝ} (hγ : 0 < γ) : Q (4 / γ) = Q γ := by
  unfold Q
  grind

private theorem dual_log_integrand {γ : ℝ} (hγ : 0 < γ)
    (z : ℂ) (t : ℝ) :
    upsilonLogIntegrand (4 / γ) z t = upsilonLogIntegrand γ z t := by
  rw [upsilonLogIntegrand, dual_Q hγ, show t * (4 / γ) / 4 = t / γ by ring,
    show t / (4 / γ) = t * γ / 4 by field_simp]
  congr 1
  ac_rfl

private theorem dual_upsilonLog {γ : ℝ} (hγ : 0 < γ) (z : ℂ) :
    upsilonLog (4 / γ) z = upsilonLog γ z := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact dual_log_integrand hγ z t

private theorem dual_integrableOn {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {x : ℝ} (hx0 : 0 < x) (hxQ : x < Q (4 / γ)) :
    IntegrableOn (upsilonLogIntegrand (4 / γ) (x : ℂ))
      (Ioi 0) := by
  apply (upsilonLogIntegrand_integrableOn hγ hγ2 (x : ℂ) (hx0)
    (by rwa [dual_Q hγ] at hxQ)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (dual_log_integrand hγ x t).symm

/-- The second strip shift, obtained by exchanging the two hyperbolic factors in the
defining integral and applying the first shift at parameter `4 / γ`. -/
theorem exp_upsilonLog_shift_binv {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {z : ℂ} (hz0 : 0 < z.re) (hzγ : z.re < γ / 2) :
    Complex.exp (upsilonLog γ (z + 2 / γ)) =
      lFun (2 / γ * z) * (γ / 2 : ℝ) ^ (4 / γ * z - 1) *
        Complex.exp (upsilonLog γ z) := by
  have dual_log_differentiableOn :
      DifferentiableOn ℂ (upsilonLog (4 / γ))
        {z | 0 < z.re ∧ z.re < Q (4 / γ)} := by
    rw [dual_Q hγ]
    conv => arg 2; equals (upsilonLog γ) =>
      funext z
      exact dual_upsilonLog hγ z
    exact upsilonLog_differentiableOn hγ hγ2
  let δ := 4 / γ
  have hforward := exp_upsilonLog_shift_b_of_integrable
    (γ := δ) (by positivity) (dual_log_differentiableOn) (by
      intro x hx0 hxQ
      simpa [δ] using dual_integrableOn hγ hγ2 hx0 (by assumption)) hz0 (by
          have hEq : 2 / (4 / γ) = γ / 2 := by field_simp [hγ.ne']; ring
          exact hEq ▸ hzγ)
  have hδcast : δ = (4 / γ : ℂ) := ofReal_div 4 γ
  have hδhalfC : ((δ : ℂ) / 2) = 2 / γ := by
    rw [hδcast]
    field_simp [Complex.ofReal_ne_zero.mpr hγ.ne']
    norm_num
  have hdualLog (w : ℂ) := dual_upsilonLog hγ w
  trans Complex.exp (upsilonLog δ (z + δ / 2))
  · rw [← hδhalfC, hdualLog]
  refine Eq.trans hforward ?_
  rw [show δ / 2 = 2 / γ by
    dsimp [δ]
    field_simp [hγ.ne']
    norm_num, hδhalfC, hdualLog,
    hδcast]
  have hexp : 1 - (4 / γ) * z = -((4 / γ) * z - 1) := by ring
  rw [show ((2 / γ : ℝ) : ℂ) = ((γ / 2 : ℝ) : ℂ)⁻¹ by
    exact_mod_cast by ring, hexp,
    Complex.inv_cpow_ofReal_nonneg (by positivity), Complex.cpow_neg]
  simp

end DOZZ.Proofs

section

/-!
# Entire Upsilon shift identities

The overlap shift identities extend to half-planes by the analytic identity theorem.
Reciprocal Gamma gives the holomorphic multiplier on the opposite half-plane; the exact
exclusions in the statements of `DOZZ.IsUpsilon.shift_b` and `DOZZ.IsUpsilon.shift_binv`
then permit pointwise inversion there.
-/

open Complex Set Filter Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

private def upsilonBForwardMultiplier (γ : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma ((γ / 2 : ℂ) * z) *
    (Complex.Gamma (1 - (γ / 2 : ℂ) * z))⁻¹ *
    ((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * z)

private def upsilonBInverseMultiplier (γ : ℝ) (z : ℂ) : ℂ :=
  ((γ / 2 : ℝ) : ℂ) ^ (-(1 - (γ : ℂ) * z)) *
    Complex.Gamma (1 - (γ / 2 : ℂ) * z) *
    (Complex.Gamma ((γ / 2 : ℂ) * z))⁻¹

private def upsilonBinvForwardMultiplier (γ : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma ((2 / γ : ℂ) * z) *
    (Complex.Gamma (1 - (2 / γ : ℂ) * z))⁻¹ *
    ((γ / 2 : ℝ) : ℂ) ^ (4 / (γ : ℂ) * z - 1)

private def upsilonBinvInverseMultiplier (γ : ℝ) (z : ℂ) : ℂ :=
  ((γ / 2 : ℝ) : ℂ) ^ (-(4 / (γ : ℂ) * z - 1)) *
    Complex.Gamma (1 - (2 / γ : ℂ) * z) *
    (Complex.Gamma ((2 / γ : ℂ) * z))⁻¹

private theorem complex_half_re (γ : ℝ) : ((γ / 2 : ℂ)).re = γ / 2 := by
  simp

private theorem complex_half_cast (γ : ℝ) :
    (γ / 2 : ℝ) = (γ / 2 : ℂ) := Complex.ofReal_div γ 2

private theorem complex_dual_re (γ : ℝ) : ((2 / γ : ℂ)).re = 2 / γ := by
  simp

private theorem differentiableOn_eqOn_of_open
    {s o : Set ℂ} {f g : ℂ → ℂ}
    (hsOpen : IsOpen s) (hsConn : IsPreconnected s)
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s)
    (hoOpen : IsOpen o) (hoSub : o ⊆ s) (z₀ : ℂ) (hz₀ : z₀ ∈ o)
    (heq : EqOn f g o) : EqOn f g s := by
  intro z hz
  exact (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hf.analyticOnNhd hsOpen) (hg.analyticOnNhd hsOpen) hsConn
    (hoSub hz₀) (by
      filter_upwards [hoOpen.mem_nhds hz₀] with z hz
      exact heq hz)) hz

private theorem differentiableAt_upsilonBForwardMultiplier
    (hγ : 0 < γ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (upsilonBForwardMultiplier γ) z := by
  let b : ℂ := γ / 2
  have hbR : 0 < γ / 2 := by positivity
  have hbzre : (b * z).re = (γ / 2) * z.re := by
    simp [b, Complex.mul_re]
  have hbDiff : DifferentiableAt ℂ (b * ·) z := by fun_prop
  have hOneMinusDiff : DifferentiableAt ℂ (1 - b * ·) z := by fun_prop
  have hGammaComp :=
    DifferentiableAt.fun_comp' z
      (Complex.differentiableAt_Gamma _ (by
        intro n hn
        exact (Complex.Gamma_ne_zero_of_re_pos (by exact hbzre ▸ mul_pos hbR hz)) (by
          exact hn ▸ Complex.Gamma_neg_nat_eq_zero n))) hbDiff
  have hInvGammaComp := DifferentiableAt.fun_comp' z (f := (1 - b * ·))
    
    Complex.differentiable_one_div_Gamma.differentiableAt hOneMinusDiff
  have hPow : DifferentiableAt ℂ
      (fun w : ℂ => ((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * w)) z := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    · exact Or.inl (by
        apply Complex.ofReal_ne_zero.mpr
        positivity)
  change DifferentiableAt ℂ
    (fun w => Complex.Gamma (b * w) * (Complex.Gamma (1 - b * w))⁻¹ *
      (γ / 2 : ℝ) ^ (1 - γ * w)) z
  fun_prop

private theorem differentiableAt_upsilonBInverseMultiplier
    (hγ : 0 < γ) {z : ℂ} (hz : z.re < 2 / γ) :
    DifferentiableAt ℂ (upsilonBInverseMultiplier γ) z := by
  let b : ℂ := γ / 2
  have hbR : 0 < γ / 2 := by positivity
  have hscale : (γ / 2) * z.re < 1 := by
    have hmul := mul_lt_mul_of_pos_left hz hbR
    convert hmul using 1
    symm
    field_simp
  have hArgRe : 0 < (1 - b * z).re := by
    rw [Complex.sub_re, Complex.one_re]
    conv_rhs => rhs; simp [b, Complex.mul_re]
    linarith
  have hbDiff : DifferentiableAt ℂ (b * ·) z := by fun_prop
  have hOneMinusDiff : DifferentiableAt ℂ (1 - b * ·) z := by fun_prop
  have hGamma :=
    Complex.differentiableAt_Gamma _ (by
      intro n hn
      have hzero := Eq.symm hn ▸ Gamma_neg_nat_eq_zero n
      exact (Complex.Gamma_ne_zero_of_re_pos hArgRe) hzero)
  have hGammaComp :=
    DifferentiableAt.fun_comp' z
      hGamma hOneMinusDiff
  have hInvGammaComp := DifferentiableAt.fun_comp' z (f := (b * ·))
    
    Complex.differentiable_one_div_Gamma.differentiableAt hbDiff
  have hPow : DifferentiableAt ℂ
      (fun w : ℂ => ((γ / 2 : ℝ) : ℂ) ^ (-(1 - (γ : ℂ) * w))) z := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    · exact Or.inl (by
        apply Complex.ofReal_ne_zero.mpr
        positivity)
  change DifferentiableAt ℂ
    (fun w => ((γ / 2 : ℝ) : ℂ) ^ (-(1 - (γ : ℂ) * w)) *
      Complex.Gamma (1 - b * w) * (Complex.Gamma (b * w))⁻¹) z
  fun_prop

private theorem differentiableAt_upsilonBinvForwardMultiplier
    (hγ : 0 < γ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (upsilonBinvForwardMultiplier γ) z := by
  let c : ℂ := 2 / γ
  have hcR : 0 < 2 / γ := by positivity
  have hczre : (c * z).re = (2 / γ) * z.re := by
    simp [c, Complex.mul_re]
  have hcDiff : DifferentiableAt ℂ (c * ·) z := by fun_prop
  have hOneMinusDiff : DifferentiableAt ℂ (1 - c * ·) z := by fun_prop
  have hGammaComp :=
    DifferentiableAt.fun_comp' z
      (Complex.differentiableAt_Gamma _ (by
        intro n hn
        exact (Complex.Gamma_ne_zero_of_re_pos (by exact hczre ▸ mul_pos hcR hz)) (by
          exact hn ▸ Complex.Gamma_neg_nat_eq_zero n))) hcDiff
  have hInvGammaComp := DifferentiableAt.fun_comp' z (f := (1 - c * ·))
    
    Complex.differentiable_one_div_Gamma.differentiableAt hOneMinusDiff
  have hPow : DifferentiableAt ℂ
      (fun w : ℂ => ((γ / 2 : ℝ) : ℂ) ^ (4 / (γ : ℂ) * w - 1)) z := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    · exact Or.inl (by
        apply Complex.ofReal_ne_zero.mpr
        positivity)
  change DifferentiableAt ℂ
    (fun w => Complex.Gamma (c * w) * (Complex.Gamma (1 - c * w))⁻¹ *
      (γ / 2 : ℝ) ^ (4 / γ * w - 1)) z
  fun_prop

private theorem differentiableAt_upsilonBinvInverseMultiplier
    (hγ : 0 < γ) {z : ℂ} (hz : z.re < γ / 2) :
    DifferentiableAt ℂ (upsilonBinvInverseMultiplier γ) z := by
  let c : ℂ := 2 / γ
  have hcR : 0 < 2 / γ := by positivity
  have hscale : (2 / γ) * z.re < 1 := by
    have hmul := mul_lt_mul_of_pos_left hz hcR
    convert hmul using 1
    symm
    field_simp
  have hArgRe : 0 < (1 - c * z).re := by
    rw [Complex.sub_re, Complex.one_re]
    conv_rhs => rhs; simp [c, Complex.mul_re]
    linarith
  have hcDiff : DifferentiableAt ℂ (c * ·) z := by fun_prop
  have hOneMinusDiff : DifferentiableAt ℂ (1 - c * ·) z := by fun_prop
  have hGamma :=
    Complex.differentiableAt_Gamma _ (by
      intro n hn
      have hzero := Eq.symm hn ▸ Gamma_neg_nat_eq_zero n
      exact (Complex.Gamma_ne_zero_of_re_pos hArgRe) hzero)
  have hGammaComp :=
    DifferentiableAt.fun_comp' z
      hGamma hOneMinusDiff
  have hInvGammaComp := DifferentiableAt.fun_comp' z (f := (c * ·))
    
    Complex.differentiable_one_div_Gamma.differentiableAt hcDiff
  have hPow : DifferentiableAt ℂ
      (fun w : ℂ => ((γ / 2 : ℝ) : ℂ) ^ (-(4 / (γ : ℂ) * w - 1))) z := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    · exact Or.inl (by
        apply Complex.ofReal_ne_zero.mpr
        positivity)
  change DifferentiableAt ℂ
    (fun w => ((γ / 2 : ℝ) : ℂ) ^ (-(4 / (γ : ℂ) * w - 1)) *
      Complex.Gamma (1 - c * w) * (Complex.Gamma (c * w))⁻¹) z
  fun_prop

private theorem upsilonBMultipliers_cancel_of_nonzero
    (hγ : 0 < γ) {z : ℂ}
    (hΓ : Complex.Gamma ((γ / 2) * z) ≠ 0)
    (hΓ1 : Complex.Gamma (1 - (γ / 2) * z) ≠ 0) :
    upsilonBInverseMultiplier γ z * upsilonBForwardMultiplier γ z = 1 := by
  have hb : ((γ / 2 : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact div_ne_zero hγ.ne' (by norm_num)
  have hpowC : ((γ / 2 : ℂ) ^ (1 - γ * z)) ≠ 0 := by
    simpa using Complex.cpow_ne_zero_iff.mpr (Or.inl hb)
  change
    ((γ / 2 : ℝ) ^ (-(1 - γ * z)) *
      Complex.Gamma (1 - (γ / 2) * z) *
      (Complex.Gamma ((γ / 2) * z))⁻¹) *
    (Complex.Gamma ((γ / 2) * z) *
      (Complex.Gamma (1 - (γ / 2) * z))⁻¹ *
      (γ / 2 : ℝ) ^ (1 - γ * z)) = 1
  rw [Complex.cpow_neg]
  trans ((((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * z)) *
      (((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * z))⁻¹) *
    (Complex.Gamma (1 - (γ / 2) * z) *
      (Complex.Gamma (1 - (γ / 2) * z))⁻¹) *
    (Complex.Gamma ((γ / 2) * z) *
      (Complex.Gamma ((γ / 2) * z))⁻¹)
  · ring_nf
  simp [hpowC, hΓ, hΓ1]

private theorem upsilonBinvMultipliers_cancel_of_nonzero
    (hγ : 0 < γ) {z : ℂ}
    (hΓ : Complex.Gamma ((2 / γ) * z) ≠ 0)
    (hΓ1 : Complex.Gamma (1 - (2 / γ) * z) ≠ 0) :
    upsilonBinvInverseMultiplier γ z * upsilonBinvForwardMultiplier γ z = 1 := by
  have hb : ((γ / 2 : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact div_ne_zero hγ.ne' (by norm_num)
  have hpowC : ((γ / 2 : ℂ) ^ (4 / γ * z - 1)) ≠ 0 := by
    simpa using Complex.cpow_ne_zero_iff.mpr (Or.inl hb)
  change
    ((γ / 2 : ℝ) ^ (-(4 / γ * z - 1)) *
      Complex.Gamma (1 - (2 / γ) * z) *
      (Complex.Gamma ((2 / γ) * z))⁻¹) *
    (Complex.Gamma ((2 / γ) * z) *
      (Complex.Gamma (1 - (2 / γ) * z))⁻¹ *
      (γ / 2 : ℝ) ^ (4 / γ * z - 1)) = 1
  rw [Complex.cpow_neg]
  trans ((((γ / 2 : ℝ) : ℂ) ^ (4 / (γ : ℂ) * z - 1)) *
      (((γ / 2 : ℝ) : ℂ) ^ (4 / (γ : ℂ) * z - 1))⁻¹) *
    (Complex.Gamma (1 - (2 / γ) * z) *
      (Complex.Gamma (1 - (2 / γ) * z))⁻¹) *
    (Complex.Gamma ((2 / γ) * z) *
      (Complex.Gamma ((2 / γ) * z))⁻¹)
  · ring_nf
  simp [hpowC, hΓ, hΓ1]

private theorem upsilonB_shift_on_right
    (hγ : 0 < γ) (hγ2 : γ < 2) {U : ℂ → ℂ} (hU : IsUpsilon γ U) :
    ∀ z : ℂ, 0 < z.re →
      U (z + (γ / 2)) = upsilonBForwardMultiplier γ z * U z := by
  let s : Set ℂ := {z | 0 < z.re}
  let o : Set ℂ := {z | 0 < z.re ∧ z.re < 2 / γ}
  let f : ℂ → ℂ := fun z => U (z + (γ / 2))
  let g : ℂ → ℂ := fun z => upsilonBForwardMultiplier γ z * U z
  have heq : EqOn f g o := by
    intro z hz
    dsimp [f, g, o] at hz ⊢
    rw [hU.2 _ (by
      simpa using add_pos hz.1 (by positivity)) (by
      rw [Complex.add_re, complex_half_re]
      unfold Q
      linarith)]
    rw [exp_upsilonLog_shift_b hγ hγ2 hz.1 hz.2, hU.2 z hz.1 (by
      unfold Q
      linarith)]
    rfl
  have hEq := differentiableOn_eqOn_of_open (Complex.isOpen_re_gt 0) (convex_halfSpace_re_gt 0).isPreconnected (by
    intro z hz
    exact (DifferentiableAt.fun_comp' z
      (hU.1 (z + (γ / 2))) (by fun_prop)).differentiableWithinAt) (by
    intro z hz
    exact (differentiableAt_upsilonBForwardMultiplier hγ hz).differentiableWithinAt.mul
      (hU.1 z).differentiableWithinAt) (by
    exact (Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt _)) (by
    intro z hz
    exact hz.1) 1 (by
    dsimp [o]
    constructor
    · norm_num
    · rw [one_lt_div hγ]
      exact hγ2) heq
  assumption

private theorem upsilonB_shift_reciprocal_on_left
    (hγ : 0 < γ) (hγ2 : γ < 2) {U : ℂ → ℂ} (hU : IsUpsilon γ U) :
    ∀ z : ℂ, z.re < 2 / γ →
      upsilonBInverseMultiplier γ z * U (z + (γ / 2 : ℂ)) = U z := by
  let s : Set ℂ := {z | z.re < 2 / γ}
  let o : Set ℂ := {z | 0 < z.re ∧ z.re < 2 / γ}
  let f : ℂ → ℂ := fun z => upsilonBInverseMultiplier γ z *
    U (z + (γ / 2 : ℂ))
  let g := U
  have hf : DifferentiableOn ℂ f s := by
    intro z hz
    exact (differentiableAt_upsilonBInverseMultiplier hγ hz).differentiableWithinAt.mul <|
      (DifferentiableAt.fun_comp' z
        (hU.1 (z + (γ / 2))) (by fun_prop)).differentiableWithinAt
  have hg : DifferentiableOn ℂ g s := by
    intro z hz
    exact (hU.1 z).differentiableWithinAt
  have hz₀ : 1 ∈ o := by
    dsimp [o]
    constructor
    · norm_num
    · rw [one_lt_div hγ]
      exact hγ2
  have heq : EqOn f g o := by
    intro z hz
    dsimp [f, g, o] at hz ⊢
    have hΓ :=
      Complex.Gamma_ne_zero_of_re_pos (by
        rw [show ((γ / 2) * z).re = (γ / 2) * z.re by simp]
        bound)
    have hΓ1 : Complex.Gamma (1 - (γ / 2) * z) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by
        have hb : 0 < γ / 2 := by positivity
        have hlt := mul_lt_mul_of_pos_left hz.2 hb
        have hcancel : (γ / 2) * (2 / γ) = 1 := by field_simp
        rw [hcancel] at hlt
        rw [Complex.sub_re, Complex.one_re]
        conv_rhs => rhs; simp
        linarith)
    have hcancel := upsilonBMultipliers_cancel_of_nonzero hγ hΓ hΓ1
    rw [upsilonB_shift_on_right hγ hγ2 hU z hz.1]
    grind
  have hEq := differentiableOn_eqOn_of_open (Complex.isOpen_re_lt (2 / γ)) (convex_halfSpace_re_lt (2 / γ)).isPreconnected hf hg ((Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt _)) (fun _ hz => hz.2) 1 hz₀ heq
  assumption

private theorem upsilonBinv_shift_on_right
    (hγ : 0 < γ) (hγ2 : γ < 2) {U : ℂ → ℂ} (hU : IsUpsilon γ U) :
    ∀ z : ℂ, 0 < z.re →
      U (z + (2 / γ)) = upsilonBinvForwardMultiplier γ z * U z := by
  let s : Set ℂ := {z | 0 < z.re}
  let o : Set ℂ := {z | 0 < z.re ∧ z.re < γ / 2}
  let f : ℂ → ℂ := fun z => U (z + (2 / γ))
  let g : ℂ → ℂ := fun z => upsilonBinvForwardMultiplier γ z * U z
  let z₀ : ℂ := (γ / 4 : ℝ)
  have hz₀ : z₀ ∈ o := by
    dsimp [z₀, o]
    constructor
    · positivity
    · linarith
  have heq : EqOn f g o := by
    intro z hz
    dsimp [f, g, o] at hz ⊢
    rw [hU.2 _ (by
      simpa using add_pos hz.1 (by positivity)) (by
      rw [Complex.add_re, complex_dual_re]
      unfold Q
      linarith)]
    rw [exp_upsilonLog_shift_binv hγ hγ2 hz.1 hz.2, hU.2 z hz.1 (by
          unfold Q
          have hpos : 0 < 2 / γ := by positivity
          linarith)]
    rfl
  have hEq := differentiableOn_eqOn_of_open (Complex.isOpen_re_gt 0) (convex_halfSpace_re_gt 0).isPreconnected (by
    intro z hz
    exact (DifferentiableAt.fun_comp' z
      (hU.1 (z + (2 / γ))) (by fun_prop)).differentiableWithinAt) (by
    intro z hz
    exact (differentiableAt_upsilonBinvForwardMultiplier hγ hz).differentiableWithinAt.mul
      (hU.1 z).differentiableWithinAt) ((Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt _)) (fun _ hz => hz.1) z₀ hz₀ heq
  assumption

private theorem upsilonBinv_shift_reciprocal_on_left
    (hγ : 0 < γ) (hγ2 : γ < 2) {U : ℂ → ℂ} (hU : IsUpsilon γ U) :
    ∀ z : ℂ, z.re < γ / 2 →
      upsilonBinvInverseMultiplier γ z * U (z + (2 / γ)) = U z := by
  let s : Set ℂ := {z | z.re < γ / 2}
  let o : Set ℂ := {z | 0 < z.re ∧ z.re < γ / 2}
  let f : ℂ → ℂ := fun z => upsilonBinvInverseMultiplier γ z *
    U (z + (2 / γ))
  let g := U
  have hf : DifferentiableOn ℂ f s := by
    intro z hz
    exact (differentiableAt_upsilonBinvInverseMultiplier hγ hz).differentiableWithinAt.mul <|
      (DifferentiableAt.fun_comp' z
        (hU.1 (z + (2 / γ))) (by fun_prop)).differentiableWithinAt
  have hg : DifferentiableOn ℂ g s := by
    intro z hz
    exact (hU.1 z).differentiableWithinAt
  let z₀ : ℂ := (γ / 4 : ℝ)
  have hz₀ : z₀ ∈ o := by
    dsimp [z₀, o]
    constructor
    · positivity
    · linarith
  have heq : EqOn f g o := by
    intro z hz
    dsimp [f, g, o] at hz ⊢
    have hzQ : z.re < Q γ := by
      unfold Q
      have hpos : 0 < 2 / γ := by positivity
      linarith
    have hΓ1 : Complex.Gamma (1 - (2 / γ) * z) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by
        have hc : 0 < 2 / γ := by positivity
        have hlt := mul_lt_mul_of_pos_left hz.2 hc
        have hcancel : (2 / γ) * (γ / 2) = 1 := by field_simp
        rw [hcancel] at hlt
        rw [Complex.sub_re, Complex.one_re]
        conv_rhs => rhs; simp
        linarith)
    have hcancel := upsilonBinvMultipliers_cancel_of_nonzero hγ (Complex.Gamma_ne_zero_of_re_pos (by
      simp
      bound)) hΓ1
    have hforward := upsilonBinv_shift_on_right hγ hγ2 hU z hz.1
    rw [hforward]
    grind
  have hEq := differentiableOn_eqOn_of_open (Complex.isOpen_re_lt _) (convex_halfSpace_re_lt (γ / 2)).isPreconnected hf hg ((Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt _)) (fun _ hz => hz.2) z₀ hz₀ heq
  assumption

/-- Reciprocal form of the first shift. The reciprocal Gamma is entire and its
totalized zeros encode the zeros created by continuation to the left. -/
theorem IsUpsilon.shift_b_reciprocal {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) (z : ℂ) (hz : z.re < 2 / γ) :
    (γ / 2 : ℝ) ^ (-(1 - γ * z)) *
      Complex.Gamma (1 - (γ / 2) * z) *
      (Complex.Gamma ((γ / 2) * z))⁻¹ * U (z + (γ / 2)) = U z := by
  simpa [upsilonBInverseMultiplier] using
    upsilonB_shift_reciprocal_on_left hγ hγ2 hU z hz

/-- First shift ([KRV, (shiftUpsilon)]), away from the poles of `Γ(γz/2)`. -/
theorem IsUpsilon.shift_b {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2) (hU : IsUpsilon γ U)
    (z : ℂ) (hz : ∀ n : ℕ, (γ / 2) * z ≠ -n) :
    U (z + γ / 2) = lFun (γ / 2 * z) * (γ / 2 : ℝ) ^ (1 - γ * z) * U z := by
  by_cases hzRe : 0 < z.re
  · have h := upsilonB_shift_on_right hγ hγ2 hU z hzRe
    assumption
  · have hrecip := upsilonB_shift_reciprocal_on_left hγ hγ2 hU z (by
      have hbound : 0 < 2 / γ := by positivity
      linarith)
    have hcancel := upsilonBMultipliers_cancel_of_nonzero hγ (Complex.Gamma_ne_zero hz) (Complex.Gamma_ne_zero_of_re_pos (by
      rw [Complex.sub_re, Complex.one_re]
      conv_rhs => rhs; simp
      nlinarith))
    have hmulNe : upsilonBInverseMultiplier γ z ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hcancel
      norm_num at hcancel
    trans (upsilonBInverseMultiplier γ z)⁻¹ * U z
    · grind
    conv_lhs => arg 1; equals upsilonBForwardMultiplier γ z => grind
    rfl

/-- Second shift ([KRV, (shiftUpsilon)]), away from the poles of `Γ(2z/γ)`. -/
theorem IsUpsilon.shift_binv {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2) (hU : IsUpsilon γ U)
    (z : ℂ) (hz : ∀ n : ℕ, (2 / γ) * z ≠ -n) :
    U (z + 2 / γ) = lFun (2 / γ * z) * (γ / 2 : ℝ) ^ (4 / γ * z - 1) * U z := by
  by_cases hzRe : 0 < z.re
  · have h := upsilonBinv_shift_on_right hγ hγ2 hU z hzRe
    assumption
  · have hrecip := upsilonBinv_shift_reciprocal_on_left hγ hγ2 hU z (by
      linarith)
    have hcancel := upsilonBinvMultipliers_cancel_of_nonzero hγ (Complex.Gamma_ne_zero hz) (Complex.Gamma_ne_zero_of_re_pos (by
      rw [Complex.sub_re, Complex.one_re]
      conv_rhs => rhs; simp
      have hc : 0 < 2 / γ := by positivity
      nlinarith))
    have hmulNe : upsilonBinvInverseMultiplier γ z ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hcancel
      norm_num at hcancel
    trans (upsilonBinvInverseMultiplier γ z)⁻¹ * U z
    · grind
    conv_lhs => arg 1; equals upsilonBinvForwardMultiplier γ z => grind
    rfl

end DOZZ.Proofs

end
