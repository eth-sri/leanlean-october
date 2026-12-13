/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Upsilon.FullShifts
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Basic

public section

namespace DOZZ.Proofs

open Complex Filter Set Topology

/-!
# Codiscrete affine loci for the DOZZ identities
-/

private lemma closedEmbedding_affine_nat {c d : ℂ} (hc : c ≠ 0) :
    IsClosedEmbedding (fun n : ℕ => c * n + d) := by
  apply Metric.isClosedEmbedding_of_pairwise_le_dist (norm_pos_iff.mpr hc)
  intro m n hmn
  have hnat := Nat.pairwise_one_le_dist hmn
  have hnat' : 1 ≤ |(m : ℝ) - n| := hnat
  rw [dist_eq_norm]
  refine le_of_eq_of_le (b := ‖c‖ * 1) ?_ ?_
  · ring
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hnat' (norm_nonneg _)) ?_
  conv_lhs => arg 2; equals ‖(m : ℂ) - n‖ =>
    symm
    rw [show m - n = ((m - n : ℝ) : ℂ) by
      push_cast
      ring, Complex.norm_real,
      Real.norm_eq_abs]
  rw [← norm_mul]
  ring

/- An affine function with nonzero slope avoids all nonpositive integer poles
outside a codiscrete set. -/
theorem eventually_affine_ne_neg_nat {c d : ℂ} (hc : c ≠ 0) :
    ∀ᶠ α : ℂ in codiscrete ℂ, ∀ n : ℕ, c * α + d ≠ -n := by
  let f : ℕ → ℂ := fun n => -(c⁻¹) * n - d / c
  have hf : IsClosedEmbedding f := by
    simpa [f, sub_eq_add_neg, neg_div] using
      closedEmbedding_affine_nat
        (neg_ne_zero.mpr (inv_ne_zero hc))
  filter_upwards [(by
    apply compl_mem_codiscrete_iff.mpr
    exact ⟨hf.isClosed_range, hf.isEmbedding.isInducing.isDiscrete_range⟩)] with α hα n
  grind

/-- `lFun` is finite and nonzero on an affine argument off a codiscrete set. -/
theorem eventually_affine_lFun_ne_zero {c d : ℂ} (hc : c ≠ 0) :
    ∀ᶠ α : ℂ in codiscrete ℂ, lFun (c * α + d) ≠ 0 := by
  have hnum := eventually_affine_ne_neg_nat (c := c) (d := d) hc
  have hden := eventually_affine_ne_neg_nat (c := -c) (d := 1 - d)
    (neg_ne_zero.mpr hc)
  filter_upwards [hnum, hden] with α hnum hden
  exact div_ne_zero (Complex.Gamma_ne_zero hnum) (Complex.Gamma_ne_zero (by
    intro n hn
    apply hden n
    convert hn using 1
    ring))

/- Every affine pullback of a nontrivial entire Upsilon is nonzero off a
codiscrete set. -/
theorem eventually_upsilon_affine_ne_zero {γ : ℝ} {U : ℂ → ℂ}
    (hγ : 0 < γ) (hU : IsUpsilon γ U) {c d : ℂ} (hc : c ≠ 0) :
    ∀ᶠ α : ℂ in codiscrete ℂ, U (c * α + d) ≠ 0 := by
  let f : ℂ → ℂ := fun α => U (c * α + d)
  have hf : AnalyticOnNhd ℂ f Set.univ := by
    intro α hα
    exact AnalyticAt.comp
      (hU.1.analyticAt _) (by fun_prop)
  let α₀ := (Q γ / 2 - d) / c
  have hcodiscrete := hf.preimage_zero_mem_codiscrete (by
    rw [show f α₀ = U (c * α₀ + d) by rfl, show c * α₀ + d = Q γ / 2 by
      dsimp [α₀]
      field_simp [hc]
      ring]
    conv_lhs => equals 1 =>
      have hQ : 0 < Q γ := by
        unfold Q
        positivity
      have hleft : 0 < (Q γ / 2 : ℂ).re := by
        simp only [Complex.div_ofNat_re, Complex.ofReal_re]
        positivity
      rw [hU.2 _ hleft (by
        simp only [Complex.div_ofNat_re, Complex.ofReal_re]
        linarith), upsilonLog_center, Complex.exp_zero]
    norm_num)
  assumption

/-- The special value `l(γ²/4)` is the corresponding real Gamma ratio. -/
theorem lFun_gammaSq_real (γ : ℝ) :
    lFun (γ ^ 2 / 4) =
      (Real.Gamma (γ ^ 2 / 4) / Real.Gamma (1 - γ ^ 2 / 4) : ℝ) := by
  conv_lhs => rhs; equals ((γ ^ 2 / 4 : ℝ) : ℂ) =>
    push_cast
    ring
  unfold lFun
  rw [Complex.Gamma_ofReal]
  conv_lhs => rhs; equals Real.Gamma (1 - γ ^ 2 / 4) =>
    convert Complex.Gamma_ofReal _ using 1
    simp
  exact (Complex.ofReal_div _ _).symm

/-- The DOZZ base `dozzBase γ μ` is positive on the physical parameter range. -/
theorem dozzBase_pos {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) :
    0 < dozzBase γ μ := by
  have hq : 0 < γ ^ 2 / 4 := by positivity
  have hq1 : 0 < 1 - γ ^ 2 / 4 := by nlinarith
  simp only [dozzBase, lFun_gammaSq_real, Complex.ofReal_re]
  positivity

/-- The reflected `lFun` factors multiply to the reciprocal square. -/
theorem lFun_mul_neg {q : ℂ} (hq : q ≠ 0)
    (hΓq : Complex.Gamma q ≠ 0) (hΓnegq : Complex.Gamma (-q) ≠ 0) :
    lFun q * lFun (-q) = -1 / q ^ 2 := by
  have hrec₁ := Complex.Gamma_add_one _ (neg_ne_zero.mpr hq)
  have hrec₂ := Complex.Gamma_add_one q hq
  unfold lFun
  grind

end DOZZ.Proofs

section

/-!
# DOZZ — punctured limit of the reflection coefficient at Q
-/

open Complex Filter Set Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

/-- The reflection coefficient has punctured limit `-1` at `Q`. -/
theorem reflectionDOZZ_tendsto_Q (hγ : 0 < γ) (hγ2 : γ < 2) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (reflectionDOZZ γ μ) (𝓝[≠] (Q γ)) (𝓝 (-1)) := by
  have hγne : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'

  have hu₀ : 0 < γ ^ 2 / 4 := by positivity
  have hγlt : γ ^ 2 < 4 := by nlinarith

  have harg : (γ ^ 2 / 4) = ((γ ^ 2 / 4 : ℝ) : ℂ) := by
    push_cast
    ring
  have hlpos : 0 < (lFun (γ ^ 2 / 4)).re := by
    conv_rhs => arg 1; equals (Real.Gamma (γ ^ 2 / 4) / Real.Gamma (1 - γ ^ 2 / 4) : ℝ) =>
      rw [harg]
      unfold lFun
      rw [Complex.Gamma_ofReal]
      conv_lhs => rhs; equals Real.Gamma (1 - γ ^ 2 / 4) =>
        convert Complex.Gamma_ofReal _ using 1
        simp
      exact (Complex.ofReal_div _ _).symm
    exact div_pos (Real.Gamma_pos_of_pos hu₀) (Real.Gamma_pos_of_pos (by linarith))
  have hbase := mul_pos (mul_pos Real.pi_pos hμ) hlpos

  let B : ℂ := dozzBase γ μ
  let d : ℂ → ℂ := fun α => Q γ - α
  let x₁ : ℂ → ℂ := fun α => γ * d α / 2
  let x₂ : ℂ → ℂ := fun α => 2 * d α / γ
  let e : ℂ → ℂ := fun α => 2 * d α / γ

  have hd : Tendsto d (𝓝[≠] (Q γ)) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : ContinuousAt d (Q γ) := by
        fun_prop
      simpa [d] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα
      simp only [mem_compl_iff, mem_singleton_iff] at hα
      have hq := Ne.symm hα
      change _ ≠ 0
      positivity

  have hscale : ∀ c : ℂ, c ≠ 0 →
      Tendsto (c * d ·) (𝓝[≠] (Q γ)) (𝓝[≠] 0) := by
    intro c hc
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hd₀ := tendsto_nhds_of_tendsto_nhdsWithin hd
      simpa using Tendsto.const_mul c hd₀
    · filter_upwards [self_mem_nhdsWithin] with α hα
      simp only [mem_compl_iff, mem_singleton_iff] at hα
      exact mul_ne_zero hc (sub_ne_zero.mpr (Ne.symm hα))

  have hx₁ : Tendsto x₁ (𝓝[≠] (Q γ)) (𝓝[≠] 0) := by
    have hc : ((γ : ℂ) / 2) ≠ 0 := div_ne_zero hγne (by norm_num)
    convert hscale _ hc using 1
    ext α
    ring
  have hx₂ : Tendsto x₂ (𝓝[≠] (Q γ)) (𝓝[≠] 0) := by
    convert hscale (2 / γ) (div_ne_zero (by norm_num) hγne) using 1
    ext α
    ring

  have hsmall : ∀ᶠ x : ℂ in 𝓝[≠] 0, ‖x‖ < 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos)] with x hx
    simpa [Metric.mem_ball] using hx

  have hGammaRatio :
      Tendsto (fun x => Complex.Gamma (-x) / Complex.Gamma x)
        (𝓝[≠] 0) (𝓝 (-1)) := by
    have hplus : Tendsto (fun x => Complex.Gamma (1 + x))
        (𝓝[≠] 0) (𝓝 1) := by
      have harg : Tendsto (1 + ·) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        have hcont : ContinuousAt (fun x : ℂ => 1 + x) 0 := by fun_prop
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [Complex.Gamma_one] using (show Tendsto (fun x => Complex.Gamma (1 + x))
        (𝓝[≠] 0) (𝓝 (Complex.Gamma 1)) from by
          convert Complex.continuousAt_Gamma_one.tendsto.comp harg using 1
          ext x
          rfl)
    have hquot : Tendsto
        (fun x => Complex.Gamma (1 - x) / Complex.Gamma (1 + x))
        (𝓝[≠] 0) (𝓝 1) := by
      convert Tendsto.div (by
        have harg : Tendsto (1 - ·) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
          have hcont : ContinuousAt (fun x : ℂ => 1 - x) 0 := by fun_prop
          simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
        have h := Complex.continuousAt_Gamma_one.tendsto.comp harg
        simpa only [Complex.Gamma_one] using (show Tendsto (fun x => Complex.Gamma (1 - x))
          (𝓝[≠] 0) (𝓝 (Complex.Gamma 1)) from by
            convert h using 1
            ext x
            rfl)) hplus one_ne_zero using 1
      ext x
      simp
    have hquotNeg := hquot.neg
    refine (tendsto_congr' ?_).mpr hquotNeg
    filter_upwards [hsmall, self_mem_nhdsWithin] with x hxsmall hxmem
    have hx0 : x ≠ 0 := hxmem
    have hxre : -1 < x.re := by
      exact (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm x) hxsmall)).1
    have hG : Complex.Gamma (1 + x) ≠ 0 := by
      apply Complex.Gamma_ne_zero_of_re_pos
      rw [add_re, one_re]
      linarith
    have hrecNeg : Complex.Gamma (1 - x) = (-x) * Complex.Gamma (-x) := by
      simpa [sub_eq_add_neg, add_comm] using
        Complex.Gamma_add_one _ (neg_ne_zero.mpr hx0)
    have hrecPos : Complex.Gamma (1 + x) = x * Complex.Gamma x := by
      simpa [add_comm] using Complex.Gamma_add_one x hx0
    have hpos : Complex.Gamma x = Complex.Gamma (1 + x) / x := by
      apply (eq_div_iff hx0).2
      simpa [mul_comm] using hrecPos.symm
    conv_lhs => lhs; equals Complex.Gamma (1 - x) / (-x) =>
      apply (eq_div_iff (neg_ne_zero.mpr hx0)).2
      simpa [mul_comm] using hrecNeg.symm
    rw [hpos]
    field_simp [hx0, hG]


  have he : Tendsto e (𝓝[≠] (Q γ)) (𝓝 0) := by
    have hd₀ := tendsto_nhds_of_tendsto_nhdsWithin hd
    simpa [e] using (Tendsto.const_mul 2 hd₀).div_const γ
  have hpow : Tendsto (B ^ e ·)
      (𝓝[≠] (Q γ)) (𝓝 1) := by
    have hB : B ∈ Complex.slitPlane := by
      exact Complex.ofReal_mem_slitPlane.2 hbase
    simpa [B] using tendsto_const_nhds.cpow he hB

  rw [show reflectionDOZZ γ μ = fun α =>
    -(B ^ e α) * (Complex.Gamma (-x₁ α) / Complex.Gamma (x₁ α)) *
      (Complex.Gamma (-x₂ α) / Complex.Gamma (x₂ α)) by
    funext α
    simp [reflectionDOZZ, B, e, d, x₁, x₂]]
  have hfinal := (hpow.neg).mul (hGammaRatio.comp hx₁) |>.mul (hGammaRatio.comp hx₂)
  simpa using hfinal

end DOZZ.Proofs

end

section

/-!
# The first DOZZ formula shift on its finite generic locus
-/

open Complex Filter Set Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

/-- The DOZZ formula shift by `γ/2`, proved directly on a codiscrete finite locus. -/
theorem dozzFormula_shift_binv {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hγk : ∀ k : ℕ, 4 / γ ^ 2 ≠ (k : ℝ)) {μ : ℝ} (hμ : 0 < μ)
    (hU : IsUpsilon γ U) (α₂ α₃ : ℂ) :
    ∀ᶠ α₁ in codiscrete ℂ,
      dozzFormula γ μ U (α₁ + 2 / γ) α₂ α₃ =
        -(1 / (Real.pi * dualMu γ μ)) * shiftCoeffA γ (2 / γ) α₁ α₂ α₃ *
          dozzFormula γ μ U (α₁ - 2 / γ) α₂ α₃ := by
  let c : ℂ := (2 / γ : ℝ)
  let s : ℂ := (γ / 2 : ℝ)
  let d₀ : ℂ := (α₂ + α₃ - c - 2 * (Q γ : ℂ)) / 2
  let d₁ : ℂ := (α₂ + α₃ - c) / 2
  let d₂ : ℂ := (-α₂ + α₃ - c) / 2
  let d₃ : ℂ := (α₂ - α₃ - c) / 2
  let v₀ : ℂ → ℂ := fun α => (1 / 2 : ℂ) * α + d₀
  let v₁ : ℂ → ℂ := fun α => (-1 / 2 : ℂ) * α + d₁
  let v₂ : ℂ → ℂ := fun α => (1 / 2 : ℂ) * α + d₂
  let v₃ : ℂ → ℂ := fun α => (1 / 2 : ℂ) * α + d₃
  let v₀p : ℂ → ℂ := fun α => (1 / 2 : ℂ) * α + (d₀ + c)
  let v₁p : ℂ → ℂ := fun α => (-1 / 2 : ℂ) * α + (d₁ + c)
  let v₂p : ℂ → ℂ := fun α => (1 / 2 : ℂ) * α + (d₂ + c)
  let v₃p : ℂ → ℂ := fun α => (1 / 2 : ℂ) * α + (d₃ + c)
  let k : ℂ → ℂ := fun z => lFun (c * z) * s ^ (4 / (γ : ℂ) * z - 1)
  let T : ℝ := dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2)
  let Tc : ℂ := (T : ℂ)
  let rR : ℝ := 4 / γ ^ 2
  let r : ℂ := (rR : ℂ)
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hc : c ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact div_ne_zero (by norm_num) hγ.ne'
  have hcCast : c = ((2 / γ : ℝ) : ℂ) := by rfl
  have hcComplex : c = (2 / (γ : ℂ)) := by
    rw [hcCast]
    norm_cast
  have hsCast : s = ((γ / 2 : ℝ) : ℂ) := rfl
  have hs : s ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact div_ne_zero hγ.ne' (by norm_num)
  have hγpos : 0 < γ := hγ
  have hsR : 0 < γ / 2 := by positivity
  have hTpos : 0 < T := by
    exact mul_pos (dozzBase_pos hγ hγ2 hμ) (Real.rpow_pos_of_pos hsR _)
  have hTc : Tc ≠ 0 := Complex.ofReal_ne_zero.mpr hTpos.ne'
  have hrpos : 0 < rR := by positivity
  have hrCast : r = ((4 / γ ^ 2 : ℝ) : ℂ) := rfl
  have hrne : ∀ n : ℕ, rR ≠ (n : ℝ) := by
    intro n
    exact hγk n
  have hΓr : Complex.Gamma r ≠ 0 := by
    rw [hrCast, Complex.Gamma_ofReal]
    exact_mod_cast (Real.Gamma_pos_of_pos hrpos).ne'
  have hΓnegr : Complex.Gamma (-r) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n hn
    have hrEq : r = (n : ℂ) := neg_inj.mp hn
    unfold r at hrEq
    have : rR = (n : ℝ) := by exact_mod_cast hrEq
    exact (hrne n) this
  have hΓ1r : Complex.Gamma (1 - r) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n hn
    have hreal : 1 - rR = -(n : ℝ) := by
      have hrEq : 1 - r = -(n : ℂ) := hn
      unfold r at hrEq
      exact_mod_cast hrEq
    have : rR = ((n + 1 : ℕ) : ℝ) := by
      have hncast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_cast
      linarith
    exact (hrne (n + 1)) this
  have hLr : lFun r ≠ 0 := by
    exact div_ne_zero hΓr hΓ1r
  have hrne0 : r ≠ 0 := by exact Complex.ofReal_ne_zero.mpr hrpos.ne'
  have hLprod := lFun_mul_neg hrne0 hΓr hΓnegr
  have hbase : 0 < dozzBase γ μ := dozzBase_pos hγ hγ2 hμ
  have hbaseNe : (dozzBase γ μ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hbase.ne'
  have hTpow : Tc ^ r =
      (((dozzBase γ μ) ^ rR * (γ / 2) ^ (rR * (2 - γ ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow hTpos.le]
    apply congrArg (fun x : ℝ => (x : ℂ))
    rw [Real.mul_rpow hbase.le (Real.rpow_nonneg hsR.le _)]
    rw [← Real.rpow_mul hsR.le]
    congr 1
    ring_nf
  have hSexp : ((4 * Q γ / γ : ℝ) : ℂ) =
      (γ : ℂ)⁻¹ * (Q γ : ℂ) * 4 := by
    push_cast
    field_simp [hγ.ne']
  let pplus : ℂ → ℂ := fun α =>
    (2 * (Q γ : ℂ) - (α + c + α₂ + α₃)) / (γ : ℂ)
  let pminus : ℂ → ℂ := fun α =>
    (2 * (Q γ : ℂ) - (α - c + α₂ + α₃)) / (γ : ℂ)
  have hexp : ∀ α : ℂ, pplus α = pminus α - r := by
    intro α
    dsimp [pplus, pminus, c, r, rR]
    push_cast
    field_simp [hγ.ne']
    ring_nf
  have hpow : ∀ α : ℂ, Tc ^ pplus α = Tc ^ pminus α / Tc ^ r := by
    intro α
    rw [hexp α, Complex.cpow_sub _ _ hTc]
  have hαm : ∀ z : ℂ, z - 2 / γ = z - c := by
    intro z
    rw [hcComplex]

  let poleA := eventually_affine_ne_neg_nat (c := c) (d := 0) hc
  let poleAm := eventually_affine_ne_neg_nat (c := c) (d := -c ^ 2) hc
  let poleV₀ := eventually_affine_ne_neg_nat (c := c / 2) (d := c * d₀) (by
    exact div_ne_zero hc (by norm_num))
  let poleV₁ := eventually_affine_ne_neg_nat (c := -c / 2) (d := c * d₁) (by
    grind)
  let poleV₂ := eventually_affine_ne_neg_nat (c := c / 2) (d := c * d₂) (by
    exact div_ne_zero hc (by norm_num))
  let poleV₃ := eventually_affine_ne_neg_nat (c := c / 2) (d := c * d₃) (by
    exact div_ne_zero hc (by norm_num))
  let nonzeroV₀ := eventually_upsilon_affine_ne_zero hγ hU (c := (1 / 2 : ℂ))
    (d := d₀) (by norm_num)
  let nonzeroV₀p := eventually_upsilon_affine_ne_zero hγ hU (c := (1 / 2 : ℂ))
    (d := d₀ + c) (by norm_num)
  let nonzeroV₁ := eventually_upsilon_affine_ne_zero hγ hU (c := (-1 / 2 : ℂ))
    (d := d₁) (by norm_num)
  let nonzeroV₁p := eventually_upsilon_affine_ne_zero hγ hU (c := (-1 / 2 : ℂ))
    (d := d₁ + c) (by norm_num)
  let nonzeroV₂ := eventually_upsilon_affine_ne_zero hγ hU (c := (1 / 2 : ℂ))
    (d := d₂) (by norm_num)
  let nonzeroV₂p := eventually_upsilon_affine_ne_zero hγ hU (c := (1 / 2 : ℂ))
    (d := d₂ + c) (by norm_num)
  let nonzeroV₃ := eventually_upsilon_affine_ne_zero hγ hU (c := (1 / 2 : ℂ))
    (d := d₃) (by norm_num)
  let nonzeroV₃p := eventually_upsilon_affine_ne_zero hγ hU (c := (1 / 2 : ℂ))
    (d := d₃ + c) (by norm_num)
  let lnonzeroV₀ := eventually_affine_lFun_ne_zero (c := c / 2) (d := c * d₀) (by
    exact div_ne_zero hc (by norm_num))
  let lnonzeroV₂ := eventually_affine_lFun_ne_zero (c := c / 2) (d := c * d₂) (by
    exact div_ne_zero hc (by norm_num))
  let lnonzeroV₃ := eventually_affine_lFun_ne_zero (c := c / 2) (d := c * d₃) (by
    exact div_ne_zero hc (by norm_num))
  filter_upwards [poleA, poleAm, poleV₀, poleV₁, poleV₂, poleV₃,
    nonzeroV₀, nonzeroV₀p, nonzeroV₁, nonzeroV₁p, nonzeroV₂, nonzeroV₂p,
    nonzeroV₃, nonzeroV₃p, lnonzeroV₀, lnonzeroV₂, lnonzeroV₃]
    with α hpa hpam hp₀ hp₁ hp₂ hp₃ hu₀ hu₀p hu₁ hu₁p hu₂ hu₂p hu₃ hu₃p hl₀ hl₂ hl₃
  have hnotA : ∀ n : ℕ, c * α ≠ -(n : ℂ) := by simpa using hpa
  have hnotAShift : ∀ n : ℕ, (2 / (γ : ℂ)) * α ≠ -(n : ℂ) := by
    simpa [hcComplex] using hnotA
  have hnotAm : ∀ n : ℕ, c * (α - c) ≠ -(n : ℂ) := by
    intro n hn
    apply hpam n
    convert hn using 1
    ring
  have hnotAmShift : ∀ n : ℕ, (2 / (γ : ℂ)) * (α - c) ≠ -(n : ℂ) := by
    simpa [hcComplex] using hnotAm
  have hnotV₀ : ∀ n : ℕ, c * v₀ α ≠ -(n : ℂ) := by
    intro n hn
    apply hp₀ n
    convert hn using 1
    ring
  have hnotV₀Shift : ∀ n : ℕ, (2 / (γ : ℂ)) * v₀ α ≠ -(n : ℂ) := by
    simpa [hcComplex] using hnotV₀
  have hnotV₁ : ∀ n : ℕ, c * v₁ α ≠ -(n : ℂ) := by
    intro n hn
    apply hp₁ n
    convert hn using 1
    ring
  have hnotV₁Shift : ∀ n : ℕ, (2 / (γ : ℂ)) * v₁ α ≠ -(n : ℂ) := by
    simpa [hcComplex] using hnotV₁
  have hnotV₂ : ∀ n : ℕ, c * v₂ α ≠ -(n : ℂ) := by
    intro n hn
    apply hp₂ n
    convert hn using 1
    ring
  have hnotV₂Shift : ∀ n : ℕ, (2 / (γ : ℂ)) * v₂ α ≠ -(n : ℂ) := by
    simpa [hcComplex] using hnotV₂
  have hnotV₃ : ∀ n : ℕ, c * v₃ α ≠ -(n : ℂ) := by
    intro n hn
    apply hp₃ n
    convert hn using 1
    ring
  have hnotV₃Shift : ∀ n : ℕ, (2 / (γ : ℂ)) * v₃ α ≠ -(n : ℂ) := by
    simpa [hcComplex] using hnotV₃
  have hsA := IsUpsilon.shift_binv hγ hγ2 hU α hnotAShift
  have hsAm := IsUpsilon.shift_binv hγ hγ2 hU (α - c) hnotAmShift
  have hs₀ := IsUpsilon.shift_binv hγ hγ2 hU (v₀ α) hnotV₀Shift
  have hs₁ := IsUpsilon.shift_binv hγ hγ2 hU (v₁ α) hnotV₁Shift
  have hs₂ := IsUpsilon.shift_binv hγ hγ2 hU (v₂ α) hnotV₂Shift
  have hs₃ := IsUpsilon.shift_binv hγ hγ2 hU (v₃ α) hnotV₃Shift
  have hnum : U (α + c) = k α * k (α - c) * U (α - c) := by
    have hsA' : U (α + c) = k α * U α := by simpa [k, hcComplex, hsCast] using hsA
    have hargAm : α - c + ((2 / γ : ℝ) : ℂ) = α := by
      ring
    rw [show U α = k (α - c) * U (α - c) by
      simpa [k, hcComplex, hsCast] using hsAm] at hsA'
    simpa [mul_assoc] using hsA'
  have hu₀' : U (v₀ α + c) = k (v₀ α) * U (v₀ α) := by
    simpa [k, hcComplex, hsCast] using hs₀
  have hu₁' : U (v₁ α + c) = k (v₁ α) * U (v₁ α) := by
    simpa [k, hcComplex, hsCast] using hs₁
  have hv₀p : v₀p α = v₀ α + c := by ring
  have hv₁p : v₁p α = v₁ α + c := by ring
  have hv₂p : v₂p α = v₂ α + c := by ring
  have hv₃p : v₃p α = v₃ α + c := by ring
  have hdenPlus : U (v₀ α + c) * U (v₁ α) * U (v₂ α + c) * U (v₃ α + c) ≠ 0 := by
    apply mul_ne_zero
    · grind
    · have h₃ : U (v₃ α + c) ≠ 0 := by exact hv₃p.symm ▸ hu₃p
      exact h₃
  have hdenMinus : U (v₀ α) * U (v₁ α + c) * U (v₂ α) * U (v₃ α) ≠ 0 := by
    apply mul_ne_zero
    · grind
    · exact hu₃
  have hUv₀p : U (v₀ α + c) ≠ 0 := by exact hv₀p.symm ▸ hu₀p
  have hUv₁p : U (v₁ α + c) ≠ 0 := by exact hv₁p.symm ▸ hu₁p
  have hUv₂p : U (v₂ α + c) ≠ 0 := by exact hv₂p.symm ▸ hu₂p
  have hUv₃p : U (v₃ α + c) ≠ 0 := by exact hv₃p.symm ▸ hu₃p
  have hargL₀ : c * v₀ α = c / 2 * α + c * d₀ := by ring
  have hargL₂ : c * v₂ α = c / 2 * α + c * d₂ := by ring
  have hargL₃ : c * v₃ α = c / 2 * α + c * d₃ := by ring
  have hL₀ : lFun (c * v₀ α) ≠ 0 := by exact hargL₀ ▸ hl₀
  have hL₂ : lFun (c * v₂ α) ≠ 0 := by exact hargL₂ ▸ hl₂
  have hL₃ : lFun (c * v₃ α) ≠ 0 := by exact hargL₃ ▸ hl₃

  have hCoeffArg₂ : c / 2 * ((α + α₂ + α₃) - 2 * α₂ - c) = c * v₂ α := by
    ring
  have hcoeff : shiftCoeffA γ (2 / γ) α α₂ α₃ =
      lFun (-r) * lFun (c * α) * lFun (c * (α - c)) * lFun (c * v₁ α) /
        (lFun (c * v₀ α) * lFun (c * v₃ α) * lFun (c * v₂ α)) := by
    have hcsq : c ^ 2 = r := by
      rw [hcCast, hrCast]
      push_cast
      field_simp [hγ.ne']
      ring
    unfold shiftCoeffA
    rw [← hcComplex, show -c ^ 2 = -r by rw [hcsq], show c * α - c ^ 2 = c * (α - c) by ring]
    conv_lhs => lhs; rhs; rhs; equals c * v₁ α => ring
    conv_lhs => rhs; lhs; lhs; rhs; equals c * v₀ α => ring
    conv_lhs => rhs; lhs; rhs; rhs; equals c * v₃ α => ring
    rw [hCoeffArg₂]
  have hscalar : Tc ^ pplus α * k α * k (α - c) * k (v₁ α) =
      -(1 / (Real.pi * dualMu γ μ)) * shiftCoeffA γ (2 / γ) α α₂ α₃ *
        Tc ^ pminus α * k (v₀ α) * k (v₂ α) * k (v₃ α) := by
    simp only [hpow α, hcoeff, k]
    conv_lhs => equals (Tc ^ pminus α / Tc ^ r) *
      (lFun (c * α) * lFun (c * (α - c)) * lFun (c * v₁ α)) *
        (s ^ (4 / (γ : ℂ) * α - 1) *
          s ^ (4 / (γ : ℂ) * (α - c) - 1) *
          s ^ (4 / (γ : ℂ) * v₁ α - 1)) =>
      ring
    conv_rhs => equals -(1 / (Real.pi * dualMu γ μ)) *
      (lFun (-r) * lFun (c * α) * lFun (c * (α - c)) * lFun (c * v₁ α) /
        (lFun (c * v₀ α) * lFun (c * v₃ α) * lFun (c * v₂ α))) * Tc ^ pminus α *
      (lFun (c * v₀ α) * lFun (c * v₂ α) * lFun (c * v₃ α)) *
        (s ^ (4 / (γ : ℂ) * v₀ α - 1) *
          s ^ (4 / (γ : ℂ) * v₂ α - 1) *
          s ^ (4 / (γ : ℂ) * v₃ α - 1)) =>
      ring
    rw [← Complex.cpow_add _ _ hs, ← Complex.cpow_add _ _ hs]
    conv_rhs => rhs; rw [← Complex.cpow_add _ _ hs, ← Complex.cpow_add _ _ hs]
    conv_lhs => rhs; rhs; equals ((4 / (γ : ℂ) * v₀ α - 1) +
      (4 / (γ : ℂ) * v₂ α - 1) + (4 / (γ : ℂ) * v₃ α - 1)) +
      (4 * (Q γ : ℂ) / γ) =>
      dsimp [v₀, v₁, v₂, v₃, d₀, d₁, d₂, d₃, c]
      push_cast
      unfold Q
      field_simp [hγ.ne']
      ring
    rw [Complex.cpow_add _ _ hs]
    have hden : (Real.pi : ℂ) * dualMu γ μ ≠ 0 := by
      rw [dualMu]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hbasepow : ((dozzBase γ μ : ℝ) : ℂ) ^ r ≠ 0 := by
        apply Complex.cpow_ne_zero_iff.mpr
        exact Or.inl hbaseNe
      exact mul_ne_zero hpi (div_ne_zero hbasepow (mul_ne_zero hpi hLr))
    field_simp [hden, hL₀, hL₂, hL₃]
    let A : ℂ := Tc ^ pminus α * lFun (c * α) * lFun (c * α - c ^ 2) *
      lFun (c * v₁ α) * s ^ (v₀ α * (γ : ℂ)⁻¹ * 4 -
        (γ : ℂ) * (γ : ℂ)⁻¹ * 3 + v₂ α * (γ : ℂ)⁻¹ * 4 +
        v₃ α * (γ : ℂ)⁻¹ * 4)
    trans A * (s ^ ((γ : ℂ)⁻¹ * (Q γ : ℂ) * 4) * (Real.pi : ℂ) / Tc ^ r)
    · dsimp [A]
      ring_nf
    conv_lhs => arg 2; equals -lFun (-r) / dualMu γ μ =>
      have hTcPow : Tc ^ r ≠ 0 := by
        apply Complex.cpow_ne_zero_iff.mpr
        exact Or.inl hTc
      have hh : Tc ^ r * (-(lFun (-r)) / (Real.pi * dualMu γ μ)) =
          s ^ ((γ : ℂ)⁻¹ * (Q γ : ℂ) * 4) := by
        conv_rhs => equals s ^ ((4 * Q γ / γ : ℝ) : ℂ) =>
          symm
          congr 1
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hDpowC : ((dozzBase γ μ : ℝ) : ℂ) ^ r ≠ 0 := by
          apply Complex.cpow_ne_zero_iff.mpr
          exact Or.inl hbaseNe
        have hgamma4 : (γ / 2) ^ 4 = 1 / rR ^ 2 := by
          dsimp [rR]
          field_simp [hγ.ne']
          ring
        have hscalarReal : (γ / 2) ^ (rR * (2 - γ ^ 2 / 2)) *
            (1 / rR ^ 2) = (γ / 2) ^ (4 * Q γ / γ) := by
          conv_lhs => rhs; equals (γ / 2) ^ (4 : ℝ) =>
            symm
            exact Eq.trans (Real.rpow_natCast _ _) hgamma4
          conv_rhs => arg 2; equals rR * (2 - γ ^ 2 / 2) + 4 =>
            symm
            dsimp [rR]
            unfold Q
            field_simp [hγ.ne']
            ring
          exact (Real.rpow_add hsR _ _).symm
        rw [hTpow]
        have hpowS : s ^ ((4 * Q γ / γ : ℝ) : ℂ) =
            (((γ / 2) ^ (4 * Q γ / γ) : ℝ) : ℂ) := by
          rw [hsCast, Complex.ofReal_cpow hsR.le]
        calc
          (((dozzBase γ μ) ^ rR * (γ / 2) ^ (rR * (2 - γ ^ 2 / 2)) : ℝ) : ℂ) *
              (-(lFun (-r)) / (Real.pi * dualMu γ μ)) =
              (((γ / 2) ^ (rR * (2 - γ ^ 2 / 2)) : ℝ) : ℂ) *
                (((dozzBase γ μ : ℝ) : ℂ) ^ r *
                  (-(lFun (-r)) / (Real.pi * dualMu γ μ))) := by
                    rw [Complex.ofReal_mul]
                    conv_lhs => lhs; lhs; rw [Complex.ofReal_cpow hbase.le]
                    ring
          _ = (((γ / 2) ^ (rR * (2 - γ ^ 2 / 2)) : ℝ) : ℂ) * (1 / r ^ 2) := by
            conv_lhs => arg 2; equals 1 / r ^ 2 =>
              rw [show dualMu γ μ =
                  ((dozzBase γ μ : ℝ) : ℂ) ^ r / (Real.pi * lFun r) by
                rfl]
              field_simp [hpi, hLr, hDpowC]
              grind
          _ = (((γ / 2) ^ (rR * (2 - γ ^ 2 / 2)) : ℝ) : ℂ) *
              ((1 / rR ^ 2 : ℝ) : ℂ) := by conv_lhs => arg 2; equals ((1 / rR ^ 2 : ℝ) : ℂ) =>
                                             rw [hrCast]
                                             exact_mod_cast (show 1 / rR ^ 2 = 1 / rR ^ 2 by rfl)
          _ = (((γ / 2) ^ (rR * (2 - γ ^ 2 / 2)) * (1 / rR ^ 2) : ℝ) : ℂ) := by
            simp
          _ = (((γ / 2) ^ (4 * Q γ / γ) : ℝ) : ℂ) := by
            exact_mod_cast hscalarReal
        exact hpowS.symm
      have hh' := congrArg (fun z : ℂ => z * (Real.pi : ℂ)) hh
      apply (div_eq_iff hTcPow).2
      refine Eq.trans hh'.symm ?_
      field_simp
    dsimp [A]
    ring
  have hpowplus : Tc ^ pplus α =
      ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ^
        ((2 * Q γ - (α + 2 / γ + α₂ + α₃)) / γ) := by
    rw [show Tc =
        ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) by
      rfl]
    congr 1
    simp [pplus, hcComplex]
  have hpowminus : Tc ^ pminus α =
      ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ^
        ((2 * Q γ - (α - 2 / γ + α₂ + α₃)) / γ) := by
    rw [show Tc =
      ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) by
      rfl]
    congr 1
    simp [pminus, hcComplex]
  unfold dozzFormula
  rw [← hpowplus, ← hpowminus]
  conv_lhs => rhs; lhs; lhs; lhs; rhs; equals v₀p α =>
    dsimp [v₀p, d₀, c]
    push_cast
    ring
  conv_rhs => rhs; rhs; lhs; lhs; lhs; rhs; equals v₀ α =>
    dsimp [v₀, d₀, c]
    push_cast
    ring
  conv_lhs => rhs; lhs; lhs; rhs; rhs; equals v₁ α =>
    dsimp [v₁, d₁, c]
    push_cast
    ring
  conv_rhs => rhs; rhs; lhs; lhs; rhs; rhs; equals v₁p α =>
    dsimp [v₁p, d₁, c]
    push_cast
    ring
  conv_lhs => rhs; lhs; rhs; rhs; equals v₂p α =>
    dsimp [v₂p, d₂, c]
    push_cast
    ring
  conv_rhs => rhs; rhs; lhs; rhs; rhs; equals v₂ α =>
    dsimp [v₂, d₂, c]
    push_cast
    ring
  conv_lhs => rhs; rhs; rhs; equals v₃p α =>
    dsimp [v₃p, d₃, c]
    push_cast
    ring
  conv_rhs => rhs; rhs; rhs; rhs; equals v₃ α =>
    dsimp [v₃, d₃, c]
    push_cast
    ring
  rw [hv₀p, hv₁p, hv₂p, hv₃p, ← mul_div_assoc, div_eq_div_iff hdenPlus hdenMinus,
    show α + 2 / γ = α + c by rw [hcComplex], hαm α, hnum, hu₀', hu₁']
  conv_rhs => rhs; lhs; rhs; equals k (v₂ α) * U (v₂ α) => simpa [k, hcComplex, hsCast] using hs₂
  conv_rhs => rhs; rhs; equals k (v₃ α) * U (v₃ α) => simpa [k, hcComplex, hsCast] using hs₃
  linear_combination
    (deriv U 0 * U (α - c) * U α₂ * U α₃ *
      U (v₀ α) * U (v₁ α) * U (v₂ α) * U (v₃ α)) * hscalar

end DOZZ.Proofs

end

section

/-!
# The first DOZZ formula shift on its finite generic locus
-/

open Complex Filter Set Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

/-- The DOZZ formula shift by `γ/2`, proved directly on a codiscrete finite locus. -/
theorem dozzFormula_shift_b {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2) {μ : ℝ} (hμ : 0 < μ)
    (hU : IsUpsilon γ U) (α₂ α₃ : ℂ) :
    ∀ᶠ α₁ in codiscrete ℂ,
      dozzFormula γ μ U (α₁ + γ / 2) α₂ α₃ =
        -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) α₁ α₂ α₃ *
          dozzFormula γ μ U (α₁ - γ / 2) α₂ α₃ := by
  let b := (γ : ℂ) / 2
  let d₀ := (α₂ + α₃ - b - 2 * (Q γ : ℂ)) / 2
  let d₁ := (α₂ + α₃ - b) / 2
  let d₂ := (-α₂ + α₃ - b) / 2
  let d₃ := (α₂ - α₃ - b) / 2
  let v₀ : ℂ → ℂ := fun α => (1 / 2 : ℂ) * α + d₀
  let v₁ : ℂ → ℂ := fun α => (-1 / 2 : ℂ) * α + d₁
  let v₂ : ℂ → ℂ := fun α => (1 / 2 : ℂ) * α + d₂
  let v₃ : ℂ → ℂ := fun α => (1 / 2 : ℂ) * α + d₃
  let v₀p : ℂ → ℂ := fun α => (1 / 2 : ℂ) * α + (d₀ + b)
  let v₁p : ℂ → ℂ := fun α => (-1 / 2 : ℂ) * α + (d₁ + b)
  let v₂p : ℂ → ℂ := fun α => (1 / 2 : ℂ) * α + (d₂ + b)
  let v₃p : ℂ → ℂ := fun α => (1 / 2 : ℂ) * α + (d₃ + b)
  let k : ℂ → ℂ := fun z => lFun (b * z) * b ^ (1 - (γ : ℂ) * z)
  let T := dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2)
  let Tc := (T : ℂ)
  let q := b ^ 2
  have hbR : 0 < γ / 2 := by positivity
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hb : b ≠ 0 := by exact div_ne_zero hγc (by norm_num)
  have hbCast : b = ((γ / 2 : ℝ) : ℂ) := by
    dsimp [b]
    push_cast
    ring
  have hTpos : 0 < T := by
    exact mul_pos (dozzBase_pos hγ hγ2 hμ) (Real.rpow_pos_of_pos hbR _)
  have hTc : Tc ≠ 0 := Complex.ofReal_ne_zero.mpr hTpos.ne'
  have hqpos : 0 < γ ^ 2 / 4 := by positivity
  have hqone : γ ^ 2 / 4 < 1 := by nlinarith
  have hqeq : q = ((γ ^ 2 / 4 : ℝ) : ℂ) := by
    dsimp [q, b]
    push_cast
    ring
  have hqne : q ≠ 0 := by
    exact hqeq ▸ Complex.ofReal_ne_zero.mpr (ne_of_gt hqpos)
  have hΓq : Complex.Gamma q ≠ 0 := by
    rw [hqeq, Complex.Gamma_ofReal]
    exact_mod_cast (Real.Gamma_pos_of_pos hqpos).ne'
  have hΓ1q : Complex.Gamma (1 - q) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      rw [Complex.sub_re, Complex.one_re, hqeq, Complex.ofReal_re]
      linarith)
  have hΓnegq : Complex.Gamma (-q) ≠ 0 := by
    intro hzero
    have hrec := Complex.Gamma_add_one (-q) (neg_ne_zero.mpr hqne)
    have hrec' : Complex.Gamma (1 - q) = (-q) * Complex.Gamma (-q) := by
      grind
    rw [hzero, mul_zero] at hrec'
    exact hΓ1q hrec'
  have hLprod := lFun_mul_neg hqne hΓq hΓnegq
  have hbaseId : Tc * b ^ ((γ * Q γ : ℝ) : ℂ) *
      (-(lFun (-q)) / (Real.pi * μ)) = 1 := by
    trans (Real.pi * μ : ℂ) * lFun q *
      (b ^ ((2 - γ ^ 2 / 2 : ℝ) : ℂ) * b ^ ((γ * Q γ : ℝ) : ℂ)) *
        (-(lFun (-q)) / (Real.pi * μ))
    · conv_lhs => lhs; lhs; dsimp [Tc, T]; rw [Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt hbR), ← hbCast]
      conv_lhs => lhs; lhs; lhs; equals (Real.pi * μ : ℂ) * lFun q =>
        have hLq : lFun q =
            ((Real.Gamma (γ ^ 2 / 4) / Real.Gamma (1 - γ ^ 2 / 4) : ℝ) : ℂ) := by
          rw [hqeq, ← show ((γ : ℂ) ^ 2 / 4) = ((γ ^ 2 / 4 : ℝ) : ℂ) by
            push_cast
            ring]
          exact lFun_gammaSq_real γ
        unfold dozzBase
        simp only [lFun_gammaSq_real, hLq, Complex.ofReal_re]
        push_cast
        ring_nf
      ring_nf
    rw [(Complex.cpow_add ((2 - γ ^ 2 / 2 : ℝ) : ℂ)
      ((γ * Q γ : ℝ) : ℂ) hb).symm]
    conv_lhs => lhs; rhs; rhs; equals 4 =>
      have hreal : 2 - γ ^ 2 / 2 + γ * Q γ = 4 := by
        unfold Q
        field_simp [hγ.ne']
        ring
      exact_mod_cast hreal
    conv_lhs => arg 1; arg 2; equals q ^ 2 =>
      rw [Complex.cpow_ofNat]
      dsimp [q]
      ring
    trans -(lFun q * lFun (-q)) * q ^ 2
    · field_simp [hμ.ne', Real.pi_ne_zero]
    rw [hLprod]
    field_simp

  let pplus : ℂ → ℂ := fun α =>
    (2 * (Q γ : ℂ) - (α + b + α₂ + α₃)) / (γ : ℂ)
  let pminus : ℂ → ℂ := fun α =>
    (2 * (Q γ : ℂ) - (α - b + α₂ + α₃)) / (γ : ℂ)
  have hexp : ∀ α : ℂ, pplus α = pminus α - 1 := by
    intro α
    dsimp [pplus, pminus, b]
    field_simp [hγc]
    ring_nf
  have hpow : ∀ α : ℂ, Tc ^ pplus α = Tc ^ pminus α / Tc := by
    intro α
    simp [hexp α, Complex.cpow_sub _ _ hTc]
  have hαm : ∀ z : ℂ, z - γ / 2 = z - b := by
    intro z
    rfl

  let poleA := eventually_affine_ne_neg_nat (c := b) (d := 0) hb
  let poleAm := eventually_affine_ne_neg_nat (c := b) (d := -b ^ 2) hb
  let poleV₀ := eventually_affine_ne_neg_nat (c := b / 2) (d := b * d₀) (by
    exact div_ne_zero hb (by norm_num))
  let poleV₁ := eventually_affine_ne_neg_nat (c := -b / 2) (d := b * d₁) (by
    grind)
  let poleV₂ := eventually_affine_ne_neg_nat (c := b / 2) (d := b * d₂) (by
    exact div_ne_zero hb (by norm_num))
  let poleV₃ := eventually_affine_ne_neg_nat (c := b / 2) (d := b * d₃) (by
    exact div_ne_zero hb (by norm_num))
  let nonzeroV₀ := eventually_upsilon_affine_ne_zero hγ hU (c := (1 / 2 : ℂ))
    (d := d₀) (by norm_num)
  let lnonzeroV₀ := eventually_affine_lFun_ne_zero (c := b / 2) (d := b * d₀) (div_ne_zero hb (by norm_num))
  let lnonzeroV₂ := eventually_affine_lFun_ne_zero (c := b / 2) (d := b * d₂) (div_ne_zero hb (by norm_num))
  let lnonzeroV₃ := eventually_affine_lFun_ne_zero (c := b / 2) (d := b * d₃) (div_ne_zero hb (by norm_num))
  filter_upwards [poleA, poleAm, poleV₀, poleV₁, poleV₂, poleV₃,
    nonzeroV₀, (eventually_upsilon_affine_ne_zero hγ hU (c := (1 / 2 : ℂ))
      (d := d₀ + b) (by norm_num)), (eventually_upsilon_affine_ne_zero hγ hU (c := (-1 / 2 : ℂ))
      (d := d₁) (by norm_num)), (eventually_upsilon_affine_ne_zero hγ hU (c := (-1 / 2 : ℂ))
      (d := d₁ + b) (by norm_num)), (eventually_upsilon_affine_ne_zero hγ hU (c := (1 / 2 : ℂ))
      (d := d₂) (by norm_num)), (eventually_upsilon_affine_ne_zero hγ hU (c := (1 / 2 : ℂ))
      (d := d₂ + b) (by norm_num)),
    (eventually_upsilon_affine_ne_zero hγ hU (c := (1 / 2 : ℂ))
      (d := d₃) (by norm_num)), (eventually_upsilon_affine_ne_zero hγ hU (c := (1 / 2 : ℂ))
      (d := d₃ + b) (by norm_num)), lnonzeroV₀, lnonzeroV₂, lnonzeroV₃]
    with α hpa hpam hp₀ hp₁ hp₂ hp₃ hu₀ hu₀p hu₁ hu₁p hu₂ hu₂p hu₃ hu₃p hl₀ hl₂ hl₃
  have hsA := IsUpsilon.shift_b hγ hγ2 hU α (by simpa using hpa)
  have hsAm := IsUpsilon.shift_b hγ hγ2 hU (α - b) (by
    intro n hn
    apply hpam n
    convert hn using 1
    ring)
  have hs₀ := IsUpsilon.shift_b hγ hγ2 hU (v₀ α) (by
    intro n hn
    apply hp₀ n
    convert hn using 1
    ring)
  have hs₁ := IsUpsilon.shift_b hγ hγ2 hU (v₁ α) (by
    intro n hn
    apply hp₁ n
    convert hn using 1
    ring)
  have hs₂ := IsUpsilon.shift_b hγ hγ2 hU (v₂ α) (by
    intro n hn
    apply hp₂ n
    convert hn using 1
    ring)
  have hs₃ := IsUpsilon.shift_b hγ hγ2 hU (v₃ α) (by
    intro n hn
    apply hp₃ n
    convert hn using 1
    ring)
  have hnum : U (α + b) = k α * k (α - b) * U (α - b) := by
    have hsA' : U (α + b) = k α * U α := by simpa using hsA
    have hargAm : α - b + ((γ / 2 : ℝ) : ℂ) = α := by
      rw [hbCast]
      ring
    rw [show U α = k (α - b) * U (α - b) by
      simpa [k, hbCast] using hsAm] at hsA'
    simpa [mul_assoc] using hsA'
  have hu₀' : U (v₀ α + b) = k (v₀ α) * U (v₀ α) := by
    simpa using hs₀
  have hu₁' : U (v₁ α + b) = k (v₁ α) * U (v₁ α) := by
    simpa using hs₁
  have hv₀p : v₀p α = v₀ α + b := by ring
  have hv₁p : v₁p α = v₁ α + b := by ring
  have hv₂p : v₂p α = v₂ α + b := by ring
  have hv₃p : v₃p α = v₃ α + b := by ring
  have hdenPlus : U (v₀ α + b) * U (v₁ α) * U (v₂ α + b) * U (v₃ α + b) ≠ 0 := by
    apply mul_ne_zero
    · grind
    · exact hv₃p.symm ▸ hu₃p
  have hdenMinus : U (v₀ α) * U (v₁ α + b) * U (v₂ α) * U (v₃ α) ≠ 0 := by
    apply mul_ne_zero
    · grind
    · exact hu₃
  have hargL₀ : b * v₀ α = b / 2 * α + b * d₀ := by ring
  have hargL₂ : b * v₂ α = b / 2 * α + b * d₂ := by ring
  have hargL₃ : b * v₃ α = b / 2 * α + b * d₃ := by ring
  have hL₀ : lFun (b * v₀ α) ≠ 0 := by exact hargL₀ ▸ hl₀
  have hL₂ : lFun (b * v₂ α) ≠ 0 := by exact hargL₂ ▸ hl₂
  have hL₃ : lFun (b * v₃ α) ≠ 0 := by exact hargL₃ ▸ hl₃

  have hCoeffArg₂ : b / 2 * ((α + α₂ + α₃) - 2 * α₂ - b) = b * v₂ α := by
    ring
  have hcoeff : shiftCoeffA γ (γ / 2) α α₂ α₃ =
      lFun (-q) * lFun (b * α) * lFun (b * (α - b)) * lFun (b * v₁ α) /
        (lFun (b * v₀ α) * lFun (b * v₃ α) * lFun (b * v₂ α)) := by
    unfold shiftCoeffA
    rw [show -b ^ 2 = -q by rfl, show b * α - b ^ 2 = b * (α - b) by ring]
    conv_lhs => arg 1; arg 2; arg 1; equals b * v₁ α =>
      dsimp [v₁, d₁]
      ring
    conv_lhs => rhs; lhs; lhs; rhs; equals b * v₀ α => ring
    conv_lhs => rhs; lhs; rhs; rhs; equals b * v₃ α => ring
    rw [hCoeffArg₂]
  have hscalar : Tc ^ pplus α * k α * k (α - b) * k (v₁ α) =
      -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) α α₂ α₃ *
        Tc ^ pminus α * k (v₀ α) * k (v₂ α) * k (v₃ α) := by
    simp only [hpow α, hcoeff, k]
    conv_lhs => equals (Tc ^ pminus α / Tc) *
      (lFun (b * α) * lFun (b * (α - b)) * lFun (b * v₁ α)) *
        (b ^ (1 - (γ : ℂ) * α) * b ^ (1 - (γ : ℂ) * (α - b)) *
          b ^ (1 - (γ : ℂ) * v₁ α)) =>
      ring
    conv_rhs => equals -(1 / (Real.pi * μ)) *
      (lFun (-q) * lFun (b * α) * lFun (b * (α - b)) * lFun (b * v₁ α) /
        (lFun (b * v₀ α) * lFun (b * v₃ α) * lFun (b * v₂ α))) * Tc ^ pminus α *
      (lFun (b * v₀ α) * lFun (b * v₂ α) * lFun (b * v₃ α)) *
        (b ^ (1 - (γ : ℂ) * v₀ α) * b ^ (1 - (γ : ℂ) * v₂ α) *
          b ^ (1 - (γ : ℂ) * v₃ α)) =>
      ring
    rw [← Complex.cpow_add _ _ hb, ← Complex.cpow_add _ _ hb]
    conv_rhs => rhs; rw [← Complex.cpow_add _ _ hb, ← Complex.cpow_add _ _ hb]
    conv_lhs => rhs; rhs; equals ((1 - (γ : ℂ) * v₀ α) + (1 - (γ : ℂ) * v₂ α) +
      (1 - (γ : ℂ) * v₃ α)) - (γ : ℂ) * (Q γ : ℂ) =>
      dsimp [v₀, v₁, v₂, v₃,
        d₀, d₁, d₂, d₃, b]
      unfold Q
      field_simp [hγ.ne']
      ring
    rw [Complex.cpow_sub _ _ hb]
    field_simp [hTc, hL₀, hL₂, hL₃, hμ.ne', Real.pi_ne_zero]
    trans (lFun (b * α) * lFun (b * (α - b)) * lFun (b * v₁ α) *
      b ^ ((1 - (γ : ℂ) * v₀ α) + (1 - (γ : ℂ) * v₂ α) +
        (1 - (γ : ℂ) * v₃ α))) * (-(Tc * lFun (-q)))
    · conv_rhs => arg 2; equals (Real.pi * μ : ℂ) /
        b ^ ((γ * Q γ : ℝ) : ℂ) =>
        symm
        have hh := hbaseId
        have hpiμ : (Real.pi * μ : ℂ) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
            (Complex.ofReal_ne_zero.mpr hμ.ne')
        have hpowne : b ^ ((γ * Q γ : ℝ) : ℂ) ≠ 0 :=
          Complex.cpow_ne_zero_iff.mpr (Or.inl hb)
        field_simp [hpiμ, hpowne] at hh ⊢
        have hh' := congrArg (fun z : ℂ => z * (μ : ℂ)) hh
        field_simp [hμ.ne'] at hh'
        simpa [mul_assoc, mul_comm, mul_left_comm] using hh'.symm
      push_cast
      ring
    ring
  unfold dozzFormula
  conv_lhs => lhs; lhs; equals Tc ^ pplus α =>
    symm
    have hbaseT : Tc =
        ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) := by
      rfl
    rw [hbaseT]
  conv_rhs => rhs; lhs; lhs; rw [← show Tc =
        ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) by
        rfl]
  conv_lhs => rhs; lhs; lhs; lhs; rhs; equals v₀p α => ring
  conv_rhs => rhs; rhs; lhs; lhs; lhs; rhs; equals v₀ α => ring
  conv_lhs => rhs; lhs; lhs; rhs; rhs; equals v₁ α => ring
  conv_rhs => rhs; rhs; lhs; lhs; rhs; rhs; equals v₁p α => ring
  conv_lhs => rhs; lhs; rhs; rhs; equals v₂p α => ring
  conv_rhs => rhs; rhs; lhs; rhs; rhs; equals v₂ α => ring
  conv_lhs => rhs; rhs; rhs; equals v₃p α => ring
  conv_rhs => rhs; rhs; rhs; rhs; equals v₃ α => ring
  rw [hv₀p, hv₁p, hv₂p, hv₃p, ← mul_div_assoc, div_eq_div_iff hdenPlus hdenMinus, hαm α,
    hnum, hu₀', hu₁']
  conv_rhs => rhs; lhs; rhs; equals k (v₂ α) * U (v₂ α) => simpa using hs₂
  conv_rhs => rhs; rhs; equals k (v₃ α) * U (v₃ α) => simpa using hs₃
  linear_combination
    (deriv U 0 * U (α - b) * U α₂ * U α₃ *
      U (v₀ α) * U (v₁ α) * U (v₂ α) * U (v₃ α)) * hscalar

end DOZZ.Proofs

end
