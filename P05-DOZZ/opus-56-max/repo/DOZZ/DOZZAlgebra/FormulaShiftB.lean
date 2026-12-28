module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import DOZZ.Upsilon.ZeroStructure
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import DOZZ.Upsilon.FullShifts
import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Complex Filter Set Topology

namespace DOZZ.Proofs

variable {γ : ℝ} {c d : ℂ} (hc : c ≠ 0)

include hc

theorem closedEmbedding_affine_nat :
    IsClosedEmbedding  fun n : ℕ => c * n + d  := by
  apply Metric.isClosedEmbedding_of_pairwise_le_dist (norm_pos_iff.mpr hc)
  intro m n hmn
  have hnat : _ ≤ _ := Nat.pairwise_one_le_dist hmn
  have hnat' : (1 : ℝ) ≤ |(m : ℝ) - n| := by
    assumption
  rw [dist_eq_norm]
  calc
    _ ≤ ‖c * (m - n)‖ := Eq.trans_le (by ring) ((mul_le_mul_of_nonneg_left hnat' (norm_nonneg _)).trans_eq (by rw [norm_mul, show ‖(m : ℂ) - n‖ = |(m : ℝ) - n| by rw [show (m : ℂ) - (n : ℂ) = (((m : ℝ) - n : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs]]))
    _ = ‖c * m + d - (c * n + d)‖ := by ring_nf

theorem eventually_affine_ne_neg_nat :
    ∀ᶠ α  in codiscrete ℂ, ∀ n : ℕ, c * α + d ≠ -n := by
  let f (n : ℕ) := - c⁻¹  * n - d / c
  have hf : IsClosedEmbedding f := by
    simpa [f, sub_eq_add_neg] using
      closedEmbedding_affine_nat  
        (neg_ne_zero.mpr (inv_ne_zero hc))
  filter_upwards [ compl_mem_codiscrete_iff.mpr ⟨hf.isClosed_range, hf.isEmbedding.isInducing.isDiscrete_range⟩ ] with α hα n
  grind

/-- `lFun` is finite and nonzero on an affine argument off a codiscrete set. -/
theorem eventually_affine_lFun_ne_zero :
    ∀ᶠ α  in codiscrete ℂ, lFun (c * α + d) ≠ 0 := by
  have hnum := eventually_affine_ne_neg_nat (c := c) (d := d) hc
  have hden := eventually_affine_ne_neg_nat (c := -c) (d := 1 - d)
    (neg_ne_zero.mpr hc)
  filter_upwards [hnum, hden] with α hnum hden
  unfold lFun
  grind

theorem eventually_upsilon_affine_ne_zero {U : ℂ → ℂ} (hγ : 0 < γ) (hU : IsUpsilon γ U) :
    ∀ᶠ α  in codiscrete ℂ, U (c * α + d) ≠ 0 := by
  let f (α : ℂ) := U (c * α + d)
  let α₀  := ( Q γ  / 2 - d) / c
  have hcenter := IsUpsilon.center hγ hU
  have hf₀ : f α₀ ≠ 0 := by
    grind
  exact (show AnalyticOnNhd ℂ .. by
      intro α hα
      exact AnalyticAt.comp   
        (hU.1.analyticAt _) (by fun_prop)).preimage_zero_mem_codiscrete hf₀

omit hc

/-- The special value `l(γ²/4)` is the corresponding real Gamma ratio. -/
theorem lFun_gammaSq_real :
    lFun (γ ^ 2 / 4) =
      (Real.Gamma (γ ^ 2 / 4) / Real.Gamma (1 - γ ^ 2 / 4) : ℝ) := by
  rw [show  γ ^ 2 / 4  = ((γ ^ 2 / 4 : ℝ) : ℂ) by simp]
  unfold lFun
  rw [Complex.Gamma_ofReal, show Complex.Gamma _ =
       Real.Gamma _  by
      convert Complex.Gamma_ofReal (1 - γ ^ 2 / 4) using 1
      simp]
  simp

/-- The DOZZ base `dozzBase γ μ` is positive on the physical parameter range. -/
theorem dozzBase_pos {μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) :
    0 < dozzBase γ μ := by
  have hq1 : 0 < 1 - γ ^ 2 / 4 := by nlinarith
  rw [dozzBase, lFun_gammaSq_real]
  simp only [Complex.ofReal_re]
  positivity

/-- The reflected `lFun` factors multiply to the reciprocal square. -/
theorem lFun_mul_neg {q : ℂ} (hq : q ≠ 0)
    (hΓq : Complex.Gamma q ≠ 0) (hΓnegq : Complex.Gamma (-q) ≠ 0) :
    lFun q * lFun (-q) = -1 / q ^ 2 := by
  have hrec₁ : Complex.Gamma (1 - q) = -q * Complex.Gamma (-q) := by
    grind [sub_eq_add_neg, add_comm]
  have hrec₂ : Complex.Gamma (1 + q) = q * Complex.Gamma q := by
    grind [add_comm]
  unfold lFun
  grind

end DOZZ.Proofs

section

open Complex Filter Set Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

/-- The reflection coefficient has punctured limit `-1` at `Q`. -/
theorem reflectionDOZZ_tendsto_Q (hγ : 0 < γ) (hγ2 : γ < 2) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (reflectionDOZZ γ μ) (𝓝[≠]  Q γ ) (𝓝 (-1)) := by
  have hu₀ : 0 < γ ^ 2 / 4 := by positivity
  have hγlt : γ ^ 2 < 4 := by nlinarith
  have hgammaNum  :=
    Real.Gamma_pos_of_pos hu₀
  have hgammaDen : 0 < Real.Gamma (1 - γ ^ 2 / 4) :=
    Real.Gamma_pos_of_pos (by linarith)
  have harg : ((γ : ℂ) ^ 2 / 4) = ((γ ^ 2 / 4 : ℝ) : ℂ) := by
    simp
  have hlFun :
      lFun ((γ : ℂ) ^ 2 / 4) =
        ((Real.Gamma (γ ^ 2 / 4) / Real.Gamma (1 - γ ^ 2 / 4) : ℝ) : ℂ) := by
    rw [harg]
    unfold lFun
    have hden : Complex.Gamma (1 - (γ ^ 2 / 4 : ℝ)) =
        (Real.Gamma (1 - γ ^ 2 / 4) : ℂ) := by
      convert Complex.Gamma_ofReal _ using 1
      simp
    rw [Complex.Gamma_ofReal, hden]
    simp
  have hlpos : 0 < (lFun ((γ : ℂ) ^ 2 / 4)).re := by
    simp_all
  have hbase : 0 < dozzBase γ μ := by
    rw [dozzBase]
    positivity

  let B : ℂ := (dozzBase γ μ : ℝ)
  let d (α : ℂ) := (Q γ : ℂ) - α
  let x₁ (α : ℂ) := (γ : ℂ) * d α / 2
  let x₂ (α : ℂ) := 2 * d α / (γ : ℂ)
  let e (α : ℂ) := 2 * d α / (γ : ℂ)

  have hd : Tendsto d (𝓝[≠] (Q γ : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa [d] using (show ContinuousAt d (Q γ : ℂ) by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα
      grind

  have hscale c : c ≠ 0 →
      Tendsto (fun α => c * d α) (𝓝[≠] (Q γ : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    intro hc
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using Tendsto.const_mul c (tendsto_nhds_of_tendsto_nhdsWithin hd)
    · filter_upwards [self_mem_nhdsWithin] with α hα
      grind

  have hx₁ : Tendsto x₁ (𝓝[≠] (Q γ : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    convert hscale ((γ : ℂ) / 2) (div_ne_zero (by exact_mod_cast hγ.ne') (by norm_num)) using 1
    grind
  have hx₂ : Tendsto x₂ (𝓝[≠] (Q γ : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    convert hscale ((2 : ℂ) / γ) (div_ne_zero (by norm_num) (by exact_mod_cast hγ.ne')) using 1
    grind

  have hsmall : ∀ᶠ x  in 𝓝[≠] (0 : ℂ), ‖x‖ < 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos)] with x hx
    simpa using hx

  have hGammaRatio :
      Tendsto (fun x  => Complex.Gamma (-x) / Complex.Gamma x)
        (𝓝[≠] (0 : ℂ)) (𝓝 (-1)) := by
    have hplus : Tendsto (fun x  => Complex.Gamma (1 + x))
        (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
      have harg : Tendsto (fun x  => 1 + x) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
        have hcont : ContinuousAt (fun x : ℂ => 1 + x) 0 := by fun_prop
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have h := Complex.continuousAt_Gamma_one.tendsto.comp harg
      aesop
    have hlocal : ∀ᶠ x  in 𝓝[≠] (0 : ℂ),
        Complex.Gamma (-x) / Complex.Gamma x =
          -(Complex.Gamma (1 - x) / Complex.Gamma (1 + x)) := by
      filter_upwards [hsmall, self_mem_nhdsWithin] with x hxsmall hxmem
      have hrecNeg : Complex.Gamma (1 - x) = (-x) * Complex.Gamma (-x) := by
        grind [sub_eq_add_neg, add_comm]
      have hrecPos : Complex.Gamma (1 + x) = x * Complex.Gamma x := by
        grind [add_comm]
      grind
    exact (tendsto_congr' hlocal).mpr (by exact (show Tendsto
  (fun x  => Complex.Gamma (1 - x) / Complex.Gamma (1 + x))
  (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) by
                                        convert (show Tendsto (fun x  => Complex.Gamma (1 - x))
  _ _ by
                                            have harg : Tendsto _ (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
                                              simpa using (show ContinuousAt (fun x : ℂ => 1 - x) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
                                            have h := Complex.continuousAt_Gamma_one.tendsto.comp harg
                                            aesop).div hplus one_ne_zero using 1
                                        simp).neg)

  rw [show reflectionDOZZ γ μ = fun α =>
      -(B ^ e α) * (Complex.Gamma (-x₁ α) / Complex.Gamma (x₁ α)) *
        (Complex.Gamma (-x₂ α) / Complex.Gamma (x₂ α)) by rfl]
  have hfinal := ((show Tendsto (fun α => B ^ e α)
      _ _ by
      have hB : B ∈ Complex.slitPlane := by
        tauto
      have h := tendsto_const_nhds.cpow (by
          exact (show Tendsto (fun α => (2 : ℂ) * d α)
    (𝓝[≠] (Q γ)) (𝓝 (0 : ℂ)) by simpa using Tendsto.const_mul _ (tendsto_nhds_of_tendsto_nhdsWithin hd)).div_const γ) hB
      simpa using h).neg).mul (hGammaRatio.comp hx₁) |>.mul (hGammaRatio.comp hx₂)
  grind

end DOZZ.Proofs

end

section

open Complex Filter Metric Set Topology

namespace DOZZ.Proofs

theorem closedEmbedding_affine_nat_ReflectionShifts {c d : ℂ} (hc : c ≠ 0) :
    IsClosedEmbedding  fun n : ℕ => c * n + d  := by
  apply Metric.isClosedEmbedding_of_pairwise_le_dist (norm_pos_iff.mpr hc)
  intro m n hmn
  have hnat : _ ≤ _ := Nat.pairwise_one_le_dist hmn
  rw [dist_eq_norm]
  calc
    _ = ‖c‖ * 1 := by ring
    _ ≤ ‖c‖ * |(m : ℝ) - n| := mul_le_mul_of_nonneg_left (by assumption) (norm_nonneg _)
    _ = ‖c * ((m : ℂ) - n)‖ := by rw [norm_mul, show ‖(m : ℂ) - n‖ = |(m : ℝ) - n| by rw [show (m : ℂ) - (n : ℂ) = (((m : ℝ) - n : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs]]
    _ = _ := by ring_nf

theorem eventually_affine_ne_neg_nat_ReflectionShifts {c d : ℂ} (hc : c ≠ 0) :
    ∀ᶠ α  in codiscrete ℂ, ∀ n : ℕ, c * α + d ≠ -n := by
  let f (n : ℕ) := - c⁻¹  * n - d / c
  have hf : IsClosedEmbedding f := by
    simpa [f, sub_eq_add_neg] using closedEmbedding_affine_nat_ReflectionShifts  
      (neg_ne_zero.mpr (inv_ne_zero hc))
  filter_upwards [ compl_mem_codiscrete_iff.mpr ⟨hf.isClosed_range, hf.isEmbedding.isInducing.isDiscrete_range⟩ ] with α hα n
  grind

theorem lFun_one_add {z : ℂ} (hz : z ≠ 0) :
    lFun (1 + z) = z * (Complex.Gamma z / Complex.Gamma (-z)) := by
  have hnum : Complex.Gamma (1 + z) = _ := Eq.trans (by ring_nf) (Complex.Gamma_add_one z hz)
  unfold lFun
  grind

theorem eventually_Gamma_Qsub_affine {Q c d : ℂ} (hc : c ≠ 0) :
    ∀ᶠ α  in codiscrete ℂ, Complex.Gamma (c * (Q - α) + d) ≠ 0 := by
  have h : ∀ᶠ α  in codiscrete ℂ, Complex.Gamma ( -c  * α + (c * Q + d)) ≠ 0 := by
      filter_upwards [eventually_affine_ne_neg_nat_ReflectionShifts (neg_ne_zero.mpr hc)] with α hα
      apply Complex.Gamma_ne_zero
      assumption
  grind

theorem gamma_ratio_shift_b {t p q : ℂ} (htq : t = q * p)
    (hΓt : Complex.Gamma t ≠ 0) (hΓnegT : Complex.Gamma (-t) ≠ 0)
    (hΓtq : Complex.Gamma (t + q) ≠ 0) (hΓnegTq : Complex.Gamma (-t - q) ≠ 0)
    (hΓp : Complex.Gamma p ≠ 0)
    (hΓp1 : Complex.Gamma (p + 1) ≠ 0) (hΓnegP1 : Complex.Gamma (-p - 1) ≠ 0) :
     Complex.Gamma (-t - q) / Complex.Gamma (t + q) *
      (Complex.Gamma (-p - 1) / Complex.Gamma (p + 1))  *
        (lFun (1 - t) * lFun (1 + t + q)) =
      q ^ 2 * (Complex.Gamma (-t) / Complex.Gamma t *
        (Complex.Gamma (-p) / Complex.Gamma p)) := by
  have ht : t ≠ 0 := by
    intro h
    simp [h] at hΓt
  have htq' : t + q ≠ 0 := by
    intro h
    simp [h] at hΓtq
  rw [show lFun _ = -t * (Complex.Gamma (-t) / Complex.Gamma t) by
      have hnum : Complex.Gamma (1 - t) = -t * Complex.Gamma _ := Eq.trans (by ring_nf) (Complex.Gamma_add_one _ (neg_ne_zero.mpr ht))
      unfold lFun
      grind, show 1 + t + q = 1 + (t + q) by ring, lFun_one_add htq', show Complex.Gamma (-p) = (-p - 1) * Complex.Gamma (-p - 1) by
      have harg :  -p - 1  + 1 = -p := by ring
      grind, show Complex.Gamma (p + 1) = p * Complex.Gamma p by grind, htq]
  field_simp [show Complex.Gamma (q * p) ≠ 0 by grind, show Complex.Gamma (-(q * p)) ≠ 0 by grind, show Complex.Gamma (q * (p + 1)) ≠ 0 by grind, show Complex.Gamma (-(q * (p + 1))) ≠ 0 by grind, show p ≠ 0 by grind]
  ring_nf

variable {γ : ℝ}

theorem gamma_ratio_shift_binv {t p N : ℂ} (htN : t * N = p)
    (hΓt : Complex.Gamma t ≠ 0) (hΓnegT : Complex.Gamma (-t) ≠ 0)
    (hΓtm1 : Complex.Gamma (t - 1) ≠ 0)
    (hΓp : Complex.Gamma p ≠ 0) (hΓnegP : Complex.Gamma (-p) ≠ 0)
    (hΓpmN : Complex.Gamma (p - N) ≠ 0) (hΓNmp : Complex.Gamma (N - p) ≠ 0) :
     Complex.Gamma (-t) / Complex.Gamma t *
      (Complex.Gamma (-p) / Complex.Gamma p)  *
        (lFun (1 + N - p) * lFun (1 + p)) =
      N ^ 2 * (Complex.Gamma (1 - t) / Complex.Gamma (t - 1) *
        (Complex.Gamma (N - p) / Complex.Gamma (p - N))) := by
  have htm1 : t - 1 ≠ 0 := by
    intro h
    simp [h] at hΓtm1
  have hp : p ≠ 0 := by
    intro h
    simp [h] at hΓp
  have hNmp : N - p ≠ 0 := by
    grind
  rw [show 1 + N - p = 1 + (N - p) by ring, lFun_one_add hNmp, lFun_one_add hp, show Complex.Gamma (1 - t) = -t * Complex.Gamma (-t) by
      grind [sub_eq_add_neg, add_comm], show Complex.Gamma t = (t - 1) * Complex.Gamma (t - 1) by
      have harg : t - 1 + 1 = t := by ring
      grind]
  grind

theorem reflectionDOZZ_shift_binv (hγ : 0 < γ) (hγ2 : γ < 2)
    (hγk : ∀ k : ℕ, 4 / γ ^ 2 ≠ k) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ α in codiscrete ℂ,
      reflectionDOZZ γ μ α =
        -( dozzBase γ μ  ^ ((4 / γ ^ 2 : ℝ) : ℂ) / lFun (4 / γ ^ 2 : ℝ)) *
          reflectionDOZZ γ μ (α + 2 / γ) /
          (lFun (-(4 / γ ^ 2 : ℝ)) * lFun (2 * α / γ) * lFun (2 + (4 / γ ^ 2 : ℝ) - 2 * α / γ)) := by
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hqRlt : γ ^ 2 / 4 < 1 := by linarith only [pow_lt_pow_left₀ hγ2 hγ.le two_ne_zero]
  have hLreal : lFun ((γ : ℂ) ^ 2 / 4) = ((Real.Gamma (γ ^ 2 / 4) / Real.Gamma (1 - γ ^ 2 / 4) : ℝ) : ℂ) := by
      rw [show  γ ^ 2 / 4  = ((γ ^ 2 / 4 : ℝ) : ℂ) by simp]
      unfold lFun
      rw [Complex.Gamma_ofReal, show Complex.Gamma (1 - (γ ^ 2 / 4 : ℝ)) =
          (Real.Gamma (1 - γ ^ 2 / 4) : ℂ) by
          convert Complex.Gamma_ofReal (1 - γ ^ 2 / 4) using 1
          simp]
      simp
  have hLpos : 0 < (lFun ((γ : ℂ) ^ 2 / 4)).re := by
    rw [hLreal, Complex.ofReal_re]
    positivity
  have hbase : 0 < dozzBase γ μ := by
    rw [dozzBase]
    positivity
  let B : ℂ := (dozzBase γ μ : ℝ)
  let NR  := 4 / γ ^ 2
  let N  := (NR : ℂ)
  have hNRpos : 0 < NR := by positivity
  have hNne : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast hNRpos.ne'
  have hNcast : ((4 / γ ^ 2 : ℝ) : ℂ) = N := rfl
  have hNcomplex : N = 4 / (γ : ℂ) ^ 2 := by
    simp_all
  have hΓN : Complex.Gamma N ≠ 0 := by
    dsimp [N]
    rw [Complex.Gamma_ofReal]
    exact_mod_cast (Real.Gamma_pos_of_pos hNRpos).ne'
  have hΓnegN : Complex.Gamma (-N) ≠ 0 := by
    dsimp [N]
    apply Complex.Gamma_ne_zero
    intro k hk
    have hval : NR = (k : ℝ) := by
      have hreal : -NR = -(k : ℝ) := by exact_mod_cast hk
      linarith
    grind
  have hΓ1subN : Complex.Gamma (1 - N) ≠ 0 := by
    dsimp [N]
    apply Complex.Gamma_ne_zero
    intro k hk
    have hval : NR = (k + 1 : ℝ) := by
      have hreal : 1 - NR = -(k : ℝ) := by exact_mod_cast hk
      linarith
    have hval' : 4 / γ ^ 2 = ((k + 1 : ℕ) : ℝ) := by
      grind
    apply hγk <;> assumption
  have hΓ1plusN : Complex.Gamma (1 + N) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [add_re, one_re]
    positivity
  have hLN : lFun N ≠ 0 := by
    unfold lFun
    positivity
  have hLnegN : lFun (-N) ≠ 0 := by
    unfold lFun
    grind
  have hLprodN : lFun N * lFun (-N) = -1 / N ^ 2 := by
      have hrec₁ : Complex.Gamma (1 - N) = -N * Complex.Gamma (-N) := by
        grind [sub_eq_add_neg, add_comm]
      have hrec₂ : Complex.Gamma (1 + N) = N * Complex.Gamma N := by
        grind [add_comm]
      unfold lFun
      grind
  have hb : (γ : ℂ) / 2 ≠ 0 := div_ne_zero hγc (by norm_num)
  have hc : (2 : ℂ) / (γ : ℂ) ≠ 0 := div_ne_zero (by norm_num) hγc
  let b  := (γ : ℂ) / 2
  let c  := (2 : ℂ) / (γ : ℂ)
  let Qc  := (Q γ : ℂ)
  have hT := eventually_Gamma_Qsub_affine (Q := Qc) (c := b) (d := 0) hb
  have hNegT := eventually_Gamma_Qsub_affine (Q := Qc) (c := -b) (d := 0)
    (neg_ne_zero.mpr hb)
  have hTm1 := eventually_Gamma_Qsub_affine (Q := Qc) (c := b) (d := -1) hb
  have hOneSubT := eventually_Gamma_Qsub_affine (Q := Qc) (c := -b) (d := 1)
    (neg_ne_zero.mpr hb)
  have hP := eventually_Gamma_Qsub_affine (Q := Qc) (c := c) (d := 0) hc
  have hNegP := eventually_Gamma_Qsub_affine (Q := Qc) (c := -c) (d := 0)
    (neg_ne_zero.mpr hc)
  have hPmN := eventually_Gamma_Qsub_affine (Q := Qc) (c := c) (d := -N) hc
  have hNmp := eventually_Gamma_Qsub_affine (Q := Qc) (c := -c) (d := N)
    (neg_ne_zero.mpr hc)
  have hOnePlusNmp := eventually_Gamma_Qsub_affine (Q := Qc) (c := -c) (d := 1 + N)
    (neg_ne_zero.mpr hc)
  have hOnePlusP := eventually_Gamma_Qsub_affine (Q := Qc) (c := c) (d := 1) hc
  filter_upwards [hT, hNegT, hTm1, hOneSubT, hP, hNegP, hPmN, hNmp,
      hOnePlusNmp, hOnePlusP]
      with α hT hNegT hTm1 hOneSubT hP hNegP hPmN hNmp hOnePlusNmp hOnePlusP
  let A  := Qc - α
  let t  := b * A
  let p  := c * A
  have hΓt : Complex.Gamma t ≠ 0 := by grind
  have hΓnegT : Complex.Gamma (-t) ≠ 0 := by grind
  have hΓtm1 : Complex.Gamma (t - 1) ≠ 0 := by
    assumption
  have hΓp : Complex.Gamma p ≠ 0 := by grind
  have hΓnegP : Complex.Gamma (-p) ≠ 0 := by grind
  have hΓpmN : Complex.Gamma (p - N) ≠ 0 := by
    assumption
  have hΓNmp : Complex.Gamma (N - p) ≠ 0 := by
    grind
  have hΓ1subT : Complex.Gamma (1 - t) ≠ 0 := by
    grind
  have hΓ1plusNmp : Complex.Gamma (1 + N - p) ≠ 0 := by
    grind
  have hΓ1plusP : Complex.Gamma (1 + p) ≠ 0 := by
    grind
  have htN : t * N = p := by
    grind
  have hL1 : lFun (1 + N - p) ≠ 0 := by
    unfold lFun
    grind
  have hL2 : lFun (1 + p) ≠ 0 := by
    unfold lFun
    grind
  have hExp : 2 * A / γ = p := by
    ring
  have hTarg : γ * A / 2 = t := by ring
  have hExpShift : 2 * (Qc - (α + c)) / γ = p - N := by
    grind
  have hTargShift : γ * (Qc - (α + c)) / 2 = t - 1 := by
    grind
  have hQc :  Q γ  = 2 / γ + (γ : ℂ) / 2 := by simp [Q]
  have hLarg1 : 2 * α / (γ : ℂ) = 1 + N - p := by grind
  have hLarg2 : 2 + N - 2 * α / γ = 1 + p := by grind
  have hExp' : 2 * ( Q γ  - α) / γ = p := by
    assumption
  have hTarg' : γ * ( Q γ  - α) / 2 = t := by
    assumption
  have hExpShift' :
      2 * ( Q γ  - (α + (2 : ℂ) / γ)) / γ = p - N := by
    assumption
  have hTargShift' :
      γ * ( Q γ  - (α + (2 : ℂ) / γ)) / 2 = t - 1 := by
    assumption
  have hBne : B ≠ 0 := by
    dsimp [B]
    exact_mod_cast hbase.ne'
  have hpow : B ^ p = B ^ N * B ^ (p - N) := by
    exact Eq.trans (by simp) (Complex.cpow_add N (p - N) hBne)
  let Gorig  := Complex.Gamma (-t) / Complex.Gamma t *
    (Complex.Gamma (-p) / Complex.Gamma p)
  let Gshift  := Complex.Gamma (1 - t) / Complex.Gamma (t - 1) *
    (Complex.Gamma (N - p) / Complex.Gamma (p - N))
  have hratio := gamma_ratio_shift_binv htN hΓt hΓnegT hΓtm1 hΓp hΓnegP hΓpmN hΓNmp
  have hden  :=
    mul_ne_zero (mul_ne_zero hLnegN hL1) hL2
  have hscaled : Gorig * (lFun N * lFun (-N) *
      lFun (1 + N - p) * lFun (1 + p)) = -Gshift := by
    calc
      _ =  Gorig * (lFun (1 + N - p) * lFun (1 + p))  *
          (lFun N * lFun (-N)) := by ring
      _ =  N ^ 2 * Gshift  * (lFun N * lFun (-N)) := by grind
      _ = -Gshift := by rw [hLprodN]; field_simp
  have hGammaCoeff :
      -Gorig * (lFun (-N) * lFun (1 + N - p) * lFun (1 + p)) = Gshift / lFun N := by
    apply (eq_div_iff hLN).2
    calc
       -Gorig * (lFun (-N) * lFun (1 + N - p) * lFun (1 + p))  * lFun N =
          -(Gorig * (lFun N * lFun (-N) * lFun (1 + N - p) * lFun (1 + p))) := by ring
      _ = Gshift := by rw [hscaled]; ring
  have hnegTm1 : -(t - 1) = 1 - t := by ring
  have hnegPmN : -(p - N) = N - p := by ring
  have hleft : reflectionDOZZ γ μ (α + 2 / γ) = -B ^ (p - N) * Gshift := by
    simp only [reflectionDOZZ, hExpShift', hTargShift', hnegTm1, hnegPmN, Gshift, B]
    ring
  have hright : reflectionDOZZ γ μ α = -B ^ p * Gorig := by
    simp only [reflectionDOZZ, hExp', hTarg', Gorig, B]
    ring
  grind

end DOZZ.Proofs

end

section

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
  let b  := (γ : ℂ) / 2
  let d₀  := (α₂ + α₃ - b - 2 * (Q γ : ℂ)) / 2
  let d₁  := (α₂ + α₃ - b) / 2
  let d₂  := (-α₂ + α₃ - b) / 2
  let d₃  := (α₂ - α₃ - b) / 2
  let v₀ (α : ℂ) := (1 / 2 : ℂ) * α + d₀
  let v₁ (α : ℂ) := (-1 / 2 : ℂ) * α + d₁
  let v₂ (α : ℂ) := (1 / 2 : ℂ) * α + d₂
  let v₃ (α : ℂ) := (1 / 2 : ℂ) * α + d₃
  let v₀p (α : ℂ) := (1 / 2 : ℂ) * α + (d₀ + b)
  let v₁p (α : ℂ) := (-1 / 2 : ℂ) * α + (d₁ + b)
  let v₂p (α : ℂ) := (1 / 2 : ℂ) * α + (d₂ + b)
  let v₃p (α : ℂ) := (1 / 2 : ℂ) * α + (d₃ + b)
  let k (z : ℂ) := lFun (b * z) * b ^ (1 - (γ : ℂ) * z)
  let T  := dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2)
  let Tc  := (T : ℂ)
  let q  := b ^ 2
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hb : b ≠ 0 := by grind
  have hbCast : b = ((γ / 2 : ℝ) : ℂ) := by
    dsimp [b]
    simp
  have hTpos : 0 < T := by
    grind [mul_pos, dozzBase_pos, Real.rpow_pos_of_pos]
  have hTc : Tc ≠ 0 := Complex.ofReal_ne_zero.mpr hTpos.ne'
  have hqpos : 0 < γ ^ 2 / 4 := by positivity
  have hqone : γ ^ 2 / 4 < 1 := by nlinarith [mul_pos hγ (sub_pos.mpr hγ2)]
  have hqeq : q = ((γ ^ 2 / 4 : ℝ) : ℂ) := by
    dsimp [q, b]
    push_cast
    ring
  have hqne : q ≠ 0 := by
    positivity
  have hΓq : Complex.Gamma q ≠ 0 := by
    rw [hqeq, Complex.Gamma_ofReal]
    exact_mod_cast (Real.Gamma_pos_of_pos hqpos).ne'
  have hΓ1q : Complex.Gamma (1 - q) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      grind [Complex.sub_re, Complex.one_re, Complex.ofReal_re])
  have hΓnegq : Complex.Gamma (-q) ≠ 0 := by
    intro hzero
    have hrec := Complex.Gamma_add_one (-q) (neg_ne_zero.mpr hqne)
    grind
  have hLprod := lFun_mul_neg hqne hΓq hΓnegq
  have hBpow : ((γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) =
      b ^ ((2 - γ ^ 2 / 2 : ℝ) : ℂ) := by
    grind [Complex.ofReal_cpow]
  have hTcEq : Tc = (dozzBase γ μ : ℂ) *
      b ^ ((2 - γ ^ 2 / 2 : ℝ) : ℂ) := by
    simp [Tc, T, hBpow]
  have hsum : ((2 - γ ^ 2 / 2 : ℝ) : ℂ) +
      ((γ * Q γ : ℝ) : ℂ) = 4 := by
    have hreal : 2 - γ ^ 2 / 2 + γ * Q γ = 4 := by
      unfold Q
      grind
    exact_mod_cast hreal
  have hB : (dozzBase γ μ : ℂ) = (Real.pi * μ : ℂ) * lFun q := by
    have harg :  (γ : ℂ) ^ 2 / 4  = ((γ ^ 2 / 4 : ℝ) : ℂ) := by
      simp
    have hLq : lFun q =
        ((Real.Gamma (γ ^ 2 / 4) / Real.Gamma (1 - γ ^ 2 / 4) : ℝ) : ℂ) := by
      grind [lFun_gammaSq_real]
    unfold dozzBase
    simp [lFun_gammaSq_real, hLq]
  have hpowmul  :=
    (Complex.cpow_add ((2 - γ ^ 2 / 2 : ℝ) : ℂ)
      ((γ * Q γ : ℝ) : ℂ) hb).symm
  have hqpow : b ^ (4 : ℂ) = q ^ 2 := by
    rw [Complex.cpow_ofNat]
    ring
  have hbaseId : Tc * b ^ ((γ * Q γ : ℝ) : ℂ) *
      (- lFun (-q)  / (Real.pi * μ)) = 1 := by
    grind

  let pplus (α : ℂ) := (2 * (Q γ : ℂ) - (α + b + α₂ + α₃)) / (γ : ℂ)
  let pminus (α : ℂ) := (2 * (Q γ : ℂ) - (α - b + α₂ + α₃)) / (γ : ℂ)
  have hexp : ∀ α : ℂ, pplus α = pminus α - 1 := by
    grind
  have hpow : ∀ α : ℂ, Tc ^ pplus α = Tc ^ pminus α / Tc := by
    intro α
    simp [hexp α, Complex.cpow_sub _ _ hTc]
  have hαm : ∀ z : ℂ, z - γ / 2 = z - b := by
    grind

  let poleA := eventually_affine_ne_neg_nat (c := b) (d := 0) hb
  let poleAm := eventually_affine_ne_neg_nat (c := b) (d := -b ^ 2) hb
  let poleV₀ := eventually_affine_ne_neg_nat (c := b / 2) (d := b * d₀) (by
    grind)
  let poleV₁ := eventually_affine_ne_neg_nat (c := -b / 2) (d := b * d₁) (by
    grind)
  let poleV₂ := eventually_affine_ne_neg_nat (c := b / 2) (d := b * d₂) (by
    grind)
  let poleV₃ := eventually_affine_ne_neg_nat (c := b / 2) (d := b * d₃) (by
    grind)
  let nonzeroV₀ := eventually_upsilon_affine_ne_zero (c := (1 / 2 : ℂ)) (d := d₀) (by norm_num) hγ hU
  let nonzeroV₀p := eventually_upsilon_affine_ne_zero (c := (1 / 2 : ℂ)) (d := d₀ + b) (by norm_num) hγ hU
  let nonzeroV₁ := eventually_upsilon_affine_ne_zero (c := (-1 / 2 : ℂ)) (d := d₁) (by norm_num) hγ hU
  let nonzeroV₁p := eventually_upsilon_affine_ne_zero (c := (-1 / 2 : ℂ)) (d := d₁ + b) (by norm_num) hγ hU
  let nonzeroV₂ := eventually_upsilon_affine_ne_zero (c := (1 / 2 : ℂ)) (d := d₂) (by norm_num) hγ hU
  let nonzeroV₂p := eventually_upsilon_affine_ne_zero (c := (1 / 2 : ℂ)) (d := d₂ + b) (by norm_num) hγ hU
  let nonzeroV₃ := eventually_upsilon_affine_ne_zero (c := (1 / 2 : ℂ)) (d := d₃) (by norm_num) hγ hU
  let nonzeroV₃p := eventually_upsilon_affine_ne_zero (c := (1 / 2 : ℂ)) (d := d₃ + b) (by norm_num) hγ hU
  let lnonzeroV₀ := eventually_affine_lFun_ne_zero (c := b / 2) (d := b * d₀) (by
    grind)
  let lnonzeroV₂ := eventually_affine_lFun_ne_zero (c := b / 2) (d := b * d₂) (by
    grind)
  let lnonzeroV₃ := eventually_affine_lFun_ne_zero (c := b / 2) (d := b * d₃) (by
    grind)
  filter_upwards [poleA, poleAm, poleV₀, poleV₁, poleV₂, poleV₃,
    nonzeroV₀, nonzeroV₀p, nonzeroV₁, nonzeroV₁p, nonzeroV₂, nonzeroV₂p,
    nonzeroV₃, nonzeroV₃p, lnonzeroV₀, lnonzeroV₂, lnonzeroV₃]
    with α hpa hpam hp₀ hp₁ hp₂ hp₃ hu₀ hu₀p hu₁ hu₁p hu₂ hu₂p hu₃ hu₃p hl₀ hl₂ hl₃
  have hnotA : ∀ n : ℕ, b * α ≠ -(n : ℂ) := by grind
  have hnotAm : ∀ n : ℕ, b * (α - b) ≠ -(n : ℂ) := by
    grind
  have hnotV₀ : ∀ n : ℕ, b * v₀ α ≠ -(n : ℂ) := by
    intro n hn
    apply hp₀ n
    grind
  have hnotV₁ : ∀ n : ℕ, b * v₁ α ≠ -(n : ℂ) := by
    intro n hn
    apply hp₁ n
    grind
  have hnotV₂ : ∀ n : ℕ, b * v₂ α ≠ -(n : ℂ) := by
    intro n hn
    apply hp₂ n
    grind
  have hnotV₃ : ∀ n : ℕ, b * v₃ α ≠ -(n : ℂ) := by
    intro n hn
    apply hp₃ n
    grind
  have hsA := IsUpsilon.shift_b hγ hγ2 hU α hnotA
  have hsAm := IsUpsilon.shift_b hγ hγ2 hU (α - b) hnotAm
  have hs₀ := IsUpsilon.shift_b hγ hγ2 hU (v₀ α) hnotV₀
  have hs₁ := IsUpsilon.shift_b hγ hγ2 hU (v₁ α) hnotV₁
  have hs₂ := IsUpsilon.shift_b hγ hγ2 hU (v₂ α) hnotV₂
  have hs₃ := IsUpsilon.shift_b hγ hγ2 hU (v₃ α) hnotV₃
  have hnum : U (α + b) = k α * k (α - b) * U (α - b) := by
    grind
  have hu₀' : U (v₀ α + b) = k (v₀ α) * U (v₀ α) := by
    grind
  have hu₁' : U (v₁ α + b) = k (v₁ α) * U (v₁ α) := by
    grind
  have hu₂' : U (v₂ α + b) = k (v₂ α) * U (v₂ α) := by
    grind
  have hu₃' : U (v₃ α + b) = k (v₃ α) * U (v₃ α) := by
    grind
  have hv₀p : v₀p α = v₀ α + b := by ring
  have hv₁p : v₁p α = v₁ α + b := by ring
  have hv₂p : v₂p α = v₂ α + b := by ring
  have hv₃p : v₃p α = v₃ α + b := by ring
  have hdenPlus : U (v₀ α + b) * U (v₁ α) * U (v₂ α + b) * U (v₃ α + b) ≠ 0 := by
    grind
  have hdenMinus : U (v₀ α) * U (v₁ α + b) * U (v₂ α) * U (v₃ α) ≠ 0 := by
    grind
  have hL₀ : lFun (b * v₀ α) ≠ 0 := by grind
  have hL₂ : lFun (b * v₂ α) ≠ 0 := by grind
  have hL₃ : lFun (b * v₃ α) ≠ 0 := by grind

  have hWplus0 :  (α + γ / 2 + α₂ + α₃ - 2 * Q γ) / 2  = v₀p α := by
    ring
  have hWminus0 :  (α - γ / 2 + α₂ + α₃ - 2 * Q γ) / 2  = v₀ α := by
    ring
  have hUplus1 :  (α + γ / 2 + α₂ + α₃) / 2 - (α + γ / 2)  = v₁ α := by
    ring
  have hUminus1 :  (α - γ / 2 + α₂ + α₃) / 2 - (α - γ / 2)  = v₁p α := by
    ring
  have hUplus2 :  (α + γ / 2 + α₂ + α₃) / 2 - α₂  = v₂p α := by
    ring
  have hUminus2 :  (α - γ / 2 + α₂ + α₃) / 2 - α₂  = v₂ α := by
    ring
  have hUplus3 :  (α + γ / 2 + α₂ + α₃) / 2 - α₃  = v₃p α := by
    ring
  have hUminus3 :  (α - γ / 2 + α₂ + α₃) / 2 - α₃  = v₃ α := by
    ring
  have hCoeffArg₁ : b / 2 * ( α + α₂ + α₃  - 2 * α - b) = b * v₁ α := by
    ring
  have hCoeffArg₀ : b / 2 * ( α + α₂ + α₃  - b - 2 * (Q γ : ℂ)) = b * v₀ α := by
    ring
  have hCoeffArg₂ : b / 2 * ( α + α₂ + α₃  - 2 * α₂ - b) = b * v₂ α := by
    ring
  have hCoeffArg₃ : b / 2 * ( α + α₂ + α₃  - 2 * α₃ - b) = b * v₃ α := by
    ring
  have hcoeff : shiftCoeffA γ (γ / 2) α α₂ α₃ =
      lFun (-q) * lFun (b * α) * lFun (b * (α - b)) * lFun (b * v₁ α) /
        (lFun (b * v₀ α) * lFun (b * v₃ α) * lFun (b * v₂ α)) := by
    unfold shiftCoeffA
    rw [show -b ^ 2 = -q by rfl]
    rw [show b * α - b ^ 2 = b * (α - b) by ring]
    grind
  have hscalar : Tc ^ pplus α * k α * k (α - b) * k (v₁ α) =
      -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) α α₂ α₃ *
        Tc ^ pminus α * k (v₀ α) * k (v₂ α) * k (v₃ α) := by
    have hpowL : b ^ (1 - (γ : ℂ) * α) *
        b ^ (1 - (γ : ℂ) * (α - b)) * b ^ (1 - (γ : ℂ) * v₁ α) =
        b ^ ( 1 - (γ : ℂ) * α  + (1 - (γ : ℂ) * (α - b)) +
          (1 - (γ : ℂ) * v₁ α)) := by
      simp [← Complex.cpow_add _ _ hb]
    have hpowR : b ^ (1 - (γ : ℂ) * v₀ α) *
        b ^ (1 - (γ : ℂ) * v₂ α) * b ^ (1 - (γ : ℂ) * v₃ α) =
        b ^ ( 1 - (γ : ℂ) * v₀ α  + (1 - (γ : ℂ) * v₂ α) +
          (1 - (γ : ℂ) * v₃ α)) := by
      simp [← Complex.cpow_add _ _ hb]
    have hExp :  1 - (γ : ℂ) * α  + (1 - (γ : ℂ) * (α - b)) +
        (1 - (γ : ℂ) * v₁ α) =
          1 - (γ : ℂ) * v₀ α  + (1 - (γ : ℂ) * v₂ α) +
          (1 - (γ : ℂ) * v₃ α)  - (γ : ℂ) * (Q γ : ℂ) := by
      grind
    rw [hpow α, hcoeff]
    dsimp [k]
    rw [show Tc ^ pminus α / Tc *
          (lFun (b * α) * b ^ (1 - (γ : ℂ) * α)) *
          (lFun (b * (α - b)) * b ^ (1 - (γ : ℂ) * (α - b))) *
          (lFun (b * v₁ α) * b ^ (1 - (γ : ℂ) * v₁ α)) =
           Tc ^ pminus α / Tc  *
            (lFun (b * α) * lFun (b * (α - b)) * lFun (b * v₁ α)) *
              (b ^ (1 - (γ : ℂ) * α) * b ^ (1 - (γ : ℂ) * (α - b)) *
                b ^ (1 - (γ : ℂ) * v₁ α)) by ring]
    rw [show -(1 / (Real.pi * μ)) *
          (lFun (-q) * lFun (b * α) * lFun (b * (α - b)) * lFun (b * v₁ α) /
            (lFun (b * v₀ α) * lFun (b * v₃ α) * lFun (b * v₂ α))) * Tc ^ pminus α *
          (lFun (b * v₀ α) * b ^ (1 - (γ : ℂ) * v₀ α)) *
          (lFun (b * v₂ α) * b ^ (1 - (γ : ℂ) * v₂ α)) *
          (lFun (b * v₃ α) * b ^ (1 - (γ : ℂ) * v₃ α)) =
          -(1 / (Real.pi * μ)) *
            (lFun (-q) * lFun (b * α) * lFun (b * (α - b)) * lFun (b * v₁ α) /
              (lFun (b * v₀ α) * lFun (b * v₃ α) * lFun (b * v₂ α))) * Tc ^ pminus α *
            (lFun (b * v₀ α) * lFun (b * v₂ α) * lFun (b * v₃ α)) *
              (b ^ (1 - (γ : ℂ) * v₀ α) * b ^ (1 - (γ : ℂ) * v₂ α) *
                b ^ (1 - (γ : ℂ) * v₃ α)) by ring]
    rw [hpowL, hpowR, hExp, Complex.cpow_sub _ _ hb]
    field_simp [hTc, hL₀, hL₂, hL₃, hμ.ne', Real.pi_ne_zero]
    have hbaseDiv : (Real.pi * μ : ℂ) /
        b ^ ((γ * Q γ : ℝ) : ℂ) = -(Tc * lFun (-q)) := by
      have hh := hbaseId
      have hpiμ : (Real.pi * μ : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
          (Complex.ofReal_ne_zero.mpr hμ.ne')
      have hpowne : b ^ ((γ * Q γ : ℝ) : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl hb)
      field_simp [hpiμ, hpowne] at hh ⊢
      grind
    calc
      _ =  lFun (b * α) * lFun (b * (α - b)) * lFun (b * v₁ α) *
          b ^ ( 1 - (γ : ℂ) * v₀ α  + (1 - (γ : ℂ) * v₂ α) +
            (1 - (γ : ℂ) * v₃ α))  *
          ((Real.pi * μ : ℂ) / b ^ ((γ * Q γ : ℝ) : ℂ)) := by
        push_cast
        ring
      _ =  lFun (b * α) * lFun (b * (α - b)) * lFun (b * v₁ α) *
          b ^ ( 1 - (γ : ℂ) * v₀ α  + (1 - (γ : ℂ) * v₂ α) +
            (1 - (γ : ℂ) * v₃ α))  *  -(Tc * lFun (-q))  := by rw [hbaseDiv]
      _ = _ := by ring
  have hpowplus : Tc ^ pplus α =
      ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ^
        ((2 * Q γ - (α + γ / 2 + α₂ + α₃)) / γ) := by
    grind
  have hpowminus : Tc ^ pminus α =
      ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ^
        ((2 * Q γ - (α - γ / 2 + α₂ + α₃)) / γ) := by
    grind
  unfold dozzFormula
  rw [← hpowplus, ← hpowminus, hWplus0, hWminus0, hUplus1, hUminus1,
    hUplus2, hUminus2, hUplus3, hUminus3, hv₀p, hv₁p, hv₂p, hv₃p, ← mul_div_assoc, div_eq_div_iff hdenPlus hdenMinus, hαm α, hnum, hu₀', hu₁', hu₂', hu₃']
  linear_combination
     deriv U 0 * U (α - b) * U α₂ * U α₃ *
      U (v₀ α) * U (v₁ α) * U (v₂ α) * U (v₃ α)  * hscalar

end DOZZ.Proofs

end
