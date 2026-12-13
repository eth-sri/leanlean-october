/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Definitions
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Polynomial

/-! The ordinary Gauss series coefficient recurrence, needed to seed the Gauss system at zero. -/

theorem ordinaryHypergeometric_pochhammer_denominator_ne_zero {c : ℂ} (n : ℕ)
    (hc : ∀ k : ℕ, c ≠ -k) :
    Polynomial.eval c (ascPochhammer ℂ n) ≠ 0 := by
  intro h
  obtain ⟨k, hkn, hkc⟩ := (ascPochhammer_eval_eq_zero_iff n c).mp h
  grind

/-- Multiplying successive ordinary-series coefficients by their denominator factors gives the
three-term recurrence for the Gauss equation. -/
theorem ordinaryHypergeometricCoefficient_gauss_recurrence (a b c : ℂ) (n : ℕ)
    (hc : ∀ k : ℕ, c ≠ -k) :
    ((n + 1) * (n + c)) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      (n + a) * (n + b) * ordinaryHypergeometricCoefficient a b c n := by
  have hcn : c + n ≠ 0 := by
    intro h
    exact hc n (by linear_combination h)
  have hfact : (n + 1).factorial = (n + 1 : ℂ) * n.factorial := by
    exact_mod_cast Nat.factorial_succ n
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, hfact]
  field_simp; ring

end DOZZ.Proofs

namespace DOZZ.Proofs

open Nat Polynomial

/-! Parameter-dependent terms of the ordinary Gauss series. -/

/-- The `n`th ordinary Gauss series term, packaged as a function of the three parameters. -/
def gaussParameterSeriesTerm
    (p : ℂ × ℂ × ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  ordinaryHypergeometricCoefficient p.1 p.2.1 p.2.2 n * z ^ n

/-- The parameter series term is holomorphic wherever its denominator Pochhammer factor is
nonzero. -/
theorem gaussParameterSeriesTerm_differentiableOn
    {U : Set (ℂ × ℂ × ℂ)} (hU : ∀ p ∈ U, ∀ k : ℕ, p.2.2 ≠ -k)
    (z : ℂ) (n : ℕ) :
    DifferentiableOn ℂ (gaussParameterSeriesTerm · z n) U := by
  have hC : DifferentiableOn ℂ
      ((ascPochhammer ℂ n).eval ·.2.2) U := by
    fun_prop
  have hCinv := hC.inv (by
    intro p hp
    exact ordinaryHypergeometric_pochhammer_denominator_ne_zero n (hU p hp))
  have hcoeff : DifferentiableOn ℂ
      (fun p => ordinaryHypergeometricCoefficient p.1 p.2.1 p.2.2 n) U := (((differentiableOn_const _).mul (by fun_prop)).mul (by fun_prop)).mul hCinv
  change DifferentiableOn ℂ
    (fun p =>
      ordinaryHypergeometricCoefficient p.1 p.2.1 p.2.2 n * z ^ n) U
  fun_prop

end DOZZ.Proofs

namespace DOZZ.Proofs

/-! Uniform tail estimates for the parameter-dependent ordinary Gauss series. -/

/-- Once the denominator index dominates all three parameter norms, successive ordinary-series
terms contract at a rate controlled by the elementary hypergeometric coefficient ratio. -/
theorem gaussParameterSeriesTerm_norm_succ_le
    (p : ℂ × ℂ × ℂ) (z : ℂ) (n : ℕ) (R q : ℝ)
    (hR : 0 ≤ R) (hRn : R < n)
    (hA : ‖p.1‖ ≤ R) (hB : ‖p.2.1‖ ≤ R) (hC : ‖p.2.2‖ ≤ R)
    (hRatio : ‖z‖ * (n + R) ^ 2 /
        ((n + 1) * (n - R)) ≤ q)
    (hc : ∀ k : ℕ, p.2.2 ≠ -k) :
    ‖gaussParameterSeriesTerm p z (n + 1)‖ ≤
      q * ‖gaussParameterSeriesTerm p z n‖ := by
  have hn0 := lt_of_le_of_lt hR hRn
  have hnc : n + p.2.2 ≠ 0 := by
    intro h
    have hcEq :=
      eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using h)
    have hnorm : n = ‖p.2.2‖ := by
      rw [hcEq, norm_neg, Complex.norm_natCast]
    linarith
  have hn1 : (n + 1 : ℂ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  have hAnorm : ‖n + p.1‖ ≤ n + R := by
    refine le_trans (norm_add_le _ _) ?_
    bound
  have hBnorm : ‖n + p.2.1‖ ≤ (n : ℝ) + R := by
    refine le_trans (norm_add_le _ _) ?_
    bound
  have hCnorm : (n : ℝ) - R ≤ ‖(n : ℂ) + p.2.2‖ := by
    have htriangle := norm_sub_norm_le (n : ℂ) ((n : ℂ) + p.2.2)
    conv at htriangle => rhs; rhs; equals -p.2.2 => abel
    rw [norm_neg] at htriangle
    conv at htriangle => lhs; lhs; simp
    linarith
  have hdenpos : 0 < (n + 1) * (n - R) := by
    positivity
  have hdennorm :=
    mul_le_mul_of_nonneg_left hCnorm (by positivity)
  have hnum : ‖n + p.1‖ * ‖n + p.2.1‖ * ‖z‖ ≤
      ‖z‖ * (n + R) ^ 2 := by
    refine le_of_le_of_eq (b := (n + R) * (n + R) * ‖z‖) ?_ ?_
    · gcongr
    ring
  have hratio :
      (‖n + p.1‖ * ‖n + p.2.1‖ * ‖z‖ /
          ((n + 1) * ‖n + p.2.2‖)) ≤
        ‖z‖ * (n + R) ^ 2 /
          ((n + 1) * (n - R)) := by
    gcongr
  calc
    ‖gaussParameterSeriesTerm p z (n + 1)‖ =
        (‖n + p.1‖ * ‖n + p.2.1‖ * ‖z‖ /
          ((n + 1) * ‖n + p.2.2‖)) *
          ‖gaussParameterSeriesTerm p z n‖ := (by
            conv_lhs => arg 1; equals ((n + p.1) * (n + p.2.1) * z /
              ((n + 1) * (n + p.2.2))) *
              gaussParameterSeriesTerm p z n =>
              /- Successive parameterized terms obey the pointwise Gauss coefficient recurrence. -/
              have gaussParameterSeriesTerm_recurrence :
                  ((n + 1) * (n + p.2.2)) * gaussParameterSeriesTerm p z (n + 1) =
                    (n + p.1) * (n + p.2.1) * z *
                      gaussParameterSeriesTerm p z n := by
                rw [gaussParameterSeriesTerm, gaussParameterSeriesTerm, pow_succ]
                trans (((n + 1) * (n + p.2.2)) *
                  ordinaryHypergeometricCoefficient p.1 p.2.1 p.2.2 (n + 1)) * z ^ n * z
                · ring
                rw [ordinaryHypergeometricCoefficient_gauss_recurrence
                  p.1 p.2.1 p.2.2 n hc]
                ring
              field_simp [mul_ne_zero hn1 hnc]
              simpa [mul_assoc, mul_left_comm, mul_comm] using
                gaussParameterSeriesTerm_recurrence
            simp only [norm_mul, norm_div]
            norm_cast)
    _ ≤ (‖z‖ * (n + R) ^ 2 /
          ((n + 1) * (n - R))) *
          ‖gaussParameterSeriesTerm p z n‖ := by
      gcongr
    _ ≤ q * ‖gaussParameterSeriesTerm p z n‖ :=
      mul_le_mul_of_nonneg_right hRatio (norm_nonneg _)

/-- A uniform tail threshold for the elementary term-ratio bound on a disk strictly inside the
unit circle. -/
theorem exists_nat_uniform_gaussParameterSeries_ratio_bound
    (z : ℂ) (hz : ‖z‖ < 1) (R : ℝ) (hR : 0 ≤ R) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → R < n ∧
      ‖z‖ * (n + R) ^ 2 /
        ((n + 1) * (n - R)) ≤ (1 + ‖z‖) / 2 := by
  let q : ℝ := (1 + ‖z‖) / 2
  let g : ℝ → ℝ := fun t => ‖z‖ * (1 + t) ^ 2 / (1 - t)
  have hq : ‖z‖ < q := by dsimp [q]; linarith
  have hgcont : ContinuousAt g 0 := by
    fun_prop (disch := norm_num)
  obtain ⟨ε, hε, hnear⟩ :=
    (Metric.continuousAt_iff.mp hgcont) ((q - ‖z‖) / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (R / ε) R)
  refine ⟨N, ?_⟩
  intro n hNn
  have hNreal : max (R / ε) R < N := by exact_mod_cast hN
  have hnreal : (N : ℝ) ≤ n := by exact_mod_cast hNn
  have hnR : R < n := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hNreal) hnreal
  have hnpos : 0 < (n : ℝ) := by linarith
  have hRat : R / ε < n :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hNreal) hnreal
  have hRlt : R < ε * n := by
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hRat
  have ht : 0 ≤ R / n := div_nonneg hR hnpos.le
  have htn : R / n < ε := (div_lt_iff₀ hnpos).2 hRlt
  have hnear' := hnear (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht]
    exact htn)
  have hgBound : g (R / n) < q := by
    rw [Real.dist_eq] at hnear'
    simp [g] at hnear'
    rw [abs_sub_lt_iff] at hnear'
    dsimp [q] at hnear' hq ⊢
    linarith
  have htnlt1 : R / n < 1 := by
    apply (div_lt_iff₀ hnpos).2
    simpa using hnR
  have hdenpos : 0 < 1 - R / n := by linarith
  have hdenlarger : 1 - R / n ≤
      (1 + 1 / n) * (1 - R / n) := by
    have hInv : 0 ≤ 1 / (n : ℝ) := by positivity
    nlinarith [mul_nonneg hInv (le_of_lt hdenpos)]
  have hnumNonneg : 0 ≤ ‖z‖ * (1 + R / n) ^ 2 :=
    mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hquot := div_le_div_of_nonneg_left hnumNonneg hdenpos hdenlarger
  have hratioEq :
      ‖z‖ * (n + R) ^ 2 /
          ((n + 1) * (n - R)) =
        ‖z‖ * (1 + R / n) ^ 2 /
          ((1 + 1 / n) * (1 - R / n)) := by
    field_simp
  grind

/-- Compactness bounds every fixed finite prefix of the parameterized Gauss series uniformly. -/
theorem exists_finite_prefix_uniform_gaussParameterSeriesTerm_bound
    {K : Set (ℂ × ℂ × ℂ)} (hK : IsCompact K)
    (hc : ∀ p ∈ K, ∀ k : ℕ, p.2.2 ≠ -k) (z : ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≤ N → ∀ p ∈ K,
      ‖gaussParameterSeriesTerm p z n‖ ≤ C := by
  have hb : ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K,
      ‖gaussParameterSeriesTerm p z n‖ ≤ B := by
    intro n
    obtain ⟨B, hB⟩ := bddAbove_def.mp (hK.bddAbove_image (gaussParameterSeriesTerm_differentiableOn hc z n).continuousOn.norm)
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    intro p hp
    exact le_trans (hB _ ⟨p, hp, rfl⟩) (le_max_left _ _)
  choose B hBnonneg hB using hb
  refine ⟨(∑ n ∈ Finset.range (N + 1), B n), (Finset.sum_nonneg fun k hk => hBnonneg k), ?_⟩
  intro n hn p hp
  exact le_trans (hB n p hp) (Finset.single_le_sum
    (fun k hk => hBnonneg k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

end DOZZ.Proofs

section

/-! Fréchet derivatives of the successive-term multiplier in the Gauss parameter series. -/

namespace DOZZ.Proofs

open Nat Polynomial

/-- The scalar multiplier from the `n`th parameterized Gauss term to its successor. -/
def gaussParameterSeriesRatio
    (p : ℂ × ℂ × ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  (((n : ℂ) + p.1) * ((n : ℂ) + p.2.1) * z) /
    ((n + 1 : ℂ) * ((n : ℂ) + p.2.2))

/-- Explicit Fréchet derivative of the successive-term multiplier. -/
def gaussParameterSeriesRatioDeriv
    (p : ℂ × ℂ × ℂ) (z : ℂ) (n : ℕ) :
    (ℂ × ℂ × ℂ) →L[ℂ] ℂ :=
  let A := (n : ℂ) + p.1
  let B := (n : ℂ) + p.2.1
  let C := (n : ℂ) + p.2.2
  let eA : (ℂ × ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let eB : (ℂ × ℂ × ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let eC : (ℂ × ℂ × ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let d := z / (n + 1 : ℂ)
  d • ((A * B) • (-(C⁻¹ ^ 2) • eC) +
    C⁻¹ • (A • eB + B • eA))

theorem gaussParameterSeriesRatio_hasFDerivAt
    (p : ℂ × ℂ × ℂ) (z : ℂ) (n : ℕ)
    (hc : n + p.2.2 ≠ 0) :
    HasFDerivAt (gaussParameterSeriesRatio · z n)
      (gaussParameterSeriesRatioDeriv p z n) p := by
  let A : ℂ × ℂ × ℂ → ℂ := fun q => (n : ℂ) + q.1
  let B : ℂ × ℂ × ℂ → ℂ := fun q => (n : ℂ) + q.2.1
  let C : ℂ × ℂ × ℂ → ℂ := fun q => (n : ℂ) + q.2.2
  let eA := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let eB :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let eC :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let d : ℂ := z / (n + 1)
  have hA : HasFDerivAt A eA p := by
    exact (hasFDerivAt_fst).const_add (n : ℂ)
  have hB : HasFDerivAt B eB p := by
    simpa [B, eB] using
      (hasFDerivAt_fst).comp p hasFDerivAt_snd |>.const_add (n : ℂ)
  have hC : HasFDerivAt C eC p := by
    simpa [C, eC] using
      (hasFDerivAt_snd).comp p hasFDerivAt_snd |>.const_add (n : ℂ)
  have hCi : HasFDerivAt (fun q => (C q)⁻¹)
      (-(C p)⁻¹ ^ 2 • eC) p := by
    convert (hasFDerivAt_inv' hc).comp p hC using 1
    · ext q
      rfl
    · apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.mulLeftRight_apply, smul_apply]
      ring
  have hAB := hA.mul hB
  have hABi := hAB.mul hCi
  have hscale := (hasFDerivAt_const d p).mul hABi
  conv => arg 1; equals fun q => d * (A q * B q * (C q)⁻¹) =>
    funext q
    dsimp [gaussParameterSeriesRatio, A, B, C, d]
    field_simp
  convert hscale using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [gaussParameterSeriesRatioDeriv, A, B, C, d, eA, eB, eC,
    ContinuousLinearMap.comp_apply, smul_apply, mul_assoc, mul_left_comm, mul_comm]

/-- On a sufficiently far tail, the derivative of the Gauss term multiplier is uniformly bounded
on bounded pole-free parameter sets. -/
theorem gaussParameterSeriesRatioDeriv_norm_le
    (p : ℂ × ℂ × ℂ) (z : ℂ) (n : ℕ) (R : ℝ)
    (hR : 0 ≤ R) (hRn : R < (n : ℝ)) (h3R : 3 * R ≤ (n : ℝ))
    (hA : ‖p.1‖ ≤ R) (hB : ‖p.2.1‖ ≤ R) (hC : ‖p.2.2‖ ≤ R) :
    ‖gaussParameterSeriesRatioDeriv p z n‖ ≤ 8 * ‖z‖ := by
  let A := (n : ℂ) + p.1
  let B := (n : ℂ) + p.2.1
  let C := (n : ℂ) + p.2.2
  let eA := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let eB :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let eC :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let x := (n : ℝ)
  have hxR : R < x := by assumption
  have hxmR : 0 < x - R := by linarith
  have hxpR : 0 ≤ x + R := by linarith
  have hA_norm : ‖A‖ ≤ x + R := by
    refine le_trans (norm_add_le _ _) ?_
    simp [x]
    linarith
  have hB_norm : ‖B‖ ≤ x + R := by
    refine le_trans (norm_add_le _ _) ?_
    simp [x]
    linarith
  have hC_lower : x - R ≤ ‖C‖ := by
    have htri := norm_sub_norm_le (n : ℂ) ((n : ℂ) + p.2.2)
    conv at htri => rhs; rhs; equals -p.2.2 => abel
    rw [norm_neg] at htri
    conv at htri => lhs; lhs; simp [x]
    linarith
  have hC_inv : ‖C⁻¹‖ ≤ 1 / (x - R) := by
    simpa [one_div] using one_div_le_one_div_of_le hxmR hC_lower
  have heA := ContinuousLinearMap.norm_fst_le ℂ ℂ (ℂ × ℂ)
  have heB : ‖eB‖ ≤ 1 := by
    refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
    bound
  have heC : ‖eC‖ ≤ 1 := by
    refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
    bound
  have hratio : (x + R) / (x - R) ≤ 2 := by
    rw [div_le_iff₀ hxmR]
    nlinarith [h3R]
  have hratio_sq : ((x + R) / (x - R)) ^ 2 ≤ 4 := by
    have hleft : 0 ≤ 2 - (x + R) / (x - R) := by linarith
    have hright : 0 ≤ 2 + (x + R) / (x - R) := by positivity
    nlinarith [mul_nonneg hleft hright]
  have hfirst : ‖(A * B) • (-(C⁻¹ ^ 2) • eC)‖ ≤ 4 := by
    have hAB_norm : ‖A * B‖ ≤ (x + R) ^ 2 := by
      rw [norm_mul _ _]
      refine le_of_le_of_eq (mul_le_mul hA_norm hB_norm
        (norm_nonneg B) hxpR) ?_
      ring
    have hinner_norm : ‖-(C⁻¹ ^ 2) • eC‖ ≤ (1 / (x - R)) ^ 2 := by
      refine le_trans (norm_smul_le (-(C⁻¹ ^ 2) : ℂ) eC) ?_
      trans ‖C⁻¹‖ ^ 2
      · simp
        bound
      gcongr
    trans ‖A * B‖ * (1 / (x - R)) ^ 2
    · calc
        _ ≤ ‖A * B‖ * ‖-(C⁻¹ ^ 2) • eC‖ := norm_smul_le _ _
        _ ≤ ‖A * B‖ * (1 / (x - R)) ^ 2 :=
          mul_le_mul_of_nonneg_left hinner_norm (norm_nonneg _)
    trans (x + R) ^ 2 * (1 / (x - R)) ^ 2
    · gcongr
    refine le_of_eq_of_le ?_ hratio_sq
    ring
  have hsecond : ‖C⁻¹ • (A • eB + B • eA)‖ ≤ 4 := by
    have hAeB : ‖A • eB‖ ≤ x + R := by
      refine le_trans (norm_smul_le A eB) ?_
      exact le_of_le_of_eq (mul_le_mul hA_norm heB
        (norm_nonneg eB) hxpR) (mul_one _)
    have hBeA : ‖B • eA‖ ≤ x + R := by
      refine le_trans (norm_smul_le B eA) ?_
      exact le_of_le_of_eq (mul_le_mul hB_norm heA
        (norm_nonneg eA) hxpR) (mul_one _)
    have hsum : ‖A • eB‖ + ‖B • eA‖ ≤ 2 * (x + R) := by linarith
    refine le_trans (norm_smul_le C⁻¹ (A • eB + B • eA)) ?_
    trans ‖C⁻¹‖ * (‖A • eB‖ + ‖B • eA‖)
    · gcongr
      exact norm_add_le _ _
    trans 2 * ((x + R) / (x - R))
    · refine le_of_le_of_eq (mul_le_mul hC_inv hsum (by positivity) (by positivity)) ?_
      ring
    linarith
  have hinner :
      ‖(A * B) • (-(C⁻¹ ^ 2) • eC) + C⁻¹ • (A • eB + B • eA)‖ ≤ 8 := by
    refine le_trans (norm_add_le _ _) ?_
    linarith
  have hd : ‖z / (n + 1 : ℂ)‖ ≤ ‖z‖ := by
    have hdenNat : 1 ≤ n + 1 := by omega
    simpa using _root_.div_le_self (norm_nonneg z) (by exact_mod_cast hdenNat)
  dsimp [gaussParameterSeriesRatioDeriv]
  trans ‖z / (n + 1 : ℂ)‖ * 8
  · calc
      _ ≤ ‖z / (n + 1 : ℂ)‖ *
          ‖(A * B) • (-(C⁻¹ ^ 2) • eC) + C⁻¹ • (A • eB + B • eA)‖ :=
            norm_smul_le _ _
      _ ≤ _ := by gcongr
  refine le_of_le_of_eq (b := ‖z‖ * 8) ?_ ?_
  · gcongr
  ring

/-- Every fixed ordinary-series term is parameter-differentiable at each point away from the
denominator poles. -/
theorem gaussParameterSeriesTerm_differentiableAt
    (p : ℂ × ℂ × ℂ) (z : ℂ) (n : ℕ)
    (hc : ∀ k : ℕ, p.2.2 ≠ -k) :
    DifferentiableAt ℂ (gaussParameterSeriesTerm · z n) p := by
  have hC : DifferentiableAt ℂ
      ((ascPochhammer ℂ n).eval ·.2.2) p := by
    fun_prop
  have hCne :=
    ordinaryHypergeometric_pochhammer_denominator_ne_zero n hc
  change DifferentiableAt ℂ
    (fun q =>
      ordinaryHypergeometricCoefficient q.1 q.2.1 q.2.2 n * z ^ n) p
  fun_prop

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter Nat Polynomial
open scoped RightActions Topology

/-! The parameter derivatives of successive Gauss-series terms obey a product recurrence. -/

/-- The coefficient recurrence only needs the finitely many denominator factors occurring in the
two adjacent terms. -/
theorem ordinaryHypergeometricCoefficient_gauss_recurrence_of_finite_pole_free
    (a b c : ℂ) (n : ℕ)
    (hc : ∀ k ∈ Finset.range (n + 1), c ≠ -k) :
    ((n + 1) * (n + c)) *
        ordinaryHypergeometricCoefficient a b c (n + 1) =
      (n + a) * (n + b) *
        ordinaryHypergeometricCoefficient a b c n := by
  have hcn : c + n ≠ 0 := by
    intro h
    exact hc n (Finset.mem_range.mpr (Nat.lt_succ_self n)) (by linear_combination h)
  have hfact : (n + 1).factorial = (n + 1 : ℂ) * n.factorial := by
    exact_mod_cast Nat.factorial_succ n
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, hfact]
  field_simp; ring

private def gaussParameterSeriesPrefixDomain (n : ℕ) : Set (ℂ × ℂ × ℂ) :=
  ⋂ k ∈ Finset.range (n + 1), {p | p.2.2 ≠ -(k : ℂ)}

private theorem gaussParameterSeriesPrefixDomain_isOpen (n : ℕ) :
    IsOpen (gaussParameterSeriesPrefixDomain n) := by
  apply isOpen_biInter_finset
  intro k hk
  exact isOpen_ne.preimage (continuous_snd.comp continuous_snd)

/-- The Fréchet derivatives of adjacent parameter-series terms satisfy the derivative of their
scalar term recurrence. -/
theorem gaussParameterSeriesTerm_fderiv_succ
    (p : ℂ × ℂ × ℂ) (z : ℂ) (n : ℕ)
    (hc : ∀ k : ℕ, p.2.2 ≠ -k) :
    fderiv ℂ (gaussParameterSeriesTerm · z (n + 1)) p =
      gaussParameterSeriesRatio p z n •
          fderiv ℂ (gaussParameterSeriesTerm · z n) p +
        gaussParameterSeriesTerm p z n •> gaussParameterSeriesRatioDeriv p z n := by
  have hfinite : ∀ k ∈ Finset.range (n + 1), p.2.2 ≠ -k := by
    intro k hk
    exact hc k
  have hpU : p ∈ gaussParameterSeriesPrefixDomain n := by
    simpa [gaussParameterSeriesPrefixDomain] using hfinite
  have hUopen := gaussParameterSeriesPrefixDomain_isOpen n
  have hrec : ∀ q ∈ gaussParameterSeriesPrefixDomain n,
      gaussParameterSeriesTerm q z (n + 1) =
        gaussParameterSeriesRatio q z n * gaussParameterSeriesTerm q z n := by
    intro q hq
    have hqfinite : ∀ k ∈ Finset.range (n + 1), q.2.2 ≠ -k := by
      simpa [gaussParameterSeriesPrefixDomain] using hq
    /- Successive parameterized terms obey their recurrence whenever the finite denominator prefix is
pole-free. -/
    have hterm :
        ((n + 1) * (n + q.2.2)) *
            gaussParameterSeriesTerm q z (n + 1) =
          (n + q.1) * (n + q.2.1) * z *
            gaussParameterSeriesTerm q z n := by
      rw [gaussParameterSeriesTerm, gaussParameterSeriesTerm, pow_succ]
      trans (((n + 1) * (n + q.2.2)) *
        ordinaryHypergeometricCoefficient q.1 q.2.1 q.2.2 (n + 1)) * z ^ n * z
      · ring
      rw [ordinaryHypergeometricCoefficient_gauss_recurrence_of_finite_pole_free
        q.1 q.2.1 q.2.2 n hqfinite]
      ring
    have hden : (n + 1) * (n + q.2.2) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast Nat.succ_ne_zero n
      · intro hzero
        have hneg : q.2.2 = -n := by linear_combination hzero
        grind
    dsimp [gaussParameterSeriesRatio]
    conv_lhs => equals ((n + q.1) * (n + q.2.1) * z *
      gaussParameterSeriesTerm q z n) /
      ((n + 1) * (n + q.2.2)) =>
      apply (eq_div_iff hden).2
      simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
    field_simp [hden]
  have hratio := gaussParameterSeriesRatio_hasFDerivAt p z n (by
    intro hzero
    have hneg : p.2.2 = -n := by linear_combination hzero
    exact hc n hneg)
  exact (hratio.mul (gaussParameterSeriesTerm_differentiableAt p z n hc |>.hasFDerivAt)).congr_of_eventuallyEq (by
    filter_upwards [hUopen.mem_nhds hpU] with q hq
    exact hrec q hq) |>.fderiv

/-! Locally uniform summable bounds for parameter derivatives of the Gauss series. -/

/-- Parameters away from denominator poles form an open subset of the three-parameter space. -/
def gaussParameterPoleFreeDomain : Set (ℂ × ℂ × ℂ) :=
  {p | ∀ n : ℕ, p.2.2 ≠ -(n : ℂ)}

private theorem gaussNegNatCastRange_isClosed :
    IsClosed (Set.range (fun n : ℕ => -(n : ℂ))) := by
  have hIso : Isometry (fun n : ℕ => -(n : ℂ)) := by
    apply Isometry.of_dist_eq
    intro m n
    calc
      dist (-(m : ℂ)) (-(n : ℂ)) = dist (m : ℂ) (n : ℂ) := by simp
      _ = dist m n := Complex.isometry_intCast.dist_eq m n
      _ = dist m n := by norm_cast
  exact hIso.isClosedEmbedding.isClosed_range

theorem gaussParameterPoleFreeDomain_isOpen :
    IsOpen gaussParameterPoleFreeDomain := by
  have hpre : gaussParameterPoleFreeDomain =
      (·.2.2) ⁻¹'
        (Set.range (fun n : ℕ => -(n : ℂ)))ᶜ := by
    ext p
    simp [gaussParameterPoleFreeDomain, eq_comm]
  exact hpre ▸ gaussNegNatCastRange_isClosed.isOpen_compl.preimage
    (continuous_snd.comp continuous_snd)

/-- A uniform scalar recurrence for the derivatives of successive parameter-series terms. -/
theorem gaussParameterSeriesTerm_fderiv_norm_succ_le
    (p : ℂ × ℂ × ℂ) (z : ℂ) (n : ℕ) (R q : ℝ)
    (hR : 0 ≤ R) (hRn : R < n) (h3R : 3 * R ≤ n)
    (hA : ‖p.1‖ ≤ R) (hB : ‖p.2.1‖ ≤ R) (hC : ‖p.2.2‖ ≤ R)
    (hRatio : ‖z‖ * (n + R) ^ 2 /
        ((n + 1) * (n - R)) ≤ q)
    (hc : ∀ k : ℕ, p.2.2 ≠ -k) :
    ‖fderiv ℂ (gaussParameterSeriesTerm · z (n + 1)) p‖ ≤
      q * ‖fderiv ℂ (gaussParameterSeriesTerm · z n) p‖ +
        (8 * ‖z‖) * ‖gaussParameterSeriesTerm p z n‖ := by
  /- The scalar term multiplier contracts uniformly once the index dominates a compact parameter
bound and the point lies strictly inside the unit disk. -/
  have hratio : ‖gaussParameterSeriesRatio p z n‖ ≤ q := by
    have hn0 := lt_of_le_of_lt hR hRn
    have hAnorm : ‖n + p.1‖ ≤ n + R := by
      refine le_trans (norm_add_le _ _) ?_
      simp
      linarith
    have hBnorm : ‖n + p.2.1‖ ≤ (n : ℝ) + R := by
      refine le_trans (norm_add_le _ _) ?_
      simp
      linarith
    have hCnorm : (n : ℝ) - R ≤ ‖(n : ℂ) + p.2.2‖ := by
      have htriangle := norm_sub_norm_le (n : ℂ) ((n : ℂ) + p.2.2)
      conv at htriangle => rhs; rhs; equals -p.2.2 => abel
      rw [norm_neg] at htriangle
      conv at htriangle => lhs; lhs; simp
      linarith
    have hdenpos : 0 < (n + 1) * (n - R) :=
      mul_pos (by linarith) (by linarith)
    have hdennorm : (n + 1) * (n - R) ≤
        (n + 1) * ‖n + p.2.2‖ :=
      mul_le_mul_of_nonneg_left hCnorm (by positivity)
    have hnum : ‖n + p.1‖ * ‖n + p.2.1‖ * ‖z‖ ≤
        ‖z‖ * (n + R) ^ 2 := by
      refine le_of_le_of_eq (b := (n + R) * (n + R) * ‖z‖) ?_ ?_
      · gcongr
      ring
    have hratioNorm : ‖gaussParameterSeriesRatio p z n‖ =
        (‖n + p.1‖ * ‖n + p.2.1‖ * ‖z‖) /
          ((n + 1) * ‖n + p.2.2‖) := by
      rw [gaussParameterSeriesRatio, norm_div, norm_mul, norm_mul, norm_mul]
      norm_cast
    have hratio := div_le_div₀
      (mul_nonneg (norm_nonneg z) (sq_nonneg _)) hnum hdenpos hdennorm
    bound
  have hratioDeriv := gaussParameterSeriesRatioDeriv_norm_le
    p z n R hR hRn h3R hA hB hC
  rw [gaussParameterSeriesTerm_fderiv_succ p z n hc]
  trans ‖gaussParameterSeriesRatio p z n •
      fderiv ℂ (gaussParameterSeriesTerm · z n) p‖ +
    ‖gaussParameterSeriesTerm p z n •> gaussParameterSeriesRatioDeriv p z n‖
  · exact norm_add_le _ _
  refine le_of_eq_of_le (b := ‖gaussParameterSeriesRatio p z n‖ *
      ‖fderiv ℂ (fun p => gaussParameterSeriesTerm p z n) p‖ +
    ‖gaussParameterSeriesRatioDeriv p z n‖ *
      ‖gaussParameterSeriesTerm p z n‖) ?_ ?_
  · rw [norm_smul, norm_smul]
    ring
  gcongr

/-- On a bounded pole-free parameter set, a finite differentiated prefix and the product recurrence
give a summable uniform majorant for all parameter derivatives of the ordinary Gauss terms. -/
theorem exists_summable_uniform_gaussParameterSeriesTerm_fderiv_bound
    {K : Set (ℂ × ℂ × ℂ)} (N : ℕ) (C D R : ℝ) (z : ℂ)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hz : ‖z‖ < 1)
    (hparams : ∀ p ∈ K,
      ‖p.1‖ ≤ R ∧ ‖p.2.1‖ ≤ R ∧ ‖p.2.2‖ ≤ R)
    (hc : ∀ p ∈ K, ∀ k : ℕ, p.2.2 ≠ -k)
    (hN : ∀ n : ℕ, N ≤ n → R < n ∧ 3 * R ≤ n ∧
      ‖z‖ * (n + R) ^ 2 /
        ((n + 1) * (n - R)) ≤ (1 + ‖z‖) / 2)
    (hbase : ∀ n : ℕ, n ≤ N → ∀ p ∈ K,
      ‖gaussParameterSeriesTerm p z n‖ ≤ C)
    (hderivBase : ∀ n : ℕ, n ≤ N → ∀ p ∈ K,
      ‖fderiv ℂ (gaussParameterSeriesTerm · z n) p‖ ≤ D) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ p ∈ K,
        ‖fderiv ℂ (gaussParameterSeriesTerm · z n) p‖ ≤ u n := by
  let q : ℝ := (1 + ‖z‖) / 2
  let A := (8 * ‖z‖ * C) / q
  let u : ℕ → ℝ := fun n => D * q ^ (n - N) +
    A * (n - N : ℕ) * q ^ (n - N)
  have hq0 : 0 < q := by positivity
  have hqnonneg := hq0.le
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hAnonneg : 0 ≤ A := by
    positivity
  have hterm : ∀ n : ℕ, ∀ p ∈ K,
      ‖gaussParameterSeriesTerm p z n‖ ≤ C * q ^ (n - N) := by
    intro n
    induction n with
    | zero =>
        intro p hp
        grind
    | succ n ih =>
        intro p hp
        by_cases hn : N ≤ n
        · rcases hN n hn with ⟨hRn, h3R, hRatio⟩
          rcases hparams p hp with ⟨hAparam, hBparam, hCparam⟩
          refine le_trans (gaussParameterSeriesTerm_norm_succ_le
            p z n R q hR hRn hAparam hBparam hCparam hRatio (hc p hp)) ?_
          refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (ih p hp) hqnonneg) ?_
          conv_rhs => rhs; rhs; equals (n - N) + 1 => omega
          rw [pow_succ]
          ring
        · have hsucc : n + 1 ≤ N := by omega
          have hb := hbase _ hsucc p hp
          simpa [Nat.sub_eq_zero_of_le hsucc, pow_zero, mul_one] using hb
  have htailDeriv : ∀ k : ℕ, ∀ p ∈ K,
      ‖fderiv ℂ (gaussParameterSeriesTerm · z (N + k)) p‖ ≤
        D * q ^ k + A * k * q ^ k := by
    intro k
    induction k with
    | zero =>
        intro p hp
        simpa using hderivBase N le_rfl p hp
    | succ k ih =>
        intro p hp
        rcases hN _ (Nat.le_add_right N k) with ⟨hRn, h3R, hRatio⟩
        rcases hparams p hp with ⟨hAparam, hBparam, hCparam⟩
        trans q * ‖fderiv ℂ (gaussParameterSeriesTerm · z (N + k)) p‖ +
          (8 * ‖z‖) * ‖gaussParameterSeriesTerm p z (N + k)‖
        · refine le_of_eq_of_le ?_ (gaussParameterSeriesTerm_fderiv_norm_succ_le
            p z _ R q hR hRn h3R hAparam hBparam hCparam hRatio (hc p hp))
          congr 1
        refine le_of_le_of_eq (add_le_add
          (mul_le_mul_of_nonneg_left (ih p hp) hqnonneg)
          (mul_le_mul_of_nonneg_left
            (by simpa using hterm (N + k) p hp) (by positivity))) ?_
        rw [pow_succ]
        push_cast
        calc
          q * (D * q ^ k + A * (k : ℝ) * q ^ k) +
              (8 * ‖z‖) * (C * q ^ k) =
              D * (q ^ k * q) + A * k * (q ^ k * q) +
              (8 * ‖z‖ * C) * q ^ k := by ring_nf
          _ = D * (q ^ k * q) +
              A * (k + 1) * (q ^ k * q) := by
            conv_lhs => arg 2; arg 1; equals A * q =>
              symm
              dsimp [A]
              field_simp [ne_of_gt hq0]
            ring_nf
  have hpoly : Summable (fun k : ℕ => k * q ^ k) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 (by
      simpa [Real.norm_eq_abs, abs_of_nonneg hqnonneg] using hq1)
  refine ⟨u, (summable_nat_add_iff N).1 ?_, ?_⟩
  · convert ((summable_geometric_of_lt_one hqnonneg hq1).mul_left D).add (hpoly.mul_left A) using 1
    funext k
    simp [u, mul_comm, mul_left_comm, mul_assoc, add_comm]
  intro n p hp
  by_cases hn : N ≤ n
  · rw [show n = N + (n - N) by omega]
    simpa [u] using htailDeriv _ p hp
  · have hle := le_of_not_ge hn
    simpa [u, Nat.sub_eq_zero_of_le hle, hqnonneg, hAnonneg] using hderivBase n hle p hp

/-- Each finite Gauss-series term is smooth in parameters on the pole-free domain. -/
theorem gaussParameterSeriesTerm_contDiffOn
    {U : Set (ℂ × ℂ × ℂ)} (hU : ∀ p ∈ U, ∀ k : ℕ, p.2.2 ≠ -k)
    (z : ℂ) (n : ℕ) :
    ContDiffOn ℂ 1 (gaussParameterSeriesTerm · z n) U := by
  have hden : ∀ p ∈ U, (ascPochhammer ℂ n).eval p.2.2 ≠ 0 := by
    intro p hp
    exact ordinaryHypergeometric_pochhammer_denominator_ne_zero n (hU p hp)
  have hpolyA : ContDiff ℂ 1 (fun x : ℂ => (ascPochhammer ℂ n).aeval x) :=
    (ascPochhammer ℂ n).contDiff_aeval 1
  have hpoly : ContDiff ℂ 1 (ascPochhammer ℂ n).eval := by
    convert hpolyA using 1
    funext x
    simp
  have hC : ContDiffOn ℂ 1
      ((ascPochhammer ℂ n).eval ·.2.2) U := by
    fun_prop
  have hCinv := hC.inv hden
  change ContDiffOn ℂ 1
    (fun p =>
      (n !⁻¹ : ℂ) * (ascPochhammer ℂ n).eval p.1 *
        (ascPochhammer ℂ n).eval p.2.1 *
          ((ascPochhammer ℂ n).eval p.2.2)⁻¹ * z ^ n) U
  fun_prop

/-- Compactness bounds the Fréchet derivatives of every fixed finite prefix of the parameterized
Gauss series. -/
theorem exists_finite_prefix_uniform_gaussParameterSeriesTerm_fderiv_bound
    {K : Set (ℂ × ℂ × ℂ)} (hK : IsCompact K)
    (hc : ∀ p ∈ K, ∀ k : ℕ, p.2.2 ≠ -k) (z : ℂ) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, n ≤ N → ∀ p ∈ K,
      ‖fderiv ℂ (gaussParameterSeriesTerm · z n) p‖ ≤ D := by
  have hb : ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K,
      ‖fderiv ℂ (gaussParameterSeriesTerm · z n) p‖ ≤ B := by
    intro n
    have hf : ContinuousOn (fun p =>
      ‖fderiv ℂ (gaussParameterSeriesTerm · z n) p‖) K := by
      exact (ContDiffOn.continuousOn_fderiv_of_isOpen (gaussParameterSeriesTerm_contDiffOn
        (U := gaussParameterPoleFreeDomain) (by
          intro p hp k
          exact hp k) z n)
        gaussParameterPoleFreeDomain_isOpen (by norm_num)).norm.mono (by
        intro p hp k
        exact hc p hp k)
    obtain ⟨B, hB⟩ := bddAbove_def.mp (hK.bddAbove_image hf)
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    intro p hp
    exact le_trans (hB _ ⟨p, hp, rfl⟩) (le_max_left _ _)
  choose B hBnonneg hB using hb
  refine ⟨(∑ n ∈ Finset.range (N + 1), B n), (Finset.sum_nonneg fun k hk => hBnonneg k), ?_⟩
  intro n hn p hp
  exact le_trans (hB n p hp) (Finset.single_le_sum
    (fun k hk => hBnonneg k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

/-- A compact pole-free parameter set admits a summable uniform majorant for the derivatives of
all ordinary Gauss-series terms, at every point strictly inside the unit disk. -/
theorem exists_summable_uniform_gaussParameterSeriesTerm_fderiv_bound_of_isCompact
    {K : Set (ℂ × ℂ × ℂ)} (hK : IsCompact K)
    (hc : ∀ p ∈ K, ∀ k : ℕ, p.2.2 ≠ -k) (z : ℂ) (hz : ‖z‖ < 1) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ p ∈ K,
        ‖fderiv ℂ (gaussParameterSeriesTerm · z n) p‖ ≤ u n := by
  let f : ℂ × ℂ × ℂ → ℝ := fun p => max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖)
  have hf : Continuous f := by fun_prop
  obtain ⟨B, hB⟩ := bddAbove_def.mp (hK.bddAbove_image hf.continuousOn)
  let R := max B 0
  have hR : 0 ≤ R := le_max_right _ _
  have hparams : ∀ p ∈ K,
      ‖p.1‖ ≤ R ∧ ‖p.2.1‖ ≤ R ∧ ‖p.2.2‖ ≤ R := by
    intro p hp
    have hfp := hB _ ⟨p, hp, rfl⟩
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · trans B
      · exact le_trans (le_max_left _ _) hfp
      exact le_max_left _ _
    · trans max ‖p.2.1‖ ‖p.2.2‖
      · exact le_max_left _ _
      trans B
      · exact le_trans (le_max_right _ _) hfp
      exact le_max_left _ _
    · trans max ‖p.2.1‖ ‖p.2.2‖
      · exact le_max_right _ _
      trans B
      · exact le_trans (le_max_right _ _) hfp
      exact le_max_left _ _
  obtain ⟨N₀, hN₀⟩ := exists_nat_uniform_gaussParameterSeries_ratio_bound z hz R hR
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (3 * R)
  let N := max N₀ N₁
  obtain ⟨C, hC, hbase⟩ :=
    exists_finite_prefix_uniform_gaussParameterSeriesTerm_bound hK hc z N
  obtain ⟨D, _, hderivBase⟩ :=
    exists_finite_prefix_uniform_gaussParameterSeriesTerm_fderiv_bound hK hc z N
  refine exists_summable_uniform_gaussParameterSeriesTerm_fderiv_bound
    N C D R z hC hR hz hparams hc ?_ hbase hderivBase
  intro n hn
  have hN₁n := (le_max_right N₀ N₁).trans hn
  rcases hN₀ n ((le_max_left N₀ N₁).trans hn) with ⟨hRn, hRatio⟩
  exact ⟨hRn, le_of_lt (lt_of_lt_of_le hN₁ (by exact_mod_cast hN₁n)), hRatio⟩

/-- The ordinary Gauss parameter series converges absolutely inside the unit disk whenever its
denominator parameter avoids its poles; terminating numerator parameters have infinite radius. -/
theorem gaussParameterSeriesTerm_summable
    (p : ℂ × ℂ × ℂ) (z : ℂ)
    (hc : ∀ k : ℕ, p.2.2 ≠ -k) (hz : ‖z‖ < 1) :
    Summable (gaussParameterSeriesTerm p z) := by
  let S := ordinaryHypergeometricSeries ℂ p.1 p.2.1 p.2.2
  have hrad : 1 ≤ S.radius := by
    by_cases ha : ∃ k : ℕ, p.1 = -k
    · obtain ⟨k, hk⟩ := ha
      simp only [S, hk, ordinaryHypergeometric_radius_top_of_neg_nat₁ ℂ _ _]
      exact le_top
    · by_cases hb : ∃ k : ℕ, p.2.1 = -k
      · obtain ⟨k, hk⟩ := hb
        simp only [S, hk, ordinaryHypergeometric_radius_top_of_neg_nat₂ ℂ p.1 p.2.2]
        exact le_top
      · rw [ordinaryHypergeometricSeries_radius_eq_one ℂ
          p.1 p.2.1 p.2.2 (by
            intro k
            refine ⟨?_, ?_, ?_⟩
            · intro h
              grind
            · intro h
              grind
            · intro h
              grind)]
  have hmem : z ∈ Metric.eball 0 S.radius := by
    rw [mem_eball_zero_iff]
    exact (ENNReal.coe_lt_coe.mpr hz).trans_le hrad
  apply (S.summable hmem).congr
  intro n
  rw [ordinaryHypergeometricSeries_apply_eq]
  simp [gaussParameterSeriesTerm, smul_eq_mul, mul_assoc]

/-- Inside the unit disk, the ordinary Gauss function is Fréchet differentiable in all three
parameters at every tuple away from denominator poles. -/
theorem ordinaryHypergeometric_differentiableAt_params
    (p : ℂ × ℂ × ℂ) (z : ℂ)
    (hc : ∀ k : ℕ, p.2.2 ≠ -k) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (fun q =>
      ordinaryHypergeometric q.1 q.2.1 q.2.2 z) p := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp gaussParameterPoleFreeDomain_isOpen p hc
  let r : ℝ := ε / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrε : r < ε := by dsimp [r]; linarith
  let K := Metric.closedBall p r
  have hKpole : ∀ q ∈ K, ∀ k : ℕ, q.2.2 ≠ -k := by
    intro q hq k
    have hqdomain := hball (Metric.closedBall_subset_ball hrε hq)
    exact hqdomain k
  obtain ⟨u, hu, huBound⟩ :=
    exists_summable_uniform_gaussParameterSeriesTerm_fderiv_bound_of_isCompact
      (isCompact_closedBall p r) hKpole z hz
  have htermsDiff : ∀ n : ℕ, ∀ q ∈ Metric.ball p r,
      HasFDerivAt (gaussParameterSeriesTerm · z n)
        (fderiv ℂ (gaussParameterSeriesTerm · z n) q) q := by
    intro n q hq
    have hqPole := hKpole q (Metric.ball_subset_closedBall hq)
    exact (gaussParameterSeriesTerm_differentiableAt q z n hqPole).hasFDerivAt
  have hsumDeriv := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    Metric.isPreconnected_ball htermsDiff (by
      intro n q hq
      exact huBound n q (Metric.ball_subset_closedBall hq))
    (Metric.mem_ball_self hr) (gaussParameterSeriesTerm_summable p z hc hz) (Metric.mem_ball_self hr)
  have hsumEq :
      (fun q => ordinaryHypergeometric q.1 q.2.1 q.2.2 z) =
        (fun q => ∑' n : ℕ, gaussParameterSeriesTerm q z n) := by
    funext q
    rw [ordinaryHypergeometric_eq_tsum]
    rfl
  exact hsumEq ▸ hsumDeriv.differentiableAt

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter Set
open scoped Topology

/-! Parameter regularity of every characterized family on the ordinary-series disk. -/

/-- On the open unit disk, every admissible family agrees locally in its parameters with the
ordinary Gauss series. This gives the parameter-holomorphic germ that continuation must propagate
to the full slit plane. -/
theorem IsGaussHypergeometricFamily.differentiableOn_params_unitDisk
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableOn ℂ (fun p => H p.1 p.2.1 p.2.2 z)
      gaussParameterPoleFreeDomain := by
  intro p hp
  exact ((ordinaryHypergeometric_differentiableAt_params p z hp hz).congr_of_eventuallyEq (by
    filter_upwards [gaussParameterPoleFreeDomain_isOpen.mem_nhds hp] with q hq
    exact (hH q.1 q.2.1 q.2.2 hq).2 z hz)).differentiableWithinAt

/-! The Gauss scalar equation as a first-order holomorphic system on its regular domain. -/

/-- The first coefficient in the first-order Gauss system for the state `(f, f')`. -/
def gaussSystemCoeff₁ (a b : ℂ) (z : ℂ) : ℂ :=
  (z * (1 - z))⁻¹ * (a * b)

/-- The second coefficient in the first-order Gauss system for the state `(f, f')`. -/
def gaussSystemCoeff₂ (a b c : ℂ) (z : ℂ) : ℂ :=
  (z * (1 - z))⁻¹ * ((a + b + 1) * z - c)

/-- Coefficient operator for the Gauss first-order system on `ℂ × ℂ`. -/
def gaussSystemOperator (a b c z : ℂ) :
    ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  let firstOutput : ℂ →L[ℂ] ℂ × ℂ :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (1, 0)
  let secondOutput : ℂ →L[ℂ] ℂ × ℂ :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (0, 1)
  (firstOutput.comp (ContinuousLinearMap.snd ℂ ℂ ℂ)) +
    ((gaussSystemCoeff₁ a b z) • (secondOutput.comp (ContinuousLinearMap.fst ℂ ℂ ℂ)) +
      (gaussSystemCoeff₂ a b c z) • (secondOutput.comp (ContinuousLinearMap.snd ℂ ℂ ℂ)))

@[simp] theorem gaussSystemOperator_apply (a b c z : ℂ) (y : ℂ × ℂ) :
    gaussSystemOperator a b c z y =
      (y.2, gaussSystemCoeff₁ a b z * y.1 + gaussSystemCoeff₂ a b c z * y.2) := by
  simp [gaussSystemOperator, gaussSystemCoeff₁, gaussSystemCoeff₂,
    ContinuousLinearMap.smulRight_apply]

theorem gaussRegularPlane_isOpen : IsOpen gaussRegularPlane := by
  exact isOpen_ne.inter isOpen_ne

theorem gaussSystemCoeff₁_differentiableOn (a b : ℂ) :
    DifferentiableOn ℂ (gaussSystemCoeff₁ a b) gaussRegularPlane := by
  have hden : DifferentiableOn ℂ (fun z => z * (1 - z)) gaussRegularPlane := by
    fun_prop
  have hden_ne : ∀ z ∈ gaussRegularPlane, z * (1 - z) ≠ 0 := by
    intro z hz
    apply mul_ne_zero hz.1
    intro hz'
    apply hz.2
    linear_combination -hz'
  unfold gaussSystemCoeff₁
  fun_prop

theorem gaussSystemCoeff₂_differentiableOn (a b c : ℂ) :
    DifferentiableOn ℂ (gaussSystemCoeff₂ a b c) gaussRegularPlane := by
  have hden : DifferentiableOn ℂ (fun z => z * (1 - z)) gaussRegularPlane := by
    fun_prop
  have hden_ne : ∀ z ∈ gaussRegularPlane, z * (1 - z) ≠ 0 := by
    intro z hz
    apply mul_ne_zero hz.1
    intro hz'
    apply hz.2
    linear_combination -hz'
  unfold gaussSystemCoeff₂
  fun_prop

theorem gaussSystemOperator_differentiableOn (a b c : ℂ) :
    DifferentiableOn ℂ (gaussSystemOperator a b c) gaussRegularPlane := by
  let firstOutput : ℂ →L[ℂ] ℂ × ℂ :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (1, 0)
  let secondOutput : ℂ →L[ℂ] ℂ × ℂ :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (0, 1)
  let firstComponent :=
    firstOutput.comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  let secondFromFirst :=
    secondOutput.comp (ContinuousLinearMap.fst ℂ ℂ ℂ)
  let secondFromSecond :=
    secondOutput.comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  exact (differentiableOn_const _).add ((gaussSystemCoeff₁_differentiableOn a b |>.smul (differentiableOn_const _)).add (gaussSystemCoeff₂_differentiableOn a b c |>.smul (differentiableOn_const _)))

theorem gaussHolomorphicOperator_eq_zero_iff_system_residual_eq_zero
    (a b c : ℂ) (f : ℂ → ℂ) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    gaussHolomorphicOperator a b c f z = 0 ↔
      deriv (deriv f) z =
        gaussSystemCoeff₁ a b z * f z + gaussSystemCoeff₂ a b c z * deriv f z := by
  conv_lhs => lhs; equals z * (1 - z) * (deriv (deriv f) z -
    (gaussSystemCoeff₁ a b z * f z + gaussSystemCoeff₂ a b c z * deriv f z)) =>
    simp only [gaussHolomorphicOperator, gaussSystemCoeff₁, gaussSystemCoeff₂]
    field_simp
    ring
  grind

/-! The principal Gauss cut plane is contractible, hence simply connected. -/

/-- The principal Gauss cut plane is an open subset of the regular plane. -/
theorem gaussCutPlane_isOpen : IsOpen gaussCutPlane := by
  exact (isOpen_compl_singleton.preimage Complex.continuous_im).union
    (isOpen_Ioo.preimage Complex.continuous_re)

/-- Every point of the principal cut plane avoids the two singularities of the Gauss system. -/
theorem gaussCutPlane_subset_regularPlane : gaussCutPlane ⊆ gaussRegularPlane := by
  intro z hz
  change _ ∨ _ at hz
  rcases hz with him | ⟨hz0, hz1⟩
  · constructor
    · intro h
      apply him
      simp [h]
    · intro h
      apply him
      simp [h]
  · constructor
    · intro h
      have hre : z.re = 0 := by simp [h]
      linarith
    · intro h
      have hre : z.re = 1 := by simp [h]
      linarith

/-- The principal Gauss cut plane is star-convex about its midpoint. -/
theorem gaussCutPlane_starConvex :
    StarConvex ℝ (1 / 2) gaussCutPlane := by
  intro z hz s t hs ht hst
  change _ ∨ _ at hz
  rcases hz with him | ⟨hz0, hz1⟩
  · by_cases ht0 : t = 0
    · right
      rw [ht0, show s = 1 by linarith]
      norm_num
    · left
      have himag : (s • (1 / 2) + t • z).im = t * z.im := by
        simp
      grind
  · right
    rw [show (s • (1 / 2) + t • z).re = s / 2 + t * z.re by
      simp [Complex.add_re]
      ring]
    constructor
    · nlinarith
    · by_cases ht0 : t = 0
      · rw [ht0, show s = 1 by linarith]
        norm_num
      · have hfirst : s / 2 ≤ s := by linarith
        have hsecond : t * z.re < t := by
          have hmul := mul_lt_mul_of_pos_left hz1 (by
            by_contra hnot
            exact ht0 (le_antisymm (le_of_not_gt hnot) ht))
          simpa using hmul
        linarith

/-- Contractibility of the principal Gauss cut plane as a subtype. -/
instance gaussCutPlane_contractible : ContractibleSpace gaussCutPlane := by
  apply gaussCutPlane_starConvex.contractibleSpace
  exact ⟨(1 / 2), by norm_num [gaussCutPlane]⟩

/-! Topology of the nonresonant parameter domain for Gauss connection coefficients. -/

private def gaussIntegerRange : Set ℂ := Set.range fun n : ℤ => (n : ℂ)

/-- Parameter triples for which both local exponents in the connection problem are
nonresonant. -/
def gaussConnectionParameterDomain : Set (ℂ × ℂ × ℂ) :=
  {p | (∀ n : ℤ, p.2.2 ≠ (n : ℂ)) ∧
    ∀ n : ℤ, p.2.2 - p.1 - p.2.1 ≠ (n : ℂ)}

/-- The integer lattice is closed in the complex plane. -/
private theorem gaussIntegerRange_isClosed : IsClosed gaussIntegerRange := by
  exact Complex.isometry_intCast.isClosedEmbedding.isClosed_range

/-- The nonresonant parameter domain is open. -/
theorem gaussConnectionParameterDomain_isOpen :
    IsOpen gaussConnectionParameterDomain := by
  have hEq : gaussConnectionParameterDomain =
      {p | p.2.2 ∉ gaussIntegerRange} ∩
        {p | p.2.2 - p.1 - p.2.1 ∉ gaussIntegerRange} := by
    ext p
    simp [gaussConnectionParameterDomain, gaussIntegerRange, eq_comm]
  exact hEq ▸ (gaussIntegerRange_isClosed.isOpen_compl.preimage
    (continuous_snd.comp continuous_snd)).inter (by
    apply gaussIntegerRange_isClosed.isOpen_compl.preimage
    fun_prop)

/-! Parameter regularity of the four connection-basis values at the common midpoint. -/

private def connectionFPlusParameters (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.1 - p.2.2 + 1, p.2.1 - p.2.2 + 1, 2 - p.2.2)

private def connectionGMinusParameters (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.1, p.2.1, 1 + p.1 + p.2.1 - p.2.2)

private def connectionGPlusParameters (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.2.2 - p.2.1, p.2.2 - p.1, 1 + p.2.2 - p.1 - p.2.1)

private theorem familyParameterValue_comp_differentiableAt
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (p : ℂ × ℂ × ℂ)
    (S : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ)
    (hS : S p ∈ gaussParameterPoleFreeDomain)
    (hSDiff : DifferentiableAt ℂ S p) (z : ℂ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (fun q => H (S q).1 (S q).2.1 (S q).2.2 z) p := by
  have hAt :=
    (IsGaussHypergeometricFamily.differentiableOn_params_unitDisk hH hz (S p) hS).differentiableAt
      (gaussParameterPoleFreeDomain_isOpen.mem_nhds hS)
  fun_prop

/-- The first zero-basis value at `1/2` varies holomorphically with the parameters on the
nonresonant connection domain. -/
theorem gaussFMinus_midpoint_differentiableAt_params
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ
      (fun q => gaussFMinus H q.1 q.2.1 q.2.2 (1 / 2 : ℂ)) p := by
  have h := familyParameterValue_comp_differentiableAt hH p id (by
      intro n hn
      apply hp.1 (-n)
      simpa using hn) (by fun_prop)
    (1 / 2 : ℂ) (by norm_num)
  assumption

/-- The second zero-basis value at `1/2` varies holomorphically with the parameters. -/
theorem gaussFPlus_midpoint_differentiableAt_params
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ
      (fun q => gaussFPlus H q.1 q.2.1 q.2.2 (1 / 2 : ℂ)) p := by
  have connectionFPlusParameters_mem : connectionFPlusParameters p ∈ gaussParameterPoleFreeDomain := by
    intro n hn
    exact (hp.1 (n + 2)) (by
      trans n + 2
      · dsimp [connectionFPlusParameters] at hn
        linear_combination -hn
      push_cast; ring)
  have hvalue := familyParameterValue_comp_differentiableAt hH p connectionFPlusParameters
    (connectionFPlusParameters_mem) (by fun_prop [connectionFPlusParameters]) (1 / 2 : ℂ) (by norm_num)
  refine DifferentiableAt.mul ?_ hvalue
  have hExponent : DifferentiableAt ℂ (1 - ·.2.2) p := by
    fun_prop
  exact hExponent.const_cpow (Or.inl (by norm_num))

/-- The first one-basis value at `1/2` varies holomorphically with the parameters. -/
theorem gaussGMinus_midpoint_differentiableAt_params
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ
      (fun q => gaussGMinus H q.1 q.2.1 q.2.2 (1 / 2 : ℂ)) p := by
  have connectionGMinusParameters_mem : connectionGMinusParameters p ∈ gaussParameterPoleFreeDomain := by
    intro n hn
    exact (hp.2 (n + 1)) (by
      trans n + 1
      · dsimp [connectionGMinusParameters] at hn
        linear_combination -hn
      push_cast; ring)
  norm_num [gaussGMinus, connectionGMinusParameters] at ⊢
  exact familyParameterValue_comp_differentiableAt hH p connectionGMinusParameters
    (connectionGMinusParameters_mem) (by fun_prop [connectionGMinusParameters]) (1 / 2 : ℂ) (by norm_num)

/-- The second one-basis value at `1/2` varies holomorphically with the parameters. -/
theorem gaussGPlus_midpoint_differentiableAt_params
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ
      (fun q => gaussGPlus H q.1 q.2.1 q.2.2 (1 / 2 : ℂ)) p := by
  have connectionGPlusParameters_mem : connectionGPlusParameters p ∈ gaussParameterPoleFreeDomain := by
    intro n hn
    let m := -((n : ℤ) + 1)
    apply (hp.2 m)
    calc
      p.2.2 - p.1 - p.2.1 = -(n + 1) := (by
        dsimp [connectionGPlusParameters] at hn
        linear_combination hn)
      _ = -((n + 1 : ℤ) : ℂ) := by push_cast; ring
      _ = (m : ℂ) := by simp [m, Int.cast_neg]
  have hvalue := familyParameterValue_comp_differentiableAt hH p connectionGPlusParameters
    (connectionGPlusParameters_mem) (by fun_prop [connectionGPlusParameters]) (1 / 2 : ℂ) (by norm_num)
  have hpower : DifferentiableAt ℂ
      (fun q => (1 / 2 : ℂ) ^ (q.2.2 - q.1 - q.2.1)) p := by
    refine DifferentiableAt.const_cpow ?_ (Or.inl (by norm_num))
    fun_prop
  have hprod := hpower.mul hvalue
  norm_num [gaussGPlus] at ⊢
  exact hprod

end DOZZ.Proofs
