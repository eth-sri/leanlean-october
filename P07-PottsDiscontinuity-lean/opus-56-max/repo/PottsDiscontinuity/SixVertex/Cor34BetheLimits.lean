module

public import Mathlib
public import PottsDiscontinuity.BetheAnsatz.Conventions
public import PottsDiscontinuity.BetheAnsatz.Scattering
public import PottsDiscontinuity.SixVertex.Cor34BetheBase
public import PottsDiscontinuity.SixVertex.Cor34BetheEigenvalue
public import PottsDiscontinuity.SixVertex.Cor34Cyclotomic
public import PottsDiscontinuity.SixVertex.InfinityValue

/-!
# Corollary 3.4: specialize the Bethe eigenvalue limit at the discrete base

This module identifies the generic continuous-family eigenvalue limits with the centered
cyclotomic products in (3.5), then evaluates them for the full range `r ≥ 0`.
-/

@[expose] public section

open Finset Complex Filter Topology
open PottsDiscontinuity.PerronFrobenius
open scoped BigOperators

namespace PottsDiscontinuity.SixVertex

/-- The centered base momenta have total momentum zero, so their phases multiply to one. -/
theorem cor34_base_z_product_eq_one {N n : ℕ} (hN : 0 < N) (hn : 2 * n ≤ N) :
    (∏ j : Fin n, BetheAnsatz.z (Bethe.discreteBaseSolution N n j)) = 1 := by
  rw [BetheAnsatz.prod_z_eq_exp_sum]
  have hsum := Bethe.sum_eq_zero_of_mem_R_n_sym (Bethe.discreteBaseSolution_mem_S_n hN hn).2.2
  simp_all

private theorem cor34_discreteIndex_ne_zero_of_even {n : ℕ} (hn : Even n) (j : Fin n) :
    Bethe.discreteBetheIndex n j ≠ 0 := by
  intro h
  have hnat : 2 * (j.val + 1) = n + 1 := by
    have hreal : 2 * (j.val + 1) = (n : ℝ) + 1 := by
      grind [Bethe.discreteBetheIndex]
    exact_mod_cast hreal
  grind

private theorem cor34_base_momentum_ne_zero_of_even {N n : ℕ}
    (hn : Even n) (hbound : 2 * n ≤ N) (j : Fin n) :
    Bethe.discreteBaseSolution N n j ≠ 0 := by
  have hnpos  := Nat.zero_lt_of_lt j.isLt
  have hlt : n < N := by omega
  simp_all [Nat.ne_of_gt, Bethe.discreteBaseSolution, cor34_discreteIndex_ne_zero_of_even]

/-- No even-parity base momentum is a zero root. -/
theorem cor34_base_z_ne_one_of_even {N n : ℕ} (hN : 0 < N) (hbound : 2 * n ≤ N)
    (hn : Even n) (j : Fin n) :
    BetheAnsatz.z (Bethe.discreteBaseSolution N n j) ≠ 1 := BetheAnsatz.z_ne_one ((Bethe.discreteBaseSolution_mem_S_n hN hbound).1 j)
    (cor34_base_momentum_ne_zero_of_even hn hbound j)

/-- The normalized even Bethe eigenvalue has the denominator form in (3.5), before
cyclotomic evaluation. -/
theorem cor34_normalizedRegularEigenvalue_base_limit {N n : ℕ}
    {p : ℝ → Fin n → ℝ} (hp : ContinuousAt p 0)
    (hp0 : p 0 = Bethe.discreteBaseSolution N n)
    (hN : 0 < N) (hbound : 2 * n ≤ N) (hn : Even n) :
    Tendsto (fun ε => cor34_normalizedRegularEigenvalue ε (p ε)) (𝓝 0)
      (𝓝 (2 / ∏ j : Fin n,
        (1 - BetheAnsatz.z (Bethe.discreteBaseSolution N n j)))) := by
  have hlim := cor34_normalizedRegularEigenvalue_tendsto hp
    (by simp_all [cor34_base_z_ne_one_of_even])
  have hprod := cor34_base_z_product_eq_one hN hbound
  have hsign : (-1 : ℂ) ^ n = 1 := by
    simp_all
  have hform :
      (∏ j : Fin n,
          BetheAnsatz.z (Bethe.discreteBaseSolution N n j) /
            (1 - BetheAnsatz.z (Bethe.discreteBaseSolution N n j))) +
        ∏ j : Fin n,
          (-1) /
            (1 - BetheAnsatz.z (Bethe.discreteBaseSolution N n j)) =
        2 / ∏ j : Fin n,
          (1 - BetheAnsatz.z (Bethe.discreteBaseSolution N n j)) := by
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
    grind [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_all

private theorem cor34_even_base_denominator_at_r_zero {N n : ℕ}
    (hnpos : 0 < n) (hn : Even n) (hN : N = 2 * n) :
    ∏ j : Fin n,
      (1 - BetheAnsatz.z (Bethe.discreteBaseSolution N n j)) = 2 := by
  classical
  have hnN : n < N := by omega
  let η : ℂ := cor34_halfRoot n
  let ζ : ℂ := η ^ 2
  let α : ℂ := η ^ (n + 1)
  have hηeq : η = Complex.exp (2 * Real.pi * Complex.I / (2 * n)) := by
    grind [cor34_halfRoot]
  have hηroot : IsPrimitiveRoot η (2 * n) := by
    rw [hηeq]
    convert Complex.isPrimitiveRoot_exp (2 * n) (by omega) using 1
    simp
  have hζroot : IsPrimitiveRoot ζ n := hηroot.pow (by omega) (by omega)
  have hηnroot : IsPrimitiveRoot (η ^ n) 2 :=
    hηroot.pow (by omega) (by omega)
  have hηn  := hηnroot.eq_neg_one_of_two_right
  have heval := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod hζroot   (by omega) (by
      calc
        (η ^ (n + 1)) ^ n = (η ^ n) ^ (n + 1) := by
          ring
        _ = (-1) ^ (n + 1) := by grind
        _ = -1 := by simp_all))
  have hprod : (∏ i ∈ Finset.range n, (1 - ζ ^ i * α)) = 2 := by
    norm_num [Polynomial.eval_prod] at heval ⊢
    exact heval.symm
  have hperiod : η ^ (2 * (n : ℤ)) = 1 := by
    convert hηroot.zpow_eq_one using 1; norm_cast
  have hphase (j : Fin n) :
      BetheAnsatz.z (Bethe.discreteBaseSolution N n j) = η ^ (n + 1 + 2 * j.val) := by
    have hNm : N - n = n := by omega
    calc
      BetheAnsatz.z _ =
          η ^ (2 * j.val + 1 - (n : ℤ)) := by
        grind [cor34_base_z_eq_halfRoot_zpow]
      _ = η ^ (2 * j.val + 1 - (n : ℤ)) * η ^ (2 * (n : ℤ)) := by
        grind
      _ = η ^ ((2 * j.val + 1 - n) + 2 * (n : ℤ)) :=
        by simp_all [zpow_add₀]
      _ = η ^ (n + 1 + 2 * j.val : ℤ) := by grind
      _ = η ^ (n + 1 + 2 * j.val) := by rfl
  grind [pow_mul, Fin.prod_univ_eq_prod_range]

private theorem cor34_halfRoot_primitive {m : ℕ} (hm : m ≠ 0) :
    IsPrimitiveRoot (cor34_halfRoot m) (2 * m) := by
  have hηeq : cor34_halfRoot m = Complex.exp (2 * Real.pi * Complex.I / (2 * m)) := by
    grind [cor34_halfRoot]
  rw [hηeq]
  convert Complex.isPrimitiveRoot_exp (2 * m) (by omega) using 1
  simp

/-- For even `n` and positive `r`, the normalized regular Bethe eigenvalue tends to the
cosine product, which is the Perron root of the limiting transfer block. -/
private theorem cor34_normalizedRegularEigenvalue_tendsto_pfRoot_positive {N n r : ℕ}
    {p : ℝ → Fin n → ℝ} (hp : ContinuousAt p 0)
    (hp0 : p 0 = Bethe.discreteBaseSolution N n)
    (hNpos : 0 < N) (hbound : 2 * n ≤ N) (hnpos : 0 < n)
    (hn : Even n) (hN : N = 2 * (n + r)) (hr : 0 < r) :
    Tendsto (fun ε => cor34_normalizedRegularEigenvalue ε (p ε)) (𝓝 0)
      (𝓝 (pfRoot (infinityBlock N n))) := by
  have hbase := cor34_normalizedRegularEigenvalue_base_limit hp hp0 hNpos hbound hn
  have hm : N - n = n + 2 * r := by omega
  let m : ℕ := n + 2 * r
  let η : ℂ := cor34_halfRoot m
  let k : ℕ := 2 * m + 1 - n
  have hmpos : 0 < m := by positivity
  have hηroot : IsPrimitiveRoot η (2 * m) := by
    grind [cor34_halfRoot_primitive]
  have hηne : η ≠ 0 := by
    grind [cor34_halfRoot, Complex.exp_ne_zero]
  have hperiod : η ^ (2 * (m : ℤ)) = 1 := by
    convert hηroot.zpow_eq_one using 1; norm_cast
  have heta : cor34_halfRoot (N - n) = η := by
    grind
  have hfactor (i : Fin n) :
      BetheAnsatz.z (Bethe.discreteBaseSolution N n i) = η ^ (k + 2 * i.val) := by
    rw [cor34_base_z_eq_halfRoot_zpow (by omega) i, heta]
    have hexp : (k + 2 * i.val) = (2 * m) +
        (2 * i.val + 1 - (n : ℤ)) := by
      omega
    calc
      η ^ (2 * i.val + 1 - (n : ℤ)) =
          η ^ ((2 * m) + (2 * i.val + 1 - (n : ℤ))) := by
            simp_all [zpow_add₀]
      _ = η ^ (k + 2 * i.val : ℤ) := by grind
      _ = η ^ (k + 2 * i.val) := by rfl
  have hden :
      (∏ i : Fin n, (1 - BetheAnsatz.z (Bethe.discreteBaseSolution N n i))) =
        ∏ i ∈ Finset.range n, (1 - η ^ (k + 2 * i)) := by
    grind [Fin.prod_univ_eq_prod_range]
  have hcyclo := cor34_cyclotomic_even_evaluation n r hn hr
  have hvalue :
      2 / ∏ i : Fin n,
          (1 - BetheAnsatz.z (Bethe.discreteBaseSolution N n i)) =
        (2 ^ r) * ∏ j ∈ Finset.range r,
          (1 + Real.cos
            (Real.pi * (2 * j + 1) / (n + 2 * r)) : ℂ) := by
    grind [cor34_halfRoot]
  simp_all [pfRoot_infinityBlock_value]

/-- For even `n` and nonnegative `r`, the normalized regular Bethe eigenvalue tends to the
cosine product, which is the Perron root of the limiting transfer block. -/
theorem cor34_normalizedRegularEigenvalue_tendsto_pfRoot {N n r : ℕ}
    {p : ℝ → Fin n → ℝ} (hp : ContinuousAt p 0)
    (hp0 : p 0 = Bethe.discreteBaseSolution N n)
    (hNpos : 0 < N) (hbound : 2 * n ≤ N) (hnpos : 0 < n)
    (hn : Even n) (hN : N = 2 * (n + r)) (hr : 0 ≤ r) :
    Tendsto (fun ε => cor34_normalizedRegularEigenvalue ε (p ε)) (𝓝 0)
      (𝓝 (pfRoot (infinityBlock N n))) := by
  by_cases hrpos : 0 < r
  · grind [cor34_normalizedRegularEigenvalue_tendsto_pfRoot_positive]
  have hrzero : r = 0 := by omega
  subst r
  have hden := cor34_even_base_denominator_at_r_zero hnpos hn (by assumption)
  have hbase := cor34_normalizedRegularEigenvalue_base_limit hp hp0 hNpos hbound hn
  simp_all [pfRoot_infinityBlock_value]

end PottsDiscontinuity.SixVertex
