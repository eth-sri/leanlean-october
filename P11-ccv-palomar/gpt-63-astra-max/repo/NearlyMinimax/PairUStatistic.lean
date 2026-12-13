module

public import NearlyMinimax.HolderTaylorBridge
public import NearlyMinimax.ObservationMoments

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section
open scoped Classical
namespace NearlyMinimax.PairUStatistic
set_option backward.isDefEq.respectTransparency false

def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2)

section
variable {n : ℕ} (f : Fin n × Fin n → ℝ)

theorem sum_orderedPairs :
    (∑ p ∈ orderedPairs n, f p) = ∑ i, ∑ j with j ≠ i, f (i, j) := by
  simp only [orderedPairs, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  grind

theorem orderedPairs_card (n : ℕ) : (orderedPairs n).card = n * (n - 1) := by
  have hfilter (i : Fin n) :
      Finset.univ.filter (fun j : Fin n => j ≠ i) = Finset.univ.erase i := by
    ext j
    simp
  have he := sum_orderedPairs (n := n) (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at he
  simp only [hfilter, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.sum_const, nsmul_eq_mul] at he
  exact_mod_cast he

theorem orderedPairs_first_count {i : Fin n} :
    (∑ p ∈ orderedPairs n, if p.1 = i then (1 : ℝ) else 0) = (n - 1 : ℕ) := by
  rw [sum_orderedPairs, Finset.sum_eq_single i]
  · have hfilter :
        Finset.univ.filter (fun k : Fin n => k ≠ i) = Finset.univ.erase i := by
      ext k
      simp
    simp [*]
  · intro j _ hji
    simp [hji]
  · simp

theorem sum_orderedPairs_swap :
    (∑ p ∈ orderedPairs n, f p.swap) = ∑ p ∈ orderedPairs n, f p := by
  apply Finset.sum_bij (fun p _ => p.swap)
  · intro p hp
    simpa only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.swap, ne_comm] using hp
  · intro a _ b _ hab
    exact Prod.swap_injective hab
  · intro b hb
    refine ⟨b.swap, ?_, by simp⟩
    simpa only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.swap, ne_comm] using hb
  simp

theorem orderedPairs_second_count (i : Fin n) :
    (∑ p ∈ orderedPairs n, if p.2 = i then (1 : ℝ) else 0) = (n - 1 : ℕ) :=
  (sum_orderedPairs_swap (fun p : Fin n × Fin n => if p.1 = i then (1 : ℝ) else 0)).trans
    (orderedPairs_first_count)

end

variable {n : ℕ} {p : Fin n × Fin n} (hp : p ∈ orderedPairs n)
include hp in
theorem orderedPairs_single_count :
    (∑ q ∈ orderedPairs n, if q = p then (1 : ℝ) else 0) = 1 := by
  simp [hp]

def overlapMajorant (p q : Fin n × Fin n) (A B : ℝ) : ℝ :=
  B * ((if q.1 = p.1 then 1 else 0) + (if q.2 = p.1 then 1 else 0) +
    (if q.1 = p.2 then 1 else 0) + (if q.2 = p.2 then 1 else 0)) +
  A * ((if q = p then 1 else 0) + (if q = p.swap then 1 else 0))

include hp

end NearlyMinimax.PairUStatistic
end

section
/-! Order-two kernel estimates for genuine independent observations. -/

open scoped Classical
namespace NearlyMinimax.PairUStatistic
set_option backward.isDefEq.respectTransparency false

variable {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {ν : Measure Ω} {μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem integral_comp_measurePreserving {f : Ω → E}
    (hf : MeasurePreserving f ν μ) {g : E → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂ν) = ∫ y, g y ∂μ := by
  rw [← hf.map_eq]
  exact (integral_map hf.aemeasurable hg.aestronglyMeasurable).symm

omit [IsProbabilityMeasure μ] in
theorem pair_measurePreserving {X : ι → Ω → E}
    (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν μ)
    {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun x => (X i x, X j x)) ν (μ.prod μ) := by
  refine ⟨(hX i).measurable.prodMk (hX j).measurable, ?_⟩
  rw [(hind.indepFun hij).map_prod_eq_prod_map_map (hX i).aemeasurable
    (hX j).aemeasurable, (hX i).map_eq, (hX j).map_eq]

section
variable {X : ι → Ω → E} (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν μ)
  {K : E × E → ℝ} (hmK : Measurable K) (hK : MemLp K 2 (μ.prod μ))
  (hsym : ∀ x y, K (x, y) = K (y, x)) {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
  (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
include hind hX hij hik hjk

omit hik hjk
include hK

theorem kernel_pair_memLp : MemLp (fun x => K (X i x, X j x)) 2 ν :=
  hK.comp_measurePreserving (pair_measurePreserving hind hX hij)

omit hK hij

theorem kernel_pair_integral
    (hK : Measurable K) {i j : ι} (hij : i ≠ j) :
    (∫ x, K (X i x, X j x) ∂ν) = ∫ z, K z ∂μ.prod μ :=
  integral_comp_measurePreserving (pair_measurePreserving hind hX hij) hK

omit hind hX
include hK

theorem shared_product_integrable :
    Integrable (fun z : (E × E) × E => K z.1 * K (z.1.1, z.2))
      ((μ.prod μ).prod μ) := by
  have hm : MeasurePreserving (fun z : (E × E) × E => (z.1.1, z.2))
      ((μ.prod μ).prod μ) (μ.prod μ) :=
    measurePreserving_fst.prod (MeasurePreserving.id μ)
  exact (hK.comp_measurePreserving measurePreserving_fst).integrable_mul (hK.comp_measurePreserving hm)

def rowIntegral (K : E × E → ℝ) (x : E) : ℝ := ∫ y, K (x, y) ∂μ

theorem row_product_integrable :
    Integrable (fun z : E × E => K z * rowIntegral (μ := μ) K z.1) (μ.prod μ) := by
  simpa only [integral_const_mul, rowIntegral] using (shared_product_integrable hK).integral_prod_left

theorem rowIntegral_sq_integrable :
    Integrable (fun x => rowIntegral (μ := μ) K x ^ 2) μ := by
  simpa only [integral_mul_const, rowIntegral, pow_two] using (row_product_integrable hK).integral_prod_left

include hind hX hmK hij hik hjk

theorem kernel_shared_product_integral :
    (∫ x, K (X i x, X j x) * K (X i x, X k x) ∂ν) =
      ∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ := by
  exact (integral_comp_measurePreserving
    (show MeasurePreserving (fun x => ((X i x, X j x), X k x)) ν ((μ.prod μ).prod μ) by
      refine ⟨((hX i).measurable.prodMk (hX j).measurable).prodMk (hX k).measurable, ?_⟩
      rw [(hind.indepFun_prodMk (fun i => (hX i).measurable) i j k hik hjk).map_prod_eq_prod_map_map
          ((hX i).aemeasurable.prodMk (hX j).aemeasurable) (hX k).aemeasurable,
        (pair_measurePreserving hind hX hij).map_eq, (hX k).map_eq])
          ((hmK.comp measurable_fst).mul (hmK.comp (measurable_fst.fst.prodMk measurable_snd)))).trans
    (show (∫ z : (E × E) × E, K z.1 * K (z.1.1, z.2) ∂(μ.prod μ).prod μ) =
      ∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ by
      rw [integral_prod _ (shared_product_integrable hK)]
      simp only [integral_const_mul]
      change (∫ z : E × E, K z * rowIntegral (μ := μ) K z.1 ∂μ.prod μ) = _
      rw [integral_prod _ (row_product_integrable hK)]
      simp only [integral_mul_const, rowIntegral, pow_two])

omit hK
include hkl hil

/-- Ordered-pair U-statistic with its actual finite sample normalization. -/
def pairAverage (n : ℕ) (K : E × E → ℝ) (x : Fin n → E) : ℝ :=
  ((n : ℝ) * (n - 1 : ℕ))⁻¹ * ∑ i, ∑ j with j ≠ i, K (x i, x j)

omit hkl hik hil hjk

theorem kernel_pair_sq_integral :
    (∫ x, K (X i x, X j x) ^ 2 ∂ν) = ∫ z, K z ^ 2 ∂μ.prod μ :=
  kernel_pair_integral hind hX (hmK.pow_const 2) hij

include hK hsym hkl

/-- Exact overlap classification for a symmetric kernel. -/
theorem kernel_pair_product_classification :
    (∫ x, K (X i x, X j x) * K (X k x, X l x) ∂ν) =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then ∫ z, K z ^ 2 ∂μ.prod μ
      else if i = k ∨ i = l ∨ j = k ∨ j = l then
        ∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ else (∫ z, K z ∂μ.prod μ) ^ 2 := by
  classical
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l
      simpa only [true_and, true_or, or_true, ite_true, pow_two] using
        kernel_pair_sq_integral hind hX hmK hij
    · simp only [true_and, hjl, and_false, Ne.symm hij, false_or, ite_false, true_or, ite_true]
      exact kernel_shared_product_integral hind hX hmK hK hij hkl hjl
  · by_cases hil : i = l
    · subst l
      by_cases hjk : j = k
      · subst k
        have he : (fun x => K (X i x, X j x) * K (X j x, X i x)) =
            (fun x => K (X i x, X j x) ^ 2) := by
          grind
        rw [he]
        simp only [and_true, or_true, ite_true]
        exact kernel_pair_sq_integral hind hX hmK hij
      · simp only [hik, false_and, true_and, hjk, or_false, ite_false, true_or,
          false_or, ite_true]
        simp [*]
        exact kernel_shared_product_integral hind hX hmK hK hij hik hjk
    · by_cases hjk : j = k
      · subst k
        have he : (fun x => K (X i x, X j x) * K (X j x, X l x)) =
            (fun x => K (X j x, X i x) * K (X j x, X l x)) := by
          simp [*]
        rw [he]
        simp only [hik, false_and, hil, false_or, true_or, ite_false, ite_true]
        exact kernel_shared_product_integral hind hX hmK hK (Ne.symm hij) hkl hil
      · by_cases hjl : j = l
        · subst l
          have he : (fun x => K (X i x, X j x) * K (X k x, X j x)) =
              (fun x => K (X j x, X i x) * K (X j x, X k x)) := by
            simp [*]
          rw [he]
          simp only [hik, false_and, hil, hjk, false_or, false_and, ite_false,
            or_true, ite_true]
          exact kernel_shared_product_integral hind hX hmK hK (Ne.symm hij)
            (Ne.symm hkl) hik
        · simp only [hik, hil, hjk, hjl, false_and, false_or, ite_false]
          have he := ((hind.indepFun_prodMk_prodMk (fun i => (hX i).measurable)
              i j k l hik hil hjk hjl).comp hmK hmK).integral_fun_mul_eq_mul_integral
            (hmK.comp ((hX i).measurable.prodMk (hX j).measurable)).aestronglyMeasurable
            (hmK.comp ((hX k).measurable.prodMk (hX l).measurable)).aestronglyMeasurable
          simp only [Function.comp_def] at he
          rw [he, kernel_pair_integral hind hX hmK hij, kernel_pair_integral hind hX hmK hkl,
            pow_two]

end

theorem pairAverage_eq_orderedPairs {n : ℕ} (K : E × E → ℝ) (x : Fin n → E) :
    pairAverage n K x =
      ((n : ℝ) * (n - 1 : ℕ))⁻¹ * ∑ p ∈ orderedPairs n, K (x p.1, x p.2) := by
  rw [pairAverage, sum_orderedPairs]

section
variable {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → E} (hind : iIndepFun X ν)
  (hX : ∀ i, MeasurePreserving (X i) ν μ) {K : E × E → ℝ} (hmK : Measurable K)
  (hK : MemLp K 2 (μ.prod μ)) (hsym : ∀ x y, K (x, y) = K (y, x))
include hind hX hK

theorem pairAverage_memLp_two :
    MemLp (fun x => pairAverage n K (fun i => X i x)) 2 ν := by
  simp only [pairAverage_eq_orderedPairs]
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro p hp
  exact kernel_pair_memLp hind hX hK (Finset.mem_filter.mp hp).2

include hn hmK

theorem pairAverage_integral :
    (∫ x, pairAverage n K (fun i => X i x) ∂ν) = ∫ z, K z ∂μ.prod μ := by
  simp only [pairAverage_eq_orderedPairs]
  rw [integral_const_mul, integral_finsetSum]
  · have he : (∑ p ∈ orderedPairs n, ∫ x, K (X p.1 x, X p.2 x) ∂ν) =
        ∑ _p ∈ orderedPairs n, ∫ z, K z ∂μ.prod μ := by
      apply Finset.sum_congr rfl
      intro p hp
      exact kernel_pair_integral hind hX hmK (Finset.mem_filter.mp hp).2
    rw [he, Finset.sum_const, orderedPairs_card, nsmul_eq_mul, Nat.cast_mul]
    refine inv_mul_cancel_left₀ ?_ _
    have hmp : 0 < n - 1 := by omega
    positivity
  · intro p hp
    exact (kernel_pair_memLp hind hX hK (Finset.mem_filter.mp hp).2).integrable (by norm_num)

include hsym

/-- The order-two localized variance bound, valid for unbounded L² kernels.
The four shared slots cost the row energy; the two equal unordered pairs
cost the full kernel energy. -/
theorem pairAverage_variance_le :
    variance (fun x => pairAverage n K (fun i => X i x)) ν ≤
      4 / (n : ℝ) * (∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ) +
      2 / ((n : ℝ) * (n - 1 : ℕ)) * (∫ z, K z ^ 2 ∂μ.prod μ) := by
  let A := ∫ z, K z ^ 2 ∂μ.prod μ
  let B := ∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ
  let Y : (Fin n × Fin n) → Ω → ℝ := fun p x => K (X p.1 x, X p.2 x)
  have hY : ∀ p ∈ orderedPairs n, MemLp (Y p) 2 ν := fun p hp =>
    kernel_pair_memLp hind hX hK (Finset.mem_filter.mp hp).2
  have hsum : (∑ p ∈ orderedPairs n, ∑ q ∈ orderedPairs n,
      covariance (Y p) (Y q) ν) ≤
      (n : ℝ) * (n - 1 : ℕ) * (4 * (n - 1 : ℕ) * B + 2 * A) := by
    calc
      _ ≤ ∑ p ∈ orderedPairs n, ∑ q ∈ orderedPairs n,
          overlapMajorant p q A B := by
        apply Finset.sum_le_sum
        intro p hp
        apply Finset.sum_le_sum
        intro q hq
        have kernel_pair_covariance_le :
            covariance (fun x => K (X p.1 x, X p.2 x)) (fun x => K (X q.1 x, X q.2 x)) ν ≤
              (∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ) *
                ((if q.1 = p.1 then 1 else 0) + (if q.2 = p.1 then 1 else 0) +
                  (if q.1 = p.2 then 1 else 0) + (if q.2 = p.2 then 1 else 0)) +
              (∫ z, K z ^ 2 ∂μ.prod μ) *
                ((if (q.1, q.2) = (p.1, p.2) then 1 else 0) + (if (q.1, q.2) = (p.2, p.1) then 1 else 0)) := by
          have hij := (Finset.mem_filter.mp hp).2
          have hkl := (Finset.mem_filter.mp hq).2
          have hB : 0 ≤ ∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
          rw [covariance_eq_sub (kernel_pair_memLp hind hX hK hij)
            (kernel_pair_memLp hind hX hK hkl)]
          simp only [Pi.mul_apply]
          rw [kernel_pair_integral hind hX hmK hij, kernel_pair_integral hind hX hmK hkl,
            ← pow_two, kernel_pair_product_classification hind hX hmK hK hsym hij hkl]
          by_cases hik : p.1 = q.1 <;> by_cases hil : p.1 = q.2 <;>
            by_cases hjk : p.2 = q.1 <;> by_cases hjl : p.2 = q.2 <;>
            subst_vars <;>
            simp_all only [Prod.mk.injEq, ne_eq, eq_comm, not_true_eq_false, eq_self_iff_true,
              true_and, and_true, or_true, true_or, false_and, and_false, false_or, or_false,
              ite_true, ite_false, zero_add, add_zero, mul_zero, mul_one, sub_self] <;> nlinarith
        simpa only [Y, overlapMajorant, A, B, Prod.mk.eta, Prod.swap] using
          kernel_pair_covariance_le
      _ = ∑ _p ∈ orderedPairs n, (4 * (n - 1 : ℕ) * B + 2 * A) := Finset.sum_congr rfl (fun p hp => by
        have hps : p.swap ∈ orderedPairs n := by
          simpa only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and,
            Prod.swap, ne_comm] using hp
        simp only [overlapMajorant, Finset.sum_add_distrib, ← Finset.mul_sum,
          orderedPairs_first_count, orderedPairs_second_count,
          orderedPairs_single_count hp, orderedPairs_single_count hps]
        ring)
      _ = _ := by
        simp only [Finset.sum_const, orderedPairs_card, nsmul_eq_mul, Nat.cast_mul]
  simp only [pairAverage_eq_orderedPairs]
  rw [variance_const_mul, variance_fun_sum' hY]
  apply LE.le.trans_eq (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  have hm0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  grind

/-- Mean-squared fluctuation form used by the ratio estimators. -/
theorem pairAverage_centered_sq_le :
    (∫ x, (pairAverage n K (fun i => X i x) - ∫ z, K z ∂μ.prod μ) ^ 2 ∂ν) ≤
      4 / (n : ℝ) * (∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ) +
      2 / ((n : ℝ) * (n - 1 : ℕ)) * (∫ z, K z ^ 2 ∂μ.prod μ) := by
  have hv := pairAverage_variance_le hn hind hX hmK hK hsym
  rw [variance_eq_integral (pairAverage_memLp_two hind hX hK).aemeasurable,
    pairAverage_integral hn hind hX hmK hK] at hv
  order

end

theorem pairAverage_measurable {n : ℕ} {K : E × E → ℝ} (hmK : Measurable K) :
    Measurable (pairAverage n K) := by
  unfold pairAverage
  fun_prop

end NearlyMinimax.PairUStatistic
end

section
/-!
Finite partition form of (U7-mass), and actual product-measure integrals
underlying scalar factorial lifts.  The partition arguments expose the cell
probabilities and volumes, rather than postulating a bound on pair mass.
-/

namespace NearlyMinimax

variable {ι : Type*} [Fintype ι] (p : ι → ℝ)

/-- Pair mass of an equal-volume partition with `K` cells. -/
def partitionPairMass : ℝ :=
  (Fintype.card ι : ℝ) * ∑ i, p i ^ 2

end NearlyMinimax
end

section
/-! Actual regular-grid geometry and design masses for the elementary
same-cell pair-difference estimator. Bounds use the original model density
cap and Hölder regularity, rather than assumed collision probabilities. -/

namespace NearlyMinimax

section
variable {d : ℕ} (C : ModelConstants d)

def elementarySmoothness : ℝ := min C.smoothness 1

theorem elementarySmoothness_pos :
    0 < elementarySmoothness C := lt_min C.smoothness_pos (by norm_num)

end

variable {d : ℕ} {C : ModelConstants d} (θ : RegressionParameter d) (hθ : Admissible C θ)
  {k : ℕ} (hk : 0 < k) (c : Fin d → Fin k) {x y : Covariate d} (hx : x ∈ unitCube d)
  (hy : y ∈ unitCube d) (hcell : regularGridCell hk x = regularGridCell hk y)
  (i : Fin d)
include hx

theorem regular_grid_cell_corner_le :
    regularGridCorner k (regularGridCell hk x) i ≤ x i :=
  by
    let x := x i
    have hkr : 0 < (k : ℝ) := by positivity
    have hfloor := Nat.floor_le (mul_nonneg hkr.le (hx i).1)
    have hmin : ((min ⌊(k : ℝ) * x⌋₊ (k - 1) : ℕ) : ℝ) ≤ ⌊(k : ℝ) * x⌋₊ := by
      bound
    apply (div_le_iff₀ hkr).2
    change ((min ⌊(k : ℝ) * x⌋₊ (k - 1) : ℕ) : ℝ) ≤ x * k
    nlinarith

include hy hcell

variable {hk}

theorem regular_grid_same_cell_radius :
    |x i - y i| ≤ 1 / k := by
  have hx' := regular_grid_cell_radius hk hx i
  have hy' := regular_grid_cell_radius hk hy i
  have hxlo := regular_grid_cell_corner_le hk hx i
  have hylo := regular_grid_cell_corner_le hk hy i
  grind

include hθ

theorem regular_grid_same_cell_regression_difference :
    |θ.regression x - θ.regression y| ≤
      (2 * ((d : ℝ) + 1) * C.holderBound) *
        (Real.sqrt (d : ℝ) * (1 / k)) ^ elementarySmoothness C := by
  have admissible_regression_spatial_modulus :
      |θ.regression x - θ.regression y| ≤
        (2 * ((d : ℝ) + 1) * C.holderBound) *
          euclideanNorm (x - y) ^ elementarySmoothness C := by
    rcases hθ with ⟨_, _, _, _, ⟨F, hcube, hreg, hNorm⟩, _, _, _⟩
    have hm := RoughRegime.Model.holderBall_spatial_modulus
      C.smoothness (2 * C.holderBound)
      (mul_nonneg (by norm_num) C.holderBound_pos.le)
      (euclideanExtension_mem_holderBall C F hreg hNorm)
      (euclideanPoint x) (euclideanPoint y) hx hy
    have hdiff : euclideanPoint x - euclideanPoint y = euclideanPoint (x - y) :=
      ((euclideanCoordinates d).symm.map_sub x y).symm
    rw [hdiff, euclideanPoint_norm] at hm
    simp only [euclideanExtension, Function.comp_apply, euclideanCoordinates_point,
      hcube x hx, hcube y hy] at hm
    unfold elementarySmoothness
    linarith
  apply admissible_regression_spatial_modulus.trans
  apply mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by unfold euclideanNorm; positivity)
      (euclideanNorm_le_coordinate_radius
        (by positivity) (regular_grid_same_cell_radius hx hy hcell))
      (elementarySmoothness_pos C).le)
  exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) C.holderBound_pos.le

variable (hk)

/-- The probability of each explicit regular-grid label under the actual
admissible design law. -/
def regularGridProbability : ℝ :=
  (designLaw θ).real ((regularGridCell hk) ⁻¹' {c})

omit hθ hx hy hcell

variable {θ}

theorem regularGridProbability_nonneg :
    0 ≤ regularGridProbability θ hk c := measureReal_nonneg

include hθ

theorem regularGridProbability_sum :
    ∑ c, regularGridProbability θ hk c = 1 := by
  letI := designLaw_isProbability C θ hθ
  unfold regularGridProbability
  simpa using sum_measureReal_preimage_singleton (μ := designLaw θ)
      (Finset.univ : Finset (Fin d → Fin k))
      (fun c hc => measurableSet_singleton c |>.preimage (regular_grid_cell_measurable hk))

/-- The original density cap gives domination by scaled cube volume. -/
theorem admissible_designLaw_le_cubeVolume :
    designLaw θ ≤ ENNReal.ofReal C.densityUpper • cubeVolume d := by
  unfold designLaw
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [hθ.2.2.1] with x hx
  bound

omit hθ in
/-- Each cell fiber, restricted to the cube, lies in a closed coordinate
box of side `1/k`. The right-boundary convention preserves this bound. -/
theorem regular_grid_fiber_volume_le :
    cubeVolume d ((regularGridCell hk) ⁻¹' {c}) ≤ ENNReal.ofReal (1 / (k : ℝ)) ^ d := by
  rw [cubeVolume, Measure.restrict_apply
    ((measurableSet_singleton c).preimage (regular_grid_cell_measurable hk))]
  let a := fun i => regularGridCorner k c i
  let b := fun i => regularGridCorner k c i + 1 / k
  have hsub : (regularGridCell hk) ⁻¹' {c} ∩ unitCube d ⊆ Icc a b := by
    intro x hx
    have hcell : regularGridCell hk x = c := hx.1
    constructor
    · intro i
      simpa only [hcell] using regular_grid_cell_corner_le hk hx.2 i
    · intro i
      have hi := (abs_le.mp (by
          simpa only [hcell] using regular_grid_cell_radius hk hx.2 i)).2
      dsimp [b]
      linarith
  apply (measure_mono hsub).trans_eq
  rw [Real.volume_Icc_pi]
  have hside (i : Fin d) : b i - a i = 1 / (k : ℝ) := by dsimp [a, b]; ring
  simp [*]

/-- A genuine uniform upper bound for every grid cell probability. -/
theorem regularGridProbability_le :
    regularGridProbability θ hk c ≤ C.densityUpper * (1 / (k : ℝ)) ^ d := by
  letI := designLaw_isProbability C θ hθ
  have hdom := Measure.le_iff.1 (admissible_designLaw_le_cubeVolume hθ)
    ((regularGridCell hk) ⁻¹' {c})
    ((measurableSet_singleton c).preimage (regular_grid_cell_measurable hk))
  rw [Measure.smul_apply, smul_eq_mul] at hdom
  have hcap : (designLaw θ) ((regularGridCell hk) ⁻¹' {c}) ≤
      ENNReal.ofReal C.densityUpper * ENNReal.ofReal (1 / (k : ℝ)) ^ d := by
    apply hdom.trans
    gcongr
    exact regular_grid_fiber_volume_le hk c
  have hu : 0 ≤ C.densityUpper := (by linarith [C.one_lt_densityUpper])
  apply (ENNReal.toReal_mono (by finiteness) hcap).trans_eq
  simp [*]

theorem regularGridProbability_cap :
    regularGridProbability θ hk c ≤ C.densityUpper / (k : ℝ) ^ d := by
  convert regularGridProbability_le hθ hk c using 1 <;> rw [div_pow, one_pow] <;> ring

end NearlyMinimax
end

section
/-! Exact collision moments for genuine finite measurable partitions of a
probability space, specialized to the original regular-grid design law. -/

namespace NearlyMinimax
attribute [local instance] Classical.propDecidable

section Partition
variable {X B : Type*} [MeasurableSpace X] [Fintype B] [MeasurableSpace B]
  [MeasurableSingletonClass B] [MeasurableEq B]
  (μ : Measure X) [IsProbabilityMeasure μ] (label : X → B) (hlabel : Measurable label)
include hlabel

theorem finite_label_integral (g : B → ℝ) :
    (∫ x, g (label x) ∂μ) = ∑ c, μ.real (label ⁻¹' {c}) * g c := by
  rw [← integral_map (μ := μ) hlabel.aemeasurable
    (measurable_of_countable g).aestronglyMeasurable, integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro c hc
  rw [measureReal_def, Measure.map_apply hlabel (measurableSet_singleton c)]
  rfl

def sameLabelKernel (z : X × X) : ℝ := if label z.1 = label z.2 then 1 else 0

variable {label}

theorem sameLabelKernel_measurable : Measurable (sameLabelKernel label) :=
  Measurable.ite (measurableSet_eq_fun (hlabel.comp measurable_fst) (hlabel.comp measurable_snd))
    measurable_const measurable_const

theorem sameLabelKernel_memLp : MemLp (sameLabelKernel label) 2 (μ.prod μ) := by
  apply MemLp.of_bound (sameLabelKernel_measurable hlabel).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro z
  unfold sameLabelKernel
  split_ifs <;> norm_num

theorem sameLabelKernel_symmetric (z : X × X) :
    sameLabelKernel label z.swap = sameLabelKernel label z := by
  simp only [sameLabelKernel, Prod.fst_swap, Prod.snd_swap, eq_comm]

variable {μ}

theorem sameLabelKernel_row (x : X) :
    (∫ y, sameLabelKernel label (x, y) ∂μ) = μ.real (label ⁻¹' {label x}) := by
  have he : (fun y => sameLabelKernel label (x, y)) =
      (label ⁻¹' {label x}).indicator (fun _ => (1 : ℝ)) := by
    funext y
    simp [sameLabelKernel, Set.indicator, eq_comm]
  rw [he, integral_indicator ((measurableSet_singleton _).preimage hlabel)]
  simp

theorem sameLabelKernel_integral :
    (∫ z, sameLabelKernel label z ∂μ.prod μ) = ∑ c, μ.real (label ⁻¹' {c}) ^ 2 := by
  rw [integral_prod _ ((sameLabelKernel_memLp μ hlabel).integrable (by norm_num))]
  simp_rw [sameLabelKernel_row hlabel]
  rw [finite_label_integral μ label hlabel (fun c => μ.real (label ⁻¹' {c}))]
  ring

theorem sameLabelKernel_square_integral :
    (∫ z, (sameLabelKernel label z) ^ 2 ∂μ.prod μ) = ∑ c, μ.real (label ⁻¹' {c}) ^ 2 := by
  have he : (fun z => (sameLabelKernel label z) ^ 2) = sameLabelKernel label := by
    funext z
    unfold sameLabelKernel
    split_ifs <;> norm_num
  rw [he, sameLabelKernel_integral hlabel]

theorem sameLabelKernel_row_square_integral :
    (∫ x, (∫ y, sameLabelKernel label (x, y) ∂μ) ^ 2 ∂μ) =
      ∑ c, μ.real (label ⁻¹' {c}) ^ 3 := by
  simp_rw [sameLabelKernel_row hlabel]
  rw [finite_label_integral μ label hlabel (fun c => μ.real (label ⁻¹' {c}) ^ 2)]
  ring

end Partition

section
variable {B : Type*} [Fintype B] {p : B → ℝ} {cap : ℝ} (hp : ∀ c, 0 ≤ p c)
  (hsum : ∑ c, p c = 1) (hcap : ∀ c, p c ≤ cap)
include hp hsum hcap

theorem finite_probability_second_moment_le : ∑ c, p c ^ 2 ≤ cap := by
  trans ∑ c, cap * p c
  · apply Finset.sum_le_sum
    intro c hc
    nlinarith [mul_le_mul_of_nonneg_right (hcap c) (hp c)]
  rw [← Finset.mul_sum, hsum, mul_one]

theorem finite_probability_third_moment_le
    (hc : 0 ≤ cap) : ∑ c, p c ^ 3 ≤ cap ^ 2 := by
  refine le_trans ?_ <| LE.le.trans_eq
    (mul_le_mul_of_nonneg_left
      (finite_probability_second_moment_le hp hsum hcap) hc)
    ?_
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hmem
    nlinarith [mul_le_mul_of_nonneg_right (hcap c) (sq_nonneg (p c))]
  · ring

end

variable {d : ℕ} {C : ModelConstants d} (θ : RegressionParameter d) (hθ : Admissible C θ)
  {k : ℕ} (hk : 0 < k)

def regularGridCollisionMass : ℝ :=
  ∑ c, regularGridProbability θ hk c ^ 2

include hθ

variable {θ}

theorem regularGridCollisionMass_lower :
    1 / (k : ℝ) ^ d ≤ regularGridCollisionMass θ hk := by
  have hmass : 1 ≤ partitionPairMass (regularGridProbability θ hk) := by
    simpa [partitionPairMass, (regularGridProbability_sum hθ hk)] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := (regularGridProbability θ hk))
  simp only [partitionPairMass, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hmass
  refine (div_le_iff₀ (pow_pos ?_ d)).2 (by simpa only [mul_comm, regularGridCollisionMass] using hmass)
  positivity

theorem regularGridCollisionMass_upper :
    regularGridCollisionMass θ hk ≤ C.densityUpper / (k : ℝ) ^ d :=
  finite_probability_second_moment_le (regularGridProbability_nonneg hk)
    (regularGridProbability_sum hθ hk) (regularGridProbability_cap hθ hk)

theorem regularGridCollisionRowEnergy_upper :
    (∑ c, regularGridProbability θ hk c ^ 3) ≤
      (C.densityUpper / (k : ℝ) ^ d) ^ 2 := by
  apply finite_probability_third_moment_le (regularGridProbability_nonneg hk)
    (regularGridProbability_sum hθ hk) (regularGridProbability_cap hθ hk)
  exact div_nonneg (by linarith [C.one_lt_densityUpper]) (pow_nonneg (Nat.cast_nonneg k) d)

end NearlyMinimax
end

section
/-! The actual weighted same-cell design-pair measure. -/

namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false

section Partition
variable {X I : Type*} [MeasurableSpace X] [Fintype I] [MeasurableSpace I]
  [MeasurableSingletonClass I] [MeasurableEq I]
variable (μ : Measure X) [IsProbabilityMeasure μ] (label : X → I)

def partitionPairMeasure (weight : ℝ) : Measure (X × X) :=
  ENNReal.ofReal weight • (μ.prod μ).restrict {z | label z.1 = label z.2}

instance partitionPairMeasure_isFinite (weight : ℝ) :
    IsFiniteMeasure (partitionPairMeasure μ label weight) := by
  unfold partitionPairMeasure
  exact ((μ.prod μ).restrict {z | label z.1 = label z.2}).smul_finite ENNReal.ofReal_ne_top

variable (hlabel : Measurable label) {weight : ℝ} (hw : 0 ≤ weight)
include hlabel hw

variable {label}

theorem partitionPairMeasure_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X × X → E) :
    (∫ z, f z ∂partitionPairMeasure μ label weight) =
      weight • ∫ z, sameLabelKernel label z • f z ∂μ.prod μ := by
  have hC : MeasurableSet {z : X × X | label z.1 = label z.2} :=
    measurableSet_eq_fun (hlabel.comp measurable_fst) (hlabel.comp measurable_snd)
  have he : (fun z : X × X => sameLabelKernel label z • f z) =
      {z : X × X | label z.1 = label z.2}.indicator f := by
    funext z
    by_cases hz : label z.1 = label z.2
    · simp [sameLabelKernel, Set.indicator_apply, hz]
    · simp [sameLabelKernel, Set.indicator_apply, hz]
  rw [partitionPairMeasure, integral_smul_measure, ENNReal.toReal_ofReal hw, he,
    integral_indicator hC]

theorem partitionPairMeasure_real_univ :
    (partitionPairMeasure μ label weight).real univ =
      weight * ∑ i : I, μ.real (label ⁻¹' {i}) ^ 2 := by
  have hi := partitionPairMeasure_integral μ hlabel hw (fun _ => (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one] at hi
  rwa [sameLabelKernel_integral hlabel] at hi

end Partition

variable {d : ℕ} {C : ModelConstants d} (θ : RegressionParameter d) (hθ : Admissible C θ)
  (k : ℕ) (hk : 0 < k)

def regularPairDesignMeasure :
    Measure (Covariate d × Covariate d) :=
  ENNReal.ofReal ((k : ℝ) ^ d) • ((designLaw θ).prod (designLaw θ)).restrict
    {z | regularGridCell hk z.1 = regularGridCell hk z.2}

include hθ

variable {k}

theorem regularPairDesignMeasure_isFinite :
    IsFiniteMeasure (regularPairDesignMeasure θ k hk) := by
  let := designLaw_isProbability C θ hθ
  change IsFiniteMeasure (partitionPairMeasure (designLaw θ) (regularGridCell hk) ((k : ℝ) ^ d))
  infer_instance

theorem regularPairDesignMeasure_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Covariate d × Covariate d → E) :
    (∫ z, f z ∂regularPairDesignMeasure θ k hk) =
      (k : ℝ) ^ d • ∫ z, sameLabelKernel (regularGridCell hk) z • f z
        ∂(designLaw θ).prod (designLaw θ) := by
  let := designLaw_isProbability C θ hθ
  exact partitionPairMeasure_integral (designLaw θ)
    (regular_grid_cell_measurable hk) (pow_nonneg (Nat.cast_nonneg k) d) f

theorem regularPairDesignMeasure_mass_bounds :
    1 ≤ (regularPairDesignMeasure θ k hk).real univ ∧
      (regularPairDesignMeasure θ k hk).real univ ≤ C.densityUpper := by
  have regularPairDesignMeasure_mass :
      (regularPairDesignMeasure θ k hk).real univ =
        (k : ℝ) ^ d * regularGridCollisionMass θ hk := by
    let := designLaw_isProbability C θ hθ
    exact partitionPairMeasure_real_univ (designLaw θ)
      (regular_grid_cell_measurable hk) (pow_nonneg (Nat.cast_nonneg k) d)
  rw [regularPairDesignMeasure_mass]
  have hkp : 0 < (k : ℝ) ^ d := pow_pos (by positivity) d
  constructor
  · have h := mul_le_mul_of_nonneg_left (regularGridCollisionMass_lower hθ hk) hkp.le
    grind
  · simpa [hkp.ne', mul_comm, mul_div_cancel₀] using mul_le_mul_of_nonneg_left (regularGridCollisionMass_upper hθ hk) hkp.le

end NearlyMinimax
end

section
/-! Actual marginal localization of the weighted design-pair measure. -/

namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false

theorem partitionPairMeasure_fst_le {X I : Type*}
    [MeasurableSpace X] [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableEq I]
    {μ : Measure X} [IsProbabilityMeasure μ] {label : X → I} (hlabel : Measurable label)
    {weight cap : ℝ} (hw : 0 ≤ weight) (hcap : 0 ≤ cap)
    (hmass : ∀ i, μ.real (label ⁻¹' {i}) ≤ cap) :
    (partitionPairMeasure μ label weight).map Prod.fst ≤ ENNReal.ofReal (weight * cap) • μ := by
  apply Measure.le_iff.2
  intro A hA
  have hC : MeasurableSet {z : X × X | label z.1 = label z.2} :=
    measurableSet_eq_fun (hlabel.comp measurable_fst) (hlabel.comp measurable_snd)
  rw [Measure.map_apply measurable_fst hA, partitionPairMeasure,
    Measure.smul_apply, Measure.restrict_apply (measurable_fst hA),
    Measure.prod_apply ((measurable_fst hA).inter hC), Measure.smul_apply,
    ENNReal.ofReal_mul hw]
  change ENNReal.ofReal weight *
    (∫⁻ x, μ (Prod.mk x ⁻¹' (Prod.fst ⁻¹' A ∩ {z : X × X | label z.1 = label z.2})) ∂μ) ≤
      (ENNReal.ofReal weight * ENNReal.ofReal cap) * μ A
  have hi : (∫⁻ x, μ (Prod.mk x ⁻¹'
      (Prod.fst ⁻¹' A ∩ {z : X × X | label z.1 = label z.2})) ∂μ) ≤
      ENNReal.ofReal cap * μ A := by
    refine LE.le.trans_eq ?_ (lintegral_indicator_const hA _)
    apply lintegral_mono
    intro x
    change μ (Prod.mk x ⁻¹' (Prod.fst ⁻¹' A ∩ {z : X × X | label z.1 = label z.2})) ≤ _
    by_cases hx : x ∈ A
    · have he : Prod.mk x ⁻¹'
          (Prod.fst ⁻¹' A ∩ {z : X × X | label z.1 = label z.2}) =
          label ⁻¹' {label x} := by
        grind
      rw [he, Set.indicator_of_mem hx]
      have hb := ENNReal.ofReal_le_ofReal (hmass (label x))
      simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using hb
    · have he : Prod.mk x ⁻¹'
          (Prod.fst ⁻¹' A ∩ {z : X × X | label z.1 = label z.2}) = ∅ := by
        ext y
        simp [hx]
      simp [*]
  refine LE.le.trans_eq ?_ (mul_assoc _ _ _).symm
  gcongr

variable {d : ℕ} {C : ModelConstants d} {θ : RegressionParameter d} (hθ : Admissible C θ)
  {k : ℕ} (hk : 0 < k)
include hθ

theorem regularPairDesignMeasure_fst_cube_le :
    (regularPairDesignMeasure θ k hk).map Prod.fst ≤
      ENNReal.ofReal (C.densityUpper ^ 2) • cubeVolume d := by
  have hp : 0 ≤ C.densityUpper := by linarith [C.one_lt_densityUpper]
  trans ENNReal.ofReal C.densityUpper • designLaw θ
  · let := designLaw_isProbability C θ hθ
    have hkp : 0 < (k : ℝ) ^ d := pow_pos (by positivity) d
    have h := partitionPairMeasure_fst_le
      (regular_grid_cell_measurable hk) hkp.le
      (div_nonneg (by linarith [C.one_lt_densityUpper]) hkp.le)
      (regularGridProbability_cap hθ hk)
    simpa only [regularPairDesignMeasure, partitionPairMeasure,
      mul_div_cancel₀ _ hkp.ne'] using h
  trans ENNReal.ofReal C.densityUpper • (ENNReal.ofReal C.densityUpper • cubeVolume d)
  · gcongr
    exact admissible_designLaw_le_cubeVolume hθ
  rw [smul_smul, ← ENNReal.ofReal_mul hp, ← pow_two]

end NearlyMinimax
end
