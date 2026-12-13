module

public import Erdos408.FinalAssembly
public import Erdos408.Graph
public import Erdos408.OneSided
public import Erdos408.TwoSided

/-!
# Proof of Erdős Problem 408: distribution of iterated totient heights

Comparator checks the three theorems in this module against the Mathlib-only
statements in `Challenge.lean`.
-/

@[expose] public section

namespace Erdos408
open Filter
open scoped Topology

/-- The rectangle statistic, from the one-sided Type II estimate and from the
two-sided correlation, which the graph transference input gives. -/
theorem rectangleInput : RectangleInput :=
  rectangleInput_of_oneSidedTypeII_of_twoSidedCorrelation oneSidedTypeII
    <| twoSidedCorrelation_of_graphTransference graphTransference

/-- Chebyshev's inequality on `(√x, x]` turns the variance bound into the exceptional
count, with at most `√x` further exceptions below `√x`. -/
theorem normal_order_rate :
    ∃ α : ℝ, 1 / Real.log 3 ≤ α ∧ α ≤ 1 / Real.log 2 ∧ ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((f n : ℝ) - α * Real.log n) ^ 2 ≤
          C * x * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 ∧
        (((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
            Real.log n / Real.log (Real.log n) < |(f n : ℝ) - α * Real.log n|).card : ℝ) ≤
          C * (x / Real.log (Real.log x) ^ 3 + √x) := by
  obtain ⟨α, hα₃, hα₂, K, hK⟩ := variance_f rectangleInput
  refine ⟨α, hα₃, hα₂, 4 * |K| + 1, ?_⟩
  filter_upwards [hK, tendsto_log_log_atTop.eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_gt_atTop 2, eventually_ge_atTop 1] with x hKx hT hL hx
  set L := Real.log x
  set T := Real.log L
  have hx₀ : 0 ≤ x := by linarith
  have hsq := Real.sqrt_nonneg x
  refine ⟨hKx.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_abs_self K).trans (by linarith [abs_nonneg K])) hx₀) (sq_nonneg _)) (pow_pos hT 5).le), ?_⟩
  set s := (Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
    Real.log n / Real.log (Real.log n) < |(f n : ℝ) - α * Real.log n|
  rw [← Finset.card_filter_add_card_filter_not (√x < ·) (s := s)]
  push_cast
  -- at most `√x` exceptions below `√x`
  have hlow : ((s.filter fun n : ℕ => ¬ √x < n).card : ℝ) ≤ √x := by
    refine (Nat.cast_le.mpr (Finset.card_le_card (by
      intro n hn
      simp only [s, Finset.mem_filter, Finset.mem_Icc, not_lt] at hn
      exact Finset.mem_Icc.mpr ⟨hn.1.1.1, Nat.le_floor hn.2⟩))).trans ?_
    rw [Nat.card_Icc, add_tsub_cancel_right]
    exact Nat.floor_le hsq
  -- above `√x`, an exception has `(f n - α log n)² ≥ L² / (4 T²)`
  have hhigh : ((s.filter fun n : ℕ => √x < n).card : ℝ) ≤ 4 * |K| * (x / T ^ 3) := by
    have hc : 0 < L ^ 2 / (4 * T ^ 2) := by positivity
    refine (card_le_sum_div (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _))
      (fun n _ => sq_nonneg ((f n : ℝ) - α * Real.log n)) hc ?_).trans ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨⟨-, hnx⟩, hP⟩, hsn⟩ := hn
      -- `L / 2 < log n ≤ L`
      have hlo : L / 2 < Real.log n := by
        rw [← Real.log_sqrt hx₀]
        exact Real.log_lt_log (Real.sqrt_pos.mpr (by linarith)) hsn
      have hhi : Real.log n ≤ L := Real.log_le_log (hsq.trans_lt hsn) ((Nat.le_floor_iff hx₀).mp hnx)
      have h₁ : L / (2 * T) ≤ Real.log n / Real.log (Real.log n) := by
        rw [← div_div]
        exact div_le_div₀ (by linarith) hlo.le (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hhi)
      have h₃ := pow_le_pow_left₀ (by positivity) (h₁.trans hP.le) 2
      rw [sq_abs] at h₃
      exact h₃.trans_eq' (by field_simp; ring)
    · rw [div_le_iff₀ hc]
      calc _ ≤ K * (x / T ^ 3) * 4 * (L ^ 2 / (4 * T ^ 2)) :=
          le_of_le_of_eq hKx (by field_simp)
        _ ≤ |K| * (x / T ^ 3) * 4 * (L ^ 2 / (4 * T ^ 2)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self K) ?_) (by norm_num)) hc.le
          exact div_nonneg hx₀ (pow_pos hT 3).le
        _ = _ := by ring
  have h3 : 0 ≤ x / T ^ 3 := div_nonneg hx₀ (pow_pos hT 3).le
  nlinarith [mul_nonneg (abs_nonneg K) hsq]

/-- The elements of `{n | p n}` below `b` are those of `range b` satisfying `p`. -/
theorem ncard_setOf_inter_Iio (p : ℕ → Prop) [DecidablePred p] (b : ℕ) :
    ({n | p n} ∩ Set.Iio b).ncard = (Finset.range b |>.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]

/-- Only a density-zero set misses any fixed tolerance: apart from a
finite initial segment, such points are exceptional for `normal_order_rate`. -/
private theorem deviations : ∃ α : ℝ, ∀ ε > (0 : ℝ),
    HasDensity {n : ℕ | ε ≤ |(f n : ℝ) / Real.log n - α|} 0 := by
  classical
  obtain ⟨α, -, -, C, hC⟩ := normal_order_rate
  refine ⟨α, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    <| tendsto_natCast_atTop_atTop.eventually
      <| tendsto_log_log_atTop.eventually_gt_atTop ε⁻¹
  have hg : Tendsto (fun x : ℝ => (N+2 : ℝ) * x⁻¹ +
      C * ((Real.log (Real.log x) ^ 3)⁻¹ + (√x)⁻¹)) atTop <| 𝓝 0 := by
    simpa using tendsto_inv_atTop_zero.const_mul (N+2 : ℝ) |>.add
      <| tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 3 ≠ 0) |>.comp
        tendsto_log_log_atTop) |>.add (tendsto_inv_atTop_zero.comp
          Real.tendsto_sqrt_atTop) |>.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hg.comp tendsto_natCast_atTop_atTop) (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hC, eventually_gt_atTop 0] with b hb hb0
  rw [Nat.floor_natCast] at hb
  rw [ncard_setOf_inter_Iio, Set.ncard_Iio_nat, Function.comp_apply,
    div_le_iff₀ <| by positivity, add_mul, mul_assoc, inv_mul_cancel₀ <| by positivity, mul_one,
    mul_assoc, add_mul, inv_mul_eq_div, mul_comm (√(b : ℝ))⁻¹, ← div_eq_mul_inv, Real.div_sqrt]
  refine le_trans ?_ <| add_le_add le_rfl hb.2
  norm_cast
  rw [← Finset.card_range <| N + 2]
  refine Finset.card_le_card ?_ |>.trans <| Finset.card_union_le _ _
  intro n hn
  obtain ⟨hn, h⟩ := Finset.mem_filter.mp hn
  rw [Finset.mem_range] at hn
  rw [Finset.mem_union, Finset.mem_range]
  by_cases hsmall : n < N + 2
  · exact Or.inl hsmall
  refine Or.inr <| Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn.le⟩, ?_⟩
  have hl := Real.log_pos <| show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega)
  have hinv := inv_lt_comm₀ hε (inv_pos.mpr hε |>.trans <| hN n <| by omega) |>.mp <| hN n <| by omega
  rw [show (f n : ℝ) / Real.log n - α = ((f n : ℝ) - α * Real.log n) / Real.log n by field_simp,
    abs_div, abs_of_pos hl, le_div_iff₀ hl] at h
  rw [div_eq_mul_inv, mul_comm]
  exact mul_lt_mul_of_pos_right hinv hl |>.trans_le h

private theorem negligible_subset {S A : Set ℕ} (h : HasDensity A 0) (hs : S ⊆ A) :
    HasDensity S 0 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => by positivity)
    fun b => div_le_div_of_nonneg_right (Nat.cast_le.mpr <| Set.ncard_le_ncard
      (Set.inter_subset_inter_left _ hs) <| Set.finite_Iio b |>.inter_of_right _) <| by positivity

private theorem full_of_negligible_compl {S : Set ℕ} (h : HasDensity Sᶜ 0) : HasDensity S 1 := by
  classical
  have ht := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have H := Finset.card_filter_add_card_filter_not (· ∈ S) (s := Finset.range b)
  rw [Finset.card_range] at H
  change 1 - (({n | n ∉ S} ∩ Set.Iio b).ncard : ℝ) / _ =
    (({n | n ∈ S} ∩ Set.Iio b).ncard : ℝ) / _
  rw [ncard_setOf_inter_Iio, ncard_setOf_inter_Iio, Set.ncard_Iio_nat, sub_eq_iff_eq_add,
    ← add_div, eq_comm, div_eq_one_iff_eq <| by positivity]
  exact_mod_cast H

/-- `f(n)/log n` is almost always constant. -/
theorem erdos_408.parts.ii :
    ∃ α : ℝ, ∀ ε > (0 : ℝ),
      HasDensity {n : ℕ | |(f n : ℝ) / Real.log n - α| < ε} 1 := by
  obtain ⟨α, hα⟩ := deviations
  exact ⟨α, fun ε hε => full_of_negligible_compl (by simpa [Set.compl_ofPred] using hα ε hε)⟩

/-- The distribution function is the point mass at the `α` of `deviations`. -/
theorem erdos_408.parts.i :
    ∃ F : ℝ → ℝ, Monotone F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
      ∀ c : ℝ, ContinuousAt F c →
        HasDensity {n : ℕ | (f n : ℝ) / Real.log n ≤ c} (F c) := by
  obtain ⟨α, hα⟩ := deviations
  -- the distribution function of the point mass at `α`
  refine ⟨fun c => if c < α then 0 else 1, fun a b hab => ?_,
    tendsto_const_nhds.congr' ((eventually_lt_atBot α).mono fun c hc => (ite_eq_left hc).symm),
    tendsto_const_nhds.congr' ((eventually_ge_atTop α).mono fun c hc =>
      (ite_eq_right (not_lt.mpr hc)).symm), fun c hc => ?_⟩
  · dsimp only
    split_ifs with ha hb hb <;> first | exact absurd (hab.trans_lt hb) ha | norm_num
  -- `F` jumps at `α`
  have hcα : c ≠ α := by
    rintro rfl
    have h₁ := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio c))
    have h₀ : Tendsto (if · < c then (0 : ℝ) else 1) (𝓝[<] c) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (ite_eq_left hy).symm)
    rw [ite_eq_right (lt_irrefl c)] at h₁
    exact one_ne_zero (tendsto_nhds_unique h₁ h₀)
  dsimp only
  rcases lt_or_gt_of_ne hcα with h | h
  · rw [ite_eq_left h]
    refine negligible_subset (hα (α - c) (by linarith)) fun n hn => ?_
    simp only [Set.mem_ofPred] at *
    linarith [neg_le_abs ((f n : ℝ) / Real.log n - α)]
  · rw [ite_eq_right (not_lt.mpr h.le)]
    refine full_of_negligible_compl (negligible_subset (hα (c - α) (by linarith)) ?_)
    intro n hn
    simp only [Set.mem_compl_iff, Set.mem_ofPred, not_le] at *
    linarith [le_abs_self ((f n : ℝ) / Real.log n - α)]

end Erdos408
