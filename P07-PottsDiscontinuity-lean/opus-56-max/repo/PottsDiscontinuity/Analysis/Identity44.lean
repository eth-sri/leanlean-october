module

public import Mathlib
public import PottsDiscontinuity.Analysis.HyperbolicSeries

/-!
# The identity (4.4): convergence, positivity and the value of the alternating tanh series

For every `lam > 0`, the partial sums `∑_{k=1}^N (-1)^k / k * tanh (k lam)` converge to a limit
`S`, the series `∑_{k ≥ 0} 4 / ((2k+1) sinh (π² (2k+1) / (2 lam)))` has a sum `T`, and
`lam + 2 S = T > 0` (`identity44`).

The proof expands `tanh (m lam) / m = ∑_j c_j(m)` into partial fractions
(`hasSum_cTerm_tanh`), interchanges the (conditionally convergent) double series with Tannery's
theorem, using the alternating-series bound `|∑_{m ≤ N} (-1)^m c_j(m)| ≤ c_j(1)`
(`alt_partial_sum_bounds`), and evaluates the inner alternating series in closed form
(`hasSum_alt_cTerm`).
-/

@[expose] public section

open Filter Topology Real

namespace PottsDiscontinuity

/-! ### Alternating partial sums of an antitone nonnegative sequence -/

theorem alt_partial_sum_bounds : ∀ (N : ℕ) (u : ℕ → ℝ), Antitone u → (∀ i, 0 ≤ u i) →
    0 ≤ ∑ i ∈ Finset.range N, (-1) ^ i * u i ∧
      ∑ i ∈ Finset.range N, (-1) ^ i * u i ≤ u 0
  | 0, u, _, h0 => by simp_all
  | N + 1, u, hu, h0 => by
    have ih := alt_partial_sum_bounds N (fun i => u (i + 1))
      (fun a b hab => hu (by omega)) fun i => h0 _
    have h01 : u 1 ≤ u 0 := hu (by omega)
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range N, (-1) ^ (i + 1) * u (i + 1) =
        -∑ i ∈ Finset.range N, (-1) ^ i * u (i + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    constructor <;> linarith 

theorem sum_Icc_one_eq_sum_range (g : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, g k = ∑ n ∈ Finset.range N, g (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih => grind [Finset.sum_Icc_succ_top, Finset.sum_range_succ]

/-! ### The sum of the odd reciprocal squares -/

theorem hasSum_odd_inv_sq : HasSum (fun j : ℕ => 1 / (2 * (j : ℝ) + 1) ^ 2) (π ^ 2 / 8) := by
  have hz := hasSum_zeta_two
  have hev : HasSum (fun k  => 1 / ((2 * k : ℕ) : ℝ) ^ 2) (π ^ 2 / 6 / 4) := by
    have h := hz.div_const 4
    grind
  have hodd : Summable fun j  => 1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2 :=
    hz.summable.comp_injective  fun x y h => by linarith
  have h3 := hz.unique (HasSum.even_add_odd  hev hodd.hasSum)
  have e : ∑' j : ℕ, 1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2 = π ^ 2 / 8 := by linarith
  rw [← e]
  convert hodd.hasSum using 1
  simp

theorem hasSum_odd_inv_sq_mul (c : ℝ) :
    HasSum (fun j : ℕ => c / (2 * j + 1) ^ 2) (c * (π ^ 2 / 8)) := by
  convert hasSum_odd_inv_sq.mul_left c using 1
  grind

/-! ### The partial-fraction terms -/

/-- `c_j(m) = 8 lam / ((2j+1)² π² + 4 m² lam²)`, so that `tanh (m lam) / m = ∑_j c_j(m)`. -/
noncomputable def cTerm (lam : ℝ) (j : ℕ) (m : ℝ) : ℝ :=
  8 * lam / ((2 * j + 1) ^ 2 * π ^ 2 + 4 * m ^ 2 * lam ^ 2)

/-- The closed form of the inner alternating series. -/
noncomputable def dTerm (lam : ℝ) (j : ℕ) : ℝ :=
  2 / ((2 * j + 1) * Real.sinh (π ^ 2 * (2 * j + 1) / (2 * lam))) -
    4 * lam / ((2 * j + 1) ^ 2 * π ^ 2)

theorem cTerm_pos {lam : ℝ} (hlam : 0 < lam) (j : ℕ) (m : ℝ) : 0 < cTerm lam j m := by
  unfold cTerm
  positivity

theorem hasSum_cTerm_tanh {lam : ℝ} (hlam : 0 < lam) {m : ℝ} (hm : 0 < m) :
    HasSum (fun j  => cTerm lam j m) (Real.tanh (m * lam) / m) := by
  have ha : 0 < 2 * m * lam / π := by positivity
  have h := (hasSum_inv_sq_add_odd_sq ha).mul_left (8 * lam / π ^ 2)
  grind [cTerm]

theorem hasSum_alt_cTerm {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    HasSum (fun n : ℕ => (-1) ^ (n + 1) * cTerm lam j (n + 1)) (dTerm lam j) := by
  set b : ℝ := (2 * j + 1) * π / (2 * lam) with hb
  have hbpos : 0 < b := by positivity
  have hpi  := Real.pi_ne_zero
  have hl0  := hlam.ne'
  have hb0  := hbpos.ne'
  convert (((hasSum_nat_add_iff'  1
      ).2 (hasSum_alt_inv_sq_add_sq hbpos)).mul_left (2 / lam)) using 1
  · grind [cTerm]
  unfold dTerm
  simp  [hb]
  field_simp
  ring

/-! ### Bounds -/

theorem cTerm_antitone {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    Antitone fun n : ℕ => cTerm lam j (n + 1) := by
  intro a b hab
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr

theorem cTerm_one_le {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    cTerm lam j ((0 : ℕ) + 1) ≤ 8 * lam / ((2 * j + 1) ^ 2 * π ^ 2) := by
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  grind [sq_nonneg]

/-- The partial sums of the inner alternating series are dominated by `c_j(1)`. -/
theorem norm_partial_cTerm_le {lam : ℝ} (hlam : 0 < lam) (j N : ℕ) :
    ‖∑ n ∈ Finset.range N, (-1) ^ (n + 1) * cTerm lam j (n + 1)‖ ≤
      8 * lam / ((2 * j + 1) ^ 2 * π ^ 2) := by
  have hb := alt_partial_sum_bounds N _
    (cTerm_antitone hlam j) (by grind [cTerm_pos])
  have e : ∑ n ∈ Finset.range N, (-1) ^ (n + 1) * cTerm lam j (n + 1) =
      -∑ n ∈ Finset.range N, (-1) ^ n * cTerm lam j (n + 1) := by
    simp_all [pow_succ]
  grind [Real.norm_eq_abs, cTerm_one_le]

theorem summable_bound {lam : ℝ} (hlam : 0 < lam) :
    HasSum (fun j : ℕ => 8 * lam / ((2 * j + 1) ^ 2 * π ^ 2)) lam := by
  have h := hasSum_odd_inv_sq_mul (8 * lam / π ^ 2)
  grind [Real.pi_ne_zero]

/-! ### The terms `4 / ((2k+1) sinh (π² (2k+1) / (2 lam)))` -/

theorem tTerm_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    0 < 4 / ((2 * k + 1) * Real.sinh (π ^ 2 * (2 * k + 1) / (2 * lam))) := by
  positivity

theorem tTerm_le {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    4 / ((2 * k + 1) * Real.sinh (π ^ 2 * (2 * k + 1) / (2 * lam))) ≤
      8 * lam / ((2 * k + 1) ^ 2 * π ^ 2) := by
  have hy : 0 < π ^ 2 * (2 * k + 1) / (2 * lam) := by positivity
  have hs  := Real.self_le_sinh_iff.2 hy.le
  calc 4 / ((2 * k + 1) * Real.sinh _)
      ≤ 4 / ((2 * k + 1) * (π ^ 2 * (2 * k + 1) / (2 * lam))) := by
        gcongr
    _ = 8 * lam / ((2 * k + 1) ^ 2 * π ^ 2) := by
        field_simp
        norm_num

theorem summable_tTerm {lam : ℝ} (hlam : 0 < lam) :
    Summable fun k : ℕ =>
      4 / ((2 * k + 1) * Real.sinh (π ^ 2 * (2 * k + 1) / (2 * lam))) :=
  Summable.of_nonneg_of_le (fun k => by positivity) (fun k => tTerm_le hlam k)
    (summable_bound hlam).summable

theorem dTerm_eq {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    dTerm lam j =
      (4 / ((2 * j + 1) * Real.sinh (π ^ 2 * (2 * j + 1) / (2 * lam)))) / 2 -
        4 * lam / ((2 * j + 1) ^ 2 * π ^ 2) := by
  grind [dTerm]

/-! ### The main identity -/

/-- **Identity (4.4)** together with the convergence and positivity statements: for every
`lam > 0`, the partial sums of `∑ (-1)^k / k * tanh (k lam)` converge to `S`, the hyperbolic series
sums to `T`, and `lam + 2 S = T > 0`. -/
theorem identity44 (lam : ℝ) (hlam : 0 < lam) :
    ∃ S T : ℝ,
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N,
          (-1) ^ k / k * Real.tanh (k * lam)) atTop (𝓝 S) ∧
      HasSum (fun k : ℕ => 4 / ((2 * k + 1) * Real.sinh (π ^ 2 * (2 * k + 1) / (2 * lam)))) T ∧
      0 < lam + 2 * S ∧ lam + 2 * S = T := by
  have hT := (summable_tTerm hlam).hasSum
  set T := ∑' k : ℕ, 4 / ((2 * k + 1) * Real.sinh _)
    with hTdef
  have hTpos  := (summable_tTerm hlam).tsum_pos (fun k => by positivity) 0
    (tTerm_pos hlam 0)
  have hd : HasSum (fun j  => dTerm lam j) (T / 2 - lam / 2) := by
    have h := (hT.div_const 2).sub (hasSum_odd_inv_sq_mul (4 * lam / π ^ 2))
    grind [Real.pi_ne_zero, dTerm_eq]
  set S := ∑' j : ℕ, dTerm lam j with hSdef
  have hS  := hd.tsum_eq
  refine ⟨S, T, ?_, hT, by linarith, by linarith⟩
  -- Tannery
  have hf : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, (-1) ^ k / k * Real.tanh (k * lam) =
      ∑' j : ℕ, ∑ n ∈ Finset.range N, (-1) ^ (n + 1) * cTerm lam j (n + 1) := by
    intro N
    rw [Summable.tsum_finsetSum, sum_Icc_one_eq_sum_range]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [(hasSum_cTerm_tanh hlam (by positivity)).mul_left _ |>.tsum_eq]
      push_cast
      ring
    intro n _
    exact ((hasSum_cTerm_tanh hlam (by positivity)).mul_left _).summable
  simp_rw [hf]
  exact tendsto_tsum_of_dominated_convergence (summable_bound hlam).summable
    (fun j => (hasSum_alt_cTerm hlam j).tendsto_sum_nat)
    (by grind [Eventually.of_forall, norm_partial_cTerm_le])

end PottsDiscontinuity
