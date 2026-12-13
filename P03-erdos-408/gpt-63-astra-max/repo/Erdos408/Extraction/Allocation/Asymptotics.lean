module

public import Erdos408.Extraction.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Algebra.BigOperators.Field

/-!
# Scale comparisons

The comparisons between `L = log x`, `T = log L` and `s = log T` used in
E6–E8: `s = o(T)`, every fixed power of `T` is at most every fixed positive
power of `L`, and `exp(-L^a)` is below every fixed negative power of `L`.
-/

@[expose] public section

namespace Erdos408

section
open Filter Real

/-- `T = log log x → ∞`. -/
lemma tendsto_logLog_atTop : Tendsto logLog atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_atTop

/-- Eventually `T ≥ C`. -/
lemma eventually_le_logLog (C : ℝ) : ∀ᶠ x : ℝ in atTop, C ≤ logLog x :=
  tendsto_logLog_atTop.eventually_ge_atTop C

/-- Eventually `L ≥ C`. -/
lemma eventually_le_log (C : ℝ) : ∀ᶠ x : ℝ in atTop, C ≤ Real.log x :=
  tendsto_log_atTop.eventually_ge_atTop C

/-- `s = o(T)`: eventually `D s ≤ ε T`. -/
lemma eventually_mul_logLogLog_le (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, D * logLogLog x ≤ ε * logLog x := by
  filter_upwards [tendsto_logLog_atTop.eventually (isLittleO_log_id_atTop.bound (c := ε / (|D| + 1)) <| by positivity), eventually_le_logLog 1] with x hx hT
  simp only [norm_eq_abs, id] at hx
  rw [abs_of_pos <| show 0 < logLog x by linarith] at hx
  have hs : |logLogLog x| ≤ ε / (|D| + 1) * logLog x := by
    rw [logLogLog]
    exact hx
  calc _ ≤ |D| * |logLogLog x| := by
        rw [← abs_mul]
        exact le_abs_self _
    _ ≤ (|D| + 1) * (ε / (|D| + 1) * logLog x) := by
        gcongr
        linarith
    _ = _ := by field_simp

/-- Every fixed power of `T` is eventually at most every fixed positive power
of `L`. -/
lemma eventually_logLog_rpow_le (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, logLog x ^ D ≤ Real.log x ^ δ := by
  filter_upwards [eventually_mul_logLogLog_le D hδ, eventually_le_logLog 1,
    eventually_le_log 1] with x hx hT hL
  rw [rpow_def_of_pos <| by linarith, rpow_def_of_pos <| by linarith]
  refine exp_le_exp.2 ?_
  rw [mul_comm, mul_comm <| Real.log <| Real.log x]
  exact hx

/-- `exp(-L^a)` is eventually below every fixed negative power of `L`. -/
lemma eventually_exp_neg_rpow_le {a : ℝ} (ha : 0 < a) (D : ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-(Real.log x ^ a)) ≤ Real.log x ^ (-D) := by
  filter_upwards [eventually_le_logLog (2 * |D| / a ^ 2 + 1), eventually_le_log 1] with x hT hL
  have hT0 : 0 < logLog x := by
    have : 0 ≤ 2 * |D| / a ^ 2 := by positivity
    linarith
  rw [rpow_def_of_pos <| by linarith, rpow_def_of_pos <| by linarith, mul_comm _ a,
    mul_comm _ <| -D]
  refine exp_le_exp.2 ?_
  -- `L^a = exp(a T) ≥ (a T)² / 2 ≥ |D| T`
  have hq := quadratic_le_exp_of_nonneg <| show 0 ≤ a * logLog x by positivity
  have h1 : |D| * logLog x ≤ (a * logLog x) ^ 2 / 2 := by
    have h2 : 2 * |D| / a ^ 2 ≤ logLog x := by linarith
    rw [div_le_iff₀ <| by positivity] at h2
    nlinarith [abs_nonneg D]
  have h3 : -D * logLog x ≥ -(|D| * logLog x) := by
    nlinarith [le_abs_self D]
  have h4 : 0 ≤ a * logLog x := by positivity
  rw [logLog] at *
  nlinarith

/-- `s³ = o(T)`: eventually `D (s + 1)³ ≤ T`. -/
lemma eventually_mul_logLogLog_cube_le (D : ℝ) :
    ∀ᶠ x : ℝ in atTop, D * (logLogLog x + 1) ^ 3 ≤ logLog x := by
  filter_upwards [eventually_le_logLog ((125 * |D| + 1) ^ 4)] with x hT
  set T := logLog x
  have hD1 : 1 ≤ 125 * |D| + 1 := by linarith [abs_nonneg D]
  have hT1 : 1 ≤ T := le_trans (one_le_pow₀ hD1) hT
  have hT0 : 0 < T := by linarith
  set q := T ^ᵣ (1 / 4) with hqdef
  have hq1 : 1 ≤ q := one_le_rpow hT1 <| by norm_num
  have hq4 : q ^ 4 = T := by
    rw [hqdef, ← rpow_natCast, ← rpow_mul hT0.le]
    norm_num
  have hs : logLogLog x ≤ 4 * q := by
    have := Real.log_le_rpow_div hT0.le <| show (0 : ℝ) < 1 / 4 by norm_num
    rw [logLogLog]
    rw [hqdef]
    linarith
  have hs0 : 0 ≤ logLogLog x := Real.log_nonneg hT1
  have hqD : 125 * |D| + 1 ≤ q := by
    by_contra h
    push Not at h
    have : q ^ 4 < (125 * |D| + 1) ^ 4 := pow_lt_pow_left₀ h (by linarith) <| by norm_num
    linarith
  calc D * (logLogLog x + 1) ^ 3 ≤ |D| * (5 * q) ^ 3 := by
        have h1 : (logLogLog x + 1) ^ 3 ≤ (5 * q) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        have h2 : D * (logLogLog x + 1) ^ 3 ≤ |D| * (logLogLog x + 1) ^ 3 :=
          mul_le_mul_of_nonneg_right (le_abs_self D) <| by positivity
        exact h2.trans <| mul_le_mul_of_nonneg_left h1 <| abs_nonneg D
    _ = 125 * |D| * q ^ 3 := by ring
    _ ≤ q * q ^ 3 := by gcongr; linarith
    _ = T := by rw [← hq4]; ring

end

/-!
# The cutoff `Ψ(y) = y Φ(y)`

`TwoSidedCorrelation` weights `w` by `Ψ(w/x) / w`, so the proxy sum's
weight `Φ(w/x)` corresponds to `Ψ(y) = y Φ(y)`, up to the factor `x`. By
Leibniz, `Ψ^{(r+1)} = y Φ^{(r+1)} + (r + 1) Φ^{(r)}`. Since `Φ` vanishes off
`[κ⁻¹, κ]`, so do its derivatives, and `|y Φ^{(r)}(y)| ≤ κ |Φ^{(r)}(y)|`.
Hence `Ψ` lies in the cutoff class with `M'_r = κ M_r + r M_{r-1}` and
`C_Ψ = max C_Φ 0`.
-/

section
open Real Topology

section
variable {Φ : ℝ → ℝ}

/-- Leibniz for `y Φ(y)`: `(y Φ)^{(r+1)} = y Φ^{(r+1)} + (r + 1) Φ^{(r)}`. -/
lemma iteratedDeriv_succ_mul_id (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ)
    (r : ℕ) : iteratedDeriv (r + 1) (fun y => y * Φ y) =
      fun y => y * iteratedDeriv (r + 1) Φ y + (r + 1) * iteratedDeriv r Φ y := by
  have hd : ∀ k, Differentiable ℝ <| iteratedDeriv k Φ := fun k =>
    hΦ.differentiable_iteratedDeriv k <| by exact_mod_cast WithTop.coe_lt_top _
  induction r with
  | zero =>
    rw [iteratedDeriv_one, iteratedDeriv_zero, iteratedDeriv_one]
    funext y
    have h : HasDerivAt (fun y => y * Φ y) (1 * Φ y + y * deriv Φ y) y :=
      (hasDerivAt_id' y).mul (hΦ.differentiable (by simp) y).hasDerivAt
    rw [h.deriv]
    push_cast
    ring
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have h : HasDerivAt (fun y => y * iteratedDeriv (r + 1) Φ y + (r + 1) * iteratedDeriv r Φ y)
        (1 * iteratedDeriv (r + 1) Φ y + y * deriv (iteratedDeriv (r + 1) Φ) y +
          (r + 1) * deriv (iteratedDeriv r Φ) y) y :=
      ((hasDerivAt_id' y).mul ((hd <| r + 1) y).hasDerivAt).add
        <| ((hd r) y).hasDerivAt.const_mul <| (r : ℝ) + 1
    rw [h.deriv, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    push_cast
    ring

variable {κ : ℝ} (hκ : 1 < κ) (hsupp : ∀ y, Φ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) (r : ℕ)
include hκ hsupp

/-- The derivatives of a function vanishing off `[κ⁻¹, κ]` vanish at `|y| > κ`. -/
lemma iteratedDeriv_eq_zero_of_lt {y : ℝ} (hy : κ < |y|) :
    iteratedDeriv r Φ y = 0 := by
  have hκ0 : 0 < κ⁻¹ := inv_pos.2 <| by linarith
  have hzero : Φ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
    by_contra h
    obtain ⟨h1, h2⟩ := hsupp z h
    have : |z| = z := abs_of_pos <| by linarith
    linarith
  rw [hzero.iteratedDeriv r |>.eq_of_nhds]
  simp

/-- `|y Φ^{(r)}(y)| ≤ κ |Φ^{(r)}(y)|`. -/
lemma abs_mul_iteratedDeriv_le (y : ℝ) :
    |y * iteratedDeriv r Φ y| ≤ κ * |iteratedDeriv r Φ y| := by
  rcases le_or_gt |y| κ with h | h
  · rw [abs_mul]
    gcongr
  · rw [iteratedDeriv_eq_zero_of_lt hκ hsupp r h]
    simp

end

/-- `Ψ(y) = y Φ(y)` is in the cutoff class of `TwoSidedCorrelation` with
`M'_r = κ M_r + r M_{r-1}` and `C_Ψ = max C_Φ 0`. -/
theorem isCutoff_mul_id {κ CΦ : ℝ} {M : ℕ → ℝ} {x : ℝ} {Φ : ℝ → ℝ} (hκ : 1 < κ)
    (hT : 1 ≤ logLog x) (hΦ : IsCutoff κ CΦ M x Φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => y * Φ y) ∧
      (∀ y, y * Φ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) ∧
      ∀ (r : ℕ) (y : ℝ), |iteratedDeriv r (fun y => y * Φ y) y| ≤
        (κ * M r + r * M (r - 1)) * Real.log (Real.log x) ^ (max CΦ 0 * r) := by
  obtain ⟨hsmooth, -, hsupp, hder⟩ := hΦ
  have hM := fun r => by
    exact nonneg_of_mul_nonneg_left (abs_nonneg _ |>.trans <| hder r 0) <| rpow_pos_of_pos (by linarith) _
  have hexp : ∀ (r : ℕ) (a : ℝ), a ≤ max CΦ 0 * r →
      Real.log (Real.log x) ^ a ≤ Real.log (Real.log x) ^ (max CΦ 0 * r) :=
    fun r a h => rpow_le_rpow_of_exponent_le hT h
  refine ⟨contDiff_id.mul hsmooth, fun y hy => hsupp y <| right_ne_zero_of_mul hy, ?_⟩
  intro r y
  cases r with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_mul, add_zero, mul_zero, rpow_zero,
      mul_one]
    have h := abs_mul_iteratedDeriv_le hκ hsupp 0 y
    have h0 := hder 0 y
    simp only [iteratedDeriv_zero, Nat.cast_zero, mul_zero, rpow_zero, mul_one] at h h0
    nlinarith
  | succ r =>
    rw [iteratedDeriv_succ_mul_id hsmooth r]
    have h1 := abs_mul_iteratedDeriv_le hκ hsupp (r + 1) y
    have h2 := hder (r + 1) y
    have h3 := hder r y
    have e1 := hexp (r + 1) (CΦ * ↑(r + 1)) <| by gcongr; exact le_max_left _ _
    have e2 := hexp (r + 1) (CΦ * r) <| by
      push_cast
      have : CΦ * r ≤ max CΦ 0 * r := by gcongr; exact le_max_left _ _
      have : 0 ≤ max CΦ 0 := le_max_right _ _
      nlinarith
    have hκ0 : 0 ≤ κ := by linarith
    have hr : (0 : ℝ) ≤ r + 1 := by positivity
    calc _
        ≤ |y * iteratedDeriv (r + 1) Φ y| + (r + 1) * |iteratedDeriv r Φ y| := by
          refine abs_add_le _ _ |>.trans <| le_of_eq ?_
          simp [*]
      _ ≤ κ * (M (r + 1) * Real.log (Real.log x) ^ (CΦ * ↑(r + 1))) +
            (r + 1) * (M r * Real.log (Real.log x) ^ (CΦ * r)) := by
          gcongr
          · exact h1.trans <| mul_le_mul_of_nonneg_left h2 hκ0
          · exact h3
      _ ≤ κ * (M (r + 1) * Real.log (Real.log x) ^ (max CΦ 0 * ↑(r + 1))) +
            (r + 1) * (M r * Real.log (Real.log x) ^ (max CΦ 0 * ↑(r + 1))) := by
          bound
      _ = _ := by
          simp only [Nat.add_sub_cancel]
          push_cast
          ring

end

/-!
# The decomposition of the proxy sum

The proxy sum is `∑_w F(w) A(w + 1)`, with `|F| ≤ B_d` and `F = 0` off the
cutoff support. Inserting `1 = S + Φ_fail` (success and failure
probabilities) and `A = G - (G - A)`, `G = min(G, Λ) + (G - min(G, Λ))`, gives

  `|∑ F A| ≤ |∑ F min(G, Λ) S| + B_d Λ⁻¹ ∑ G² + B_d ∑_{bad} G + B_d ∑_{near} A Φ_fail`,

where `G - A` is supported on the candidate-square multiples ("bad") and
`G - min(G, Λ) ≤ G² / Λ`. The bad sum is bounded by Cauchy–Schwarz, and the
candidate-square multiples are counted directly.
-/

open Finset

/-- The decomposition inequality. -/
theorem abs_sum_le_of_decomp {W : Finset ℕ} {F Aw Gt S Fl : ℕ → ℝ} {Λ Bd : ℝ}
    (Pbad Pnear : ℕ → Prop) [DecidablePred Pbad] [DecidablePred Pnear] (hBd : 0 ≤ Bd)
    (hΛ : 0 < Λ) (hF : ∀ w ∈ W, |F w| ≤ Bd) (hFz : ∀ w ∈ W, ¬ Pnear w → F w = 0)
    (hA : ∀ w ∈ W, 0 ≤ Aw w ∧ Aw w ≤ Gt w) (hAeq : ∀ w ∈ W, ¬ Pbad w → Aw w = Gt w)
    (hS : ∀ w ∈ W, 0 ≤ S w ∧ S w ≤ 1) (hSF : ∀ w ∈ W, S w + Fl w = 1)
    (hFl : ∀ w ∈ W, 0 ≤ Fl w) :
    |∑ w ∈ W, F w * Aw w| ≤ |∑ w ∈ W, F w * min (Gt w) Λ * S w| +
      Bd * (∑ w ∈ W, Gt w ^ 2) / Λ + Bd * ∑ w ∈ W with Pbad w, Gt w +
        Bd * ∑ w ∈ W with Pnear w, Aw w * Fl w := by
  have hsplit : ∑ w ∈ W, F w * Aw w = ∑ w ∈ W, F w * min (Gt w) Λ * S w +
      (∑ w ∈ W, F w * (Gt w - min (Gt w) Λ) * S w - ∑ w ∈ W, F w * (Gt w - Aw w) * S w +
        ∑ w ∈ W, F w * Aw w * Fl w) := by
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    have := hSF w hw
    rw [show Fl w = 1 - S w by linarith]
    ring
  have hG := fun w hw => hA w hw |>.1.trans (hA w hw).2
  have hBd' : ∀ w ∈ W, |F w| * |S w| ≤ Bd := fun w hw => by
    rw [abs_of_nonneg (hS w hw).1]
    have := hF w hw
    have := hS w hw
    nlinarith [abs_nonneg (F w)]
  -- the clipping error: `G - min(G, Λ) ≤ G² / Λ`
  have h1 : |∑ w ∈ W, F w * (Gt w - min (Gt w) Λ) * S w| ≤ Bd * (∑ w ∈ W, Gt w ^ 2) / Λ := by
    rw [mul_div_assoc, sum_div, mul_sum]
    refine abs_sum_le_sum_abs _ _ |>.trans <| sum_le_sum fun w hw => ?_
    have hm : 0 ≤ Gt w - min (Gt w) Λ := sub_nonneg.2 <| min_le_left _ _
    have hq : Gt w - min (Gt w) Λ ≤ Gt w ^ 2 / Λ := by
      rcases le_total (Gt w) Λ with h | h
      · rw [min_eq_left h, sub_self]
        positivity
      · rw [min_eq_right h, le_div_iff₀ hΛ]
        nlinarith [hG w hw]
    rw [abs_mul, abs_mul, abs_of_nonneg hm]
    exact le_of_eq_of_le (by
          ring)
      <| mul_le_mul (hBd' w hw) hq hm hBd
  -- the candidate-square error: `G - A` vanishes off the bad set
  have h2 : |∑ w ∈ W, F w * (Gt w - Aw w) * S w| ≤ Bd * ∑ w ∈ W with Pbad w, Gt w := by
    rw [sum_filter, mul_sum]
    refine abs_sum_le_sum_abs _ _ |>.trans <| sum_le_sum fun w hw => ?_
    by_cases hb : Pbad w
    · simp only [hb, ↓reduceIte]
      rw [abs_mul, abs_mul, abs_of_nonneg <| sub_nonneg.2 (hA w hw).2]
      exact le_of_eq_of_le (by ring)
        <| mul_le_mul (hBd' w hw) (by linarith [(hA w hw).1])
            (sub_nonneg.2 (hA w hw).2) hBd
    · simp_all
  -- the failure term vanishes off the cutoff support
  have h3 : |∑ w ∈ W, F w * Aw w * Fl w| ≤ Bd * ∑ w ∈ W with Pnear w, Aw w * Fl w := by
    rw [sum_filter, mul_sum]
    refine abs_sum_le_sum_abs _ _ |>.trans <| sum_le_sum fun w hw => ?_
    by_cases hb : Pnear w
    · simp only [hb, ↓reduceIte]
      rw [abs_mul, abs_mul, abs_of_nonneg (hA w hw).1, abs_of_nonneg <| hFl w hw, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hF w hw) <| mul_nonneg (hA w hw).1 <| hFl w hw
    · simp_all
  rw [hsplit]
  calc _ ≤ |∑ w ∈ W, F w * min (Gt w) Λ * S w| +
        (|∑ w ∈ W, F w * (Gt w - min (Gt w) Λ) * S w| +
          |∑ w ∈ W, F w * (Gt w - Aw w) * S w| + |∑ w ∈ W, F w * Aw w * Fl w|) := by
        refine abs_add_le _ _ |>.trans <| add_le_add le_rfl ?_
        exact abs_add_le _ _ |>.trans <| add_le_add (abs_sub _ _) le_rfl
    _ ≤ _ := by linarith

/-- Cauchy–Schwarz on a subset: `∑_{w ∈ s, P w} f ≤ √(#{P} ∑_s f²)`. -/
lemma sum_filter_le_sqrt {s : Finset ℕ} {f : ℕ → ℝ} (P : ℕ → Prop) [DecidablePred P] :
    ∑ w ∈ s with P w, f w ≤ Real.sqrt ((s.filter P).card * ∑ w ∈ s, f w ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  calc _ = (∑ w ∈ s with P w, 1 * f w) ^ 2 := by simp
    _ ≤ (s.filter P).card * ∑ w ∈ s, f w ^ 2 :=
      le_trans (sum_mul_sq_le_sq_mul_sq _ _ _) <| by
        rw [one_pow, sum_const, nsmul_eq_mul, mul_one]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun w _ _ => sq_nonneg _) <| Nat.cast_nonneg _

/-- The number of `w ∈ [1, M]` with `p² ∣ w + 1` for some `p ∈ S` is at most
`∑_{p ∈ S} (M + 1) / p²`. -/
lemma card_filter_sq_dvd_le (S : Finset ℕ) (M : ℕ) :
    (((Icc 1 M).filter fun w => ∃ p ∈ S, p * p ∣ w + 1).card : ℝ) ≤
      ∑ p ∈ S, ((M : ℝ) + 1) / (p * p) := by
  refine (Nat.cast_le.2 ((card_le_card (by
    intro w hw
    obtain ⟨hw, p, hp, hdvd⟩ := mem_filter.1 hw
    exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨hw, hdvd⟩⟩)).trans card_biUnion_le)).trans ?_
  push_cast
  refine sum_le_sum fun p _ => ?_
  -- shift `w ↦ w + 1` into `(0, M + 1]`
  have hcard : ((Icc 1 M).filter fun w => p * p ∣ w + 1).card ≤ (M + 1) / (p * p) := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    refine card_le_card_of_injOn (· + 1) (fun w hw => ?_) fun a _ b _ h => by simpa using h
    obtain ⟨hw, hdvd⟩ := mem_filter.1 <| mem_coe.1 hw
    rw [mem_Icc] at hw
    exact mem_coe.2 <| mem_filter.2 ⟨mem_Ioc.2 ⟨Nat.succ_pos w, Nat.succ_le_succ hw.2⟩, hdvd⟩
  calc (((Icc 1 M).filter fun w => p * p ∣ w + 1).card : ℝ) ≤ ((M + 1) / (p * p) : ℕ) := by
        exact_mod_cast hcard
    _ ≤ ((M : ℝ) + 1) / (p * p) := by
        have := Nat.cast_div_le (α := ℝ) (m := M + 1) (n := p * p)
        push_cast at this
        exact this

end Erdos408
