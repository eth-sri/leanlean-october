module

public import Erdos408.Extraction.Sieve.Smooth
public import Erdos408.TwoSided.Setup

/-!
# Twisted sums over progressions

Step 3 of Lemma E2 (`blueprint/two_sided_correlation.md` §6.2, (6.29)). For `m` coprime to
`k` and `f(0) = 0`, the twisted sum `∑_{w ≤ N, m ∣ w} f(w) e(hw/k)` is
`κ_{h,k} m⁻¹ ∑_{w ≤ N} f(w)` up to `k` times the total variation of `f`, where
`κ_{h,k} = k⁻¹ ∑_{a < k} e(ha/k)` does not depend on `m`. The main terms therefore cancel
against `C_B` without comparing the full sum with an integral.

* `LowFreq.norm_sum_modEq_sub_le`: the complex form of `Sieve.abs_sum_modEq_sub_le`.
* `LowFreq.norm_sum_dvd_twist_sub_le`: the twisted progression sum.
* `LowFreq.sum_norm_sub_le`: the total variation of `w ↦ ψ₁(w/Y) w^{iτ}` on `[1, N]` is at
  most `N (M₁(1) + |τ| M₁(0)) / Y`.
-/

@[expose] public section

namespace Erdos408.TwoSided.LowFreq

open Finset

section
variable (h : ℤ)

/-- The additive character `e(h w / k)`. -/
noncomputable def addTwist (k w : ℕ)  :=
  Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ))

/-- The complete average `κ_{h,k} = k⁻¹ ∑_{a < k} e(h a / k)`. -/
noncomputable def twistMean (k : ℕ)  :=
  (k : ℂ)⁻¹ * ∑ a ∈ range k, addTwist h k a

/-- `|e(hw/k)| = 1`. -/
theorem norm_addTwist (k w) : ‖addTwist h k w‖ = 1 := by
  rw [addTwist, Complex.norm_exp]
  simp

/-- `e(hw/k)` depends only on `w mod k`. -/
theorem addTwist_mod {k } (hk : 0 < k) (w) :
    addTwist h k w = addTwist h k (w % k) := by
  unfold addTwist
  have hw : (w : ℝ) = k * (w / k : ℕ) + (w % k : ℕ) := by
    exact_mod_cast (Nat.div_add_mod w k).symm
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have : (h * w / k : ℝ) = ((h * (w / k : ℕ) : ℤ) : ℝ) + h * (w % k : ℕ) / k := by
    rw [Int.cast_mul, Int.cast_natCast]
    grind
  rw [this, Complex.ofReal_add, mul_add, Complex.exp_add]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ((h * (w / k : ℕ) : ℤ) : ℝ)) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I (h * (w / k : ℕ))]
    congr 1
    push_cast
    ring
  grind

end

section
variable {f : ℕ → ℂ} (hf0 : f 0 = 0)
include hf0

/-- `f(u) = ∑_{1 ≤ m ≤ u} (f(m) - f(m-1))` when `f(0) = 0`. -/
theorem eq_sum_Icc_sub (u) :
    f u = ∑ m ∈ Icc 1 u, (f m - f (m - 1)) := by
  induction u with
  | zero => simp [hf0]
  | succ u ih => rw [sum_Icc_succ_top (by omega), ← ih, Nat.add_sub_cancel]; ring

/-- A sum over `[1, N]` restricted by a condition, through the increments of `f`. -/
theorem sum_filter_eq_sum_sub (N) (p)
    [DecidablePred p] :
    ∑ u ∈ (Icc 1 N).filter p, f u =
      ∑ m ∈ Icc 1 N, (f m - f (m - 1)) * #((Icc m N).filter p) := by
  rw [sum_congr rfl fun u _ => eq_sum_Icc_sub hf0 u, sum_comm' (t' := Icc 1 N) (s' := fun m => (Icc m N).filter p)]
  · refine sum_congr rfl fun m _ => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  grind

end

/-- A complex sum over a residue class modulo `q` in `[1, N]` is `1/q` of the full sum, up to
the total variation. -/
theorem norm_sum_modEq_sub_le {q } (hq : 0 < q) (v N) {f : ℕ → ℂ} (hf0 : f 0 = 0) :
    ‖∑ u ∈ (Icc 1 N).filter (· ≡ v [MOD q]), f u - (1 / q : ℂ) * ∑ u ∈ Icc 1 N, f u‖ ≤
      ∑ m ∈ Icc 1 N, ‖f m - f (m - 1)‖ := by
  have hfull : ∑ u ∈ Icc 1 N, f u =
      ∑ m ∈ Icc 1 N, (f m - f (m - 1)) * ((N + 1 - m : ℕ) : ℂ) := by
    have := sum_filter_eq_sum_sub hf0 N (fun _ => True)
    rw [filter_true_of_mem fun _ _ => trivial] at this
    rw [this]
    simp
  rw [sum_filter_eq_sum_sub hf0, hfull, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  obtain ⟨hm1, hmN⟩ := mem_Icc.1 hm
  have h := Sieve.abs_card_modEq_sub_le hq v hm1 (by omega : m ≤ N + 1)
  rw [show (f m - f (m - 1)) * #((Icc m N).filter (· ≡ v [MOD q])) -
      1 / q * ((f m - f _) * (N + 1 - m : ℕ)) =
      (f m - f (m - 1)) * (#((Icc m N).filter (· ≡ v [MOD q])) -
        (N + 1 - m : ℕ) / q : ℝ) by push_cast; ring, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) h

/-- **The twisted progression sum (6.29).** For `m ≥ 1` coprime to `k ≥ 1` and `f(0) = 0`,
`∑_{w ≤ N, m ∣ w} f(w) e(hw/k) = κ_{h,k} m⁻¹ ∑_{w ≤ N} f(w)` up to `k` times the total
variation of `f`. -/
theorem norm_sum_dvd_twist_sub_le {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hmk : Nat.Coprime m k)
    (h : ℤ) (N) {f : ℕ → ℂ} (hf0 : f 0 = 0) :
    ‖∑ w ∈ (Icc 1 N).filter (m ∣ ·), f w * addTwist h k w -
        twistMean h k * (∑ w ∈ Icc 1 N, f w) / m‖ ≤
      k * ∑ w ∈ Icc 1 N, ‖f w - f (w - 1)‖ := by
  -- split by the residue of `w` modulo `k`
  have hsplit : ∑ w ∈ (Icc 1 N).filter (m ∣ ·), f w * addTwist h k w =
      ∑ a ∈ range k, addTwist h k a *
        ∑ w ∈ ((Icc 1 N).filter (m ∣ ·)).filter (fun w => w % k = a), f w := by
    rw [← sum_fiberwise_of_maps_to (g := (· % k)) (t := range k)
      (fun w _ => mem_range.2 (Nat.mod_lt w hk))]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    grind [addTwist_mod]
  rw [hsplit, show twistMean h k * (∑ w ∈ Icc 1 N, f w) / m = ∑ a ∈ range k, addTwist h k a * (1 / (m * k : ℕ) * ∑ w ∈ Icc 1 N, f w) by
      rw [← sum_mul, twistMean]
      grind, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc _
      ≤ ∑ _a ∈ range k, ∑ w ∈ Icc 1 N, ‖f w - f _‖ := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨v, hv⟩ := (show ∀ a ∈ range k, ∃ v, ((Icc 1 N).filter (m ∣ ·)).filter (fun w => w % k = a) = (Icc 1 N).filter (· ≡ v [MOD m * k]) by
            intro a ha
            obtain ⟨v, hv⟩ := show ∃ v, ∀ w, m ∣ w ∧ w ≡ a [MOD k] ↔ w ≡ v [MOD m * k] by
                obtain ⟨v, hv₁, hv₂⟩ := Nat.chineseRemainder hmk 0 a
                refine ⟨v, fun w => ?_⟩
                rw [← Nat.modEq_and_modEq_iff_modEq_mul hmk, ← Nat.modEq_zero_iff_dvd]
                constructor
                · rintro ⟨h₁, h₂⟩
                  exact ⟨h₁.trans hv₁.symm, h₂.trans hv₂.symm⟩
                · rintro ⟨h₁, h₂⟩
                  exact ⟨h₁.trans hv₁, h₂.trans hv₂⟩
            refine ⟨v, ?_⟩
            rw [filter_filter]
            refine filter_congr fun w _ => ?_
            rw [← hv]
            unfold Nat.ModEq
            rw [Nat.mod_eq_of_lt (mem_range.1 ha)]) a ha
        rw [← mul_sub, norm_mul, norm_addTwist, one_mul, hv]
        have := norm_sum_modEq_sub_le (Nat.mul_pos hm hk) v N hf0
        omega
    _ = k * ∑ w ∈ Icc 1 N, ‖f w - f _‖ := by
        simp

/-- `|v^{iτ} - u^{iτ}| ≤ |τ| (v - u)/u` for `0 < u ≤ v`. -/
theorem norm_cpow_sub_cpow_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (τ : ℝ) :
    ‖(v : ℂ) ^ ((τ : ℂ) * Complex.I) - (u : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤
      |τ| * (v - u) / u := by
  have hv : 0 < v := hu.trans_le huv
  have hcpow : ∀ y : ℝ, 0 < y →
      y ^ (τ * Complex.I) = Complex.exp (Complex.I * (τ * Real.log y : ℝ)) := by
    intro y hy
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), ← Complex.ofReal_log hy.le]
    congr 1
    push_cast
    ring
  rw [hcpow v hv, hcpow u hu, show Complex.exp (Complex.I * (τ * Real.log v : ℝ)) - Complex.exp (Complex.I * (τ * Real.log u : ℝ)) = Complex.exp (Complex.I * (τ * Real.log u : ℝ)) * (Complex.exp (Complex.I * (τ * Real.log v - τ * Real.log u : ℝ)) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, Real.exp_zero, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  have hlog' : Real.log v - Real.log u ≤ (v - u) / u := by
    rw [← Real.log_div hv.ne' hu.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hv hu)).trans_eq ?_
    field_simp
  rw [abs_of_nonneg (show 0 ≤ Real.log v - Real.log u by linarith [Real.log_le_log hu huv]), mul_div_assoc]
  gcongr
