module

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

section
open Finset

section
variable (h : ℤ)

/-- The additive character `e(h w / k)`. -/
noncomputable def addTwist (k w : ℕ) : ℂ :=
  Complex.exp <| 2 * Real.pi * Complex.I * (h * w / k : ℝ)

/-- The complete average `κ_{h,k} = k⁻¹ ∑_{a < k} e(h a / k)`. -/
noncomputable def twistMean (k : ℕ) : ℂ :=
  (k : ℂ)⁻¹ * ∑ a ∈ range k, addTwist h k a

/-- `|e(hw/k)| = 1`. -/
theorem norm_addTwist (k w : ℕ) : ‖addTwist h k w‖ = 1 := by
  rw [addTwist, Complex.norm_exp]
  simp

/-- `e(hw/k)` depends only on `w mod k`. -/
theorem addTwist_mod {k : ℕ} (hk : 0 < k) (w : ℕ) :
    addTwist h k w = addTwist h k (w % k) := by
  unfold addTwist
  have hw : (w : ℝ) = k * (w / k : ℕ) + (w % k : ℕ) := by
    exact_mod_cast Nat.div_add_mod w k |>.symm
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [show (h * w / k : ℝ) = ((h * (w / k : ℕ) : ℤ) : ℝ) + h * (w % k : ℕ) / k by
    rw [Int.cast_mul, Int.cast_natCast]
    nth_rewrite 1 [hw]
    field_simp, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [show Complex.exp (2 * Real.pi * Complex.I * ((h * (w / k : ℕ) : ℤ) : ℝ)) = 1 by
    rw [← Complex.exp_int_mul_two_pi_mul_I <| h * (w / k : ℕ)]
    congr 1
    push_cast
    ring, one_mul]

end

section
variable {f : ℕ → ℂ} (hf0 : f 0 = 0)
include hf0

/-- `f(u) = ∑_{1 ≤ m ≤ u} (f(m) - f(m-1))` when `f(0) = 0`. -/
theorem eq_sum_Icc_sub (u : ℕ) :
    f u = ∑ m ∈ Icc 1 u, (f m - f (m - 1)) := by
  induction u with
  | zero => simp [hf0]
  | succ u ih => rw [sum_Icc_succ_top <| by omega, ← ih, Nat.add_sub_cancel]; ring

/-- A sum over `[1, N]` restricted by a condition, through the increments of `f`. -/
theorem sum_filter_eq_sum_sub (N : ℕ) (p : ℕ → Prop)
    [DecidablePred p] :
    ∑ u ∈ Icc 1 N |>.filter p, f u =
      ∑ m ∈ Icc 1 N, (f m - f (m - 1)) * #(Icc m N |>.filter p) := by
  rw [sum_congr rfl fun u _ => eq_sum_Icc_sub hf0 u,
    sum_comm' (t' := Icc 1 N) (s' := fun m => Icc m N |>.filter p)]
  · refine sum_congr rfl fun m _ => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  grind

end

/-- A complex sum over a residue class modulo `q` in `[1, N]` is `1/q` of the full sum, up to
the total variation. -/
theorem norm_sum_modEq_sub_le {q : ℕ} (hq : 0 < q) (v N : ℕ) {f : ℕ → ℂ} (hf0 : f 0 = 0) :
    ‖∑ u ∈ Icc 1 N |>.filter (· ≡ v [MOD q]), f u - (1 / q : ℂ) * ∑ u ∈ Icc 1 N, f u‖ ≤
      ∑ m ∈ Icc 1 N, ‖f m - f (m - 1)‖ := by
  have hfull : ∑ u ∈ Icc 1 N, f u =
      ∑ m ∈ Icc 1 N, (f m - f (m - 1)) * ((N + 1 - m : ℕ) : ℂ) := by
    have := sum_filter_eq_sum_sub hf0 N fun _ => True
    rw [filter_true_of_mem fun _ _ => trivial] at this
    rw [this]
    refine sum_congr rfl fun m _ => ?_
    rw [filter_true_of_mem fun _ _ => trivial, Nat.card_Icc]
  rw [sum_filter_eq_sum_sub hf0, hfull, mul_sum, ← sum_sub_distrib]
  refine norm_sum_le _ _ |>.trans <| sum_le_sum fun m hm => ?_
  obtain ⟨hm1, hmN⟩ := mem_Icc.1 hm
  have h := Sieve.abs_card_modEq_sub_le hq v hm1 (by omega : m ≤ N + 1)
  rw [show (f m - f (m - 1)) * (#(Icc m N |>.filter (· ≡ v [MOD q])) : ℂ) -
      1 / q * ((f m - f (m - 1)) * ((N + 1 - m : ℕ) : ℂ)) =
      (f m - f (m - 1)) * (((#(Icc m N |>.filter (· ≡ v [MOD q])) : ℝ) -
        ((N + 1 - m : ℕ) : ℝ) / q : ℝ) : ℂ) by push_cast; ring, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) h

/-- By the Chinese remainder theorem, `m ∣ w ∧ w ≡ a (mod k)` is a residue class modulo
`m k`, for coprime `m, k`. -/
theorem exists_modEq_iff {m k : ℕ} (hmk : Nat.Coprime m k) (a : ℕ) :
    ∃ v, ∀ w, m ∣ w ∧ w ≡ a [MOD k] ↔ w ≡ v [MOD m * k] := by
  obtain ⟨v, hv₁, hv₂⟩ := Nat.chineseRemainder hmk 0 a
  refine ⟨v, fun w => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hmk, ← Nat.modEq_zero_iff_dvd]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.trans hv₁.symm, h₂.trans hv₂.symm⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.trans hv₁, h₂.trans hv₂⟩

/-- **The twisted progression sum (6.29).** For `m ≥ 1` coprime to `k ≥ 1` and `f(0) = 0`,
`∑_{w ≤ N, m ∣ w} f(w) e(hw/k) = κ_{h,k} m⁻¹ ∑_{w ≤ N} f(w)` up to `k` times the total
variation of `f`. -/
theorem norm_sum_dvd_twist_sub_le {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hmk : Nat.Coprime m k)
    (h : ℤ) (N : ℕ) {f : ℕ → ℂ} (hf0 : f 0 = 0) :
    ‖∑ w ∈ Icc 1 N |>.filter (m ∣ ·), f w * addTwist h k w -
        twistMean h k * (∑ w ∈ Icc 1 N, f w) / m‖ ≤
      k * ∑ w ∈ Icc 1 N, ‖f w - f (w - 1)‖ := by
  -- split by the residue of `w` modulo `k`
  have hsplit : ∑ w ∈ Icc 1 N |>.filter (m ∣ ·), f w * addTwist h k w =
      ∑ a ∈ range k, addTwist h k a *
        ∑ w ∈ (Icc 1 N |>.filter (m ∣ ·)).filter (· % k = a), f w := by
    rw [← sum_fiberwise_of_maps_to (g := (· % k)) (t := range k)
      fun w _ => mem_range.2 <| Nat.mod_lt w hk]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [addTwist_mod h hk w, mem_filter.1 hw |>.2, mul_comm]
  have hclass : ∀ a ∈ range k, ∃ v, (Icc 1 N |>.filter (m ∣ ·)).filter (· % k = a) =
      (Icc 1 N).filter (· ≡ v [MOD m * k]) := by
    intro a ha
    obtain ⟨v, hv⟩ := exists_modEq_iff hmk a
    refine ⟨v, ?_⟩
    rw [filter_filter]
    refine filter_congr fun w _ => ?_
    rw [← hv]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt <| mem_range.1 ha]
  have hmain : twistMean h k * (∑ w ∈ Icc 1 N, f w) / m =
      ∑ a ∈ range k, addTwist h k a * (1 / ((m * k : ℕ) : ℂ) * ∑ w ∈ Icc 1 N, f w) := by
    rw [← sum_mul, twistMean]
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
  rw [hsplit, hmain, ← sum_sub_distrib]
  refine norm_sum_le _ _ |>.trans ?_
  calc _
      ≤ ∑ _a ∈ range k, ∑ w ∈ Icc 1 N, ‖f w - f (w - 1)‖ := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨v, hv⟩ := hclass a ha
        rw [← mul_sub, norm_mul, norm_addTwist, one_mul, hv]
        have := norm_sum_modEq_sub_le (Nat.mul_pos hm hk) v N hf0
        assumption
    _ = _ := by
        simp

/-- `|v^{iτ} - u^{iτ}| ≤ |τ| (v - u)/u` for `0 < u ≤ v`. -/
theorem norm_cpow_sub_cpow_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (τ : ℝ) :
    ‖(v : ℂ) ^ ((τ : ℂ) * Complex.I) - (u : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤
      |τ| * (v - u) / u := by
  have hv := hu.trans_le huv
  have hcpow : ∀ y : ℝ, 0 < y →
      (y : ℂ) ^ ((τ : ℂ) * Complex.I) = Complex.exp (Complex.I * ((τ * Real.log y : ℝ) : ℂ)) := by
    intro y hy
    rw [Complex.cpow_def_of_ne_zero <| by exact_mod_cast hy.ne', ← Complex.ofReal_log hy.le]
    congr 1
    push_cast
    ring
  rw [hcpow v hv, hcpow u hu]
  have hsplit : Complex.exp (Complex.I * ((τ * Real.log v : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((τ * Real.log u : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((τ * Real.log u : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((τ * Real.log v - τ * Real.log u : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hsplit, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, Real.exp_zero, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  have hlog : 0 ≤ Real.log v - Real.log u := by
    linarith [Real.log_le_log hu huv]
  have hlog' : Real.log v - Real.log u ≤ (v - u) / u := by
    rw [← Real.log_div hv.ne' hu.ne']
    refine Real.log_le_sub_one_of_pos (div_pos hv hu) |>.trans_eq ?_
    field_simp
  rw [abs_of_nonneg hlog, mul_div_assoc]
  gcongr

/-- **The total variation of the smooth weight.** For `ψ₁` differentiable with
`|ψ₁| ≤ M₁(0)`, `|ψ₁'| ≤ M₁(1)` and `ψ₁(y) ≠ 0 → y ≥ 1`, and `Y > 0`, the weight
`w ↦ ψ₁(w/Y) w^{iτ}` has total variation `≤ N (M₁(1) + |τ| M₁(0)) / Y` on `[1, N]`. -/
theorem sum_norm_sub_le {ψ₁ : ℝ → ℂ} (hd : Differentiable ℝ ψ₁) {M₀ M₁ : ℝ}
    (h₀ : ∀ y, ‖ψ₁ y‖ ≤ M₀) (h₁ : ∀ y, ‖deriv ψ₁ y‖ ≤ M₁) (hs : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y)
    {Y : ℝ} (hY : 0 < Y) (τ : ℝ) (N : ℕ) :
    ∑ w ∈ Icc 1 N, ‖ψ₁ (w / Y) * (w : ℂ) ^ ((τ : ℂ) * Complex.I) -
        ψ₁ ((w - 1 : ℕ) / Y) * ((w - 1 : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤
      N * ((M₁ + |τ| * M₀) / Y) := by
  have hterm : ∀ w ∈ Icc 1 N, ‖ψ₁ (w / Y) * (w : ℂ) ^ ((τ : ℂ) * Complex.I) -
      ψ₁ ((w - 1 : ℕ) / Y) * ((w - 1 : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤
        (M₁ + |τ| * M₀) / Y := by
    intro w hw
    have hw1 := mem_Icc.1 hw |>.1
    have hcast : ((w - 1 : ℕ) : ℝ) = w - 1 := by rw [Nat.cast_sub hw1, Nat.cast_one]
    have hw0 : (0 : ℝ) < w := by exact_mod_cast hw1
    have hsplit : ψ₁ (w / Y) * (w : ℂ) ^ ((τ : ℂ) * Complex.I) -
        ψ₁ ((w - 1 : ℕ) / Y) * ((w - 1 : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I) =
        (ψ₁ (w / Y) - ψ₁ ((w - 1 : ℕ) / Y)) * (w : ℂ) ^ ((τ : ℂ) * Complex.I) +
          ψ₁ ((w - 1 : ℕ) / Y) * ((w : ℂ) ^ ((τ : ℂ) * Complex.I) -
            ((w - 1 : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)) := by ring
    rw [hsplit]
    refine norm_add_le _ _ |>.trans ?_
    -- the change of `ψ₁`
    have hA : ‖(ψ₁ (w / Y) - ψ₁ ((w - 1 : ℕ) / Y)) * (w : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤
        M₁ / Y := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hw1]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, Real.rpow_zero, mul_one]
      have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (fun y _ => hd y)
        (fun y _ => h₁ y) convex_univ (Set.mem_univ <| ((w - 1 : ℕ) : ℝ) / Y)
        <| Set.mem_univ <| (w : ℝ) / Y
      refine this.trans_eq ?_
      rw [hcast, show (w : ℝ) / Y - (w - 1) / Y = 1 / Y by ring, Real.norm_eq_abs,
        abs_of_pos <| by positivity]
      ring
    -- the change of `w^{iτ}`
    have hB : ‖ψ₁ ((w - 1 : ℕ) / Y) * ((w : ℂ) ^ ((τ : ℂ) * Complex.I) -
        ((w - 1 : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I))‖ ≤ |τ| * M₀ / Y := by
      by_cases h0 : ψ₁ ((w - 1 : ℕ) / Y) = 0
      · rw [h0, zero_mul, norm_zero]
        have := norm_nonneg (ψ₁ 0) |>.trans <| h₀ 0
        positivity
      · have h1 := hs _ h0
        rw [le_div_iff₀ hY, one_mul] at h1
        have hu := hY.trans_le h1
        have hle : ((w - 1 : ℕ) : ℝ) ≤ w := by rw [hcast]; linarith
        rw [norm_mul]
        have hc := norm_cpow_sub_cpow_le hu hle τ
        rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at hc
        have hdiff : |τ| * ((w : ℝ) - ((w - 1 : ℕ) : ℝ)) / ((w - 1 : ℕ) : ℝ) ≤ |τ| / Y := by
          rw [hcast, sub_sub_cancel, mul_one, ← hcast]
          exact div_le_div_of_nonneg_left (abs_nonneg τ) hY h1
        calc _ ≤ _ :=
              mul_le_mul (h₀ _) (hc.trans hdiff) (norm_nonneg _)
                <| norm_nonneg (ψ₁ 0) |>.trans <| h₀ 0
          _ = _ := by ring
    exact le_of_le_of_eq (add_le_add hA hB) <| by ring
  exact le_of_le_of_eq (sum_le_sum hterm) <| by simp

end

/-!
# One progression of the low-frequency sum

Steps 2–3 of Lemma E2 (`blueprint/two_sided_correlation.md` §6.2) for one modulus `m`
(`m = l_Q` for a slot tuple, or `m = 1` for the constant term). For marks `H` with
`H(mn) = H(n)` (U8) and a model `A` supported on `D`, with every `m d` coprime to `k` (U3),
the progression sum `P_m = ∑_{w ≤ N, m ∣ w} G(w) e(hw/k) H(w)` is
`κ_{h,k} S Ā / m`, with `S = ∑_{w ≤ N} G(w)` and `Ā = ∑_d A_d / d`, up to

* the model error `M₀ √2 √C_N (Y/m) ρ^{1/2}`, by Cauchy–Schwarz and E1(c) at the scale
  `R = Y/m` (`LowFreq.norm_sum_mul_sub_model_le`);
* the progression errors `(∑_d |A_d|) k TV(G)` (`LowFreq.norm_sum_dvd_sub_le`).
-/

section
open Finset

/-- The divisor sum of a model supported on `D`, for `n ≠ 0`. -/
theorem sum_divisors_eq_sum_filter {A : ℕ → ℂ} {D : Finset ℕ} (hA : ∀ d, A d ≠ 0 → d ∈ D)
    {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, A d = ∑ d ∈ D, if d ∣ n then A d else 0 := by
  rw [← sum_filter]
  have h₁ : ∑ d ∈ n.divisors, A d = ∑ d ∈ n.divisors ∩ D, A d := by
    refine (sum_subset inter_subset_left fun d hd hd' => ?_).symm
    by_contra h
    exact hd' <| mem_inter.2 ⟨hd, hA d h⟩
  rw [h₁]
  congr 1
  ext d
  simp only [mem_inter, Nat.mem_divisors, mem_filter]
  tauto

/-- **Steps 2–3, the algebra.** For `H(mn) = H(n)` and a model supported on `D`,
`P_m = ∑_d A_d ∑_{w ≤ N, md ∣ w} Φ(w) + ∑_{w ≤ N, m ∣ w} Φ(w) (H - ∑_{d ∣ ·} A_d)(w/m)`. -/
theorem sum_dvd_eq {Φ H A : ℕ → ℂ} {D : Finset ℕ} (hA : ∀ d, A d ≠ 0 → d ∈ D) {m : ℕ}
    (hm : 0 < m) (hH : ∀ n, H (m * n) = H n) (Nw : ℕ) :
    ∑ w ∈ (Icc 1 Nw).filter (m ∣ ·), Φ w * H w =
      ∑ d ∈ D, A d * ∑ w ∈ (Icc 1 Nw).filter (m * d ∣ ·), Φ w +
        ∑ w ∈ (Icc 1 Nw).filter (m ∣ ·),
          Φ w * (H (w / m) - ∑ d ∈ (w / m).divisors, A d) := by
  have hw : ∀ w ∈ (Icc 1 Nw).filter (m ∣ ·), Φ w * H w =
      (∑ d ∈ D, A d * if m * d ∣ w then Φ w else 0) +
        Φ w * (H (w / m) - ∑ d ∈ (w / m).divisors, A d) := by
    intro w hw'
    obtain ⟨hw₁, hmw⟩ := mem_filter.1 hw'
    have hw0 : w ≠ 0 := by have := (mem_Icc.1 hw₁).1; omega
    have hq0 : w / m ≠ 0 := by
      intro h
      rw [Nat.div_eq_zero_iff_lt hm] at h
      exact hw0 <| Nat.eq_zero_of_dvd_of_lt hmw h
    rw [show H w = H (w / m) by rw [← hH <| w / m, Nat.mul_div_cancel' hmw], sum_divisors_eq_sum_filter hA hq0, mul_sub, mul_sum]
    have : ∀ d ∈ D, (Φ w * if d ∣ w / m then A d else 0) =
        A d * if m * d ∣ w then Φ w else 0 := by
      intro d _
      by_cases hd : m * d ∣ w
      · rw [ite_eq_left <| (Nat.dvd_div_iff_mul_dvd hmw).2 hd, ite_eq_left hd]
        ring
      · simp [*]
    rw [sum_congr rfl this]
    ring
  rw [sum_congr rfl hw, sum_add_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sum, ← sum_filter, filter_filter]
  congr 2
  refine filter_congr fun w _ => ?_
  constructor
  · simp
  · exact fun h => ⟨(Dvd.intro d rfl).trans h, h⟩

/-- **Step 2, the model error.** If `|Φ| ≤ M₀`, `Φ(w) ≠ 0 → Y < w`, `m ≤ Y` and the model
error `E` has `∑_{R < n ≤ 2R} |E(n)|² ≤ C_N R ρ` at `R = Y/m`, then
`|∑_{w ≤ 2Y, m ∣ w} Φ(w) E(w/m)| ≤ M₀ √2 √C_N (Y/m) √ρ`. -/
theorem norm_sum_mul_sub_model_le {Φ E : ℕ → ℂ} {M₀ Y CNN ρ : ℝ} (hM₀ : 0 ≤ M₀)
    (hρ : 0 ≤ ρ) (hΦ : ∀ w, ‖Φ w‖ ≤ M₀) (hΦs : ∀ w : ℕ, Φ w ≠ 0 → Y < w) {m : ℕ}
    (hm : 0 < m) (hmY : (m : ℝ) ≤ Y)
    (hE : ∑ n ∈ Ioc ⌊Y / m⌋₊ ⌊2 * (Y / m)⌋₊, ‖E n‖ ^ 2 ≤ CNN * (Y / m) * ρ) :
    ‖∑ w ∈ Icc 1 ⌊2 * Y⌋₊ |>.filter (m ∣ ·), Φ w * E (w / m)‖ ≤
      M₀ * (Real.sqrt 2 * Real.sqrt CNN * (Y / m) * Real.sqrt ρ) := by
  set R := Y / m with hR
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hR1 : 1 ≤ R := by rw [hR, le_div_iff₀ hm', one_mul]; exact hmY
  set I := Ioc ⌊R⌋₊ ⌊2 * R⌋₊
  set F := (Icc 1 ⌊2 * Y⌋₊ |>.filter (m ∣ ·)).filter fun w : ℕ => Y < w
  -- only `Y < w ≤ 2Y` contribute, and `w ↦ w/m` maps them into `(R, 2R]`
  have h1 : ‖∑ w ∈ Icc 1 ⌊2 * Y⌋₊ |>.filter (m ∣ ·), Φ w * E (w / m)‖ ≤
      M₀ * ∑ w ∈ F, ‖E <| w / m‖ := by
    refine norm_sum_le _ _ |>.trans ?_
    rw [mul_sum, show (∑ w ∈ F, M₀ * ‖E <| w / m‖) = ∑ w ∈ Icc 1 ⌊2 * Y⌋₊ |>.filter (m ∣ ·),
      if Y < w then M₀ * ‖E <| w / m‖ else 0 from sum_filter _ _]
    refine sum_le_sum fun w _ => ?_
    split_ifs with hw
    · rw [norm_mul]
      bound
    · rw [show Φ w = 0 by
          by_contra h
          exact hw <| hΦs w h, zero_mul, norm_zero]
  have hinj : Set.InjOn (· / m) (F : Set ℕ) := by
    intro w₁ hw₁ w₂ hw₂ h
    have h₁ := mem_filter.1 (mem_filter.1 hw₁).1 |>.2
    have h₂ := mem_filter.1 (mem_filter.1 hw₂).1 |>.2
    simp only at h
    rw [← Nat.mul_div_cancel' h₁, ← Nat.mul_div_cancel' h₂, h]
  have himg : F.image (· / m) ⊆ I := by
    intro n hn
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hn
    obtain ⟨⟨hw₁, hmw⟩, hYw⟩ := mem_filter.1 hw |>.imp_left mem_filter.1
    have hwN := mem_Icc.1 hw₁ |>.2
    have hcast : ((w / m : ℕ) : ℝ) = w / m := Nat.cast_div hmw hm'.ne'
    have hw2 : (w : ℝ) ≤ 2 * Y := Nat.cast_le.2 hwN |>.trans <| Nat.floor_le <| by
      linarith
    refine mem_Ioc.2 ⟨?_, ?_⟩
    · rw [← Nat.cast_lt (α := ℝ), hcast]
      refine Nat.floor_le (by linarith) |>.trans_lt ?_
      exact div_lt_div_of_pos_right hYw hm'
    · refine Nat.le_floor ?_
      rw [hcast, hR, mul_div_assoc']
      exact div_le_div_of_nonneg_right hw2 hm'.le
  have h2 : ∑ w ∈ F, ‖E <| w / m‖ ≤ ∑ n ∈ I, ‖E n‖ := by
    rw [← sum_image (f := fun n => ‖E n‖) hinj]
    exact sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => norm_nonneg _
  -- Cauchy–Schwarz on `(R, 2R]`, which has at most `2R` points
  have h3 : (∑ n ∈ I, ‖E n‖) ^ 2 ≤ 2 * R * (CNN * R * ρ) := by
    have := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) fun n => ‖E n‖
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at this
    refine this.trans ?_
    exact mul_le_mul (by
      rw [Nat.card_Ioc]
      have h₁ := Nat.floor_le <| show 0 ≤ 2 * R by linarith
      have h₂ := Nat.lt_floor_add_one R
      rw [Nat.cast_sub <| Nat.floor_le_floor <| by linarith]
      linarith) hE (sum_nonneg fun _ _ => by positivity) <| by linarith
  have h4 : ∑ n ∈ I, ‖E n‖ ≤ Real.sqrt 2 * Real.sqrt CNN * R * Real.sqrt ρ := by
    have hsq : Real.sqrt (2 * R * (CNN * R * ρ)) =
        Real.sqrt 2 * Real.sqrt CNN * R * Real.sqrt ρ := by
      rw [show 2 * R * (CNN * R * ρ) = CNN * (2 * (R ^ 2 * ρ)) by ring,
        Real.sqrt_mul' _ <| by positivity, Real.sqrt_mul' _ <| by positivity,
        Real.sqrt_mul' _ hρ, Real.sqrt_sq <| by linarith]
      ring
    rw [← hsq]
    exact Real.le_sqrt_of_sq_le h3
  exact le_trans h1 <| le_trans (mul_le_mul_of_nonneg_left h2 hM₀) <| mul_le_mul_of_nonneg_left h4 hM₀

/-- **Steps 2–3 for one modulus.** With the hypotheses of `sum_dvd_eq` and
`norm_sum_mul_sub_model_le`, `m d` coprime to `k` on the support and `G(0) = 0`,
`|P_m - κ_{h,k} S Ā / m| ≤ M₀ √2 √C_N (Y/m) √ρ + (∑_{d ∈ D} |A_d|) k TV(G)`. -/
theorem norm_sum_dvd_sub_le {G H A : ℕ → ℂ} {D : Finset ℕ} (hA : ∀ d, A d ≠ 0 → d ∈ D)
    (hD : ∀ d ∈ D, 0 < d) {M₀ Y CNN ρ : ℝ} (hM₀ : 0 ≤ M₀) (hρ : 0 ≤ ρ) {h : ℤ} {k : ℕ}
    (hk : 0 < k) (hG0 : G 0 = 0) (hΦ : ∀ w, ‖G w * LowFreq.addTwist h k w‖ ≤ M₀)
    (hΦs : ∀ w : ℕ, G w * LowFreq.addTwist h k w ≠ 0 → Y < w) {m : ℕ} (hm : 0 < m)
    (hmY : (m : ℝ) ≤ Y) (hH : ∀ n, H (m * n) = H n)
    (hcop : ∀ d ∈ D, A d ≠ 0 → Nat.Coprime (m * d) k)
    (hE : ∑ n ∈ Ioc ⌊Y / m⌋₊ ⌊2 * (Y / m)⌋₊, ‖H n - ∑ d ∈ n.divisors, A d‖ ^ 2 ≤
      CNN * (Y / m) * ρ) :
    ‖∑ w ∈ Icc 1 ⌊2 * Y⌋₊ |>.filter (m ∣ ·), G w * LowFreq.addTwist h k w * H w -
        twistMean h k * (∑ w ∈ Icc 1 ⌊2 * Y⌋₊, G w) * (∑ d ∈ D, A d / d) / m‖ ≤
      M₀ * (Real.sqrt 2 * Real.sqrt CNN * (Y / m) * Real.sqrt ρ) +
        (∑ d ∈ D, ‖A d‖) * (k * ∑ w ∈ Icc 1 ⌊2 * Y⌋₊, ‖G w - G (w - 1)‖) := by
  set Nw := ⌊2 * Y⌋₊
  set S := ∑ w ∈ Icc 1 Nw, G w
  set TV := ∑ w ∈ Icc 1 Nw, ‖G w - G (w - 1)‖
  rw [sum_dvd_eq (Φ := fun w => G w * addTwist h k w) hA hm hH Nw]
  have hmain : twistMean h k * S * (∑ d ∈ D, A d / d) / m =
      ∑ d ∈ D, A d * (twistMean h k * S / (m * d : ℕ)) := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hD d hd |>.ne'
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
  rw [hmain, add_sub_right_comm, ← sum_sub_distrib]
  refine norm_add_le _ _ |>.trans ?_
  refine add_le_add ?_ (norm_sum_mul_sub_model_le hM₀ hρ hΦ hΦs hm hmY hE) |>.trans_eq
    <| add_comm _ _
  · -- the progression errors
    refine norm_sum_le _ _ |>.trans ?_
    rw [sum_mul]
    refine sum_le_sum fun d hd => ?_
    rw [← mul_sub, norm_mul]
    by_cases hAd : A d = 0
    · simp [*]
    · refine mul_le_mul_of_nonneg_left ?_ <| norm_nonneg _
      exact norm_sum_dvd_twist_sub_le (Nat.mul_pos hm <| hD d hd) hk (hcop d hd hAd) h Nw
        hG0

end

/-!
# Inputs to the low-frequency bound

The remaining pieces of Lemma E2 (`blueprint/two_sided_correlation.md` §6.2).

* Step 1 (`LowFreq.twistedPoly_eq`): the endpoint polynomial is
  `Y⁻¹ (∑_Q B(init Q) P_{l_Q} - C_B P_1)`, with the progression sums
  `P_m = ∑_{w ≤ 2Y, m ∣ w} ψ₁(w/Y) w^{iτ} e(hw/k) H_m(w)` and `τ = σ + t`.
* Step 5 (`LowFreq.norm_combine_le`): the main terms `Θ/l_Q` cancel against `C_B Θ`, since
  `C_B = ∑_Q B(init Q)/l_Q` over the same tuples.
* `ψ₁(1) = 0` for a continuous piece supported in `[1, 2]`.
* The growth facts of O2: `3L^{0.47} ≤ (c/2) L/T²⁰`, `K L^C e^{2L^{0.47}} ≤ exp((c/2) L/T²⁰)`
  and `L ≤ x^{1 - c/T²⁰}`.
-/

/-! ### Step 1: the progression sums -/

open Filter Finset

/-- The smooth weight `ψ₁(w/Y) w^{iτ}`. -/
noncomputable def lowWeight (ψ₁ : ℝ → ℂ) (Y τ : ℝ) (w : ℕ) : ℂ :=
  ψ₁ (w / Y) * (w : ℂ) ^ ((τ : ℂ) * Complex.I)

/-- The marks `H_m(n) = 𝒲(n) W_S^b(n)` with `S = unsharedSlots C`. -/
noncomputable def marks (x q q₀ : ℝ) {r : ℕ} (a : Fin r → ℝ) {ι : Type} [Fintype ι]
    [DecidableEq ι] (P : ι → Finset ℕ) {J : ℕ} (C : ι → Finset (Fin J))
    (b : (ι → Fin (J + 1) → ℕ) → ℂ) (n : ℕ) : ℂ :=
  (markedWeight Finset.univ q (fun i => band x <| a i) n : ℂ) *
    markedListWeight P q₀ (unsharedSlots C) b n

/-- The progression sum `P_m = ∑_{w ≤ 2Y, m ∣ w} ψ₁(w/Y) w^{iτ} e(hw/k) H(w)`. -/
noncomputable def progSum (ψ₁ : ℝ → ℂ) (Y τ : ℝ) (h : ℤ) (k : ℕ) (H : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ w ∈ Icc 1 ⌊2 * Y⌋₊ |>.filter (m ∣ ·), lowWeight ψ₁ Y τ w * addTwist h k w * H w

/-- **Step 1.** The endpoint polynomial in terms of the progression sums. -/
theorem twistedPoly_eq (x q q₀ : ℝ) {r d : ℕ} (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ)
    (Bc : (Fin d → ℕ) → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ)
    {J : ℕ} (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ) {ψ₁ : ℝ → ℂ}
    (hψs : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y) {Y : ℝ} (hY : 1 ≤ Y) (σ : ℝ) (h : ℤ) (k : ℕ) (t : ℝ) :
    twistedPoly Y (endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ) h k t =
      (Y : ℂ)⁻¹ * (∑ Q ∈ slotTuples x u v, (Bc <| Fin.init Q : ℂ) *
          progSum ψ₁ Y (σ + t) h k (marks x q q₀ a P C b) (∏ i, Q i) -
        (slotMean x u v Bc : ℂ) * progSum ψ₁ Y (σ + t) h k (marks x q q₀ a P C b) 1) := by
  unfold twistedPoly
  congr 1
  set Nw := ⌊2 * Y⌋₊
  set Φ : ℕ → ℂ := fun w => lowWeight ψ₁ Y (σ + t) w * addTwist h k w * marks x q q₀ a P C b w
  -- extend the sum to `[1, 2Y]`: `ψ₁(w/Y) = 0` for `w < Y`
  have hY0 : 0 < Y := by linarith
  have hext : ∑ w ∈ Icc ⌈Y⌉₊ Nw, endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w *
        Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) *
        (w : ℂ) ^ ((t : ℂ) * Complex.I) =
      ∑ w ∈ Icc 1 Nw, endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w *
        Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) *
        (w : ℂ) ^ ((t : ℂ) * Complex.I) := by
    refine sum_subset (Icc_subset_Icc_left <| Nat.one_le_iff_ne_zero.2
      (Nat.ceil_pos.2 hY0).ne') fun w hw hw' => ?_
    have hwY : (w : ℝ) < Y := by
      have : w < ⌈Y⌉₊ := by
        by_contra h'
        exact hw' <| mem_Icc.2 ⟨not_lt.1 h', mem_Icc.1 hw |>.2⟩
      exact Nat.lt_ceil.1 this
    simp [endpointCoeff, show ψ₁ (w / Y) = 0 by
      by_contra h'
      have := hψs _ h'
      rw [le_div_iff₀ hY0, one_mul] at this
      linarith]
  have hterm : ∀ w ∈ Icc 1 Nw, endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w *
        Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) *
        (w : ℂ) ^ ((t : ℂ) * Complex.I) =
      Φ w * ((slotCount x u v Bc w : ℂ) - (slotMean x u v Bc : ℂ)) := by
    intro w hw
    have hw0 : (w : ℂ) ≠ 0 := by
      have := mem_Icc.1 hw |>.1
      exact_mod_cast (show w ≠ 0 by omega)
    simp only [Φ, endpointCoeff, centeredCore, lowWeight, addTwist, marks]
    rw [show ((σ + t : ℝ) : ℂ) * Complex.I = (σ : ℂ) * Complex.I + (t : ℂ) * Complex.I by
      push_cast; ring, Complex.cpow_add _ _ hw0]
    push_cast
    ring
  rw [hext, sum_congr rfl hterm]
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · -- the tuple term
    simp only [show ∀ w, (slotCount x u v Bc w : ℂ) =
        ∑ Q ∈ slotTuples x u v, if ∏ i, Q i ∣ w then (Bc <| Fin.init Q : ℂ) else 0 by
      intro w
      rw [slotCount, ← sum_filter]
      push_cast
      rfl, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => ?_
    rw [progSum, mul_sum, sum_filter]
    grind
  · rw [progSum, filter_true_of_mem fun w _ => one_dvd w, mul_sum]
    exact sum_congr rfl fun w _ => mul_comm _ _

/-! ### Step 5: the cancellation -/

/-- **Step 5.** If `|P_{l_Q} - Θ/l_Q| ≤ αY/l_Q + β` for every slot tuple and
`|P_1 - Θ| ≤ αY + β`, then, since `C_B = ∑_Q B(init Q)/l_Q`,
`|∑_Q B(init Q) P_{l_Q} - C_B P_1| ≤ 2αY ∑_Q 1/l_Q + β (#Q + ∑_Q 1/l_Q)`. -/
theorem norm_combine_le {d : ℕ} {Ts : Finset (Fin (d + 1) → ℕ)} {Bc : (Fin d → ℕ) → ℝ}
    (hBc : ∀ Q, |Bc Q| ≤ 1) (hl : ∀ Q ∈ Ts, 0 < ∏ i, Q i) {Pm : ℕ → ℂ} {Θ : ℂ}
    {α β Y : ℝ}
    (hΔ : ∀ Q ∈ Ts, ‖Pm (∏ i, Q i) - Θ / ((∏ i, Q i : ℕ) : ℂ)‖ ≤
      α * Y / (∏ i, Q i : ℕ) + β)
    (hΔ₁ : ‖Pm 1 - Θ‖ ≤ α * Y + β) :
    ‖∑ Q ∈ Ts, (Bc <| Fin.init Q : ℂ) * Pm (∏ i, Q i) -
        ((∑ Q ∈ Ts, Bc (Fin.init Q) / ∏ i, (Q i : ℝ) : ℝ) : ℂ) * Pm 1‖ ≤
      2 * α * Y * (∑ Q ∈ Ts, 1 / ∏ i, (Q i : ℝ)) +
        β * (#Ts + ∑ Q ∈ Ts, 1 / ∏ i, (Q i : ℝ)) := by
  set Sinv := ∑ Q ∈ Ts, 1 / ∏ i, (Q i : ℝ)
  set CB := ∑ Q ∈ Ts, Bc (Fin.init Q) / ∏ i, (Q i : ℝ)
  have hcast : ∀ Q : Fin (d + 1) → ℕ, ((∏ i, Q i : ℕ) : ℝ) = ∏ i, (Q i : ℝ) := fun Q => by
    push_cast; rfl
  have hCB : |CB| ≤ Sinv := by
    refine abs_sum_le_sum_abs _ _ |>.trans <| sum_le_sum fun Q hQ => ?_
    have hpos : (0 : ℝ) < ∏ i, (Q i : ℝ) := by rw [← hcast]; exact_mod_cast hl Q hQ
    rw [abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (hBc _) hpos.le
  -- the main terms cancel
  have hsplit : ∑ Q ∈ Ts, (Bc <| Fin.init Q : ℂ) * Pm (∏ i, Q i) - (CB : ℂ) * Pm 1 =
      ∑ Q ∈ Ts, (Bc <| Fin.init Q : ℂ) * (Pm (∏ i, Q i) - Θ / ((∏ i, Q i : ℕ) : ℂ)) -
        (CB : ℂ) * (Pm 1 - Θ) := by
    have : (CB : ℂ) * Θ = ∑ Q ∈ Ts, (Bc <| Fin.init Q : ℂ) * (Θ / ((∏ i, Q i : ℕ) : ℂ)) := by
      simp only [CB, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun Q _ => ?_
      push_cast
      ring
    simp only [mul_sub, sum_sub_distrib]
    rw [← this]
    ring
  rw [hsplit]
  refine norm_sub_le _ _ |>.trans ?_
  have h₁ : ‖∑ Q ∈ Ts, (Bc <| Fin.init Q : ℂ) * (Pm (∏ i, Q i) - Θ / ((∏ i, Q i : ℕ) : ℂ))‖ ≤
      α * Y * Sinv + β * #Ts := by
    refine norm_sum_le _ _ |>.trans ?_
    calc _ ≤ ∑ Q ∈ Ts, (α * Y * (1 / ∏ i, (Q i : ℝ)) + β) := by
          refine sum_le_sum fun Q hQ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hb := hΔ Q hQ
          rw [hcast] at hb
          exact le_of_le_of_eq (mul_le_mul (hBc _) hb (norm_nonneg _) zero_le_one) <| by ring
      _ = _ := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm β]
  have h₂ : ‖(CB : ℂ) * (Pm 1 - Θ)‖ ≤ Sinv * (α * Y + β) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hCB hΔ₁ (norm_nonneg _) <| abs_nonneg _ |>.trans hCB
  linarith

/-! ### The cutoff piece -/

/-- A continuous piece supported in `[1, 2]` vanishes at `1`, so `ψ₁(y) ≠ 0` forces
`y > 1`. -/
theorem one_lt_of_ne_zero {ψ₁ : ℝ → ℂ} (hc : Continuous ψ₁)
    (hs : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) {y : ℝ} (hy : ψ₁ y ≠ 0) : 1 < y := by
  have hsub : Set.Iio (1 : ℝ) ⊆ {y | ψ₁ y = 0} := by
    intro z hz
    by_contra h
    exact absurd (hs z h).1 <| not_le.2 hz
  have hcl :=
    IsClosed.closure_subset_iff (isClosed_eq hc continuous_const) |>.2 hsub
  rw [closure_Iio] at hcl
  have h1 := hcl <| Set.mem_Iic.2 le_rfl
  grind

/-! ### Growth facts (O2) -/

/-- `K L^a ≤ L^b` eventually, for `a < b`. -/
theorem eventually_mul_log_rpow_le (K : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, K * Real.log x ^ a ≤ Real.log x ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hab) |>.comp
      Real.tendsto_log_atTop).eventually_ge_atTop K,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hK hL
  simp only [Function.comp_apply] at hK
  rw [show Real.log x ^ b = Real.log x ^ (b - a) * Real.log x ^ a by
    rw [← Real.rpow_add hL]
    ring_nf]
  gcongr

/-- `L^A < exp(L^g)` eventually, for `g > 0`. -/
theorem eventually_rpow_lt_exp_rpow (A : ℝ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ A < Real.exp (Real.log x ^ g) := by
  filter_upwards [(tendsto_exp_div_rpow_atTop (A / g) |>.comp
    <| tendsto_rpow_atTop hg |>.comp Real.tendsto_log_atTop).eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hL
  have hx' : 1 < Real.exp (Real.log x ^ g) / (Real.log x ^ g) ^ (A / g) := hx
  rw [← Real.rpow_mul <| by linarith, mul_div_cancel₀ _ hg.ne'] at hx'
  rwa [one_lt_div <| by positivity] at hx'

section
variable {c : ℝ} (hc : 0 < c)
include hc

/-- `3 L^{0.47} ≤ (c/2) L / T²⁰` eventually. -/
theorem eventually_three_rpow_le :
    ∀ᶠ x : ℝ in atTop,
      3 * Real.log x ^ᵣ 0.47 ≤ c / 2 * Real.log x / Real.log (Real.log x) ^ 20 := by
  filter_upwards [Sieve.eventually_mul_rpow_le_log_rpow 1 20 (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_log_rpow_le (6 / c) (show (0.47 : ℝ) < 1 / 2 by norm_num),
    Sieve.tendsto_logLog.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x hT20 h47 hT1 hL
  simp only [logLog, one_mul] at hT20 hT1
  set L := Real.log x
  set T := Real.log L
  have hT20' : T ^ 20 ≤ L ^ᵣ (1 / 2) := by
    rw [← Real.rpow_natCast]
    exact_mod_cast hT20
  calc _ = c / 2 * (6 / c * L ^ᵣ 0.47) := by field_simp; ring
    _ ≤ c / 2 * L ^ᵣ (1 / 2) := by gcongr
    _ ≤ c / 2 * L / T ^ 20 :=
      le_of_eq_of_le (by rw [mul_div_assoc, show L / L ^ᵣ (1 / 2) = L ^ᵣ (1 / 2) by
      rw [div_eq_iff <| by positivity, ← Real.rpow_add hL]
      norm_num]) <| div_le_div_of_nonneg_left (by positivity) (by positivity) hT20'

/-- `K L^C e^{2 L^{0.47}} ≤ exp((c/2) L / T²⁰)` eventually: the slot margin `x^{-ε/2}`
absorbs the model mass, the moduli and the twists. -/
theorem eventually_mul_exp_le (K C : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * Real.log x ^ C * Real.exp (2 * Real.log x ^ᵣ 0.47) ≤
      Real.exp (c / 2 * Real.log x / Real.log (Real.log x) ^ 20) := by
  filter_upwards [eventually_three_rpow_le hc,
    Sieve.eventually_mul_rpow_le_log_rpow (Real.log (|K| + 1) + |C|) 1
      (show (0 : ℝ) < 0.47 by norm_num),
    Sieve.tendsto_logLog.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x h3 hK hT1 hL
  simp only [logLog, Real.rpow_one] at hK hT1
  set L := Real.log x
  set T := Real.log L
  have hK1 : 0 < |K| + 1 := by positivity
  have hLC : K * L ^ C ≤ Real.exp (L ^ᵣ 0.47) := by
    calc K * L ^ C ≤ (|K| + 1) * L ^ C :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) <| by positivity
      _ = Real.exp (Real.log (|K| + 1) + C * T) := by
          rw [Real.exp_add, Real.exp_log hK1, Real.rpow_def_of_pos hL, mul_comm C]
      _ ≤ Real.exp (L ^ᵣ 0.47) := by
          refine Real.exp_le_exp.2 <| le_trans ?_ hK
          have : C * T ≤ |C| * T := mul_le_mul_of_nonneg_right (le_abs_self C) <| by linarith
          have h0 : 0 ≤ Real.log (|K| + 1) := Real.log_nonneg <| by linarith [abs_nonneg K]
          nlinarith
  calc K * L ^ C * Real.exp (2 * L ^ᵣ 0.47)
      ≤ Real.exp (L ^ᵣ 0.47) * Real.exp (2 * L ^ᵣ 0.47) :=
        mul_le_mul_of_nonneg_right hLC (Real.exp_pos _).le
    _ = Real.exp (3 * L ^ᵣ 0.47) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 h3

end

/-- `L ≤ x^{1 - c/T²⁰}` eventually. -/
theorem eventually_log_le_rpow (c : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      Real.log x ≤ x ^ (1 - c / Real.log (Real.log x) ^ 20) := by
  filter_upwards [Sieve.tendsto_logLog.eventually_ge_atTop (max 1 <| 2 * c),
    Sieve.eventually_mul_rpow_le_log_rpow 2 1 one_pos,
    Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with x hT h2 hL hx
  simp only [logLog, Real.rpow_one] at hT h2
  set L := Real.log x
  set T := Real.log L
  have hT1 := le_of_max_le_left hT
  have hT2 := le_of_max_le_right hT
  have hT20 : T ≤ T ^ 20 := le_self_pow₀ hT1 <| by norm_num
  have hε : c / T ^ 20 ≤ 1 / 2 := by
    rw [div_le_iff₀ <| by positivity]
    linarith
  rw [Real.rpow_def_of_pos hx]
  exact le_of_eq_of_le (Real.exp_log hL).symm <| by
        refine Real.exp_le_exp.2 ?_
        nlinarith

end Erdos408.TwoSided.LowFreq
