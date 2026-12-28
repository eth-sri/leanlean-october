module

public import Erdos408.BlockSieve
public import Erdos408.Extraction.Allocation
public import Erdos408.Extraction.Sieve.Budget
public import Erdos408.Extraction.TypeII

/-!
# The smoothed rectangle statistic

Steps E0–E3 and E9–E11 of the blueprint. For slots with margin `c T⁻²⁰`,
coefficients `|𝔟| ≤ 1`, and cutoffs `Φ` in the class,

  `(L / x) |∑_p Φ((p - 1)/x) (f_𝔟(p - 1) - C_𝔟)| ≤ C T⁻³⁰⁰`.

* E0. Split `𝔟 = 𝔟⁺ - 𝔟⁻` into nonnegative parts. Then `C_𝔟 ≤ T⁴` and
  `|f_𝔟| ≤ T⁶¹` on `n ≤ x²` (`Sieve.eventually_slot_size`).
* E1. The progression lemma for the inert polynomial
  (`Sieve.eventually_progression`): at level `r ≤ x^{ε/4}`,
  `∑_r |∑_{r ∣ u+1} Φ(u/x) f_𝔟(u) H(u) - (x/r) I C_𝔟 M_x(H)|` is `O(x / L²)`
  for every `|H| ≤ 1` determined by the band primes, with the cutoff mass
  `I = x⁻¹ ∑_{u ≤ κ x} Φ(u/x)`. In each progression the band set of `u` has
  the law of the independent divisor model `M_x`, by `BlockSieve` on each
  fiber and Rankin's bound for large band parts (`Sieve.Kubilius`).
* E2. Presieve with `BlockSieve` at depth `h` on the weights `Φ P f_𝔟` and
  `Φ P` (`Sieve.eventually_presieve`). The main terms cancel; the relative
  error is `O(e^{-h} γ⁻¹) C_𝔟 = O(T²⁶ e^{-h})`.
* E3. In the surviving `z`-rough `u + 1`, discard nonsquarefree `u + 1`
  (`O(x/z)`) and `ω(u + 1) > J_c` (Rankin, `O(T⁴⁴ 2^{-J_c} x / L)`) in
  `Sieve.eventually_composite`. The rest is `∑_{2 ≤ j ≤ J_c} Comp_j / j!`,
  which is `eventually_compositeSum_sub_proxySum` plus
  `eventually_abs_proxySum_le`.
* E9–E10. This gives the statistic weighted by `P`. Remove `P` by the upper
  sieve (`BlockSieve` at `h = 2`) on `1 - P` (`Sieve.eventually_mark_removal`),
  whose divisor-model mean is `≤ K exp(-N / (12 e))`.
* E11. With `h = 2 ⌈200 s⌉`, `J_c = ⌈1001 s⌉` and `N = ⌈30000 s⌉` bands per
  cluster, every error is `≤ T⁻³⁰⁰` (`Sieve.final_budget`).
-/

public section

namespace Erdos408

open Filter Real Finset Sieve

/-- The smoothed rectangle statistic. -/
theorem eventually_smooth_rectangle (h₁ : OneSidedTypeII) (h₂ : TwoSidedCorrelation)
    (c κ CΦ) (M) (hc : 0 < c) (hκ : 1 < κ) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (Φ : ℝ → ℝ),
        AdmissibleSlots c x u v → (∀ Q, |B Q| ≤ 1) → IsCutoff κ CΦ M x Φ →
        Real.log x / x *
            |∑ p ∈ primesIcc 2 (κ * x + 1),
              Φ ((p - 1) / x) * (slotCount x u v B (p - 1) - slotMean x u v B)| ≤
          C * logLog x ^ (-300 : ℝ) := by
  refine ⟨14, ?_⟩
  filter_upwards [show ∀ᶠ x : ℝ in atTop, ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (Φ : ℝ → ℝ), AdmissibleSlots c x u v → (∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) → IsCutoff κ CΦ M x Φ → Real.log x / x * |∑ p ∈ primesIcc 2 (κ * x + 1), Φ (((p : ℝ) - 1) / x) * (slotCount x u v B (p - 1) - slotMean x u v B)| ≤ 7 * (logLog x ^ 300)⁻¹ by
      have h₃ := blockSieve
      obtain ⟨K₀, hK₀⟩ := eventually_compositeSum_sub_proxySum h₁ (1 / 2) (1 / 12) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      set K := max K₀ 1
      have hK : 1 ≤ K := le_max_right _ _
      obtain ⟨C₁, c₁, hc₁, hTII⟩ := hK₀ K (le_max_left _ _) (30000 * K) c 200 1001 κ CΦ M hc hκ
      obtain ⟨C₂, c₂, hc₂, hAll⟩ := eventually_abs_proxySum_le h₂ (1 / 2) (1 / 12) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) K (30000 * K) c 200 1001 κ CΦ M hK hc hκ
      obtain ⟨C₁₀, h10⟩ := eventually_mark_removal h₃ hK (30000 * K) (CΦ := CΦ) M hc
        (by norm_num : (0 : ℝ) < 200) hκ
      obtain ⟨CP, hpre⟩ := eventually_presieve h₃ hK (30000 * K) (CΦ := CΦ) M hc
        (by norm_num : (0 : ℝ) < 200) hκ
      obtain ⟨C₃, htail⟩ := eventually_composite h₃ hK (30000 * K) (CΦ := CΦ) M 1001 hc
        (by norm_num : (0 : ℝ) < 200) hκ
      filter_upwards [hTII, hAll, h10, hpre, htail, show ∀ᶠ x : ℝ in atTop, 1 ≤ logLog x ∧ exp (-(sieveDepth 200 x : ℝ)) ≤ (logLog x ^ 400)⁻¹ ∧ ((2 : ℝ) ^ compositeCutoff 1001 x)⁻¹ ≤ (logLog x ^ 600)⁻¹ ∧ exp (-(inertPerCluster K (30000 * K) x / (12 * exp 1))) ≤ (logLog x ^ 600)⁻¹ ∧ 1 / Real.log x ≤ (logLog x ^ 400)⁻¹ ∧ Real.log x / x ^ presieveExponent c 200 x ≤ (logLog x ^ 400)⁻¹ ∧ Real.log x ^ (- Min.min c₁ c₂) ≤ (logLog x ^ 400)⁻¹ ∧ (compositeCutoff 1001 x : ℝ) ≤ logLog x by
          have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
          filter_upwards [tendsto_logLog.eventually_ge_atTop 1,
            eventually_sieveDepth (Ch := 200) (by norm_num) 0,
            Erdos408.Sieve.eventually_presieveExponent hc (by norm_num : (0 : ℝ) < 200),
            eventually_mul_rpow_le_log_rpow 1 400 one_pos, eventually_mul_rpow_le_log_rpow 1 400 (lt_min hc₁ hc₂),
            eventually_mul_rpow_le_log_rpow 2 23 one_pos, Erdos408.Sieve.eventually_mul_logLogLog_le 1002,
            eventually_gt_atTop 0, tendsto_log_atTop.eventually_gt_atTop 0]
            with x hT ⟨_, _, hh⟩ ⟨hγ0, _, hγinv, _⟩ hL400 hLc hL23 hJ hx0 hL
          set T := logLog x
          have hT0 : 0 < T := by linarith
          have hs0 : 0 ≤ logLogLog x := by
            rw [logLogLog]
            exact log_nonneg hT
          have hpow : ∀ n : ℕ, T ^ (n : ℝ) = T ^ n := by simp
          rw [one_mul, rpow_one, show (400 : ℝ) = ((400 : ℕ) : ℝ) by norm_num, hpow] at hL400
          rw [one_mul, show (400 : ℝ) = ((400 : ℕ) : ℝ) by norm_num, hpow] at hLc
          rw [rpow_one, show (23 : ℝ) = (23 : ℕ) by norm_num, hpow] at hL23
          refine ⟨hT, hh.trans (rpow_neg_le_inv_pow hT (by norm_num)), ?_, ?_, ?_, ?_, ?_, ?_⟩
          · refine (show ((2 : ℝ) ^ compositeCutoff 1001 x)⁻¹ ≤ logLog x ^ (-(1001 * Real.log 2)) by
              rw [logLog_rpow_eq hT0, show 2 ^ compositeCutoff 1001 x = exp (compositeCutoff 1001 x * Real.log 2) by rw [← rpow_natCast, rpow_def_of_pos (by norm_num), mul_comm], ← exp_neg]
              apply exp_le_exp.2
              have hJ : 1001 * logLogLog x ≤ compositeCutoff 1001 x := Nat.le_ceil _
              have hl : 0 < Real.log 2 := by positivity
              nlinarith).trans (rpow_neg_le_inv_pow hT ?_)
            have := log_two_gt_d9
            push_cast
            linarith
          · -- `N ≥ 30000 s`, so `exp(-N/(12e)) ≤ exp(-600 s) = T⁻⁶⁰⁰`
            have hN : 30000 * logLogLog x ≤ inertPerCluster K (30000 * K) x := by
              have := Nat.le_ceil (30000 * K * logLogLog x / K)
              rw [inertPerCluster]
              have h' : 30000 * K * logLogLog x / K = 30000 * logLogLog x := by field_simp
              grind
            have he : exp 1 < 3 := exp_one_lt_three
            have h1 : 600 * logLogLog x ≤ inertPerCluster K (30000 * K) x / (12 * exp 1) := by
              rw [le_div_iff₀ (by positivity)]
              nlinarith
            calc _ ≤ exp (-(600 * logLogLog x)) :=
                  exp_le_exp.2 (by linarith)
              _ = T ^ (-(600 : ℝ)) := by rw [logLog_rpow_eq hT0]; ring_nf
              _ ≤ _ := rpow_neg_le_inv_pow hT (by norm_num)
          · rw [one_div]
            gcongr
          · -- `z = exp(γ L) ≥ exp(2T) = L²` and `L ≥ T⁴⁰⁰`
            have hγL : 2 * T ≤ presieveExponent c 200 x * Real.log x := by
              rw [one_div, inv_le_iff_one_le_mul₀ hγ0] at hγinv
              nlinarith [mul_le_mul_of_nonneg_right hL23 hγ0.le]
            have hz : Real.log x ^ 2 ≤ x ^ presieveExponent c 200 x := by
              rw [rpow_def_of_pos hx0, show Real.log x ^ 2 = exp (2 * T) by
                rw [show 2 * T = (2 : ℕ) * T by norm_num, exp_nat_mul, show exp (logLog x) = Real.log x from exp_log hL]]
              exact exp_le_exp.2 (by linarith)
            rw [div_le_iff₀ (by positivity)]
            calc _ = _ := by field_simp
              _ ≤ _ :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL400 hL.le) (by positivity)
              _ ≤ _ :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          · rw [rpow_neg hL.le]
            gcongr
          · have := Nat.ceil_lt_add_one (show 0 ≤ 1001 * logLogLog x by positivity)
            rw [compositeCutoff]
            linarith,
        eventually_slot_size hc, eventually_inertPoly_mem hK (30000 * K),
        tendsto_logLog.eventually_ge_atTop (|CP| + |C₃| + (|C₁| + |C₂|) + |C₁₀| + 2),
        eventually_ge_atTop (κ + 1), tendsto_log_atTop.eventually_ge_atTop 1]
        with x hTIIx hAllx h10x hprex htailx ⟨hT, heh, hj2, he1, hiL, hLz, hLc, hJ⟩ hsize hP hTC
          hxκ hL k hk u v B Φ hslot hB hΦ
      have hx0 : 0 < x := by linarith
      have hL0 : 0 < Real.log x := by linarith
      have hB' : ∀ Q, |B Q| ≤ 1 := fun Q => by rw [abs_le]; constructor <;> linarith [hB Q]
      set T := logLog x
      set J := compositeCutoff 1001 x
      set Pw := inertPoly (1 / 2) (1 / 12) K (30000 * K) x
      set c' := min c₁ c₂
      set C₁₂ := |C₁| + |C₂|
      have hcompsum : |∑ j ∈ Icc 2 J, (j.factorial : ℝ) ⁻¹ *
          compositeSum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B| ≤
          x / Real.log x * (J * (C₁₂ * Real.log x ^ (-c'))) := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (show ∀ j ∈ Icc 2 J, |((j.factorial : ℝ))⁻¹ * compositeSum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B| ≤ C₁₂ * (x / Real.log x * Real.log x ^ (-c')) by
            intro j hj
            obtain ⟨hj2', hjJ⟩ := mem_Icc.1 hj
            have h1 := hTIIx k hk u v B Φ j hslot hB hΦ hj2' hjJ
            have h2 := hAllx k hk u v B Φ j hslot hB hΦ hj2' hjJ
            have hpos : 0 ≤ x / Real.log x := by positivity
            have hfi : (j.factorial : ℝ) ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j))
            rw [abs_mul, abs_of_pos (inv_pos.2 (by exact_mod_cast Nat.factorial_pos j))]
            set Comp := compositeSum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B
            set Prox := proxySum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B
            have h3 : |Comp| ≤ C₁₂ * (x / Real.log x * Real.log x ^ (-c')) := by
              have e1 : C₁ * (x / Real.log x) * Real.log x ^ (-c₁) ≤
                  |C₁| * (x / Real.log x * Real.log x ^ (-c')) := by
                rw [mul_assoc]
                exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left _ _))) hpos) (by positivity)
                  (abs_nonneg _)
              have e2 : C₂ * (x / Real.log x) * Real.log x ^ (-c₂) ≤
                  |C₂| * (x / Real.log x * Real.log x ^ (-c')) := by
                rw [mul_assoc]
                exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right _ _))) hpos) (by positivity)
                  (abs_nonneg _)
              simp only [C₁₂]
              linarith [abs_sub_abs_le_abs_sub Comp Prox]
            calc _ ≤ _ := mul_le_mul_of_nonneg_right hfi (abs_nonneg _)
              _ ≤ _ := by rw [one_mul]; exact h3)).trans ?_)
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : 0 ≤ C₁₂ * (x / Real.log x * Real.log x ^ (-c')) := by positivity
        calc _
            ≤ _ :=
              mul_le_mul_of_nonneg_right (show ((J + 1 - 2 : ℕ) : ℝ) ≤ J by simp) this
          _ = _ := by ring
      have hR : |∑ p ∈ primesIcc 2 (κ * x + 1),
          Φ ((p - 1) / x) * (1 - Pw (p - 1)) * (slotCount x u v B (p - 1) - slotMean x u v B)| ≤
          x / Real.log x * (T ^ 62 * (C₁₀ * (T ^ 22 *
            exp (-(inertPerCluster K (30000 * K) x / (12 * exp 1))) + 1 / Real.log x))) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_sum (show ∀ p ∈ primesIcc 2 (κ * x + 1), |Φ ((p - 1) / x) * (1 - Pw (p - 1)) * (slotCount x u v B (p - 1) - slotMean x u v B)| ≤ T ^ 62 * (Φ ((p - 1) / x) * (1 - Pw (p - 1))) by
            intro p hp
            have h0 : 0 ≤ Φ (((p : ℝ) - 1) / x) * (1 - Pw (p - 1)) :=
              mul_nonneg (hΦ.2.1 _) (by linarith [(hP (p - 1)).2])
            rw [abs_mul, abs_of_nonneg h0, mul_comm]
            exact mul_le_mul_of_nonneg_right ((show ∀ p ∈ primesIcc 2 (κ * x + 1), |slotCount x u v B (p - 1) - slotMean x u v B| ≤ T ^ 62 by
                intro p hp
                obtain ⟨hpp, hpY⟩ := mem_primesIcc_two.1 hp
                have hp2 := hpp.two_le
                have h1 := (hsize k hk u v B hslot hB').1 (p - 1) (by omega) (by
                    rw [Nat.cast_sub (by omega), Nat.cast_one]
                    nlinarith)
                have h2 := (hsize k hk u v B hslot hB').2
                have h61 : T ^ 4 ≤ T ^ 61 := pow_le_pow_right₀ hT (by norm_num)
                have h62 : 2 * T ^ 61 ≤ T ^ 62 := by
                  have : T ^ 62 = T ^ 61 * T := pow_succ T 61
                  have hT2 : (2 : ℝ) ≤ T := by
                    have := abs_nonneg CP
                    have := abs_nonneg C₃
                    have := abs_nonneg C₁₀
                    have := abs_nonneg C₁
                    have := abs_nonneg C₂
                    linarith
                  have hT61 : 0 ≤ T ^ 61 := by positivity
                  nlinarith
                calc _ ≤ |slotCount x u v B (p - 1)| + |slotMean x u v B| := abs_sub _ _
                  _ ≤ T ^ 62 := by linarith) p hp) h0)).trans ?_
        rw [← mul_sum]
        calc _
            ≤ T ^ 62 * (C₁₀ * (x / Real.log x) * (T ^ 22 *
              exp (-(inertPerCluster K (30000 * K) x / (12 * exp 1))) + 1 / Real.log x)) :=
              mul_le_mul_of_nonneg_left (h10x Φ hΦ) (by positivity)
          _ = _ := by ring
      have hpre' := hprex k hk u v B Φ hslot hB hΦ
      have htail' := htailx k hk u v B Φ hslot hB' hΦ
      set S₀ := presieved κ x (x ^ presieveExponent c 200 x)
        (fun m => Φ (m / x) * endpoint (1 / 2) (1 / 12) K (30000 * K) x u v B m)
      set Sc := ∑ j ∈ Icc 2 J, (j.factorial : ℝ) ⁻¹ *
        compositeSum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B
      set A := ∑ p ∈ primesIcc 2 (κ * x + 1),
        Φ _ * endpoint (1 / 2) (1 / 12) K (30000 * K) x u v B (p - 1)
      set R := ∑ p ∈ primesIcc 2 (κ * x + 1),
        Φ _ * (1 - Pw (p - 1)) * (slotCount x u v B (p - 1) - slotMean x u v B)
      rw [show ∑ p ∈ primesIcc 2 (κ * x + 1), Φ ((p - 1) / x) * (slotCount x u v B (p - 1) - slotMean x u v B) = S₀ - (S₀ - A - Sc) - Sc + R by
          have : A + R = ∑ p ∈ primesIcc 2 (κ * x + 1),
              Φ ((p - 1) / x) * (slotCount x u v B (p - 1) - slotMean x u v B) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun p _ => ?_
            simp only [endpoint, Pw]
            ring
          rw [← this]
          ring]
      calc _
          ≤ _ :=
            mul_le_mul_of_nonneg_left (show |(S₀ - (S₀ - A - Sc) - Sc) + R| ≤ x / Real.log x * (CP * (T ^ 4 * T ^ 22 * exp (- sieveDepth 200 x) + T ^ 4 * (1 / Real.log x)) + C₃ * (T ^ 62 * (Real.log x / x ^ presieveExponent c 200 x) + T ^ 62 * T ^ 44 * ((2 : ℝ) ^ J)⁻¹) + J * (C₁₂ * Real.log x ^ (-c')) + T ^ 62 * (C₁₀ * (T ^ 22 * exp (-(inertPerCluster K (30000 * K) x / (12 * exp 1))) + 1 / Real.log x))) by
                have h1 : |(S₀ - (S₀ - A - Sc) - Sc) + R| ≤ |S₀| + |S₀ - A - Sc| + |Sc| + |R| := by
                  have := abs_add_le (S₀ - (S₀ - A - Sc) - Sc) R
                  have := abs_sub (S₀ - (S₀ - A - Sc)) Sc
                  have := abs_sub S₀ (S₀ - A - Sc)
                  linarith
                rw [show CP * (x / Real.log x) * (T ^ 4 * T ^ 22 * exp (- sieveDepth 200 x) + T ^ 4 * (1 / Real.log x)) = x / Real.log x * (CP * (T ^ 4 * T ^ 22 * exp (- sieveDepth 200 x) + T ^ 4 * (1 / Real.log x))) by ring] at hpre'
                rw [show C₃ * (x / Real.log x) * (T ^ 62 * (Real.log x / x ^ presieveExponent c 200 x) + T ^ 62 * T ^ 44 * ((2 : ℝ) ^ J)⁻¹) = x / Real.log x * (C₃ * (T ^ 62 * (Real.log x / x ^ presieveExponent c 200 x) + T ^ 62 * T ^ 44 * ((2 : ℝ) ^ J)⁻¹)) by ring] at htail'
                rw [mul_add, mul_add, mul_add]
                linarith) (by positivity)
        _ = _ := by field_simp
        _ ≤ _ := final_budget hT (exp_pos _).le heh (by positivity) hiL (by positivity) hLz
              (by positivity) hj2 (exp_pos _).le he1 (by positivity) hLc hJ
              (by linarith [abs_nonneg C₃, abs_nonneg C₁₀, abs_nonneg C₁, abs_nonneg C₂])
              (by linarith [abs_nonneg CP, abs_nonneg C₁₀, abs_nonneg C₁, abs_nonneg C₂])
              (by rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg CP, abs_nonneg C₃,
                abs_nonneg C₁₀])
              (by positivity)
              (by linarith [abs_nonneg CP, abs_nonneg C₃, abs_nonneg C₁, abs_nonneg C₂])
              (C₂ := CP) (C₃ := C₃) (C₁₂ := C₁₂) (C₁₀ := C₁₀),
    tendsto_logLog.eventually_gt_atTop 0, eventually_ge_atTop 1]
    with x hx hT hx1 k hk u v B Φ hslot hB hΦ
  -- E0: split `𝔟 = 𝔟⁺ - 𝔟⁻` into nonnegative parts
  set B₁ : (Fin k → ℕ) → ℝ := fun Q => max (B Q) 0
  set B₂ : (Fin k → ℕ) → ℝ := fun Q => max (-B Q) 0
  have hB₁ : ∀ Q, 0 ≤ B₁ Q ∧ B₁ Q ≤ 1 := by grind
  have hB₂ : ∀ Q, 0 ≤ B₂ Q ∧ B₂ Q ≤ 1 := by grind
  have h1 := hx k hk u v B₁ Φ hslot hB₁ hΦ
  have h2 := hx k hk u v B₂ Φ hslot hB₂ hΦ
  have hLx : 0 ≤ Real.log x / x := div_nonneg (Real.log_nonneg hx1) (by linarith)
  rw [rpow_neg hT.le, show (300 : ℝ) = (300 : ℕ) by norm_num, rpow_natCast, show ∑ p ∈ primesIcc 2 (κ * x + 1), Φ _ * (slotCount x u v B (p - 1) - slotMean x u v B) = ∑ p ∈ primesIcc 2 (κ * x + 1), Φ _ * (slotCount x u v B₁ (p - 1) - slotMean x u v B₁) - ∑ p ∈ primesIcc 2 (κ * x + 1), Φ _ * (slotCount x u v B₂ (p - 1) - slotMean x u v B₂) by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [show B = fun Q => B₁ Q - B₂ Q by grind, slotCount_sub, slotMean_sub]
      ring]
  calc _ ≤ _ :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hLx
    _ ≤ 7 * (logLog x ^ 300)⁻¹ + 7 * (logLog x ^ 300)⁻¹ := by grind
    _ = 14 * (logLog x ^ 300)⁻¹ := by ring
