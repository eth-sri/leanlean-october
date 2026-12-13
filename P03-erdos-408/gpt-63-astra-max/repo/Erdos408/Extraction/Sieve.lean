module

public import Erdos408.Analytic.ProxyTwist
public import Erdos408.Extraction.TypeII.Eventually
public import Erdos408.BlockSieve
public import Erdos408.Extraction.Allocation
public import Erdos408.Extraction.Sieve.Budget

/-!
# Replacing primes by the damped proxy

Steps E4–E5 of the blueprint. In the composite sum `Comp_j`, replace the
`j` primes one at a time by the unstripped damped proxy (E4), then strip
the candidate primes (E5), arriving at the proxy sum `Prox_j`.

* E4. Telescope one factor `m` at a time. Aggregate the other `j - 1`
  factors, with their `> x^γ` cutoffs, into one companion coefficient
  `β(n)`, and split only `(m, n)` into dyads (`O(L²)` boxes, independent of
  `j`). The companion's mean square is `≤ H L^{-1+o(1)}` (the paper, §6.3);
  clip it at a fixed power `L^{B_comp}`. Replace `Φ((mn - 1)/x)` by `Φ(mn/x)`
  and separate `m, n` by Fourier inversion in `log(mn/x)`. Expand the inert
  polynomial into monomials (coefficient mass `2^N = L^{o(1)}`). In each
  monomial, take one band per cluster as the distinguished bands of
  `OneSidedTypeII`, and put the other band weights and `f_𝔟 - C_𝔟`, clipped
  and normalized, into the invariant endpoint `F`. The coefficient
  `α_m = m^{iv}([m prime, m > x^γ] - a_j^0(m))` satisfies P1–P4 by
  `eventually_proxyTwist`, and the kernel premise holds by
  `eventually_kernel_premise`.
* E5. `a_j^0 → a_j`. The weighted count of `log(m / m̄)` on a dyad is
  `≪ H D_j L^{0.45} / j`. The threshold strips and the denominator change
  cost `(x/L) L^{-c + o(1)}`, using full `j`-factor boxes, at most
  `(j + O(1)) (C L)^{j-1}` of them, each with proxy mass `≤ x / (γ L)^j`.

See `blueprint/rectangle_input.md` §4 (E4–E5) and §6.3 of the paper
*The normal order of the number of iterations of Euler's function* (Plasma AI,
2026).
-/

@[expose] public section

namespace Erdos408

section
open Filter

/-- E4–E5: the composite sum and the proxy sum differ by `O(x L^{-1-c'})`,
uniformly in `2 ≤ j ≤ J_c`, the admissible slots, coefficients `0 ≤ 𝔟 ≤ 1`,
and cutoffs in the class. -/
theorem eventually_compositeSum_sub_proxySum (h₁ : OneSidedTypeII) (q cw : ℝ) (hq : 0 < q)
    (hq₁ : q < 1) (hcw : 0 < cw) (hcw₁ : cw ≤ (1 - q) ^ 2 / 3) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ (CN c Ch Cj κ CΦ : ℝ) (M : ℕ → ℝ), 0 < c → 1 < κ →
      ∃ C c' : ℝ, 0 < c' ∧ ∀ᶠ x : ℝ in atTop,
        ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (Φ : ℝ → ℝ) (j : ℕ),
          AdmissibleSlots c x u v → (∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) → IsCutoff κ CΦ M x Φ →
          2 ≤ j → j ≤ compositeCutoff Cj x →
          |compositeSum q cw K CN x (presieveExponent c Ch x) κ j Φ u v B -
              proxySum q cw K CN x (presieveExponent c Ch x) κ j Φ u v B| ≤
            C * (x / Real.log x) * Real.log x ^ (-c') := by
  have hcw1 : cw ≤ 1 := by nlinarith
  obtain ⟨K₀, hK₀⟩ := TypeII.typeII_box h₁ hq hq₁ eventually_kernel_premise
  refine ⟨max K₀ 1, fun K hK CN c Ch Cj κ CΦ M hc hκ => ?_⟩
  obtain ⟨C₂, hC₂, hbox⟩ := hK₀ K (le_of_max_le_left hK) c Ch Cj κ hc hκ
    fun A Cm Kan => eventually_proxyTwist c Ch Cj A Cm Kan hc
  obtain ⟨c₃, hc₃, hmert⟩ := TypeII.mertens_third_lower
  obtain ⟨A₁, C₁r, hA₁, hG⟩ := TypeII.sum_dampedWeight_le
  obtain ⟨E₂, hE₂0, hE₂⟩ := TypeII.sum_inv_primes_le
  obtain ⟨L₀, hL₀⟩ := TypeII.harmonicMass_band_ge
  obtain ⟨EM1, hEM10, hEM1⟩ := mertens_first
  obtain ⟨EM2, -, hEM2⟩ := mertens_second
  refine ⟨2 * κ * M 0 + 25 * M 0 * C₂ * κ + 56 * κ ^ 2 * M 1 +
    2 * κ * M 0 * (A₁ / c₃ + 1) * (6 * (A₁ / c₃ + 1) + 4 / c₃), 1 / 20, by norm_num, ?_⟩
  filter_upwards [TypeII.eventually_largeX (CN := CN) (CΦ := CΦ) (C₁r := C₁r) (E₂ := E₂)
    (L₀ := L₀) (EM1 := EM1) (EM2 := EM2) hc hκ hc₃ hbox] with x hX
  exact TypeII.final_at hq hq₁ hcw.le hcw1 (le_of_max_le_right hK) hc hκ hC₂ hc₃ hmert hA₁ hG
    hE₂0 hE₂ hL₀ hEM10 hEM1 hEM2 hX

end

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

open Filter Real Finset Sieve

variable (h₁ : OneSidedTypeII) (h₂ : TwoSidedCorrelation) (h₃ : BlockSieve) (c κ CΦ : ℝ)
  (M : ℕ → ℝ) (hc : 0 < c) (hκ : 1 < κ)
include h₁ h₂ hc hκ

include h₃ in
/-- The statistic for coefficients `0 ≤ 𝔟 ≤ 1`, with the parameters `q = 1/2`,
`c_w = 1/12`, `K = max K₀ 1`, `C_h = 200`, `C_j = 1001` and `C_N = 30000 K`. -/
lemma eventually_smooth_rectangle_nonneg :
    ∀ᶠ x : ℝ in atTop,
      ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (Φ : ℝ → ℝ),
        AdmissibleSlots c x u v → (∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) → IsCutoff κ CΦ M x Φ →
        Real.log x / x *
            |∑ p ∈ primesIcc 2 <| κ * x + 1,
              Φ (((p : ℝ) - 1) / x) * (slotCount x u v B (p - 1) - slotMean x u v B)| ≤
          7 * (logLog x ^ 300)⁻¹ := by
  obtain ⟨K₀, hK₀⟩ := eventually_compositeSum_sub_proxySum h₁ (1 / 2) (1 / 12) (by norm_num)
    (by norm_num) (by norm_num) <| by norm_num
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
  filter_upwards [hTII, hAll, h10, hpre, htail, eventually_savings hK hc (lt_min hc₁ hc₂),
    eventually_slot_size hc, eventually_inertPoly_mem hK (30000 * K),
    tendsto_logLog.eventually_ge_atTop (|CP| + |C₃| + (|C₁| + |C₂|) + |C₁₀| + 2),
    eventually_ge_atTop (κ + 1), tendsto_log_atTop.eventually_ge_atTop 1]
    with x hTIIx hAllx h10x hprex htailx ⟨hT, heh, hj2, he1, hiL, hLz, hLc, hJ⟩ hsize hP hTC
      hxκ hL k hk u v B Φ hslot hB hΦ
  have hx0 : 0 < x := by linarith
  have hB' : ∀ Q, |B Q| ≤ 1 := fun Q => by rw [abs_le]; constructor <;> linarith [hB Q]
  set T := logLog x
  set J := compositeCutoff 1001 x
  set Pw := inertPoly (1 / 2) (1 / 12) K (30000 * K) x
  set c' := min c₁ c₂
  set C₁₂ := |C₁| + |C₂|
  -- E4–E8: each composite sum is `O((x / L) L^{-c'})`
  have hcomp : ∀ j ∈ Icc 2 J, |((j.factorial : ℝ))⁻¹ *
      compositeSum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B| ≤
      C₁₂ * (x / Real.log x * Real.log x ^ (-c')) := by
    intro j hj
    obtain ⟨hj2', hjJ⟩ := mem_Icc.1 hj
    have h1 := hTIIx k hk u v B Φ j hslot hB hΦ hj2' hjJ
    have h2 := hAllx k hk u v B Φ j hslot hB hΦ hj2' hjJ
    have hLc₂ : Real.log x ^ (-c₂) ≤ Real.log x ^ (-c') :=
      rpow_le_rpow_of_exponent_le hL <| neg_le_neg <| min_le_right _ _
    have hpos : 0 ≤ x / Real.log x := by positivity
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hf1 : (1 : ℝ) ≤ j.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 <| Nat.factorial_ne_zero j
    rw [abs_mul, abs_of_pos <| inv_pos.2 hf]
    set Comp := compositeSum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B
    set Prox := proxySum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B
    have h3 : |Comp| ≤ C₁₂ * (x / Real.log x * Real.log x ^ (-c')) := by
      have e1 : C₁ * (x / Real.log x) * Real.log x ^ (-c₁) ≤
          |C₁| * (x / Real.log x * Real.log x ^ (-c')) := by
        rw [mul_assoc]
        exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL <| neg_le_neg <| min_le_left _ _) hpos) (by positivity)
          <| abs_nonneg _
      have e2 : C₂ * (x / Real.log x) * Real.log x ^ (-c₂) ≤
          |C₂| * (x / Real.log x * Real.log x ^ (-c')) := by
        rw [mul_assoc]
        exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left hLc₂ hpos) (by positivity)
          <| abs_nonneg _
      have e3 := abs_sub_abs_le_abs_sub Comp Prox
      simp only [C₁₂]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hf1) <| abs_nonneg _) <| by rw [one_mul]; exact h3
  have hcompsum : |∑ j ∈ Icc 2 J, ((j.factorial : ℝ))⁻¹ *
      compositeSum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B| ≤
      x / Real.log x * (J * (C₁₂ * Real.log x ^ (-c'))) := by
    refine abs_sum_le_sum_abs _ _ |>.trans <| sum_le_sum hcomp |>.trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((J + 1 - 2 : ℕ) : ℝ) ≤ J := by exact_mod_cast (by omega : J + 1 - 2 ≤ J)
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_right hcard <| by positivity) <| by ring
  -- E10: the mark removal
  have hfC : ∀ p ∈ primesIcc 2 <| κ * x + 1,
      |slotCount x u v B (p - 1) - slotMean x u v B| ≤ T ^ 62 := by
    intro p hp
    obtain ⟨hpp, hpY⟩ := mem_primesIcc_two.1 hp
    have hp2 := hpp.two_le
    have h1 := hsize k hk u v B hslot hB' |>.1 (p - 1) (by omega) <| by
      rw [Nat.cast_sub <| by omega, Nat.cast_one]
      nlinarith
    have h2 := hsize k hk u v B hslot hB' |>.2
    have h61 : T ^ 4 ≤ T ^ 61 := pow_le_pow_right₀ hT <| by norm_num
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
    exact le_trans (abs_sub _ _) <| by linarith
  have hR : |∑ p ∈ primesIcc 2 <| κ * x + 1,
      Φ (((p : ℝ) - 1) / x) * (1 - Pw (p - 1)) * (slotCount x u v B (p - 1) - slotMean x u v B)| ≤
      x / Real.log x * (T ^ 62 * (C₁₀ * (T ^ 22 *
        exp (-(inertPerCluster K (30000 * K) x / (12 * exp 1))) + 1 / Real.log x))) := by
    refine abs_sum_le_sum_abs _ _ |>.trans ?_
    have h1 : ∀ p ∈ primesIcc 2 <| κ * x + 1, |Φ (((p : ℝ) - 1) / x) * (1 - Pw (p - 1)) *
        (slotCount x u v B (p - 1) - slotMean x u v B)| ≤
        T ^ 62 * (Φ (((p : ℝ) - 1) / x) * (1 - Pw (p - 1))) := by
      intro p hp
      have h0 : 0 ≤ Φ (((p : ℝ) - 1) / x) * (1 - Pw (p - 1)) :=
        mul_nonneg (hΦ.2.1 _) <| by linarith [(hP <| p - 1).2]
      rw [abs_mul, abs_of_nonneg h0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hfC p hp) h0
    refine sum_le_sum h1 |>.trans ?_
    rw [← mul_sum]
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (h10x Φ hΦ) <| by positivity) <| by ring
  -- E2 and E3
  have hpre' := hprex k hk u v B Φ hslot hB hΦ
  have htail' := htailx k hk u v B Φ hslot hB' hΦ
  set S₀ := presieved κ x (x ^ presieveExponent c 200 x)
    fun m => Φ (m / x) * endpoint (1 / 2) (1 / 12) K (30000 * K) x u v B m
  set Sc := ∑ j ∈ Icc 2 J, ((j.factorial : ℝ))⁻¹ *
    compositeSum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B
  set A := ∑ p ∈ primesIcc 2 <| κ * x + 1,
    Φ (((p : ℝ) - 1) / x) * endpoint (1 / 2) (1 / 12) K (30000 * K) x u v B (p - 1)
  set R := ∑ p ∈ primesIcc 2 <| κ * x + 1,
    Φ (((p : ℝ) - 1) / x) * (1 - Pw (p - 1)) * (slotCount x u v B (p - 1) - slotMean x u v B)
  have hdec : ∑ p ∈ primesIcc 2 <| κ * x + 1,
      Φ (((p : ℝ) - 1) / x) * (slotCount x u v B (p - 1) - slotMean x u v B) =
      S₀ - (S₀ - A - Sc) - Sc + R := by
    have : A + R = ∑ p ∈ primesIcc 2 <| κ * x + 1,
        Φ (((p : ℝ) - 1) / x) * (slotCount x u v B (p - 1) - slotMean x u v B) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      simp only [endpoint, Pw]
      ring
    rw [← this]
    ring
  rw [hdec]
  have hbound : |S₀ - (S₀ - A - Sc) - Sc + R| ≤ x / Real.log x *
      (CP * (T ^ 4 * T ^ 22 * exp (-(sieveDepth 200 x : ℝ)) + T ^ 4 * (1 / Real.log x)) +
        C₃ * (T ^ 62 * (Real.log x / x ^ presieveExponent c 200 x) +
          T ^ 62 * T ^ 44 * ((2 : ℝ) ^ J)⁻¹) +
        J * (C₁₂ * Real.log x ^ (-c')) + T ^ 62 * (C₁₀ * (T ^ 22 *
          exp (-(inertPerCluster K (30000 * K) x / (12 * exp 1))) + 1 / Real.log x))) := by
    have h1 : |S₀ - (S₀ - A - Sc) - Sc + R| ≤ |S₀| + |S₀ - A - Sc| + |Sc| + |R| := by
      have := abs_add_le (S₀ - (S₀ - A - Sc) - Sc) R
      have := abs_sub (S₀ - (S₀ - A - Sc)) Sc
      have := abs_sub S₀ <| S₀ - A - Sc
      linarith
    have e1 : CP * (x / Real.log x) * (T ^ 4 * T ^ 22 * exp (-(sieveDepth 200 x : ℝ)) +
        T ^ 4 * (1 / Real.log x)) = x / Real.log x * (CP * (T ^ 4 * T ^ 22 *
          exp (-(sieveDepth 200 x : ℝ)) + T ^ 4 * (1 / Real.log x))) := by ring
    have e2 : C₃ * (x / Real.log x) * (T ^ 62 * (Real.log x / x ^ presieveExponent c 200 x) +
        T ^ 62 * T ^ 44 * ((2 : ℝ) ^ J)⁻¹) = x / Real.log x * (C₃ * (T ^ 62 *
          (Real.log x / x ^ presieveExponent c 200 x) + T ^ 62 * T ^ 44 * ((2 : ℝ) ^ J)⁻¹)) := by
      ring
    rw [e1] at hpre'
    rw [e2] at htail'
    rw [mul_add, mul_add, mul_add]
    linarith
  have hfin := final_budget hT (exp_pos _).le heh (by positivity) hiL (by positivity) hLz
    (by positivity) hj2 (exp_pos _).le he1 (by positivity) hLc hJ
    (by linarith [abs_nonneg CP, abs_nonneg C₃, abs_nonneg C₁₀, abs_nonneg C₁, abs_nonneg C₂])
    (by linarith [abs_nonneg CP, abs_nonneg C₃, abs_nonneg C₁₀, abs_nonneg C₁, abs_nonneg C₂])
    (by rw [abs_of_nonneg <| by positivity]; linarith [abs_nonneg CP, abs_nonneg C₃,
      abs_nonneg C₁₀])
    (by positivity)
    (by linarith [abs_nonneg CP, abs_nonneg C₃, abs_nonneg C₁₀, abs_nonneg C₁, abs_nonneg C₂])
    (C₂ := CP) (C₃ := C₃) (C₁₂ := C₁₂) (C₁₀ := C₁₀)
  exact le_trans (mul_le_mul_of_nonneg_left hbound <| by positivity) <| le_of_eq_of_le (by field_simp) hfin

/-- The smoothed rectangle statistic. -/
theorem eventually_smooth_rectangle :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (Φ : ℝ → ℝ),
        AdmissibleSlots c x u v → (∀ Q, |B Q| ≤ 1) → IsCutoff κ CΦ M x Φ →
        Real.log x / x *
            |∑ p ∈ primesIcc 2 <| κ * x + 1,
              Φ (((p : ℝ) - 1) / x) * (slotCount x u v B (p - 1) - slotMean x u v B)| ≤
          C * logLog x ^ᵣ (-300) := by
  refine ⟨14, ?_⟩
  filter_upwards [eventually_smooth_rectangle_nonneg h₁ h₂ blockSieve c κ CΦ M hc hκ,
    tendsto_logLog.eventually_gt_atTop 0, eventually_ge_atTop 1]
    with x hx hT hx1 k hk u v B Φ hslot hB hΦ
  -- E0: split `𝔟 = 𝔟⁺ - 𝔟⁻` into nonnegative parts
  set B₁ : (Fin k → ℕ) → ℝ := fun Q => max (B Q) 0
  set B₂ : (Fin k → ℕ) → ℝ := fun Q => max (-B Q) 0
  have hB₁ : ∀ Q, 0 ≤ B₁ Q ∧ B₁ Q ≤ 1 := fun Q =>
    ⟨le_max_right _ _, max_le (le_abs_self _ |>.trans (hB Q)) zero_le_one⟩
  have hB₂ : ∀ Q, 0 ≤ B₂ Q ∧ B₂ Q ≤ 1 := fun Q =>
    ⟨le_max_right _ _, max_le (neg_le_abs _ |>.trans (hB Q)) zero_le_one⟩
  have hBeq : B = fun Q => B₁ Q - B₂ Q := funext fun Q => max_zero_sub_max_neg_zero_eq_self _ |>.symm
  have hsplit : ∑ p ∈ primesIcc 2 <| κ * x + 1,
      Φ (((p : ℝ) - 1) / x) * (slotCount x u v B (p - 1) - slotMean x u v B) =
      ∑ p ∈ primesIcc 2 <| κ * x + 1,
        Φ (((p : ℝ) - 1) / x) * (slotCount x u v B₁ (p - 1) - slotMean x u v B₁) -
      ∑ p ∈ primesIcc 2 <| κ * x + 1,
        Φ (((p : ℝ) - 1) / x) * (slotCount x u v B₂ (p - 1) - slotMean x u v B₂) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [hBeq, slotCount_sub, slotMean_sub]
    ring
  have h1 := hx k hk u v B₁ Φ hslot hB₁ hΦ
  have h2 := hx k hk u v B₂ Φ hslot hB₂ hΦ
  rw [rpow_neg hT.le, show (300 : ℝ) = ((300 : ℕ) : ℝ) by norm_num, rpow_natCast, hsplit]
  calc _ ≤ 7 * (logLog x ^ 300)⁻¹ + 7 * (logLog x ^ 300)⁻¹ :=
      le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) <| div_nonneg (Real.log_nonneg hx1) <| by linarith) <| by linarith
    _ = _ := by ring

end Erdos408
