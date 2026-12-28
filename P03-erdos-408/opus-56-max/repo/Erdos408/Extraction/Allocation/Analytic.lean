module

public import Erdos408.Extraction.Allocation.CoreMoment
public import Erdos408.Extraction.Allocation.Expansion
public import Erdos408.Extraction.Allocation.Failure.Main

/-!
# The analytic inputs of E6 and E8

The two estimates that E6–E8 (`blueprint/rectangle_input.md` §4) use beyond
`TwoSidedCorrelation`, stated for the proxy coefficient `A_j(w + 1)` and the
core `G_j(w + 1)` on `w ≤ κ x`, uniformly in `2 ≤ j ≤ J_c`.

* `exists_failure_mass_le` (E6): with `c₁ = 1/4`, `c₂ = a/4` and
  `a = (1 - e⁻¹)/4500`, the proxy mass of the outcomes with fewer than `c₂ T`
  successes in either family is at most `20 κ (x/L) L^{-a/2}`; see
  `Erdos408.Extraction.Allocation.Failure.Main`. In the proof, `A_j ≤ G_j`
  since the allocation factor lies in `[0, 1]`; Chernoff bounds the failure
  probability by
  `e^{c₂ T} ∏_g (1 - θ s_g)`; the depth-two bound `ω 2^{1-ω} ≥ ω - C(ω, 2)`
  expands the `u`-side of each coin into residue conditions on at most two
  primes per group; one free core factor carries the residue law, by Bonferroni
  at depth `⌈6 T⌉` over the primes up to `Y` and partial summation;
  the `v`-side model factors exactly over the groups through the candidate part
  `v_P`, whose Euler product cancels the normalization `κ_j^j` of the proxy;
  and the `j - 1` other factors cost `exp(O(s²)) = L^{o(1)}`.
* `exists_sum_proxyCore_sq_le` (E8, the core moment bound at `r = 2`): the
  core has mean square at most `x L^{15}`; see
  `Erdos408.Extraction.Allocation.CoreMoment`.
-/

public section

namespace Erdos408

open Filter

variable (c Ch Cj κ : ℝ) (hc : 0 < c) (hκ : 1 < κ)
include hc hκ

/-- E6: few successes have small proxy mass. -/
theorem exists_failure_mass_le :
    ∃ c₁ c₂ c₃ C : ℝ, 0 < c₁ ∧ c₁ ≤ 1 / 4 ∧ 0 < c₂ ∧ 0 < c₃ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ j : ℕ, 2 ≤ j → j ≤ compositeCutoff Cj x →
        ∑ w ∈ Finset.Icc 1 ⌊κ * x⌋₊ with x / κ ≤ (w : ℕ),
            proxyCoeff x (presieveExponent c Ch x) j (w + 1) * failureProb c₁ c₂ x w ≤
          C * (x / Real.log x) * Real.log x ^ (-c₃) := by
  refine ⟨1 / 4, failureDecay / 4, failureDecay / 2, 20 * κ, by norm_num, le_rfl,
    by have := failureDecay_pos; positivity, by have := failureDecay_pos; positivity, ?_⟩
  filter_upwards [eventually_freeFactorSum_le hc Ch Cj κ hκ, eventually_candidateGroups,
    eventually_presieveExponent hc Ch, eventually_gt_atTop 1, eventually_le_log 1,
    eventually_le_logLog 1] with x hfree hgroups hγ hx hlog hT j hj hjJ
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  refine (sum_proxyCoeff_mul_failureProb_le (c₁ := 1 / 4) (c₂ := failureDecay / 4)
        (κ := κ) (by norm_num) (by norm_num) (Real.one_le_rpow hx.le hγ.1.le) (fun g hg => (hgroups.1 g hg).1) j').trans ?_
  exact final_le failureDecay_pos (by
      unfold failureDecay
      have := chernoffTheta_le_one
      linarith) (by linarith)
    (exp_logLog (by linarith)) (Nat.cast_nonneg _) (by
        push_cast
        have := Nat.floor_le (show 0 ≤ κ * x by positivity)
        nlinarith) (hfree j' hjJ (smallGroups x) (by simp)) (hfree j' hjJ (bigGroups x) (by simp))

/-- E8: the core has a fixed-log-power mean square. -/
theorem exists_sum_proxyCore_sq_le :
    ∃ C₅ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ j : ℕ, 2 ≤ j → j ≤ compositeCutoff Cj x →
      ∑ w ∈ Finset.Icc 1 ⌊κ * x⌋₊, proxyCore x (presieveExponent c Ch x) j (w + 1) ^ 2 ≤
        x * Real.log x ^ C₅ :=
  ⟨15, by
      obtain ⟨E, hE, hM⟩ := mertens_second
      filter_upwards [show ∀ᶠ x : ℝ in atTop, ∀ j : ℕ, 1 ≤ j → ∀ e : ℕ, coreFactor x (presieveExponent c Ch x) j e ≤ 1 by
          obtain ⟨C₁, hC₁, hprod⟩ := exists_prod_one_sub_ge
          set M := max Ch 0
          have hM : 0 ≤ M := le_max_right _ _
          set K₀ := 4 * (8 * M + 11) / (C₁ * c)
          have hK₀ : 0 ≤ K₀ := by positivity
          filter_upwards [eventually_gt_atTop 1, eventually_le_logLog (K₀ + 1),
            eventually_logLog_rpow_le 25 one_pos] with x hx hT hL25 j hj e
          set T := logLog x
          set L := Real.log x
          set γ := presieveExponent c Ch x
          have hT1 : 1 ≤ T := by linarith
          have hT0 : 0 < T := by linarith
          have hL : 0 < L := Real.log_pos hx
          rw [Real.rpow_one, show (25 : ℝ) = (25 : ℕ) by norm_num, Real.rpow_natCast] at hL25
          have hT25 : 0 < T ^ 25 := by positivity
          have hlogY : Real.log (proxyCutoff x) = L / T ^ 25 := by
            rw [proxyCutoff, Real.log_exp]
          have hlogY1 : 1 ≤ L / T ^ 25 := by rw [le_div_iff₀ hT25]; linarith
          have hY2 : 2 ≤ proxyCutoff x := by
            rw [proxyCutoff]
            have := Real.add_one_le_exp (L / T ^ 25)
            linarith
          have hs : logLogLog x ≤ T := by
            have := Real.log_le_sub_one_of_pos hT0
            rw [logLogLog]
            linarith
          have hs0 : 0 ≤ logLogLog x := by rw [logLogLog]; exact Real.log_nonneg hT1
          have hh : (sieveDepth Ch x : ℝ) ≤ 2 * (M * T + 1) := by
            rw [sieveDepth]
            push_cast
            have h1 : (⌈Ch * logLogLog x⌉₊ : ℝ) ≤ M * logLogLog x + 1 := by
              refine (Nat.cast_le.2 (Nat.ceil_mono (show Ch * logLogLog x ≤ M * logLogLog x from
                mul_le_mul_of_nonneg_right (le_max_left _ _) hs0))).trans ?_
              exact (Nat.ceil_lt_add_one (by positivity)).le
            nlinarith
          have hden : 4 * (sieveDepth Ch x : ℝ) + 3 ≤ (8 * M + 11) * T := by nlinarith
          have hden0 : 0 < 4 * (sieveDepth Ch x : ℝ) + 3 := by positivity
          have hγT : 1 ≤ C₁ * (γ * T ^ 25) := by
            have hγ : γ * T ^ 25 = c * T ^ 5 / (4 * (4 * (sieveDepth Ch x : ℝ) + 3)) := by
              simp only [γ, presieveExponent, T]
              field_simp
            rw [hγ, mul_div_assoc', le_div_iff₀ (by positivity)]
            have hT4 : T ≤ T ^ 4 := le_self_pow₀ hT1 (by norm_num)
            have hK : K₀ * (C₁ * c) = 4 * (8 * M + 11) := by
              simp only [K₀]
              field_simp
            have h1 : 4 * (8 * M + 11) ≤ C₁ * c * T := by nlinarith
            calc _ ≤ 4 * ((8 * M + 11) * T) := by linarith
              _ ≤ C₁ * c * T * T := by nlinarith
              _ ≤ C₁ * c * T ^ 4 * T := by gcongr
              _ = C₁ * (c * T ^ 5) := by ring
          unfold coreFactor
          split_ifs with h
          · obtain ⟨he, -⟩ := h
            have hloge : γ * L < Real.log e := by
              rw [← Real.log_rpow (by linarith)]
              gcongr
            have hγ0 : 0 ≤ γ := by
              simp only [γ, presieveExponent]
              positivity
            have hD : C₁ / (L / T ^ 25) ≤ dampedDensity x j := by
              rw [dampedDensity, ← hlogY]
              calc C₁ / Real.log (proxyCutoff x) ≤ ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) :=
                    hprod _ hY2
                _ ≤ _ := le_mul_of_one_le_right (le_trans (div_nonneg hC₁.le (by
                      linarith)) (hprod _ hY2)) (one_le_prod_candidate x hj)
            have hD0 : 0 < C₁ / (L / T ^ 25) := by positivity
            rw [div_le_one (mul_pos (hD0.trans_le hD) (by nlinarith))]
            calc (1 : ℝ) ≤ C₁ * (γ * T ^ 25) := hγT
              _ = C₁ / (L / T ^ 25) * (γ * L) := by field_simp
              _ ≤ dampedDensity x j * Real.log e := by
                  gcongr
                  linarith
          · exact zero_le_one, eventually_candidateGroups,
        eventually_gt_atTop 1, eventually_le_log (κ + 1), eventually_le_logLog (64 + E),
        eventually_logLog_rpow_le 52 one_pos,
        eventually_mul_logLogLog_cube_le (52 * (|Cj| + 1) ^ 2)]
        with x hb hgroups hx hκL hT hL52 hcube j hj2 hjJ
      set L := Real.log x
      set T := logLog x
      set s := logLogLog x
      set γ := presieveExponent c Ch x
      have hT1 : 1 ≤ T := by linarith
      have hL : 0 < L := Real.log_pos hx
      rw [Real.rpow_one, show 52 = ((52 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hL52
      have hEL : E ≤ L / T ^ 25 := by
        rw [le_div_iff₀ (by positivity)]
        calc _ ≤ T * T ^ 25 := by gcongr; linarith
          _ = T ^ 26 := by ring
          _ ≤ T ^ 52 := pow_le_pow_right₀ hT1 (by norm_num)
          _ ≤ L := hL52
      have hj1 : 1 ≤ j := by omega
      have hs0 : 0 ≤ s := Real.log_nonneg hT1
      have hjs : j ≤ (|Cj| + 1) * (s + 1) := by
        have h1 : (j : ℝ) ≤ ⌈Cj * s⌉₊ := by exact_mod_cast hjJ
        have h2 : (⌈Cj * s⌉₊ : ℝ) ≤ max (Cj * s) 0 + 1 :=
          (Nat.cast_le.2 (Nat.ceil_mono (le_max_left _ 0))).trans
            (Nat.ceil_lt_add_one (le_max_right _ _)).le
        have h3 : max (Cj * s) 0 ≤ |Cj| * s :=
          max_le ((le_abs_self (Cj * s)).trans (by rw [abs_mul, abs_of_nonneg hs0]))
            (by positivity)
        nlinarith [abs_nonneg Cj]
      have hj52 : 52 * (j : ℝ) ^ 2 * (s + 1) ≤ T := by
        refine le_trans ?_ hcube
        have h1 : (j : ℝ) ^ 2 ≤ ((|Cj| + 1) * (s + 1)) ^ 2 :=
          by gcongr
        nlinarith
      have hjT : (j : ℝ) ≤ T := by
        have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        nlinarith
      have h1 := sum_first_le_at  hM hx hκ hκL hT1 ((pow_le_pow_right₀ hT1 (by norm_num)).trans hL52) hEL hgroups hj52
      have h2 := by
          have hT : 64 ≤ logLog x := (by linarith)
          have hT1 : 1 ≤ logLog x := by linarith
          obtain ⟨hY2, hYZ, hZ, hlogY, hrpos, hratio⟩ := core_scale_facts hx hκ hκL hT1 ((pow_le_pow_right₀ hT1 (by norm_num)).trans hL52)
          set L := Real.log x
          set T := logLog x
          set s := logLogLog x
          set Y := proxyCutoff x
          set M := ⌊κ * x⌋₊
          have hL : 0 < L := Real.log_pos hx
          have hs0 : 0 ≤ s := Real.log_nonneg hT1
          have hsT : s ≤ T := by
            have := Real.log_le_sub_one_of_pos (show 0 < T by linarith)
            simp only [s, logLogLog]
            linarith
          have hlY : 0 < Real.log Y := by rw [hlogY]; positivity
          have hY0 : 0 < Y := by linarith
          set B := Real.exp (4 * T ^ 26)
          have hterm : ∀ w ∈ Finset.Icc 1 M,
              (if IsYRough Y (candidateStrip x (w + 1)) ∧ ¬ Squarefree (candidateStrip x (w + 1)) then
                (j : ℝ) ^ (2 * ArithmeticFunction.cardFactors (candidateStrip x (w + 1))) else 0) ≤
              if IsYRough Y (candidateStrip x (w + 1)) ∧ ¬ Squarefree (candidateStrip x (w + 1)) then
                B else 0 := by
            intro w hw
            split_ifs with h
            · have hn0 := stripPrimes_ne_zero (candidatePrimes x) (w + 1)
              have hsv : candidateStrip x (w + 1) ∣ w + 1 :=
                ⟨keepPrimes (candidatePrimes x) (w + 1),
                  (stripPrimes_mul_keepPrimes _ (Nat.succ_ne_zero w)).symm⟩
              have hwM := (Finset.mem_Icc.1 hw).2
              refine (pow_two_mul_cardFactors_le (by linarith) hj1 hn0 (show candidateStrip x (w + 1) ≤ M + 1 from (Nat.le_of_dvd (Nat.succ_pos w) hsv).trans (by omega)) h.1).trans (Real.exp_le_exp.2 ?_)
              have hlj : Real.log j ≤ T :=
                (Real.log_le_sub_one_of_pos (by exact_mod_cast hj1)).trans (by linarith)
              have hlj0 : 0 ≤ Real.log j := by positivity
              calc 2 * Real.log j * (Real.log (M + 1 : ℕ) / Real.log Y)
                  ≤ 2 * T * (2 * T ^ 25) := by gcongr
                _ = 4 * T ^ 26 := by ring
            · exact le_rfl
          push_cast at hYZ hrpos hratio
          have hsum : ∑ p ∈ primesIoc Y ((M : ℝ) + 1), ((M : ℝ) + 1) / (p * p) ≤
              ((M : ℝ) + 1) / Y * (26 * (s + 1)) := by
            have hm := (abs_le.1 (hM Y _ hY2 hYZ)).2
            have h1 : Real.log (Real.log ((M : ℝ) + 1) / Real.log Y) ≤ Real.log 2 + 25 * s := by
              calc Real.log (Real.log ((M : ℝ) + 1) / Real.log Y) ≤ _ :=
                    Real.log_le_log hrpos hratio
                _ = _ := by
                    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
                    push_cast
                    rfl
            have h2 : E / Real.log Y ≤ 1 := by
              rwa [div_le_one hlY, hlogY]
            calc ∑ p ∈ primesIoc Y ((M : ℝ) + 1), ((M : ℝ) + 1) / (p * p)
                ≤ _ := Finset.sum_le_sum (show ∀ p ∈ primesIoc Y ((M : ℝ) + 1), ((M : ℝ) + 1) / (p * p) ≤ ((M : ℝ) + 1) / Y * (1 / p) by
                    intro p hp
                    obtain ⟨-, hYp, -⟩ := mem_primesIoc.1 hp
                    have hp0 : (0 : ℝ) < p := hY0.trans hYp
                    rw [div_mul_div_comm, mul_one]
                    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                      (mul_le_mul_of_nonneg_right hYp.le hp0.le))
              _ = ((M : ℝ) + 1) / Y * ∑ p ∈ primesIoc Y ((M : ℝ) + 1), (1 : ℝ) / p := by rw [Finset.mul_sum]
              _ ≤ ((M : ℝ) + 1) / Y * (26 * (s + 1)) := by
                  gcongr
                  have := Real.log_two_lt_d9
                  linarith
          have hgrow : L * (26 * (s + 1)) * B ≤ Y := by
            have hLT : Real.exp T = L := Real.exp_log hL
            have h26 : 26 * (s + 1) ≤ Real.exp (52 * T) := by
              have := Real.add_one_le_exp (52 * T)
              linarith
            calc _ ≤ Real.exp T * Real.exp (52 * T) * B := by
                  rw [hLT]
                  gcongr
              _ = Real.exp (T + 52 * T + 4 * T ^ 26) := by rw [← Real.exp_add, ← Real.exp_add]
              _ ≤ _ := Real.exp_le_exp.2 ((show T + 52 * T + 4 * T ^ 26 ≤ T ^ 27 by
                  have h1 : 64 * T ^ 26 ≤ T * T ^ 26 := by gcongr
                  have h2 : T ≤ T ^ 26 := le_self_pow₀ hT1 (by norm_num)
                  grind).trans (by
                  rw [le_div_iff₀ (by positivity)]
                  grind))
              _ = Y := rfl
          calc _ ≤ _ := Finset.sum_le_sum hterm
            _ = _ := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((M : ℝ) + 1) / Y * (26 * (s + 1)) * B := by
                gcongr
                exact (show (((Finset.Icc 1 M).filter fun w => IsYRough (proxyCutoff x) (candidateStrip x (w + 1)) ∧ ¬ Squarefree (candidateStrip x (w + 1))).card : ℝ) ≤ ∑ p ∈ primesIoc (proxyCutoff x) (M + 1), ((M : ℝ) + 1) / (p * p) by
                    refine le_trans ?_ (card_filter_sq_dvd_le _ M)
                    refine Nat.cast_le.2 (Finset.card_le_card fun w hw => ?_)
                    obtain ⟨hw, hr, hs⟩ := Finset.mem_filter.1 hw
                    refine Finset.mem_filter.2 ⟨hw, ?_⟩
                    rw [Nat.squarefree_iff_prime_squarefree] at hs
                    push Not at hs
                    obtain ⟨p, hp, hpp⟩ := hs
                    have hsv : candidateStrip x (w + 1) ∣ w + 1 := ⟨keepPrimes (candidatePrimes x) (w + 1), by
                      rw [candidateStrip, stripPrimes_mul_keepPrimes _ (by omega)]⟩
                    have hpf := Nat.mem_primeFactors.2 ⟨hp, (dvd_mul_right p p).trans hpp, stripPrimes_ne_zero (candidatePrimes x) (w + 1)⟩
                    refine ⟨p, mem_primesIoc.2 ⟨hp, hr p hpf, ?_⟩, hpp.trans hsv⟩
                    have := Nat.le_of_dvd (by omega) ((Nat.dvd_of_mem_primeFactors hpf).trans hsv)
                    have hwM := (Finset.mem_Icc.1 hw).2
                    exact_mod_cast by omega).trans hsum
            _ ≤ x * L / Y * (26 * (s + 1)) * B := by
                gcongr
                grind
            _ = x * (L * (26 * (s + 1)) * B) / Y := by ring
            _ ≤ x * Y / Y := by gcongr
            _ = x := by field_simp
      have hL15 : L ^ (14 : ℝ) + 1 ≤ L ^ (15 : ℝ) := by
        have hL2 : 2 ≤ L := by
          linarith
        have h14 : 1 ≤ L ^ (14 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        rw [show (15 : ℝ) = 14 + 1 by norm_num, Real.rpow_add hL, Real.rpow_one]
        nlinarith
      calc ∑ w ∈ Finset.Icc 1 ⌊κ * x⌋₊, proxyCore x γ j (w + 1) ^ 2
          ≤ ∑ w ∈ Finset.Icc 1 ⌊κ * x⌋₊, ((if IsYRough (proxyCutoff x) (candidateStrip x (w + 1)) then
              ((Nat.finMulAntidiag (j ^ 2) (candidateStrip x (w + 1))).card : ℝ) else 0) +
            if IsYRough (proxyCutoff x) (candidateStrip x (w + 1)) ∧
                ¬ Squarefree (candidateStrip x (w + 1)) then
              (j : ℝ) ^ (2 * ArithmeticFunction.cardFactors (candidateStrip x (w + 1))) else 0) :=
            Finset.sum_le_sum (fun w _ => by
                have hγ : 1 ≤ x ^ γ := (Real.one_le_rpow hx.le (by
                          simp only [γ, presieveExponent]
                          positivity))
                have h0 := proxyCore_nonneg hj1 hγ (w + 1)
                have hle := show proxyCore x γ j (w + 1) ≤ if IsYRough (proxyCutoff x) (candidateStrip x (w + 1)) then ((Nat.finMulAntidiag j (candidateStrip x (w + 1))).card : ℝ) else 0 by
                    unfold proxyCore
                    split_ifs with hr
                    · calc _
                          ≤ _ :=
                            Finset.sum_le_sum fun e _ =>
                              Finset.prod_le_one₀ (fun i _ => coreFactor_nonneg hj1 hγ _) fun i _ => (hb j hj1) _
                        _ = _ := by simp
                    · refine le_of_eq (Finset.sum_eq_zero fun e he => ?_)
                      -- a prime `p ≤ Y` of `v̄` divides some factor `e_i`
                      simp only [IsYRough, not_forall, not_lt] at hr
                      obtain ⟨p, hp, hpY⟩ := hr
                      have hpr := Nat.prime_of_mem_primeFactors hp
                      obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).1 (by
                          rw [Nat.prod_eq_of_mem_finMulAntidiag he]
                          exact Nat.dvd_of_mem_primeFactors hp)
                      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
                      unfold coreFactor
                      split_ifs with hc
                      · have := hc.2 p (Nat.mem_primeFactors.2 ⟨hpr, hi, Nat.ne_zero_of_mem_finMulAntidiag he i⟩)
                        linarith
                      · rfl
                set n := candidateStrip x (w + 1)
                by_cases hr : IsYRough (proxyCutoff x) n
                · simp only [hr, ↓reduceIte] at hle
                  have hsq := pow_le_pow_left₀ h0 hle 2
                  by_cases hs : Squarefree n
                  · simp only [hr, hs, not_true_eq_false, and_false, ↓reduceIte, add_zero]
                    rw [Nat.card_finMulAntidiag_of_squarefree hs] at hsq
                    rw [Nat.card_finMulAntidiag_of_squarefree hs]
                    push_cast at hsq ⊢
                    rw [← pow_mul, mul_comm, pow_mul] at hsq
                    exact hsq
                  · simp only [hr, hs, not_false_eq_true, and_self, ↓reduceIte]
                    have hd : ((Nat.finMulAntidiag j n).card : ℝ) ≤
                        (j : ℝ) ^ ArithmeticFunction.cardFactors n := by
                      exact_mod_cast card_finMulAntidiag_le j n
                    have : ((Nat.finMulAntidiag j n).card : ℝ) ^ 2 ≤
                        (j : ℝ) ^ (2 * ArithmeticFunction.cardFactors n) := by
                      rw [mul_comm, pow_mul]
                      gcongr
                    linarith
                · simp only [hr, ↓reduceIte] at hle
                  have : proxyCore x γ j (w + 1) = 0 := le_antisymm hle h0
                  rw [this]
                  grind)
        _ ≤ x * L ^ (14 : ℝ) + x := by
            rw [Finset.sum_add_distrib]
            linarith
        _ ≤ x * L ^ (15 : ℝ) := by nlinarith⟩
