module

public import Erdos408.Analytic.IntegerKernel
public import Erdos408.Analytic.ProxyTwist
public import Erdos408.Extraction.TypeII.Eventually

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

public section

namespace Erdos408

open Filter

/-- E4–E5: the composite sum and the proxy sum differ by `O(x L^{-1-c'})`,
uniformly in `2 ≤ j ≤ J_c`, the admissible slots, coefficients `0 ≤ 𝔟 ≤ 1`,
and cutoffs in the class. -/
theorem eventually_compositeSum_sub_proxySum (h₁ : OneSidedTypeII) (q cw) (hq : 0 < q)
    (hq₁ : q < 1) (hcw : 0 < cw) (hcw₁ : cw ≤ (1 - q) ^ 2 / 3) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ (CN c Ch Cj κ CΦ : ℝ) (M : ℕ → ℝ), 0 < c → 1 < κ →
      ∃ C c' : ℝ, 0 < c' ∧ ∀ᶠ x : ℝ in atTop,
        ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (Φ : ℝ → ℝ) (j : ℕ),
          AdmissibleSlots c x u v → (∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) → IsCutoff κ CΦ M x Φ →
          2 ≤ j → j ≤ compositeCutoff Cj x →
          |compositeSum q cw K CN x (presieveExponent c Ch x) κ j Φ u v B -
              proxySum q cw K CN x (presieveExponent c Ch x) κ j Φ u v B| ≤
            C * (x / Real.log x) * Real.log x ^ (-c') := by
  obtain ⟨K₀, hK₀⟩ := show ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ (c Ch Cj κ : ℝ), 0 < c → 1 < κ → Erdos408.TypeII.ProxyTwistPremise c Ch Cj → ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ᶠ x : ℝ in atTop, Erdos408.TypeII.BoxBound q K c Ch Cj κ C₂ x by
      obtain ⟨K₀, A₀, B, A, hTII⟩ := h₁ q 4 12 1 (21 / 200) (39 / 200) hq hq₁ (by norm_num)
        (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨c₃, hc₃, hmert⟩ := Erdos408.TypeII.mertens_third_lower
      refine ⟨max K₀ 1, fun K hK c Ch Cj κ hc hκ hPT => ?_⟩
      have hK0 : (0 : ℝ) < K := by
        have : 1 ≤ K := le_of_max_le_right hK
        exact_mod_cast this
      obtain ⟨κp, hκp⟩ := hPT A (|A₀| + 1) 3
      obtain ⟨cG, hcG⟩ := (fun CX B => eventually_kernel_premise CX B) 1 B
      obtain ⟨C₁, hC₁⟩ := hTII K (le_of_max_le_left hK) (2 / 100 / K) (|κp| * 2 ^ |A|) cG
        (by positivity)
      obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 hC₁
      obtain ⟨X₂, hX₂⟩ := eventually_atTop.1 hcG
      refine ⟨|C₁| * 2 ^ (12 : ℝ), by positivity, ?_⟩
      have hκ0 : 0 < κ := by linarith
      filter_upwards [hκp, eventually_ge_atTop (κ * max (max X₁ X₂) 1 + κ),
        Erdos408.TypeII.eventually_le_log 16, Erdos408.TypeII.eventually_le_log (2 * Real.log κ), Erdos408.TypeII.eventually_le_logLog 50,
        Erdos408.TypeII.eventually_presieveExponent_bounds c Ch hc,
        Erdos408.TypeII.eventually_logLog_rpow_le 21 (72 / 100) (by norm_num),
        Erdos408.TypeII.eventually_logLog_rpow_le 25 (72 / 100) (by norm_num),
        Erdos408.TypeII.eventually_log_rpow_le_mul (24 / 100) (28 / 100) (1 / 2) (by norm_num) (by norm_num),
        Erdos408.TypeII.eventually_le_logLog ((1 / c₃) ^ (1 / 4 : ℝ) + 1),
        Erdos408.TypeII.eventually_le_log (2 ^ |A₀|),
        Erdos408.TypeII.eventually_mul_log_rpow_le (2 * κ * 2 ^ |B|) |B| 1 one_pos,
        Erdos408.TypeII.eventually_logLog_rpow_le 21 (1 / 200) (by norm_num),
        Erdos408.TypeII.eventually_log_rpow_le_mul (1 / 200) (1 / 100) (1 / 4) (by norm_num) (by norm_num)]
        with x hκpx hxX hL16 hLκ hT50 hγb hT21 hT25 hL24 hTc₃ hLA₀ hBx hT21' hL200
      intro a F lam mu lo hi j β ha hgap hF hFinv hlam hmu hx1 hx2 hlo hhi hj1 hj2 hβ
      obtain ⟨hγlow, hγ1⟩ := hγb
      have hmax1 : 1 ≤ max (max X₁ X₂) 1 := le_max_right _ _
      have hκmax : κ ≤ κ * max (max X₁ X₂) 1 := by
        have := mul_le_mul_of_nonneg_left hmax1 hκ0.le; linarith
      have hxκ : κ ≤ x := by linarith
      have hx1' : 1 < x := by linarith
      have hx0 : 0 < x := by linarith
      have hL0 : 0 < Real.log x := by linarith
      have hT0 : 0 < logLog x := by linarith
      have hγ0 : 0 < presieveExponent c Ch x := lt_of_lt_of_le (by positivity) hγlow
      have hxγ1 : 1 ≤ x ^ presieveExponent c Ch x := Real.one_le_rpow hx1'.le hγ0.le
      have hlam0 : 0 < lam := lt_of_lt_of_le (by linarith) hlam
      have hmu0 : 0 < mu := lt_of_lt_of_le (by linarith) hmu
      have hx'0 : 0 < lam * mu := by positivity
      have hx'X : max X₁ X₂ ≤ lam * mu := by
        have : max (max X₁ X₂) 1 ≤ x / κ := by
          rw [le_div_iff₀ hκ0]; linarith
        exact (le_max_left _ _).trans (this.trans hx1)
      obtain ⟨hp1, hp2⟩ := Erdos408.TypeII.log_scale_bounds hx0 hκ hx1 hx2 hLκ
      have hLp0 : 0 < Real.log (lam * mu) := by linarith
      have hLp1' : 1 ≤ Real.log (lam * mu) := by linarith
      obtain ⟨hTp0, hρ1, hρ2⟩ := Erdos408.TypeII.ratio_bounds hL0 hp1 hp2 hT50
      have hxx : lam * mu ≤ x ^ 2 := by
        calc _ ≤ _ := hx2
          _ ≤ _ := mul_le_mul_of_nonneg_right hxκ hx0.le
          _ = x ^ 2 := (sq x).symm
      have hx'γ := Erdos408.TypeII.rpow_half_le hx0 hx'0 hxx hγ0.le
      have hγ' := Erdos408.TypeII.log_rpow_le_half hL0 hp1 hT0 hγlow hT21' hL200
      have hexpγ := Erdos408.TypeII.exp_le_rpow_gamma hx0 hL0 hT0 hγlow hT21
      have hexpY := Erdos408.TypeII.exp_le_proxyCutoff hL0 hT0 hT25
      have hprodY := Erdos408.TypeII.one_le_prod_mul hc₃ hmert (by linarith) hT0 hγlow (by
          have : (1 : ℝ) ≤ Real.log x ^ (28 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          have := Real.add_one_le_exp (Real.log x ^ (28 / 100 : ℝ))
          linarith) (by
          have h1 : (1 / c₃) ^ (1 / 4 : ℝ) ≤ logLog x := by linarith
          calc 1 / c₃ = ((1 / c₃) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
            _ ≤ logLog x ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) h1 _)
      have hdiff : ∀ m, |Erdos408.TypeII.primeProxyDiff x (presieveExponent c Ch x) j m| ≤ 1 := by
        intro m
        obtain ⟨h0, h1⟩ := Erdos408.TypeII.unstrippedProxy_le_one hx1' (by linarith) hγ0 hj1 hprodY m
        unfold Erdos408.TypeII.primeProxyDiff
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      set a' : Fin K → ℝ := fun i => a i * (logLog x / Real.log (Real.log (lam * mu))) with ha'def
      have hband := fun i =>
        Erdos408.TypeII.band_rescale hL0 hLp0 hTp0.ne' (a i)
      set α : ℕ → ℂ := fun m => if m ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊ then
        Erdos408.TypeII.primeProxyDiff x (presieveExponent c Ch x) j m else 0 with hαdef
      have hlamx : lam ≤ x ^ (3 : ℝ) := by
        have  := le_mul_of_one_le_right hlam0.le (hxγ1.trans hmu)
        have hx23 : x ^ (2 : ℕ) ≤ x ^ (3 : ℕ) := pow_le_pow_right₀ hx1'.le (by norm_num)
        calc lam ≤ _ := this.trans hxx
          _ ≤ _ := hx23
          _ = x ^ (3 : ℝ) := by norm_cast
      have hH : x ^ presieveExponent c Ch x / 2 ≤ lam := by
        have : 0 ≤ x ^ presieveExponent c Ch x := by positivity
        linarith
      have hBx' : 2 * κ * 2 ^ |B| * Real.log x ^ |B| ≤ x := by
        have := hBx; rwa [Real.rpow_one] at this
      have hP4' := Erdos408.TypeII.box_P4 hκpx hκ0 hx1' hL0 hp1 hp2 hLp1' hLA₀ hBx' hx2 hlamx hH hlo hhi hj1 hj2
      have hHm := hx'γ.trans hlam
      have hHn := hx'γ.trans hmu
      have hker := hX₂ _ ((le_max_right _ _).trans hx'X) _
        lam mu hγ' hHm hHn (by simp)
      have key := hX₁ _ ((le_max_left _ _).trans hx'X) a' _
        lam mu F α β (fun i =>
              Erdos408.TypeII.rescale_window hρ1 hρ2 (ha i).1 (ha i).2) (fun i i' h =>
              Erdos408.TypeII.rescale_gap hK0 hρ1 (hgap i i' h)) hγ' hHm hHn (by simp) (by simp) hF (by
            intro i h p hp
            rw [hband i] at hp
            exact hFinv i h p hp) (by
            intro m hm
            have hmI : m ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊ := by
              by_contra h
              exact hm (by simp only [hαdef, h, ↓reduceIte])
            have hαm : α m = (Erdos408.TypeII.primeProxyDiff x (presieveExponent c Ch x) j m : ℂ) := by
              simp only [hαdef, hmI, ↓reduceIte]
            rw [hαm] at hm ⊢
            have hd : Erdos408.TypeII.primeProxyDiff x (presieveExponent c Ch x) j m ≠ 0 := fun h =>
              hm (by rw [h, Complex.ofReal_zero])
            obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hmI
            have hlom : lo < m := (Nat.floor_lt (by linarith)).1 h1
            have hmhi : (m : ℝ) ≤ hi := (Nat.le_floor_iff' (by omega)).1 h2
            refine ⟨by linarith, by linarith, fun p hp => Erdos408.TypeII.roughLevel_lt hL0 hp2 hLp0 hL24
              (Erdos408.TypeII.primeFactors_ge_of_primeProxyDiff (by linarith) hexpγ hexpY hd p hp), ?_⟩
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact (hdiff m).trans (Real.one_le_rpow hLp1' (by norm_num))) (by
            intro k hk1 hk χ t ht
            have hsum : ∑ m ∈ Finset.Icc ⌈lam⌉₊ ⌊2 * lam⌋₊, α m * χ m * (m : ℂ) ^ ((t : ℂ) * Complex.I) =
                ∑ m ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊, χ m * (m : ℂ) ^ ((t : ℂ) * Complex.I) *
                  (((if m.Prime ∧ x ^ presieveExponent c Ch x < m then 1 else 0 : ℝ) : ℂ) -
                    (unstrippedProxy x (presieveExponent c Ch x) j m : ℂ)) := by
              simp only [mul_assoc]
              rw [Erdos408.TypeII.sum_Icc_ite_Ioc hlo hhi hlam0.le]
              refine Finset.sum_congr rfl fun m _ => ?_
              simp only [Erdos408.TypeII.primeProxyDiff, Complex.ofReal_sub]
              ring
            rw [hsum]
            exact hP4' k hk1 hk χ t ht)
        (by
            intro n hn
            obtain ⟨h1, h2, h3, h4⟩ := hβ n hn
            exact ⟨h1.le, h2, fun p hp => Erdos408.TypeII.roughLevel_lt hL0 hp2 hLp0 hL24 (h3 p hp),
              h4.trans (Erdos408.TypeII.log_cube_le hL16 hp1)⟩) hker
      rw [funext hband] at key
      rw [show ∑ m ∈ Finset.Icc ⌈lam⌉₊ ⌊2 * lam⌋₊, ∑ n ∈ Finset.Icc ⌈mu⌉₊ ⌊2 * mu⌋₊, α m * β n * F (m * n - 1) * (markedWeight Finset.univ q (fun i => band x (a i)) (m * n - 1) : ℂ) = ∑ m ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊, ∑ n ∈ Finset.Icc ⌈mu⌉₊ ⌊2 * mu⌋₊, (Erdos408.TypeII.primeProxyDiff x (presieveExponent c Ch x) j m : ℂ) * β n * F (m * n - 1) * (markedWeight Finset.univ q (fun i => band x (a i)) (m * n - 1) : ℂ) by
          simp only [mul_assoc]
          simp only [← Finset.mul_sum]
          exact Erdos408.TypeII.sum_Icc_ite_Ioc hlo hhi hlam0.le _ _] at key
      calc _ ≤ _ := key
        _ ≤ _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hx'0.le) (by positivity)
        _ ≤ _ :=
            mul_le_mul_of_nonneg_left (show Real.log (lam * mu) ^ (-12 : ℝ) ≤ 2 ^ (12 : ℝ) * Real.log x ^ (-12 : ℝ) by
                have := Erdos408.TypeII.rpow_le_of_near hL0 hp1 (by linarith) (-12)
                rwa [show |(-12 : ℝ)| = 12 by norm_num] at this) (by positivity)
        _ = _ := by ring
  refine ⟨max K₀ 1, fun K hK CN c Ch Cj κ CΦ M hc hκ => ?_⟩
  obtain ⟨C₂, hC₂, hbox⟩ := hK₀ K (le_of_max_le_left hK) c Ch Cj κ hc hκ
    fun A Cm Kan => eventually_proxyTwist c Ch Cj A Cm Kan hc
  obtain ⟨c₃, hc₃, hmert⟩ := TypeII.mertens_third_lower
  obtain ⟨A₁, C₁r, hA₁, hG⟩ := show ∃ A C₁ : ℝ, 0 < A ∧ ∀ (x : ℝ) (j W : ℕ) (θ : ℝ), 1 ≤ Real.log x → 1 ≤ j → 2 ≤ proxyCutoff x → C₁ ≤ Real.log (proxyCutoff x) → 0 < θ → ∑ m ∈ Finset.Icc 1 W, dampedWeight x j m ≤ A * W / Real.log (proxyCutoff x) * ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ + (W : ℝ) ^ θ * ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-θ))⁻¹ by
      obtain ⟨A, C₁, hA, hrough⟩ := Erdos408.TypeII.roughCount_le
      refine ⟨A, C₁, hA, fun x j W θ hL hj hY2 hC₁ hθ => ?_⟩
      set Y := proxyCutoff x with hYdef
      set P := candidatePrimes x with hPdef
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have ht0 : 0 ≤ (j : ℝ)⁻¹ := by positivity
      have ht1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hj'
      have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
      have hPp : ∀ p ∈ P, p.Prime := fun p hp => (Erdos408.TypeII.mem_candidatePrimes hL hp).1
      set R : ℕ → Prop := fun n => ∀ p : ℕ, p ∈ n.primeFactors → Y < p with hRdef
      have hmaps : ∀ m ∈ Finset.Icc 1 W, Erdos408.TypeII.partPrimes P m ∈ Finset.Icc 1 W := by
        intro m hm
        obtain ⟨h1, hmW⟩ := Finset.mem_Icc.1 hm
        exact Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero (Erdos408.TypeII.partPrimes_ne_zero P m),
          (Nat.le_of_dvd (Nat.pos_of_ne_zero (by omega)) (Dvd.intro_left _ (Erdos408.TypeII.stripPrimes_mul_partPrimes P (by omega)))).trans hmW⟩
      set Ploc : ℕ → ℝ := fun p => if p ∈ P then (j : ℝ)⁻¹ / p else 0 with hPloc
      set Qloc : ℕ → ℝ := fun p => if p ∈ P then (p : ℝ) ^ (-θ) else 0 with hQloc
      have hp2 : ∀ p ∈ P, (2 : ℝ) ≤ p := fun p hp => by exact_mod_cast (hPp p hp).two_le
      have hEulerP : ∑ a ∈ Finset.Icc 1 W, Erdos408.TypeII.cmul Ploc a ≤ ∏ p ∈ P, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
        refine (Erdos408.TypeII.sum_cmul_le_prod (fun p _ => ?_) (fun p _ => ?_) W).trans
          (Erdos408.TypeII.prod_primes_ite_le P _ (fun p hp => by positivity) (fun p hp => ?_) W)
        · simp only [hPloc]; split_ifs <;> positivity
        · simp only [hPloc]; split_ifs with h
          · rw [div_lt_one (by grind)]; grind
          · norm_num
        · rw [div_lt_one (by grind)]; grind
      have hrpow : ∀ p ∈ P, (p : ℝ) ^ (-θ) < 1 := fun p hp =>
        Real.rpow_lt_one_of_one_lt_of_neg (by grind) (by linarith)
      have hEulerQ : ∑ a ∈ Finset.Icc 1 W, Erdos408.TypeII.cmul Qloc a ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-θ))⁻¹ := by
        refine (Erdos408.TypeII.sum_cmul_le_prod (fun p _ => ?_) (fun p _ => ?_) W).trans
          (Erdos408.TypeII.prod_primes_ite_le P _ (fun p hp => by positivity) hrpow W)
        · simp only [hQloc]; split_ifs <;> positivity
        · simp only [hQloc]; split_ifs with h
          · grind
          · norm_num
      have hfirst : ∀ a ∈ Finset.Icc 1 W, (if a.primeFactors ⊆ P then dampedWeight x j a else 0) / a ≤
          Erdos408.TypeII.cmul Ploc a := by
        intro a ha
        have ha0 : a ≠ 0 := by grind
        split_ifs with haP
        · rw [Erdos408.TypeII.dampedWeight_eq_cmul x j ha0, Erdos408.TypeII.cmul_div ha0]
          refine le_of_eq (Erdos408.TypeII.cmul_congr fun p hp => ?_)
          simp [hPloc, haP hp, Erdos408.TypeII.proxyLoc_of_candidate (haP hp)]
        · rw [zero_div]
          exact Erdos408.TypeII.cmul_nonneg (fun p _ => by simp only [hPloc]; split_ifs <;> positivity) a
      have hsecond : ∀ a ∈ Finset.Icc 1 W, (if a.primeFactors ⊆ P then dampedWeight x j a else 0) ≤
          W ^ θ * Erdos408.TypeII.cmul Qloc a := by
        intro a ha
        obtain ⟨ha1, haW⟩ := Finset.mem_Icc.1 ha
        have hcQ := Erdos408.TypeII.cmul_nonneg (loc := Qloc) (fun p _ => by
          simp only [hQloc]; split_ifs <;> positivity) a
        split_ifs with haP
        · rw [show Erdos408.TypeII.cmul Qloc a = a ^ (-θ) by
              rw [← Erdos408.TypeII.cmul_rpow (-θ) (by omega)]
              exact Erdos408.TypeII.cmul_congr fun p hp => by grind]
          have : 1 ≤ (W : ℝ) ^ θ * a ^ (-θ) := by
            rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
            exact Real.rpow_le_rpow (by linarith) (by exact_mod_cast haW) hθ.le
          linarith [Erdos408.TypeII.dampedWeight_le_one x hj a]
        · positivity
      calc _
          ≤ _ :=
            Finset.sum_le_sum (show ∀ m ∈ Finset.Icc 1 W, dampedWeight x j m ≤ if R (stripPrimes P m) then dampedWeight x j (Erdos408.TypeII.partPrimes P m) else 0 by
                intro m hm
                have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.1 hm).1; omega
                rw [show dampedWeight x j m = dampedWeight x j (stripPrimes P m) * dampedWeight x j (Erdos408.TypeII.partPrimes P m) by
                    rw [Erdos408.TypeII.dampedWeight_eq_cmul x j hm0, Erdos408.TypeII.dampedWeight_eq_cmul x j (Erdos408.TypeII.stripPrimes_ne_zero P m),
                      Erdos408.TypeII.dampedWeight_eq_cmul x j (Erdos408.TypeII.partPrimes_ne_zero P m), ← map_mul,
                      Erdos408.TypeII.stripPrimes_mul_partPrimes P hm0]]
                split_ifs with hR
                · exact mul_le_of_le_one_left (Erdos408.TypeII.dampedWeight_nonneg x j (Erdos408.TypeII.partPrimes P m)) (Erdos408.TypeII.dampedWeight_le_one x hj _)
                · simp only [hRdef, not_forall, not_lt] at hR
                  obtain ⟨p, hp, hpY⟩ := hR
                  rw [Erdos408.TypeII.primeFactors_stripPrimes, Finset.mem_filter] at hp
                  rw [Erdos408.TypeII.dampedWeight_eq_cmul x j (Erdos408.TypeII.stripPrimes_ne_zero P m),
                    Erdos408.TypeII.cmul_eq_zero (p := p) (by rwa [Erdos408.TypeII.primeFactors_stripPrimes, Finset.mem_filter])
                      (Erdos408.TypeII.proxyLoc_of_le hpY hp.2), zero_mul])
        _ = ∑ a ∈ Finset.Icc 1 W, ∑ m ∈ (Finset.Icc 1 W).filter (Erdos408.TypeII.partPrimes P · = a),
              if R _ then dampedWeight x j (Erdos408.TypeII.partPrimes P m) else 0 :=
            (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        _ ≤ _ := Finset.sum_le_sum (show ∀ a ∈ Finset.Icc 1 W, ∑ m ∈ (Finset.Icc 1 W).filter (Erdos408.TypeII.partPrimes P · = a), (if R (stripPrimes P m) then dampedWeight x j (Erdos408.TypeII.partPrimes P m) else 0) ≤ (if a.primeFactors ⊆ P then dampedWeight x j a else 0) * (A * W / (a * Real.log Y) + 1) by
            intro a ha
            have ha1 : 1 ≤ a := by grind
            have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
            have hga := Erdos408.TypeII.dampedWeight_nonneg x j a
            by_cases haP : a.primeFactors ⊆ P
            · simp only [haP, ite_true]
              set F := (Finset.Icc 1 W).filter (Erdos408.TypeII.partPrimes P · = a) with hF
              have hsum : ∑ m ∈ F,
                  (if R (stripPrimes P m) then dampedWeight x j (Erdos408.TypeII.partPrimes P m) else 0) =
                  dampedWeight x j a * (F.filter fun m => R (stripPrimes P m)).card := by
                rw [Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2], Finset.sum_ite, Finset.sum_const_zero,
                  add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
              rw [hsum]
              refine mul_le_mul_of_nonneg_left ?_ hga
              -- `m ↦ m̄` injects the fiber into the rough numbers up to `W / a`
              have hcard : (F.filter fun m => R (stripPrimes P m)).card ≤ Erdos408.TypeII.roughCount Y (W / a) := by
                unfold Erdos408.TypeII.roughCount
                refine Finset.card_le_card_of_injOn (stripPrimes P) (fun m hm => ?_) ?_
                · rw [Finset.mem_coe, Finset.mem_filter, hF, Finset.mem_filter, Finset.mem_Icc] at hm
                  obtain ⟨⟨⟨h1, hmW⟩, hpa⟩, hR⟩ := hm
                  have hm0 : m ≠ 0 := by omega
                  have hmul := Erdos408.TypeII.stripPrimes_mul_partPrimes P hm0
                  rw [hpa] at hmul
                  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
                  refine ⟨⟨Nat.pos_of_ne_zero (Erdos408.TypeII.stripPrimes_ne_zero P m), ?_⟩, hR⟩
                  rw [Nat.le_div_iff_mul_le (by omega), hmul]
                  exact hmW
                · intro m hm m' hm' h
                  rw [Finset.mem_coe, Finset.mem_filter, hF, Finset.mem_filter, Finset.mem_Icc] at hm hm'
                  have e1 := Erdos408.TypeII.stripPrimes_mul_partPrimes P (show m ≠ 0 by omega)
                  have e2 := Erdos408.TypeII.stripPrimes_mul_partPrimes P (show m' ≠ 0 by omega)
                  grind
              have hW : ((W / a : ℕ) : ℝ) ≤ W / a := Nat.cast_div_le
              calc ((F.filter fun m => R (stripPrimes P m)).card : ℝ) ≤ Erdos408.TypeII.roughCount Y (W / a) := by
                    exact_mod_cast hcard
                _ ≤ A * ((W / a : ℕ) : ℝ) / Real.log Y + 1 := hrough Y hY2 hC₁ _
                _ ≤ A * (W / a) / Real.log Y + 1 := by gcongr
                _ = A * W / (a * Real.log Y) + 1 := by field_simp
            · simp only [haP, ite_false, zero_mul]
              refine le_of_eq (Finset.sum_eq_zero fun m hm => ?_)
              exfalso
              apply haP
              rw [← (Finset.mem_filter.1 hm).2, Erdos408.TypeII.primeFactors_partPrimes]
              grind)
        _ = A * W / Real.log Y *
                ∑ a ∈ Finset.Icc 1 W, (if a.primeFactors ⊆ P then dampedWeight x j a else 0) / a +
              ∑ a ∈ Finset.Icc 1 W, if a.primeFactors ⊆ P then dampedWeight x j a else 0 := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a ha => ?_
            have : 0 < a := by have := (Finset.mem_Icc.1 ha).1; exact_mod_cast this
            field_simp
        _ ≤ A * W / Real.log Y * ∑ a ∈ Finset.Icc 1 W, Erdos408.TypeII.cmul Ploc a +
              ∑ a ∈ Finset.Icc 1 W, (W : ℝ) ^ θ * Erdos408.TypeII.cmul Qloc a := by
            gcongr with a ha a ha
            · grind
            grind
        _ ≤ _ := by
            rw [← Finset.mul_sum]
            gcongr
  obtain ⟨E₂, hE₂0, hE₂⟩ := TypeII.sum_inv_primes_le
  obtain ⟨L₀, hL₀⟩ := TypeII.harmonicMass_band_ge
  obtain ⟨EM1, hEM10, hEM1⟩ := mertens_first
  obtain ⟨EM2, -, hEM2⟩ := mertens_second
  refine ⟨2 * κ * M 0 + 25 * M 0 * C₂ * κ + 56 * κ ^ 2 * M 1 +
    2 * κ * M 0 * (A₁ / c₃ + 1) * (6 * (A₁ / c₃ + 1) + 4 / c₃), 1 / 20, by norm_num, ?_⟩
  filter_upwards [TypeII.eventually_largeX (CN := CN) (CΦ := CΦ) (C₁r := C₁r) (E₂ := E₂)
    (L₀ := L₀) (EM1 := EM1) (EM2 := EM2) hc hκ hc₃ hbox] with x hX
  exact TypeII.final_at hq hq₁ hcw.le (by nlinarith) (le_of_max_le_right hK) hc hκ hC₂ hc₃ hmert hA₁ hG
    hE₂0 hE₂ hL₀ hEM10 hEM1 hEM2 hX
