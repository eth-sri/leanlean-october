module

public import Erdos408.Extraction.TypeII.Proxy
public import Erdos408.Extraction.TypeII.Asymp
public import Erdos408.Extraction.TypeII.PrimeSums

/-!
# One box of the Type II estimate

`OneSidedTypeII` applied to one box `m ∈ (lo, hi] ⊂ [λ, 2λ]`, `n ∈ [μ, 2μ]` with
`λμ ≍ x`, and the coefficient `α_m = [m prime, m > x^γ] - a_j^0(m)`. The hypothesis is
applied at the scale `x' = λμ` (so `C_X = 1`), with the band exponents rescaled by
`log L / log log x'` so that the bands at `x'` are the bands at `x`, and with `γ/2` in place
of `γ`. Its premises come from:

* P1–P3: `α` is supported on `(lo, hi]`, its prime factors are candidate primes or exceed
  `Y`, or `α` is supported on primes `> x^γ`; all of these exceed `W' = exp((log x')^{0.24})`.
  `|α| ≤ 1`, since `0 ≤ a_j^0 ≤ 1`.
* P4: the twisted-cancellation premise `ProxyTwistPremise` (AC1, `eventually_proxyTwist`).
* The kernel premise `KernelPremise` (AC3, `eventually_kernel_premise`).

The two analytic premises are stated here as hypotheses, so that this file does not depend on
their proofs.
-/

@[expose] public section

namespace Erdos408.TypeII

open Filter Finset

/-- The bound of `eventually_proxyTwist` (AC1) at one `x`. -/
def ProxyTwistAt (c Ch Cj A Cm Kan κ x : ℝ)  :=
  ∀ (j : ℕ), 1 ≤ j → j ≤ Cj * logLogLog x + 1 →
  ∀ H lo hi : ℝ, x ^ presieveExponent c Ch x / 2 ≤ H → H ≤ x ^ Kan → H ≤ lo →
    hi ≤ 2 * H →
  ∀ (k : ℕ), 1 ≤ k → k ≤ Real.log x ^ Cm → ∀ (χ : DirichletCharacter ℂ k)
    (t : ℝ), |t| ≤ x ^ Kan →
    ‖(H : ℂ)⁻¹ * ∑ n ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊,
        χ n * n ^ (t * Complex.I) *
          ((if n.Prime ∧ x ^ presieveExponent c Ch x < n then 1 else 0 : ℝ) -
            unstrippedProxy x (presieveExponent c Ch x) j n)‖ ≤
      κ * Real.log x ^ (-A)

/-- The statement of `eventually_proxyTwist` (AC1) for fixed `c, C_h, C_j`. -/
def ProxyTwistPremise (c Ch Cj)  :=
  ∀ A Cm Kan, ∃ κ, ∀ᶠ x : ℝ in atTop, ProxyTwistAt c Ch Cj A Cm Kan κ x

/-- The statement of `eventually_kernel_premise` (AC3). -/
def KernelPremise  :=
  ∀ CX B : ℝ, ∃ cG : ℝ, ∀ᶠ x : ℝ in atTop,
    ∀ γ Hm Hn : ℝ, Real.log x ^ (-(1 / 100 : ℝ)) ≤ γ → x ^ γ ≤ Hm → x ^ γ ≤ Hn →
      Hm * Hn ≤ CX * x → ∀ Δ : ℝ, 1 ≤ |Δ| → |Δ| ≤ 4 * (Hm * Hn) * Real.log x ^ B + 2 →
        Hn⁻¹ * ‖∑ n ∈ Finset.Icc ⌈Hn⌉₊ ⌊2 * Hn⌋₊, (n : ℂ) ^ (Δ * Complex.I)‖ ≤
          cG * (|Δ|⁻¹ + Real.exp (-Real.log x ^ (0.95 : ℝ)))

/-- The prime-minus-proxy coefficient `[m prime, m > x^γ] - a_j^0(m)`. -/
noncomputable def primeProxyDiff (x γ : ℝ) (j m : ℕ)  :=
  (if m.Prime ∧ x ^ γ < m then 1 else 0) - unstrippedProxy x γ j m

/-- Rescaling the band exponents by `log L / log log x'` gives the same bands at `x'`. -/
theorem band_rescale {x x' } (hL : 0 < Real.log x) (hL' : 0 < Real.log x')
    (hT' : Real.log (Real.log x') ≠ 0) (a) :
    band x' (a * (logLog x / Real.log (Real.log x'))) = band x a := by
  have h : Real.log x' ^ (a * (logLog x / Real.log (Real.log x'))) = Real.log x ^ a := by
    rw [Real.rpow_def_of_pos hL', Real.rpow_def_of_pos hL, logLog]
    congr 1
    field_simp
  unfold band
  grind

section
variable {x γ : ℝ}

/-- `0 ≤ a_j^0 ≤ 1` once `∏_{p ≤ Y} (1 - 1/p) · γ L ≥ 1`. -/
theorem unstrippedProxy_le_one (hx : 1 < x) (hL : 1 ≤ Real.log x) (hγ : 0 < γ)
    {j } (hj : 1 ≤ j)
    (hY : 1 ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x))
    (n) : 0 ≤ unstrippedProxy x γ j n ∧ unstrippedProxy x γ j n ≤ 1 := by
  obtain ⟨h0, h1⟩ := unstrippedProxy_le hx hL hγ hj n
  refine ⟨h0, h1.trans ?_⟩
  obtain ⟨-, hPiD⟩ := prod_le_dampedDensity hL hj
  have hD := dampedDensity_pos hL hj
  have hγL : 0 < γ * Real.log x := by positivity
  have hg : (if x ^ γ < n then dampedWeight x j n else 0) ≤ 1 := by
    split_ifs
    · exact dampedWeight_le_one x hj n
    · exact zero_le_one
  rw [div_le_one (by positivity)]
  nlinarith

/-- The prime factors of a number where `[m prime, m > x^γ] - a_j^0(m) ≠ 0` are at least
`exp(L^{0.28})`. -/
theorem primeFactors_ge_of_primeProxyDiff (hL : 1 ≤ Real.log x) {j m }
    (hγ : Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ x ^ γ)
    (hY : Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ proxyCutoff x)
    (h : primeProxyDiff x γ j m ≠ 0) :
    ∀ p ∈ m.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p := by
  intro p hp
  unfold primeProxyDiff at h
  by_cases hm : m.Prime ∧ x ^ γ < m
  · rw [Nat.Prime.primeFactors hm.1, mem_singleton] at hp
    grind
  · simp only [hm, ↓reduceIte, zero_sub, neg_ne_zero] at h
    unfold unstrippedProxy at h
    split_ifs at h with hxm
    · have hg : dampedWeight x j m ≠ 0 := by grind
      by_cases hpP : p ∈ candidatePrimes x
      · exact (mem_candidatePrimes hL hpP).2.1
      · unfold dampedWeight at hg
        split_ifs at hg with hrough
        · have hpm : p ∈ (candidateStrip x m).primeFactors := by
            rw [candidateStrip, primeFactors_stripPrimes, mem_filter]
            grind
          grind
        grind
    grind

end

/-- `r^e ≤ 2^{|e|}` for `1/2 ≤ r ≤ 2`. -/
theorem rpow_le_two_rpow_abs {r : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 2) (e : ℝ) :
    r ^ e ≤ 2 ^ |e| := by
  have hr : 0 < r := by linarith
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he]
    gcongr
  · rw [abs_of_neg he]
    have : r⁻¹ ≤ 2 := by rw [inv_le_comm₀ hr (by norm_num)]; linarith
    calc _ = _ := by rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) this (by linarith)

/-- Comparing powers of nearby logarithms: `a^e ≤ 2^{|e|} b^e` for `b/2 ≤ a ≤ 2b`. -/
theorem rpow_le_of_near {a b : ℝ} (hb : 0 < b) (h1 : b / 2 ≤ a) (h2 : a ≤ 2 * b) (e : ℝ) :
    a ^ e ≤ 2 ^ |e| * b ^ e := by
  have := rpow_le_two_rpow_abs (show 1 / 2 ≤ a / b by
      rw [le_div_iff₀ hb]
      linarith) (by
      rw [div_le_iff₀ hb]
      linarith) e
  rw [Real.div_rpow (show 0 < a by linarith).le hb.le, div_le_iff₀ (by positivity)] at this
  exact this

section

variable {x x' κ γ : ℝ}

/-! ### The scale `x' = λμ` -/

/-- `L/2 ≤ log x' ≤ 2L` when `x' ∈ [x/κ, κx]` and `2 log κ ≤ L`. -/
theorem log_scale_bounds (hx : 0 < x) (hκ : 1 < κ) (h1 : x / κ ≤ x') (h2 : x' ≤ κ * x)
    (hLκ : 2 * Real.log κ ≤ Real.log x) :
    Real.log x / 2 ≤ Real.log x' ∧ Real.log x' ≤ 2 * Real.log x := by
  have h := show |Real.log x' - Real.log x| ≤ Real.log κ by
      have hκ0 : 0 < κ := by linarith
      rw [abs_le]
      constructor
      · have := Real.log_le_log (by positivity) h1
        rw [Real.log_div hx.ne' hκ0.ne'] at this
        linarith
      · have := Real.log_le_log (lt_of_lt_of_le (by positivity) h1) h2
        rw [Real.log_mul hκ0.ne' hx.ne'] at this
        linarith
  grind

/-- The rescaling ratio `T / log log x'` lies in `[0.96, 1.02]` when `T ≥ 50`. -/
theorem ratio_bounds (hL : 0 < Real.log x) (hp1 : Real.log x / 2 ≤ Real.log x')
    (hp2 : Real.log x' ≤ 2 * Real.log x) (hT : 50 ≤ logLog x) :
    0 < Real.log (Real.log x') ∧ 96 / 100 ≤ logLog x / Real.log (Real.log x') ∧
      logLog x / Real.log (Real.log x') ≤ 102 / 100 := by
  have hTp1 : logLog x - Real.log 2 ≤ Real.log (Real.log x') := by
    have := Real.log_le_log (by positivity) hp1
    rw [Real.log_div hL.ne' (by norm_num)] at this
    unfold logLog; linarith
  have hTp2 : Real.log (Real.log x') ≤ logLog x + Real.log 2 := by
    have := Real.log_le_log (by linarith) hp2
    rw [Real.log_mul (by norm_num) hL.ne'] at this
    unfold logLog; linarith
  have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlog2' : 0 < Real.log 2 := by positivity
  have hTp0 : 0 < Real.log (Real.log x') := by linarith
  refine ⟨hTp0, ?_, ?_⟩
  · rw [le_div_iff₀ hTp0]; linarith
  · rw [div_le_iff₀ hTp0]; linarith

/-- The window `[0.11, 0.19]` rescales into `[0.105, 0.195]`. -/
theorem rescale_window {ρ a : ℝ} (hρ1 : 96 / 100 ≤ ρ) (hρ2 : ρ ≤ 102 / 100)
    (ha1 : 11 / 100 ≤ a) (ha2 : a ≤ 19 / 100) :
    21 / 200 ≤ a * ρ ∧ a * ρ ≤ 39 / 200 := by
  constructor
  · nlinarith
  nlinarith

/-- The gap `0.04 / K` rescales to at least `0.02 / K`. -/
theorem rescale_gap {ρ a a' K : ℝ} (hK : 0 < K) (hρ1 : 96 / 100 ≤ ρ)
    (h : a + 4 / 100 / K ≤ a') : a * ρ + 2 / 100 / K ≤ a' * ρ := by
  have h4 : 2 / 100 / K ≤ ρ * (4 / 100 / K) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hK.le
  nlinarith

/-- `(log x')^{-1/100} ≤ γ/2`. -/
theorem log_rpow_le_half (hL : 0 < Real.log x) (hp1 : Real.log x / 2 ≤ Real.log x')
    (hT : 0 < logLog x) (hγ : logLog x ^ (-21 : ℝ) ≤ γ)
    (h1 : logLog x ^ (21 : ℝ) ≤ Real.log x ^ (1 / 200 : ℝ))
    (h2 : Real.log x ^ (1 / 200 : ℝ) ≤ 1 / 4 * Real.log x ^ (1 / 100 : ℝ)) :
    Real.log x' ^ (-(1 / 100 : ℝ)) ≤ γ / 2 := by
  have hLp0 : 0 < Real.log x' := by linarith
  have hT21 : 0 < logLog x ^ (21 : ℝ) := by positivity
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have h3 : Real.log x ^ (1 / 100 : ℝ) / 2 ≤ Real.log x' ^ (1 / 100 : ℝ) := by
    calc Real.log x ^ (1 / 100 : ℝ) / 2
        ≤ Real.log x ^ (1 / 100 : ℝ) / 2 ^ (1 / 100 : ℝ) := by
          gcongr
          calc _ ≤ _ :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
      _ = (Real.log x / 2) ^ (1 / 100 : ℝ) := by rw [Real.div_rpow hL.le (by norm_num)]
      _ ≤ Real.log x' ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hp1 (by norm_num)
  rw [Real.rpow_neg hLp0.le, inv_le_comm₀ (by positivity) (by positivity)]
  have h4 : (γ / 2)⁻¹ ≤ 2 * logLog x ^ (21 : ℝ) := by
    rw [inv_div, div_le_iff₀ hγ0]
    have := mul_le_mul_of_nonneg_left hγ hT21.le
    rw [Real.rpow_neg hT.le, mul_inv_cancel₀ hT21.ne'] at this
    linarith
  linarith

/-- `x'^{γ/2} ≤ x^γ` for `x' ≤ x²`. -/
theorem rpow_half_le (hx : 0 < x) (hx' : 0 < x') (hxx : x' ≤ x ^ 2) (hγ : 0 ≤ γ) :
    x' ^ (γ / 2) ≤ x ^ γ := by
  calc _ ≤ _ := Real.rpow_le_rpow hx'.le hxx (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; ring_nf

/-- Primes above `exp(L^{0.28})` exceed the roughness level at `x'`. -/
theorem roughLevel_lt (hL : 0 < Real.log x) (hp2 : Real.log x' ≤ 2 * Real.log x)
    (hLp : 0 < Real.log x')
    (h24 : Real.log x ^ (24 / 100 : ℝ) ≤ 1 / 2 * Real.log x ^ (28 / 100 : ℝ)) {p }
    (hp : Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p) : roughLevel x' < p := by
  refine lt_of_lt_of_le ?_ hp
  unfold roughLevel
  rw [Real.exp_lt_exp]
  have h1 : Real.log x' ^ (0.24 : ℝ) ≤ (2 * Real.log x) ^ (0.24 : ℝ) :=
    by gcongr
  have h2 : (2 * Real.log x) ^ (0.24 : ℝ) = 2 ^ (0.24 : ℝ) * Real.log x ^ (0.24 : ℝ) :=
    Real.mul_rpow (by norm_num) hL.le
  have h3 : (2 : ℝ) ^ (0.24 : ℝ) < 2 := by
    calc _ < _ :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : 0 < Real.log x ^ (0.24 : ℝ) := by positivity
  nlinarith

/-- `exp(L^{0.28}) ≤ x^γ` when `γ ≥ T^{-21}` and `T^{21} ≤ L^{0.72}`. -/
theorem exp_le_rpow_gamma (hx : 0 < x) (hL : 0 < Real.log x) (hT : 0 < logLog x)
    (hγ : logLog x ^ (-21 : ℝ) ≤ γ) (h21 : logLog x ^ (21 : ℝ) ≤ Real.log x ^ (72 / 100 : ℝ)) :
    Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ x ^ γ := by
  rw [Real.rpow_def_of_pos hx, Real.exp_le_exp]
  have hT21 : 0 < logLog x ^ (21 : ℝ) := by positivity
  have h2 : Real.log x * logLog x ^ (-21 : ℝ) ≤ Real.log x * γ :=
    mul_le_mul_of_nonneg_left hγ hL.le
  rw [Real.rpow_neg hT.le] at h2
  have h1' : Real.log x ^ (28 / 100 : ℝ) ≤ Real.log x * (logLog x ^ (21 : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv]; exact (le_div_iff₀ hT21).2 (by
        calc _
            ≤ Real.log x ^ (28 / 100 : ℝ) * Real.log x ^ (72 / 100 : ℝ) := by gcongr
          _ = Real.log x := by rw [← Real.rpow_add hL]; norm_num)
  linarith

/-- `exp(L^{0.28}) ≤ Y` when `T^{25} ≤ L^{0.72}`. -/
theorem exp_le_proxyCutoff (hL : 0 < Real.log x) (hT : 0 < logLog x)
    (h25 : logLog x ^ (25 : ℝ) ≤ Real.log x ^ (72 / 100 : ℝ)) :
    Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ proxyCutoff x := by
  unfold proxyCutoff
  rw [Real.exp_le_exp, le_div_iff₀ (by positivity)]
  rw [show logLog x ^ (25 : ℝ) = logLog x ^ 25 by norm_cast] at h25
  calc _
      ≤ Real.log x ^ (28 / 100 : ℝ) * Real.log x ^ (72 / 100 : ℝ) := by gcongr
    _ = Real.log x := by rw [← Real.rpow_add hL]; norm_num

/-- `1 ≤ ∏_{p ≤ Y} (1 - 1/p) · γ L` once `c₃ T⁴ ≥ 1`, from Mertens. -/
theorem one_le_prod_mul {c₃ } (hc₃ : 0 < c₃)
    (hmert : ∀ y, 2 ≤ y → c₃ / Real.log y ≤ ∏ p ∈ primesIcc 2 y, (1 - (1 : ℝ) / p))
    (hL : 1 ≤ Real.log x) (hT : 0 < logLog x) (hγ : logLog x ^ (-21 : ℝ) ≤ γ)
    (hY2 : 2 ≤ proxyCutoff x) (hTc : 1 / c₃ ≤ logLog x ^ 4) :
    1 ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x) := by
  have hm := hmert _ hY2
  rw [show Real.log (proxyCutoff x) = Real.log x / logLog x ^ 25 by
      unfold proxyCutoff
      simp] at hm
  have hPi0 : 0 ≤ ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) :=
    prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIcc.1 hp).1.two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
  calc _ ≤ c₃ * logLog x ^ 4 := by rw [div_le_iff₀ hc₃] at hTc; linarith
    _ = c₃ / (Real.log x / logLog x ^ 25) * (logLog x ^ (-21 : ℝ) * Real.log x) := by
        rw [← show logLog x ^ (-21 : ℝ) * logLog x ^ 25 = logLog x ^ 4 by
            rw [show logLog x ^ 25 = logLog x ^ (25 : ℝ) by norm_cast, ← Real.rpow_add hT]
            norm_num]; field_simp
    _ ≤ _ := by gcongr

end

/-- P4 for the box coefficient at the scale `x'`, from AC1 at `x`. -/
theorem box_P4 {c Ch Cj A A₀ B κp κ : ℝ} {x x' lam lo hi } {j : ℕ}
    (hκpx : ProxyTwistAt c Ch Cj A (|A₀| + 1) 3 κp x) (hκ : 0 < κ) (hx1 : 1 < x)
    (hL : 0 < Real.log x) (hp1 : Real.log x / 2 ≤ Real.log x')
    (hp2 : Real.log x' ≤ 2 * Real.log x) (hLp1 : 1 ≤ Real.log x')
    (hLA₀ : 2 ^ |A₀| ≤ Real.log x) (hBx : 2 * κ * 2 ^ |B| * Real.log x ^ |B| ≤ x)
    (hx2 : x' ≤ κ * x) (hlamx : lam ≤ x ^ (3 : ℝ))
    (hH : x ^ presieveExponent c Ch x / 2 ≤ lam) (hlo : lam ≤ lo) (hhi : hi ≤ 2 * lam)
    (hj1 : 1 ≤ j) (hj2 : j ≤ Cj * logLogLog x + 1) :
    ∀ (k : ℕ), 1 ≤ k → (k : ℝ) ≤ Real.log x' ^ A₀ → ∀ (χ : DirichletCharacter ℂ k)
      (t : ℝ), |t| ≤ 2 * x' * Real.log x' ^ B →
      ‖(lam : ℂ)⁻¹ * ∑ m ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, χ m * (m : ℂ) ^ ((t : ℂ) * Complex.I) *
          (((if m.Prime ∧ x ^ presieveExponent c Ch x < m then 1 else 0 : ℝ) : ℂ) -
            (unstrippedProxy x (presieveExponent c Ch x) j m : ℂ))‖ ≤
        |κp| * 2 ^ |A| * Real.log x' ^ (-A) := by
  intro k hk1 hk χ t ht
  have hLp0 : 0 < Real.log x' := by linarith
  have hbound := hκpx j hj1 hj2 lam lo hi hH hlamx hlo hhi k hk1 (show k ≤ Real.log x ^ (|A₀| + 1) by
      refine hk.trans ?_
      rcases le_or_gt 0 A₀ with hA | hA
      · calc _ ≤ _ := Real.rpow_le_rpow hLp0.le hp2 hA
          _ = _ := Real.mul_rpow (by norm_num) hL.le
          _ ≤ Real.log x * Real.log x ^ A₀ := by
              gcongr
              calc _ ≤ _ :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_abs_self _)
                _ ≤ _ := hLA₀
          _ = Real.log x ^ (|A₀| + 1) := by
              rw [abs_of_nonneg hA, Real.rpow_add hL, Real.rpow_one, mul_comm]
      · have : 1 ≤ Real.log x := by
          have := Real.one_le_rpow (show (1 : ℝ) ≤ 2 by norm_num) (abs_nonneg A₀); linarith
        calc _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLp1 hA.le
          _ ≤ _ := Real.one_le_rpow this (by positivity)) χ t (by
      have h1L : 1 ≤ 2 * Real.log x := by linarith
      have h2L : (2 * Real.log x) ^ |B| = 2 ^ |B| * Real.log x ^ |B| :=
        Real.mul_rpow (by norm_num) hL.le
      calc _ ≤ _ := ht
        _ ≤ _ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx2 (by norm_num)) (by
                rcases le_or_gt 0 B with hB | hB
                · calc _ ≤ _ := Real.rpow_le_rpow hLp0.le hp2 hB
                    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1L (le_abs_self _)
                · calc _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLp1 hB.le
                    _ ≤ _ := Real.one_le_rpow h1L (abs_nonneg _)) (by positivity) (by positivity)
        _ = x * (2 * κ * 2 ^ |B| * Real.log x ^ |B|) := by grind
        _ ≤ _ := mul_le_mul_of_nonneg_left hBx (show 0 < x by linarith).le
        _ ≤ _ := by
            rw [show x ^ (3 : ℝ) = x ^ (3 : ℕ) by norm_cast, pow_succ, sq]
            exact le_mul_of_one_le_right (by positivity) hx1.le)
  have hLA : Real.log x ^ (-A) ≤ 2 ^ |-A| * Real.log x' ^ (-A) :=
    rpow_le_of_near hLp0 (by linarith) (by linarith) (-A)
  rw [abs_neg] at hLA
  calc _ ≤ _ := hbound
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hLA (abs_nonneg _)
    _ = _ := by ring

/-- `L³ ≤ (log x')⁴` for `log x' ≥ L/2 ≥ 8`. -/
theorem log_cube_le {x x' } (hL16 : 16 ≤ Real.log x) (hp1 : Real.log x / 2 ≤ Real.log x') :
    Real.log x ^ (3 : ℝ) ≤ Real.log x' ^ (4 : ℝ) := by
  rw [show Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) by simp, show Real.log x' ^ (4 : ℝ) = Real.log x' ^ 4 by simp]
  have h16 : Real.log x ^ 3 * 16 ≤ Real.log x ^ 3 * Real.log x :=
    by gcongr
  calc _ ≤ _ := by
        linarith
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hp1 4

/-- Restricting a sum over `[⌈λ⌉, ⌊2λ⌋]` to `(lo, hi]`. -/
theorem sum_Icc_ite_Ioc {lam lo hi : ℝ} (hlo : lam ≤ lo) (hhi : hi ≤ 2 * lam) (hlam : 0 ≤ lam)
    (f G : ℕ → ℂ) :
    ∑ m ∈ Icc ⌈lam⌉₊ ⌊2 * lam⌋₊, (if m ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊ then f m else 0) * G m =
      ∑ m ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, f m * G m := by
  rw [← sum_subset (by
      intro m hm
      obtain ⟨h1, h2⟩ := mem_Ioc.1 hm
      have : lo < m := (Nat.floor_lt (by linarith)).1 h1
      exact mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), h2.trans (Nat.floor_le_floor (by linarith))⟩) fun m _ hm => by grind]
  exact sum_congr rfl fun m hm => by grind

/-- The conclusion of `typeII_box` at one `x`. -/
def BoxBound (q) (K) (c Ch Cj κ C₂ x)  :=
  ∀ (a : Fin K → ℝ) (F : ℕ → ℂ) (lam mu lo hi : ℝ) (j : ℕ) (β : ℕ → ℂ),
    (∀ i, 11 / 100 ≤ a i ∧ a i ≤ 19 / 100) →
    (∀ i i' : Fin K, i < i' → a i + 4 / 100 / K ≤ a i') →
    (∀ h, ‖F h‖ ≤ 1) → (∀ i h, ∀ p ∈ band x (a i), F (p * h) = F h) →
    x ^ presieveExponent c Ch x ≤ lam → x ^ presieveExponent c Ch x ≤ mu →
    x / κ ≤ lam * mu → lam * mu ≤ κ * x → lam ≤ lo → hi ≤ 2 * lam →
    1 ≤ j → j ≤ Cj * logLogLog x + 1 →
    (∀ n, β n ≠ 0 → mu < n ∧ n ≤ 2 * mu ∧
      (∀ p ∈ n.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p) ∧
      ‖β n‖ ≤ Real.log x ^ (3 : ℝ)) →
    ‖∑ m ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
        primeProxyDiff x (presieveExponent c Ch x) j m * β n * F (m * n - 1) *
          markedWeight Finset.univ q (fun i => band x (a i)) (m * n - 1)‖ ≤
      C₂ * (lam * mu) * Real.log x ^ (-12 : ℝ)
