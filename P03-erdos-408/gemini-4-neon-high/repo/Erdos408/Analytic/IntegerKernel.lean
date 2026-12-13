module

public import Erdos408.Analytic.VKExpSum
public import Erdos408.Hypotheses
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The integer kernel in progressions

AC3 of `blueprint/rectangle_input.md` §3: the premise `IntegerKernelBound` of
`TwoSidedCorrelation` and the integer-kernel premise of `OneSidedTypeII`, proved
directly from the Euler–Maclaurin, van der Corput, and Vinogradov–Korobov exponential
sum estimates in `Erdos408.Analytic.VKExpSum`.
-/

@[expose] public section

namespace Erdos408

open Filter Classical

namespace IntegerKernel

open Complex Erdos408.Analytic.VKExpSum

/-- `‖n^{iu}‖ ≤ 1` for every `n : ℕ` and `u : ℝ`. -/
theorem norm_natCast_cpow_I_mul_le (u : ℝ) (n : ℕ) : ‖(n : ℂ) ^ ((u : ℂ) * I)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases eq_or_ne u 0 with rfl | hu
    · simp
    · rw [Nat.cast_zero, zero_cpow (by simpa using hu), norm_zero]
      exact zero_le_one
  · rw [norm_natCast_cpow_of_pos hn]
    simp

/-- A smaller power is eventually at most `ε` times a larger power. -/
theorem eventually_rpow_le_mul_rpow {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, X ^ a ≤ ε * X ^ b := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).eventually (gt_mem_nhds hε)
  filter_upwards [h, eventually_gt_atTop 0] with X hL hL0
  rw [show a = -(b - a) + b by ring, Real.rpow_add hL0]
  exact mul_le_mul_of_nonneg_right hL.le (Real.rpow_nonneg hL0.le _)

/-- The logarithm is eventually at most `ε` times any positive power. -/
theorem eventually_log_le_mul_rpow {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, Real.log X ≤ ε * X ^ b := by
  filter_upwards [(isLittleO_log_rpow_atTop hb).bound hε, eventually_gt_atTop 0] with X hL hL0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hL
  exact (le_abs_self _).trans hL

/-- A constant is eventually at most `ε` times any positive power. -/
theorem eventually_const_le_mul_rpow (c : ℝ) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, c ≤ ε * X ^ b := by
  filter_upwards [(tendsto_rpow_atTop hb).eventually_ge_atTop (c / ε)] with X hL
  rwa [div_le_iff₀' hε] at hL

/-- Reparameterize `(Finset.Ioc lo hi).filter (· ≡ a [MOD k])` as an image of `Finset.Icc A B`
under `m ↦ k * m + (a % k)` whenever it is nonempty. -/
lemma exists_Icc_eq_filter_modEq {H : ℝ} {lo hi k a : ℕ} {u : ℝ} (hk : 1 ≤ k)
    (hlo : H ≤ (lo : ℝ) + 1) (hhi : (hi : ℝ) ≤ 2 * H)
    (hne : ((Finset.Ioc lo hi).filter (· ≡ a [MOD k])).Nonempty) :
    ∃ A B : ℕ, A ≤ B ∧ H ≤ (k : ℝ) * A + (a % k : ℕ) ∧
      (k : ℝ) * B + (a % k : ℕ) ≤ 2 * H ∧
      ∑ n ∈ (Finset.Ioc lo hi).filter (· ≡ a [MOD k]), (n : ℂ) ^ ((u : ℂ) * I) =
        ∑ m ∈ Finset.Icc A B, ((k * m + a % k : ℕ) : ℂ) ^ ((u : ℂ) * I) := by
  set F := (Finset.Ioc lo hi).filter (· ≡ a [MOD k])
  set r := a % k
  have hr : r < k := Nat.mod_lt a (by omega)
  have hne_im : (F.image (· / k)).Nonempty := hne.image _
  set A := (F.image (· / k)).min' hne_im
  set B := (F.image (· / k)).max' hne_im
  have hAB : A ≤ B := Finset.min'_le _ B (Finset.max'_mem _ hne_im)
  have hmem_F : ∀ n ∈ F, n = k * (n / k) + r := fun n hn ↦ by
    have hmod : n % k = r := (Finset.mem_filter.mp hn).2
    have := Nat.div_add_mod n k
    omega
  obtain ⟨nA, hnA_F, hnA_div⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne_im)
  obtain ⟨nB, hnB_F, hnB_div⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne_im)
  have hnA_eq : nA = k * A + r := by simp only [A, ← hnA_div]; exact hmem_F nA hnA_F
  have hnB_eq : nB = k * B + r := by simp only [B, ← hnB_div]; exact hmem_F nB hnB_F
  have hlo' : H ≤ (k : ℝ) * A + r := by
    have h1 : lo < nA := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hnA_F).1).1
    have h2 : (lo : ℝ) + 1 ≤ nA := by exact_mod_cast h1
    rw [hnA_eq] at h2; push_cast at h2; linarith
  have hhi' : (k : ℝ) * B + r ≤ 2 * H := by
    have h1 : nB ≤ hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hnB_F).1).2
    have h2 : (nB : ℝ) ≤ hi := by exact_mod_cast h1
    rw [hnB_eq] at h2; push_cast at h2; linarith
  have hF_eq : F = (Finset.Icc A B).image (fun m ↦ k * m + r) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hn
      refine ⟨n / k, ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem (· / k) hn),
        Finset.le_max' _ _ (Finset.mem_image_of_mem (· / k) hn)⟩, (hmem_F n hn).symm⟩
    · rintro ⟨m, ⟨hmA, hmB⟩, rfl⟩
      have hloA : lo < k * A + r := hnA_eq ▸ (Finset.mem_Ioc.mp (Finset.mem_filter.mp hnA_F).1).1
      have hhiB : k * B + r ≤ hi := hnB_eq ▸ (Finset.mem_Ioc.mp (Finset.mem_filter.mp hnB_F).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
      · have : k * A ≤ k * m := Nat.mul_le_mul_left k hmA; omega
      · have : k * m ≤ k * B := Nat.mul_le_mul_left k hmB; omega
      · change (k * m + r) % k = a % k
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  refine ⟨A, B, hAB, hlo', hhi', ?_⟩
  rw [hF_eq, Finset.sum_image fun x _ y _ h ↦ by
    have : k * x = k * y := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this]

/-- The progression kernel bound at scale `H ≥ exp(L^{0.985})`:
`H⁻¹ ‖∑_{n ∈ (lo, hi], n ≡ a [MOD k]} n^{iu}‖ ≤ 12 ((1 + |u|)⁻¹ + exp(-L^{0.95}))`. -/
theorem eventually_norm_sum_filter_modEq_le (Cm : ℝ) : ∀ᶠ x : ℝ in atTop,
    ∀ (H : ℝ) (lo hi k a : ℕ) (u : ℝ),
      Real.exp (Real.log x ^ (0.985 : ℝ)) ≤ H → H ≤ (lo : ℝ) + 1 → (hi : ℝ) ≤ 2 * H →
      1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm → 1 ≤ |u| → |u| ≤ x ^ 3 →
      H⁻¹ * ‖∑ n ∈ (Finset.Ioc lo hi).filter (· ≡ a [MOD k]), (n : ℂ) ^ ((u : ℂ) * I)‖ ≤
        12 * ((1 + |u|)⁻¹ + Real.exp (-Real.log x ^ (0.95 : ℝ))) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hvk⟩ := norm_sum_Icc_cpow_vk
  let a := |Cm|
  filter_upwards [
    eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_log_le_mul_rpow (b := 0.985) (by norm_num)
      (ε := 1 / (2 * (a + 1))) (by positivity)),
    Real.tendsto_log_atTop.eventually (eventually_const_le_mul_rpow (2 * Real.log 16) (b := 0.985)
      (by norm_num) (ε := 1) one_pos),
    Real.tendsto_log_atTop.eventually (eventually_const_le_mul_rpow 1 (b := 0.015)
      (by norm_num) (ε := 1) one_pos),
    Real.tendsto_log_atTop.eventually (eventually_rpow_le_mul_rpow (a := 0.09) (b := 0.985)
      (by norm_num) (ε := 1 / (2 * C₀ * 8 ^ 6)) (by positivity)),
    Real.tendsto_log_atTop.eventually (eventually_const_le_mul_rpow (Real.log 8) (b := 0.002)
      (by norm_num) (ε := 1 / 2) (by norm_num)),
    Real.tendsto_log_atTop.eventually (eventually_log_le_mul_rpow (b := 0.002) (by norm_num)
      (ε := 1 / 2) (by norm_num)),
    Real.tendsto_log_atTop.eventually (eventually_rpow_le_mul_rpow (a := 0.95) (b := 0.953)
      (by norm_num) (ε := c₀ / 72) (by positivity))]
    with x hx2 hl2 hlogk_985 hlog16 h1_015 hthresh hlog8 hlog_002 h953
  intro H lo hi k a₀ u hH hlo hhi hk hkl hu1 hux
  set l := Real.log x
  have hl0 : 0 < l := by linarith
  have hx0 : 0 < x := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hH0 : 0 < H := (Real.exp_pos _).trans_le hH
  have hlogk : Real.log (k : ℝ) ≤ l ^ (0.985 : ℝ) / 2 := by
    have h1 : Real.log (k : ℝ) ≤ Cm * Real.log l := by
      have := Real.log_le_log (by positivity) hkl
      rwa [Real.log_rpow hl0] at this
    have h2 : Cm * Real.log l ≤ a * Real.log l :=
      mul_le_mul_of_nonneg_right (le_abs_self Cm) (Real.log_nonneg (by linarith))
    have h3 : a * Real.log l ≤ a * (1 / (2 * (a + 1)) * l ^ (0.985 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogk_985 (abs_nonneg Cm)
    have h4 : a / (a + 1) ≤ 1 := (div_le_one (by positivity : 0 < a + 1)).mpr (by linarith)
    have h5 : a * (1 / (2 * (a + 1)) * l ^ (0.985 : ℝ)) = a / (a + 1) * (l ^ (0.985 : ℝ) / 2) := by
      field_simp
    have h6 : a / (a + 1) * (l ^ (0.985 : ℝ) / 2) ≤ l ^ (0.985 : ℝ) / 2 :=
      mul_le_of_le_one_left (by positivity) h4
    linarith
  set ℓ := Real.log (H / k)
  have hℓ_lo : l ^ (0.985 : ℝ) / 2 ≤ ℓ := by
    have hlogH : l ^ (0.985 : ℝ) ≤ Real.log H := by
      have := Real.log_le_log (Real.exp_pos _) hH
      rwa [Real.log_exp] at this
    rw [show ℓ = Real.log H - Real.log k from Real.log_div hH0.ne' (by positivity)]
    linarith
  have hHk16 : 16 ≤ H / k := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 16), ← Real.exp_log (by positivity : 0 < H / k)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ_lo
  by_cases hne : ((Finset.Ioc lo hi).filter (· ≡ a₀ [MOD k])).Nonempty
  · obtain ⟨A, B, hAB, hlo', hhi', hsum⟩ := exists_Icc_eq_filter_modEq (u := u) hk hlo hhi hne
    rw [hsum]
    by_cases hsmall : |u| ≤ (H / k) ^ (1 / 2 : ℝ)
    · have h1 := norm_sum_Icc_cpow_small hk (by linarith) hAB hlo' hhi' hu1 hsmall
      have h10 : 10 / (1 + |u|) = 10 * (1 + |u|)⁻¹ := div_eq_mul_inv _ _
      have hexp := Real.exp_pos (-l ^ (0.95 : ℝ))
      have hinv : 0 ≤ (1 + |u|)⁻¹ := by positivity
      linarith
    · push Not at hsmall
      have hlogu_hi : Real.log |u| ≤ 3 * l := by
        have := Real.log_le_log (by linarith) hux
        rw [Real.log_pow] at this; push_cast at this; exact this
      have hlogu_pos : 0 < Real.log |u| := by
        have h1 : (1 : ℝ) < (H / k) ^ (1 / 2 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
        exact Real.log_pos (h1.trans hsmall)
      set lam := Real.log |u| / ℓ
      have hlam_nn : 0 ≤ lam := by positivity
      have hlam_hi : lam ≤ 6 * l ^ (0.015 : ℝ) := by
        calc lam = Real.log |u| / ℓ := rfl
          _ ≤ (3 * l) / (l ^ (0.985 : ℝ) / 2) := div_le_div₀ (by positivity) hlogu_hi (by positivity) hℓ_lo
          _ = 6 * (l / l ^ (0.985 : ℝ)) := by ring
          _ = 6 * l ^ (0.015 : ℝ) := by
              rw [show (0.015 : ℝ) = 1 - 0.985 by norm_num, Real.rpow_sub hl0, Real.rpow_one]
      have hlam2_hi : lam + 2 ≤ 8 * l ^ (0.015 : ℝ) := by linarith
      have hlog_lam2_le : Real.log (lam + 2) ≤ l ^ (0.002 : ℝ) := by
        calc Real.log (lam + 2)
            ≤ Real.log (8 * l ^ (0.015 : ℝ)) := Real.log_le_log (by linarith) hlam2_hi
          _ = Real.log 8 + 0.015 * Real.log l := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hl0]
          _ ≤ Real.log 8 + Real.log l := by
              have := Real.log_nonneg (by linarith : 1 ≤ l); nlinarith
          _ ≤ l ^ (0.002 : ℝ) := by linarith
      have hlog_lam2_nn : 0 ≤ Real.log (lam + 2) := Real.log_nonneg (by linarith)
      have hlog_lam2_pos : 0 < Real.log (2 + lam) := Real.log_pos (by linarith)
      -- Check VK threshold
      have hvk_cond : C₀ * (lam + 2) ^ 4 * (Real.log (lam + 2)) ^ 2 ≤ ℓ := by
        have h1 : Real.log (lam + 2) ≤ 8 * l ^ (0.015 : ℝ) :=
          ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)).trans hlam2_hi
        have h2 : (8 * l ^ (0.015 : ℝ)) ^ 6 = 8 ^ 6 * l ^ (0.09 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (l ^ (0.015 : ℝ)), ← Real.rpow_mul hl0.le]
          norm_num
        have h3 : C₀ * 8 ^ 6 * l ^ (0.09 : ℝ) ≤ l ^ (0.985 : ℝ) / 2 := by
          have hmul := mul_le_mul_of_nonneg_left hthresh (by positivity : 0 ≤ C₀ * 8 ^ 6)
          have heq : C₀ * 8 ^ 6 * (1 / (2 * C₀ * 8 ^ 6) * l ^ (0.985 : ℝ)) = l ^ (0.985 : ℝ) / 2 := by
            field_simp [hC₀.ne']
          linarith
        calc C₀ * (lam + 2) ^ 4 * (Real.log (lam + 2)) ^ 2
            ≤ C₀ * (8 * l ^ (0.015 : ℝ)) ^ 4 * (8 * l ^ (0.015 : ℝ)) ^ 2 := by gcongr
          _ = C₀ * (8 * l ^ (0.015 : ℝ)) ^ 6 := by ring
          _ = C₀ * 8 ^ 6 * l ^ (0.09 : ℝ) := by rw [h2]; ring
          _ ≤ l ^ (0.985 : ℝ) / 2 := h3
          _ ≤ ℓ := hℓ_lo
      have hvk_app := hvk hk hHk16 hAB hlo' hhi' hsmall.le hvk_cond
      -- Check saving exponent ≥ `l ^ 0.95`
      have hexp_ge : l ^ (0.95 : ℝ) ≤
          c₀ * ℓ ^ 3 / ((Real.log |u|) ^ 2 * Real.log (2 + lam)) := by
        have hℓ3 : (l ^ (0.985 : ℝ) / 2) ^ 3 = l ^ (2.955 : ℝ) / 8 := by
          rw [div_pow, ← Real.rpow_natCast (l ^ (0.985 : ℝ)), ← Real.rpow_mul hl0.le]
          norm_num
        have hpow_div : l ^ (2.955 : ℝ) / (l ^ 2 * l ^ (0.002 : ℝ)) = l ^ (0.953 : ℝ) := by
          rw [← Real.rpow_natCast l 2, ← Real.rpow_add hl0, ← Real.rpow_sub hl0]
          norm_num
        have hlog2 : Real.log (2 + lam) ≤ l ^ (0.002 : ℝ) := by rwa [add_comm]
        calc l ^ (0.95 : ℝ)
            ≤ c₀ / 72 * l ^ (0.953 : ℝ) := h953
          _ = c₀ * (l ^ (2.955 : ℝ) / 8) / ((3 * l) ^ 2 * l ^ (0.002 : ℝ)) := by
              rw [← hpow_div]; ring
          _ = c₀ * (l ^ (0.985 : ℝ) / 2) ^ 3 / ((3 * l) ^ 2 * l ^ (0.002 : ℝ)) := by rw [hℓ3]
          _ ≤ c₀ * ℓ ^ 3 / ((Real.log |u|) ^ 2 * Real.log (2 + lam)) := by gcongr
      have hneg : -c₀ * ℓ ^ 3 / ((Real.log |u|) ^ 2 * Real.log (2 + lam)) ≤ -l ^ (0.95 : ℝ) := by
        have : -c₀ * ℓ ^ 3 / ((Real.log |u|) ^ 2 * Real.log (2 + lam)) =
            -(c₀ * ℓ ^ 3 / ((Real.log |u|) ^ 2 * Real.log (2 + lam))) := by ring
        linarith
      have h8 : 8 * Real.exp (-c₀ * ℓ ^ 3 / ((Real.log |u|) ^ 2 * Real.log (2 + lam))) ≤
          8 * Real.exp (-l ^ (0.95 : ℝ)) := by gcongr
      have hinv : 0 ≤ (1 + |u|)⁻¹ := by positivity
      have hexp := Real.exp_pos (-l ^ (0.95 : ℝ))
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero, mul_zero]
    positivity

end IntegerKernel

open IntegerKernel

/-- The integer kernel in progressions (AC3), the premise
`IntegerKernelBound` of `TwoSidedCorrelation`. -/
theorem eventually_integerKernelBound (Cm : ℝ) :
    ∃ κ : ℝ, ∀ᶠ x : ℝ in atTop, IntegerKernelBound x Cm κ := by
  refine ⟨12, ?_⟩
  filter_upwards [eventually_norm_sum_filter_modEq_le Cm,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_log_le_mul_rpow (b := 0.015 / 22)
      (by norm_num) (ε := 1) one_pos)] with x hx hl1 hlog22'
  intro H lo hi hH _ hlo hhi k a hk hkl u hu1 hux
  set l := Real.log x
  have hl0 : 0 < l := by linarith
  have hlog22 : Real.log l ^ 22 ≤ l ^ (0.015 : ℝ) := by
    have h1 : Real.log l ≤ l ^ (0.015 / 22 : ℝ) := by linarith
    calc Real.log l ^ 22 ≤ (l ^ (0.015 / 22 : ℝ)) ^ 22 :=
          pow_le_pow_left₀ (Real.log_nonneg hl1.le) h1 22
      _ = l ^ (0.015 : ℝ) := by
          rw [← Real.rpow_natCast (l ^ (0.015 / 22 : ℝ)), ← Real.rpow_mul hl0.le]; norm_num
  have hloglog : 0 < Real.log l ^ 22 := pow_pos (Real.log_pos hl1) 22
  have hscale : Real.exp (l ^ (0.985 : ℝ)) ≤ H := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hH
    calc l ^ (0.985 : ℝ) = l / l ^ (0.015 : ℝ) := by
          rw [show (0.985 : ℝ) = 1 - 0.015 by norm_num, Real.rpow_sub hl0, Real.rpow_one]
      _ ≤ l / Real.log l ^ 22 := div_le_div_of_nonneg_left hl0.le hloglog hlog22
  have hH0 : 0 < H := (Real.exp_pos _).trans_le hscale
  refine hx H ⌊lo⌋₊ ⌊hi⌋₊ k a u hscale (hlo.trans (Nat.lt_floor_add_one lo).le) ?_ hk hkl hu1 hux
  calc (⌊hi⌋₊ : ℝ) ≤ ⌊2 * H⌋₊ := by exact_mod_cast Nat.floor_mono hhi
    _ ≤ 2 * H := Nat.floor_le (by positivity)

/-- The integer-kernel premise of `OneSidedTypeII`: on `[H_n, 2H_n]` with
`H_n ≥ x^γ`, `γ ≥ L^{-1/100}` and `H_m H_n ≤ C_X x`,
`H_n⁻¹ |∑ n^{iΔ}| ≪ |Δ|⁻¹ + exp(-L^{0.95})` for `1 ≤ |Δ| ≤ 4 H_m H_n L^B + 2`. -/
theorem eventually_kernel_premise (CX B : ℝ) : ∃ cG : ℝ, ∀ᶠ x : ℝ in atTop,
    ∀ γ Hm Hn : ℝ, Real.log x ^ (-(1 / 100 : ℝ)) ≤ γ → x ^ γ ≤ Hm → x ^ γ ≤ Hn →
      Hm * Hn ≤ CX * x → ∀ Δ : ℝ, 1 ≤ |Δ| → |Δ| ≤ 4 * (Hm * Hn) * Real.log x ^ B + 2 →
        Hn⁻¹ * ‖∑ n ∈ Finset.Icc ⌈Hn⌉₊ ⌊2 * Hn⌋₊, (n : ℂ) ^ ((Δ : ℂ) * Complex.I)‖ ≤
          cG * (|Δ|⁻¹ + Real.exp (-Real.log x ^ (0.95 : ℝ))) := by
  refine ⟨24, ?_⟩
  filter_upwards [eventually_norm_sum_filter_modEq_le 0,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_rpow_le_mul_rpow (a := 0.985) (b := 0.99)
      (by norm_num) (ε := 1 / 2) (by norm_num)),
    Real.tendsto_log_atTop.eventually (eventually_const_le_mul_rpow 1 (b := 0.99)
      (by norm_num) (ε := 1 / 2) (by norm_num)),
    ((isLittleO_log_rpow_rpow_atTop B one_pos).bound one_pos),
    eventually_ge_atTop (4 * |CX| + 2)] with x hx hl1 h985 h1_99 hlogB hxCX
  intro γ Hm Hn hγ hHm hHn hmn Δ hΔ1 hΔ2
  set l := Real.log x
  have hl0 : 0 < l := by linarith
  have hx0 : 0 < x := by linarith [abs_nonneg CX]
  have hxγ : Real.exp (l ^ (0.99 : ℝ)) ≤ x ^ γ := by
    rw [Real.rpow_def_of_pos hx0]
    refine Real.exp_le_exp.mpr ?_
    calc l ^ (0.99 : ℝ) = l * l ^ (-(1 / 100 : ℝ)) := by
          rw [← Real.rpow_one_add' hl0.le (by norm_num)]; norm_num
      _ ≤ l * γ := mul_le_mul_of_nonneg_left hγ hl0.le
  have he : (4 / 3 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hscale : Real.exp (l ^ (0.985 : ℝ)) ≤ 3 * Hn / 4 := by
    have : Real.exp (l ^ (0.985 : ℝ)) * Real.exp 1 ≤ Real.exp (l ^ (0.99 : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    nlinarith [Real.exp_pos (l ^ (0.985 : ℝ))]
  have hHn0 : 0 < Hn := by linarith [Real.exp_pos (l ^ (0.985 : ℝ))]
  have hΔx : |Δ| ≤ x ^ 3 := by
    have hlB : l ^ B ≤ x := by
      simpa [Real.norm_eq_abs, abs_of_pos hx0, abs_of_nonneg (Real.rpow_nonneg hl0.le B)]
        using hlogB
    have hCX : Hm * Hn ≤ |CX| * x := hmn.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hx0.le)
    calc |Δ| ≤ 4 * (Hm * Hn) * l ^ B + 2 := hΔ2
      _ ≤ 4 * (|CX| * x) * x + 2 := by gcongr
      _ ≤ x ^ 3 := by
          have := mul_le_mul_of_nonneg_right hxCX (sq_nonneg x)
          nlinarith [abs_nonneg CX]
  have hk0 : ((1 : ℕ) : ℝ) ≤ l ^ (0 : ℝ) := by simp
  set N := ⌊3 * Hn / 2⌋₊
  have hc1 : 1 ≤ ⌈Hn⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcN : ⌈Hn⌉₊ - 1 ≤ N := by
    refine Nat.le_floor ?_
    rw [Nat.cast_sub hc1, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hHn0.le]
  have hN2 : N ≤ ⌊2 * Hn⌋₊ := Nat.floor_mono (by linarith)
  have hIcc : Finset.Icc ⌈Hn⌉₊ ⌊2 * Hn⌋₊ = Finset.Ioc (⌈Hn⌉₊ - 1) N ∪ Finset.Ioc N ⌊2 * Hn⌋₊ := by
    rw [Finset.Ioc_union_Ioc_eq_Ioc hcN hN2]
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hfilter : ∀ p q : ℕ, (Finset.Ioc p q).filter (· ≡ 0 [MOD 1]) = Finset.Ioc p q :=
    fun p q ↦ Finset.filter_true_of_mem fun n _ ↦ Nat.modEq_one
  have h₁ := hx (3 * Hn / 4) (⌈Hn⌉₊ - 1) N 1 0 Δ hscale (by
      rw [Nat.cast_sub hc1, Nat.cast_one, sub_add_cancel]
      linarith [Nat.le_ceil Hn]) (by linarith [Nat.floor_le (by positivity : 0 ≤ 3 * Hn / 2)])
    le_rfl hk0 hΔ1 hΔx
  have h₂ := hx Hn N ⌊2 * Hn⌋₊ 1 0 Δ (hscale.trans (by linarith))
    (by linarith [Nat.lt_floor_add_one (3 * Hn / 2)]) (Nat.floor_le (by positivity)) le_rfl hk0
    hΔ1 hΔx
  rw [hfilter] at h₁ h₂
  set R := (1 + |Δ|)⁻¹ + Real.exp (-l ^ (0.95 : ℝ))
  have hR : 0 ≤ R := by positivity
  rw [inv_mul_le_iff₀ (by positivity)] at h₁ h₂
  rw [hIcc, Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
    simp only [Finset.mem_Ioc] at h1 h2; omega), inv_mul_le_iff₀ hHn0]
  have hRΔ : R ≤ |Δ|⁻¹ + Real.exp (-l ^ (0.95 : ℝ)) := by
    have : (1 + |Δ|)⁻¹ ≤ |Δ|⁻¹ := inv_anti₀ (by linarith) (by linarith)
    simp only [R]; linarith
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 3 * Hn / 4 * (12 * R) + Hn * (12 * R) := add_le_add h₁ h₂
    _ ≤ Hn * (24 * R) := by nlinarith
    _ ≤ Hn * (24 * (|Δ|⁻¹ + Real.exp (-l ^ (0.95 : ℝ)))) := by gcongr

end Erdos408
