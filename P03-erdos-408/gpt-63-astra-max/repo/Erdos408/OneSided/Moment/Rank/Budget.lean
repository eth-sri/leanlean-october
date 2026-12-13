module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Erdos408.OneSided.Memory.Partition
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The rank budgets

The real inequalities behind the rank cut in M10 (`blueprint/one_sided_type_ii.md` §13,
PD `mem:high-rank` and `mem:low-rank`). Here `L → ∞`, the number of edges is `N ≈ L^{1/2}`,
the number of birth addresses is `Q ≤ L⁴`, and the rank-`r` coefficient mass is `Q^{2r}`.
The cut is `r₀ = ⌈L^{9/20}⌉` instead of PD's `⌈C' N log L / L^{.1}⌉`: it is `o(N / log L)`,
and `r₀ L^{1/10} ≥ L^{11/20}` beats `N log L`.

* `eventually_highRank_sum_le`: the ranks `r ≥ r₀` cost
  `Q^{2r} L^{C₁(N+1)} (C₁ exp(-L^{α₋}))^r`. This is a geometric series of ratio at most
  `exp(-L^{1/10}/2)`, so in total at most `L^{-(E₀ + 2) N}`.
* `eventually_lowRank_sum_le`: the ranks `r < r₀` cost
  `Q^{2r} C₀^{N+1} L^{-GN + 2(C_e + G) r} 2^{KM}`. Since `r₀ = o(N / log L)` and
  `KM = o(N)`, this is at most `L^{-GN + 2N} = L^{-(E₀ + 2) N}` for `G = E₀ + 4`.
* `eventually_addrCount_le`: `Q = KM + NK + (N + 1)B ≤ L⁴` for `B ≤ L² + 1`.
-/

/-! ### Growth facts -/

@[expose] public noncomputable section

namespace Erdos408.OneSided

section
open Filter Finset

/-- For `0 ≤ a < b`, eventually `c (L^a + 1) ≤ L^b`. -/
theorem eventually_mul_rpow_add_one_le (c : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ L : ℝ in atTop, c * (L ^ a + 1) ≤ L ^ b := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop <| sub_pos.2 hab).eventually_ge_atTop (2 * |c|)] with L hL h
  have hLa := Real.one_le_rpow hL ha
  calc _ ≤ |c| * (2 * L ^ a) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self c) <| by positivity) <| by gcongr; linarith
    _ = 2 * |c| * L ^ a := by ring
    _ ≤ L ^ (b - a) * L ^ a := by gcongr
    _ = _ := by rw [← Real.rpow_add <| by linarith, sub_add_cancel]

/-- For `c, ε > 0`, eventually `log L ≤ c L^ε`. -/
theorem eventually_log_le_const_mul_rpow {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ c * L ^ ε := by
  filter_upwards [(isLittleO_log_rpow_atTop hε).bound hc, eventually_ge_atTop 0] with L h hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ L ^ ε)] at h
  exact le_abs_self _ |>.trans h

/-- For `L ≥ 16`, `4 ≤ L^{1/2}`. -/
theorem four_le_rpow_half {L : ℝ} (hL : 16 ≤ L) : 4 ≤ L ^ (1 / 2 : ℝ) := le_of_eq_of_le (by
        norm_num)
    <| Real.rpow_le_rpow (by norm_num) hL <| by norm_num

/-- The cut `r₀ = ⌈L^{9/20}⌉` is between `L^{9/20}` and `L^{9/20} + 1`. -/
theorem rankCut_bounds {L : ℝ} (hL : 0 ≤ L) :
    L ^ (9 / 20 : ℝ) ≤ ⌈L ^ (9 / 20 : ℝ)⌉₊ ∧ (⌈L ^ (9 / 20 : ℝ)⌉₊ : ℝ) ≤ L ^ (9 / 20 : ℝ) + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity) |>.le⟩

/-! ### The number of addresses -/

/-- `KM + NK + (N + 1)B ≤ L⁴` for `M = J + 1`, `J ≤ L^{1/100}`, `N ≤ L^{1/2} + 2` and
`B ≤ L² + 1`. -/
theorem eventually_addrCount_le (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ N J B : ℕ, (N : ℝ) ≤ L ^ (1 / 2 : ℝ) + 2 →
      (J : ℝ) ≤ L ^ (1 / 100 : ℝ) → (B : ℝ) ≤ L ^ 2 + 1 →
      ((K * (J + 1) + (N * K + (N + 1) * B) : ℕ) : ℝ) ≤ L ^ 4 := by
  filter_upwards [eventually_ge_atTop (8 + 5 * (K : ℝ)), eventually_ge_atTop 1]
    with L hLK hL1 N J B hN hJ hB
  have hL0 : 0 ≤ L := by linarith
  -- `L^{1/2}, L^{1/100} ≤ L`
  have hs : L ^ (1 / 2 : ℝ) ≤ L := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL1 <| show (1 / 2 : ℝ) ≤ 1 by norm_num
  have ht : L ^ (1 / 100 : ℝ) ≤ L := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL1 <| show (1 / 100 : ℝ) ≤ 1 by norm_num
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hN' : (N : ℝ) + 1 ≤ 4 * L := by linarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hB' : (B : ℝ) ≤ 2 * L ^ 2 := by linarith
  push_cast
  -- `K M + N K ≤ 5 K L` and `(N + 1) B ≤ 8 L³`
  have h₁ : (K : ℝ) * (J + 1) + N * K ≤ 5 * K * L := by
    have a : (K : ℝ) * (J + 1) ≤ K * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hK
    have b : (N : ℝ) * K ≤ (L + 2) * K := mul_le_mul_of_nonneg_right (by linarith) hK
    have c : (K : ℝ) * (2 * L + 3) ≤ K * (5 * L) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h₂ :=
    calc _ ≤ _ :=
          mul_le_mul hN' hB' (Nat.cast_nonneg _) <| by positivity
      _ = 8 * L ^ 3 := by ring
  have h₃ : 5 * K * L ≤ 5 * K * L ^ 3 := by
    exact mul_le_mul_of_nonneg_left (calc L = L * 1 := mul_one L |>.symm
        _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hL0
        _ = L ^ 3 := by ring) <| by positivity
  calc _ ≤ L * L ^ 3 := le_trans (by linarith) <| mul_le_mul_of_nonneg_right hLK <| by positivity
    _ = _ := by ring

/-! ### High ranks -/

/-- **The high ranks**: for `Q ≤ L⁴` and `N ≤ L^{1/2} + 2`, the ranks `r₀ ≤ r ≤ Q` cost in total
at most `L^{-(E + 2) N}`. -/
theorem eventually_highRank_sum_le {C₁ E alo : ℝ} (hC₁ : 0 ≤ C₁) (hE : 0 ≤ E)
    (halo : 1 / 10 ≤ alo) :
    ∀ᶠ L : ℝ in atTop, ∀ N Q : ℕ, (N : ℝ) ≤ L ^ (1 / 2 : ℝ) + 2 → (Q : ℝ) ≤ L ^ 4 →
      ∑ r ∈ Ico ⌈L ^ (9 / 20 : ℝ)⌉₊ <| Q + 1, (Q : ℝ) ^ (2 * r) *
          (L ^ (C₁ * (N + 1)) * (C₁ * Real.exp (-L ^ alo)) ^ r) ≤
        L ^ (-((E + 2) * N)) := by
  set A := 3 * C₁ + 2 * E + 9 with hA
  have hA0 : 0 < A := by positivity
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    eventually_log_le_const_mul_rpow (show (0 : ℝ) < 1 / 32 by norm_num)
      (show (0 : ℝ) < 1 / 10 by norm_num),
    (tendsto_rpow_atTop <| show (0 : ℝ) < 1 / 10 by norm_num).eventually_ge_atTop
      (4 * Real.log (C₁ + 1)),
    eventually_log_le_const_mul_rpow (inv_pos.2 <| mul_pos two_pos hA0)
      (show (0 : ℝ) < 1 / 20 by norm_num)] with L hL16 hlog₁ hC hlog₂ N Q hN hQ
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL := Real.log_nonneg hL1
  set u := L ^ (1 / 10 : ℝ) with hu
  set s := L ^ (1 / 2 : ℝ) with hs
  have hs4 := four_le_rpow_half hL16
  have hu0 : 0 ≤ u := by positivity
  obtain ⟨hr₀, -⟩ := rankCut_bounds hL0.le
  set r₀ := ⌈L ^ (9 / 20 : ℝ)⌉₊
  -- the ratio `ρ = Q² C₁ exp(-L^{α₋})` is at most `exp(-L^{1/10}/2)`
  set ρ := (Q : ℝ) ^ 2 * (C₁ * Real.exp (-L ^ alo)) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ Real.exp (-(u / 2)) := by
    have hexp : Real.exp (-L ^ alo) ≤ Real.exp (-u) :=
      Real.exp_le_exp.2 <| neg_le_neg <| Real.rpow_le_rpow_of_exponent_le hL1 halo
    have hQ2 :=
      calc _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
        _ = L ^ 8 := by ring
    calc ρ ≤ L ^ 8 * ((C₁ + 1) * Real.exp (-u)) := by
          rw [hρ]
          gcongr
          linarith
      _ = Real.exp (8 * Real.log L + Real.log (C₁ + 1) - u) := by
          rw [show L ^ 8 = Real.exp (8 * Real.log L) by
            rw [← Real.log_rpow hL0, Real.exp_log <| by positivity]
            norm_cast, Real.exp_sub, Real.exp_add, Real.exp_log <| by linarith, Real.exp_neg]
          ring
      _ ≤ _ := Real.exp_le_exp.2 <| by linarith
  have hρ1' := hρ1.trans <| by rw [Real.exp_le_one_iff]; linarith
  -- `ρ^{r₀} ≤ exp(-L^{11/20}/2)`
  have hρr₀ : ρ ^ r₀ ≤ Real.exp (-(L ^ (11 / 20 : ℝ) / 2)) := by
    have h₁ : L ^ (11 / 20 : ℝ) ≤ r₀ * u := le_of_eq_of_le (by
            rw [hu, ← Real.rpow_add hL0]
            norm_num)
        <| mul_le_mul_of_nonneg_right hr₀ hu0
    calc _ ≤ Real.exp (-(r₀ * u / 2)) :=
        le_of_le_of_eq (pow_le_pow_left₀ hρ0 hρ1 r₀) <| by
          rw [← Real.exp_nat_mul]
          ring_nf
      _ ≤ _ := Real.exp_le_exp.2 <| by linarith
  -- each term is at most `L^{C₁(N+1)} exp(-L^{11/20}/2)`
  have hterm : ∀ r ∈ Ico r₀ <| Q + 1, (Q : ℝ) ^ (2 * r) *
      (L ^ (C₁ * (N + 1)) * (C₁ * Real.exp (-L ^ alo)) ^ r) ≤
        L ^ (C₁ * (N + 1)) * Real.exp (-(L ^ (11 / 20 : ℝ) / 2)) := by
    intro r hr
    calc _
        = L ^ (C₁ * (N + 1)) * ρ ^ r := by rw [hρ, mul_pow, pow_mul]; ring
      _ ≤ _ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1' (mem_Ico.1 hr).1) <| by positivity
    gcongr
  -- the final comparison, in logarithms
  have hcard : (Ico r₀ (Q + 1) |>.card : ℝ) ≤ L ^ 4 + 1 := by
    rw [Nat.card_Ico]
    trans ((Q + 1 : ℕ) : ℝ)
    · exact_mod_cast Nat.sub_le _ _
    · push_cast; linarith
  have hL5 : L ^ 4 + 1 ≤ Real.exp (5 * Real.log L) := by
    have : L ^ 5 = Real.exp (5 * Real.log L) := by
      rw [← Real.log_rpow hL0, Real.exp_log <| by positivity]
      norm_cast
    have h4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
    calc _ ≤ L ^ 4 + L ^ 4 := by linarith
      _ ≤ L * L ^ 4 := by
          have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ L by linarith) (by positivity :
            (0 : ℝ) ≤ L ^ 4)
          linarith
      _ = _ := by rw [← this]; ring
  have hexpo : 5 * Real.log L + Real.log L * (C₁ * (N + 1)) - L ^ (11 / 20 : ℝ) / 2 ≤
      Real.log L * (-((E + 2) * N)) := by
    have hN₂ : (N : ℝ) ≤ 2 * s := by linarith
    -- `5 + C₁ (N + 1) + (E + 2) N ≤ A L^{1/2}`
    have hlin : 5 + C₁ * (N + 1) + (E + 2) * N ≤ A * s := by
      have h₁ : C₁ * (N + 1) ≤ C₁ * (3 * s) := mul_le_mul_of_nonneg_left (by linarith) hC₁
      have h₂ : (E + 2) * N ≤ (E + 2) * (2 * s) := mul_le_mul_of_nonneg_left hN₂ <| by linarith
      rw [hA]
      linarith
    -- `log L ⋅ A L^{1/2} ≤ L^{1/20} L^{1/2} / 2 = L^{11/20} / 2`
    have hmain :=
      calc _ ≤ (2 * A)⁻¹ * L ^ (1 / 20 : ℝ) * (A * s) :=
            mul_le_mul_of_nonneg_right hlog₂ <| by positivity
        _ = L ^ (1 / 20 : ℝ) * s / 2 := by field_simp
        _ = L ^ (11 / 20 : ℝ) / 2 := by
            rw [hs, ← Real.rpow_add hL0]
            norm_num
    have := mul_le_mul_of_nonneg_left hlin hlogL
    linarith
  calc _ ≤ (Ico r₀ <| Q + 1).card * (L ^ (C₁ * (N + 1)) * Real.exp (-(L ^ (11 / 20 : ℝ) / 2))) :=
      le_of_le_of_eq (sum_le_sum hterm) <| by
        simp
    _ ≤ Real.exp (5 * Real.log L) *
          (L ^ (C₁ * (N + 1)) * Real.exp (-(L ^ (11 / 20 : ℝ) / 2))) := by
        gcongr
        exact hcard.trans hL5
    _ ≤ Real.exp (Real.log L * (-((E + 2) * N))) :=
      le_of_eq_of_le (by
        rw [Real.rpow_def_of_pos hL0, Real.exp_sub, Real.exp_add, Real.exp_neg]
        ring) <| Real.exp_le_exp.2 hexpo
    _ = _ := Real.rpow_def_of_pos hL0 _ |>.symm

/-! ### Low ranks -/

/-- **The low ranks**: for `N ≥ L^{1/2}`, `J ≤ L^{1/100}` and `Q ≤ L⁴`, the ranks `r < r₀`
cost in total at most `L^{-(E + 2) N}` when `G = E + 4`. -/
theorem eventually_lowRank_sum_le (K : ℕ) {C₀ Ce G E : ℝ} (hC₀ : 1 ≤ C₀) (hCe : 0 ≤ Ce)
    (hG : 0 ≤ G) (hGE : G = E + 4) :
    ∀ᶠ L : ℝ in atTop, ∀ N J Q : ℕ, L ^ (1 / 2 : ℝ) ≤ N → (J : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      (Q : ℝ) ≤ L ^ 4 →
      ∑ r ∈ range ⌈L ^ (9 / 20 : ℝ)⌉₊, (Q : ℝ) ^ (2 * r) *
          (C₀ ^ (N + 1) * L ^ (-G * N + (Ce + G) * ((2 * r : ℕ) : ℝ)) * 2 ^ (K * (J + 1))) ≤
        L ^ (-((E + 2) * N)) := by
  set A := 2 * (Ce + G) + 8 with hA
  have hA0 : 0 ≤ A := by positivity
  filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_ge_atTop (C₀ ^ 4),
    eventually_ge_atTop (Real.exp 1),
    eventually_mul_rpow_add_one_le 2 (show (0 : ℝ) ≤ 9 / 20 by norm_num)
      (show (9 / 20 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_rpow_add_one_le (2 * K) (show (0 : ℝ) ≤ 1 / 100 by norm_num)
      (show (1 / 100 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_rpow_add_one_le (2 * A) (show (0 : ℝ) ≤ 9 / 20 by norm_num)
      (show (9 / 20 : ℝ) < 1 / 2 by norm_num)]
    with L hL16 hLC hLe h₁ h₂ h₃ N J Q hN hJ hQ
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hLe
  have hlog0 : 0 ≤ Real.log L := by linarith
  obtain ⟨hr₀', hr₀⟩ := rankCut_bounds hL0.le
  set r₀ := ⌈L ^ (9 / 20 : ℝ)⌉₊
  have hr₀pos := lt_of_lt_of_le (by positivity) hr₀'
  set s := L ^ (1 / 2 : ℝ) with hs
  have hs4 := four_le_rpow_half hL16
  set n : ℝ := (N : ℝ) with hn
  -- every term is at most `T = C₀^{N+1} 2^{K(J+1)} L^{-G n + A r₀}`
  set T := C₀ ^ (N + 1) * 2 ^ (K * (J + 1)) * L ^ (-G * n + A * r₀) with hT
  have hterm : ∀ r ∈ range r₀, (Q : ℝ) ^ (2 * r) *
      (C₀ ^ (N + 1) * L ^ (-G * n + (Ce + G) * ((2 * r : ℕ) : ℝ)) * 2 ^ (K * (J + 1))) ≤ T := by
    intro r hr
    have hr' : (r : ℝ) ≤ r₀ := by exact_mod_cast mem_range.1 hr |>.le
    have hQr : (Q : ℝ) ^ (2 * r) ≤ L ^ ((8 * r : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact le_of_le_of_eq (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _) <| by ring
    have hcomb : L ^ ((8 * r : ℕ) : ℝ) * L ^ (-G * n + (Ce + G) * ((2 * r : ℕ) : ℝ)) =
        L ^ (-G * n + A * r) := by
      rw [← Real.rpow_add hL0, hA]
      push_cast
      ring_nf
    have hexp : L ^ (-G * n + A * r) ≤ L ^ (-G * n + A * r₀) :=
      Real.rpow_le_rpow_of_exponent_le hL1 <| by
        gcongr
    calc _
        ≤ L ^ ((8 * r : ℕ) : ℝ) *
          (C₀ ^ (N + 1) * L ^ (-G * n + (Ce + G) * ((2 * r : ℕ) : ℝ)) * 2 ^ (K * (J + 1))) := by
          gcongr
      _ = C₀ ^ (N + 1) * 2 ^ (K * (J + 1)) *
          (L ^ ((8 * r : ℕ) : ℝ) * L ^ (-G * n + (Ce + G) * ((2 * r : ℕ) : ℝ))) := by ring
      _ ≤ T := by
          rw [hcomb, hT]
          gcongr
  -- the logarithm of `r₀ C₀^{N+1} 2^{K(J+1)} L^{A r₀}` is at most `2 n log L`
  have e₁ : Real.log r₀ ≤ n / 2 * Real.log L := by
    have : Real.log r₀ ≤ r₀ := Real.log_le_sub_one_of_pos hr₀pos |>.trans <| by linarith
    have : (r₀ : ℝ) ≤ n / 2 := by linarith
    exact le_trans (by linarith) <| mul_le_mul_of_nonneg_left hlog <| by linarith
  have e₂ : (N + 1 : ℝ) * Real.log C₀ ≤ n / 2 * Real.log L := by
    have h4 : 4 * Real.log C₀ ≤ Real.log L := by
      rw [← show Real.log (C₀ ^ 4) = 4 * Real.log C₀ by
        rw [Real.log_pow]
        norm_num]
      exact Real.log_le_log (by positivity) hLC
    have hN1 : (N + 1 : ℝ) ≤ 2 * n := by linarith
    calc _ ≤ _ :=
          mul_le_mul_of_nonneg_right hN1 <| Real.log_nonneg hC₀
      _ ≤ n / 2 * Real.log L := le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_left h4 <| by linarith
  have e₃ : ((K * (J + 1) : ℕ) : ℝ) * Real.log 2 ≤ n / 2 * Real.log L := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have hK : ((K * (J + 1) : ℕ) : ℝ) ≤ n / 2 := by
      push_cast
      have : (K : ℝ) * (J + 1) ≤ K * (L ^ (1 / 100 : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) <| Nat.cast_nonneg _
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hlog2 <| Nat.cast_nonneg _) <| le_trans (by linarith) <| mul_le_mul_of_nonneg_left hlog <| by linarith
  have e₄ : A * r₀ * Real.log L ≤ n / 2 * Real.log L := by
    have : A * r₀ ≤ n / 2 := by
      have : A * r₀ ≤ A * (L ^ (9 / 20 : ℝ) + 1) := mul_le_mul_of_nonneg_left hr₀ hA0
      linarith
    exact mul_le_mul_of_nonneg_right this hlog0
  have hfinal : (r₀ : ℝ) * T ≤ L ^ (-((E + 2) * n)) := by
    have hC₀N : C₀ ^ (N + 1) = Real.exp ((N + 1 : ℝ) * Real.log C₀) := by
      rw [← Real.exp_log <| show 0 < C₀ ^ (N + 1) by positivity, Real.log_pow]
      push_cast
      rfl
    calc _ = Real.exp (Real.log r₀ + (N + 1 : ℝ) * Real.log C₀ +
          ((K * (J + 1) : ℕ) : ℝ) * Real.log 2 + Real.log L * (-G * n + A * r₀)) := by
          rw [hT, hC₀N, show (2 : ℝ) ^ (K * (J + 1)) = Real.exp (((K * (J + 1) : ℕ) : ℝ) * Real.log 2) by
            rw [← Real.log_pow, Real.exp_log <| by positivity], Real.rpow_def_of_pos hL0, Real.exp_add, Real.exp_add, Real.exp_add,
            Real.exp_log hr₀pos]
          ring
      _ ≤ L ^ (-((E + 2) * n)) :=
        le_of_le_of_eq (by
          refine Real.exp_le_exp.2 ?_
          rw [hGE]
          linarith) (Real.rpow_def_of_pos hL0 _).symm
  exact le_trans (sum_le_sum hterm) <| le_of_eq_of_le (by simp) hfinal

end

/-!
# Local phases for a block system

PD `mem:local-phases` (`blueprint/one_sided_type_ii.md` §13, M10, low rank), with a finite
Fourier average in place of the circle integral. Fix a block system `𝒞` with addresses
`U = ⋃ 𝒞`, and choose in each block a pivot. Then
`[C realized] = ∏_{a ∈ C} [β_a performed and β_a = β_{piv a}]`. For values below `P`, with
`ζ = e(1/P)`,
`[p = p'] = P⁻¹ ∑_{k < P} ζ^{k (p + (P - 1) p')}`.

Expanding the product over the addresses gives an average over frequency vectors `κ` of
products `∏_a ψ_κ(a, β_a)` of *local* phases: each depends on one address and its value only
(`exists_blockPhase`). The phase of an address outside `U` is `1`, and every phase has
modulus at most one. The pivot collects the frequencies of its block, so its phase is
`ζ^{p e_κ(a)}` with `e_κ(a) = κ_a + (P - 1) ∑_{piv a' = a} κ_{a'}`.

A rank-`r` system has at most `2r` addresses (`card_biUnion_le_two_mul_blockRank`).
-/

/-! ### The Fourier average -/

open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The root of unity `ζ = e(1/P)`. -/
def unitRoot (P : ℕ) : ℂ := Complex.exp <| 2 * Real.pi * Complex.I / P

/-- `ζ` has modulus one. -/
theorem norm_unitRoot {P : ℕ} (hP : 0 < P) : ‖unitRoot P‖ = 1 :=
  Complex.isPrimitiveRoot_exp P hP.ne' |>.norm'_eq_one hP.ne'

/-- For `p, p' < P`, `P` divides `p + (P - 1) p'` exactly when `p = p'`. -/
theorem dvd_add_mul_iff {P p p' : ℕ} (hP : 0 < P) (hp : p < P) (hp' : p' < P) :
    P ∣ p + (P - 1) * p' ↔ p = p' := by
  obtain ⟨P, rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  constructor
  · intro h
    -- `p ≡ p + (P + 1) p' = (p + P p') + p' ≡ p'`
    have h₁ : p % (P + 1) = (p + P * p' + p') % (P + 1) := by
      rw [show p + P * p' + p' = p + (P + 1) * p' by ring, Nat.add_mul_mod_self_left]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod] at h₁
    rwa [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hp'] at h₁
  · rintro rfl
    exact ⟨p, by ring⟩

/-- The Fourier factor `ζ^{k (p + (P - 1) p')}` of a pair of values, zero unless both are
performed. -/
def fourierFactor (P k : ℕ) : Option ℕ → Option ℕ → ℂ
  | some p, some p' => unitRoot P ^ (k * (p + (P - 1) * p'))
  | _, _ => 0

/-- **The Fourier average**: for values below `P`, the average of the Fourier factors over
`k < P` is the indicator that both values are performed and equal. -/
theorem fourierFactor_average {P : ℕ} (hP : 0 < P) {o o' : Option ℕ}
    (ho : ∀ p, o = some p → p < P) (ho' : ∀ p, o' = some p → p < P) :
    (P : ℂ)⁻¹ * ∑ k ∈ range P, fourierFactor P k o o' = if o ≠ none ∧ o = o' then 1 else 0 := by
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  rcases o with _ | p
  · simp [fourierFactor]
  rcases o' with _ | p'
  · simp [fourierFactor]
  have hζ : IsPrimitiveRoot (unitRoot P) P := Complex.isPrimitiveRoot_exp P hP.ne'
  set m := p + (P - 1) * p'
  have hsum : ∑ k ∈ range P, fourierFactor P k (some p) (some p') =
      ∑ k ∈ range P, (unitRoot P ^ m) ^ k :=
    sum_congr rfl fun k _ => by
      simp only [fourierFactor, ← pow_mul]
      rw [mul_comm]
  rw [hsum]
  by_cases hm : P ∣ m
  · -- `ζ^m = 1`: the average is `1`
    have h1 : unitRoot P ^ m = 1 := hζ.pow_eq_one_iff_dvd m |>.2 hm
    have hpp : p = p' := dvd_add_mul_iff hP (ho p rfl) (ho' p' rfl) |>.1 hm
    simp [h1, hpp, hP']
  · -- `ζ^m ≠ 1` is a `P`-th root of unity: the geometric sum vanishes
    have h1 : unitRoot P ^ m ≠ 1 := fun h => hm <| hζ.pow_eq_one_iff_dvd m |>.1 h
    have hpp : p ≠ p' := fun h => hm <| dvd_add_mul_iff hP (ho p rfl) (ho' p' rfl) |>.2 h
    have hP1 : (unitRoot P ^ m) ^ P = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [geom_sum_eq h1, hP1, sub_self, zero_div, mul_zero]
    simp [hpp]

/-! ### Pivots -/

/-- A block system has a pivot map: on each block it is constant, with its value in the
block. -/
theorem exists_pivot {𝒞 : Finset <| Finset α} (h𝒞 : 𝒞 ∈ blockSystems α) :
    ∃ piv : α → α, ∀ C ∈ 𝒞, ∀ a ∈ C, piv a ∈ C ∧ ∀ a' ∈ C, piv a' = piv a := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  obtain ⟨-, hdisj, hcard⟩ := mem_filter.1 h𝒞
  have hrep : ∀ C ∈ 𝒞, ∃ c, c ∈ C := fun C hC =>
    card_pos.1 <| by have := hcard C hC; omega
  choose! rep hrep using hrep
  have hblk : ∀ a ∈ 𝒞.biUnion id, ∃ C ∈ 𝒞, a ∈ C := fun a ha => mem_biUnion.1 ha
  choose! blk hblk using hblk
  -- the block of an address of `C` is `C`, by disjointness
  have key := fun C hC a ha =>
    have h := hblk a <| mem_biUnion.2 ⟨C, hC, ha⟩
    Set.PairwiseDisjoint.elim_finset hdisj h.1 hC a h.2 ha
  refine ⟨fun a => rep <| blk a, fun C hC a ha => ⟨?_, fun a' ha' => ?_⟩⟩
  · show rep (blk a) ∈ C
    rw [key C hC a ha]
    exact hrep C hC
  · simp only [key C hC a ha, key C hC a' ha']

open scoped Classical in
/-- With a pivot map, a block is realized when each of its addresses is performed with the
value of its pivot. -/
theorem prod_blockRealized_eq {𝒞 : Finset <| Finset α} (h𝒞 : 𝒞 ∈ blockSystems α)
    {piv : α → α} (hpiv : ∀ C ∈ 𝒞, ∀ a ∈ C, piv a ∈ C ∧ ∀ a' ∈ C, piv a' = piv a)
    (β : α → Option ℕ) :
    (∏ C ∈ 𝒞, if BlockRealized β C then 1 else 0 : ℂ) =
      ∏ a ∈ 𝒞.biUnion id, if β a ≠ none ∧ β a = β (piv a) then 1 else 0 := by
  obtain ⟨-, hdisj, hcard⟩ := mem_filter.1 h𝒞
  rw [prod_biUnion hdisj]
  refine prod_congr rfl fun C hC => ?_
  obtain ⟨c, hc⟩ : ∃ c, c ∈ C := card_pos.1 <| by have := hcard C hC; omega
  have hiff : BlockRealized β C ↔ ∀ a ∈ C, β a ≠ none ∧ β a = β (piv a) := by
    constructor
    · rintro ⟨p, hp⟩ a ha
      grind
    · intro h
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (h c hc).1
      -- `β a = β (piv a) = β (piv c) = β c = p`
      refine ⟨p, fun a ha => ?_⟩
      grind
  simp only [prod_boole, id]
  by_cases h : BlockRealized β C
  · grind
  grind

/-! ### The local phases -/

/-- The local phase of the address `a`, for the frequency vector `κ` and the pivot map `piv`
on the addresses `U`: `ζ^{p e_κ(a)}` on a performed value `p`, with
`e_κ(a) = κ_a + (P - 1) ∑_{a' ∈ U, piv a' = a} κ_{a'}`; zero on `none`; and `1` off `U`. -/
def blockPhase (P : ℕ) (U : Finset α) (piv : α → α) (κ : α → ℕ) (a : α) : Option ℕ → ℂ :=
  if a ∈ U then fun o =>
    o.elim 0 fun p => unitRoot P ^ (p * (κ a + (P - 1) * ∑ a' ∈ U with piv a' = a, κ a'))
  else fun _ => 1

omit [Fintype α] in
/-- The local phases have modulus at most one. -/
theorem norm_blockPhase_le {P : ℕ} (hP : 0 < P) (U : Finset α) (piv : α → α) (κ : α → ℕ)
    (a : α) (o : Option ℕ) : ‖blockPhase P U piv κ a o‖ ≤ 1 := by
  unfold blockPhase
  split_ifs
  · rcases o with _ | p
    · simp
    · simp [norm_pow, norm_unitRoot hP]
  · simp

/-- For a frequency vector `κ`, the product of the Fourier factors of the pairs
`(β_a, β_{piv a})`, `a ∈ U`, is the product of the local phases: the pivot collects the
frequencies of its block. -/
theorem prod_fourierFactor_eq (P : ℕ) {U : Finset α} {piv : α → α}
    (hpiv : ∀ a ∈ U, piv a ∈ U) (κ : α → ℕ) (β : α → Option ℕ) :
    ∏ a, (if a ∈ U then fourierFactor P (κ a) (β a) <| β <| piv a else 1) =
      ∏ a, blockPhase P U piv κ a (β a) := by
  by_cases hperf : ∀ a ∈ U, ∃ p, β a = some p
  · choose! val hval using hperf
    -- both sides are `ζ` to a power: the pairs `(a, piv a)` regroup by pivot
    have hL : ∀ a, (if a ∈ U then fourierFactor P (κ a) (β a) <| β <| piv a else 1) =
        if a ∈ U then unitRoot P ^ (κ a * (val a + (P - 1) * val (piv a))) else 1 := by
      intro a
      split_ifs with ha
      · rw [hval a ha, hval _ <| hpiv a ha]
        rfl
      · rfl
    have hR : ∀ a, blockPhase P U piv κ a (β a) =
        if a ∈ U then
          unitRoot P ^ (val a * (κ a + (P - 1) * ∑ a' ∈ U with piv a' = a, κ a'))
        else 1 := by
      intro a
      unfold blockPhase
      split_ifs with ha
      · rw [hval a ha]
        rfl
      · rfl
    simp only [hL, hR, Fintype.prod_ite_mem, prod_pow_eq_pow_sum]
    congr 1
    -- `∑_{a ∈ U} κ_a val(piv a) = ∑_{a ∈ U} val a ∑_{piv a' = a} κ_{a'}`
    have hfib : ∑ a ∈ U, val a * ∑ a' ∈ U with piv a' = a, κ a' =
        ∑ a ∈ U, κ a * val (piv a) := by
      rw [← sum_fiberwise_of_maps_to hpiv fun a => κ a * val (piv a)]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun a' ha' => ?_
      rw [mem_filter.1 ha' |>.2, mul_comm]
    have e₁ : ∑ a ∈ U, κ a * (val a + (P - 1) * val (piv a)) =
        ∑ a ∈ U, κ a * val a + (P - 1) * ∑ a ∈ U, κ a * val (piv a) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by ring
    have e₂ : ∑ a ∈ U, val a * (κ a + (P - 1) * ∑ a' ∈ U with piv a' = a, κ a') =
        ∑ a ∈ U, κ a * val a + (P - 1) * ∑ a ∈ U, val a * ∑ a' ∈ U with piv a' = a, κ a' := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [e₁, e₂, hfib]
  · -- an unperformed address of `U` kills both sides
    push Not at hperf
    obtain ⟨a, ha, hnone⟩ := hperf
    have hβ : β a = none := by
      rcases h : β a with _ | p
      · rfl
      · exact hnone p h |>.elim
    rw [prod_eq_zero (mem_univ a) <| by simp [ha, hβ, fourierFactor],
      prod_eq_zero (mem_univ a) <| by simp [blockPhase, ha, hβ]]

open scoped Classical in
/-- **The local phases of a block system**: for `P` larger than every performed value, the
realization indicator of a block system is the average over frequency vectors `κ < P` of a
product of local phases `ψ_κ(a, β_a)`, each of modulus at most one and equal to `1` off the
addresses of the blocks. -/
theorem exists_blockPhase {𝒞 : Finset <| Finset α} (h𝒞 : 𝒞 ∈ blockSystems α) {P : ℕ}
    (hP : 0 < P) :
    ∃ ψ : (α → ℕ) → α → Option ℕ → ℂ,
      (∀ κ a o, ‖ψ κ a o‖ ≤ 1) ∧
      (∀ κ a, a ∉ 𝒞.biUnion id → ψ κ a = fun _ => 1) ∧
      ∀ β : α → Option ℕ, (∀ a p, β a = some p → p < P) →
        (∏ C ∈ 𝒞, if BlockRealized β C then 1 else 0 : ℂ) =
          ((P : ℂ) ^ Fintype.card α)⁻¹ *
            ∑ κ ∈ Fintype.piFinset fun _ : α => range P, ∏ a, ψ κ a (β a) := by
  obtain ⟨piv, hpiv⟩ := exists_pivot h𝒞
  set U := 𝒞.biUnion id with hU
  have hpivU : ∀ a ∈ U, piv a ∈ U := fun a ha => by
    grind
  refine ⟨blockPhase P U piv, norm_blockPhase_le hP U piv, fun κ a ha => by
    simp [blockPhase, ha], fun β hβ => ?_⟩
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hb := hβ
  rw [prod_blockRealized_eq h𝒞 hpiv β]
  calc ∏ a ∈ U, (if β a ≠ none ∧ β a = β (piv a) then 1 else 0 : ℂ)
      = ∏ a, ((P : ℂ)⁻¹ * ∑ k ∈ range P,
          if a ∈ U then fourierFactor P k (β a) <| β <| piv a else 1) := by
        rw [← Fintype.prod_ite_mem]
        refine prod_congr rfl fun a _ => ?_
        by_cases ha : a ∈ U
        · simp only [ha, ↓reduceIte]
          rw [fourierFactor_average hP (hb a) <| hb <| piv a]
        · simp [ha, hP']
    _ = ((P : ℂ) ^ Fintype.card α)⁻¹ * ∑ κ ∈ Fintype.piFinset fun _ : α => range P,
          ∏ a, (if a ∈ U then fourierFactor P (κ a) (β a) <| β <| piv a else 1) := by
        rw [prod_mul_distrib, prod_const, card_univ, inv_pow,
          prod_univ_sum (fun _ => range P)
            fun a k => if a ∈ U then fourierFactor P k (β a) <| β <| piv a else 1]
    _ = _ := by
        congr 1
        exact sum_congr rfl fun κ _ => prod_fourierFactor_eq P hpivU κ β

/-! ### Rank and addresses -/

variable {𝒞 : Finset <| Finset α} (h𝒞 : 𝒞 ∈ blockSystems α)
include h𝒞

/-- A block system of rank `r` has at most `2r` addresses: each block has `|C| ≤ 2(|C| - 1)`. -/
theorem card_biUnion_le_two_mul_blockRank : #(𝒞.biUnion id) ≤ 2 * blockRank 𝒞 := by
  classical
  obtain ⟨-, hdisj, hcard⟩ := mem_filter.1 h𝒞
  rw [card_biUnion hdisj, blockRank, mul_sum]
  exact sum_le_sum fun C hC => by
    grind

/-- The rank of a block system is at most the number of addresses. -/
theorem blockRank_le_card :
    blockRank 𝒞 ≤ Fintype.card α := by
  classical
  obtain ⟨-, hdisj, -⟩ := mem_filter.1 h𝒞
  exact le_trans (by
        rw [card_biUnion hdisj, blockRank]
        bound) <| card_le_univ _

end Erdos408.OneSided
