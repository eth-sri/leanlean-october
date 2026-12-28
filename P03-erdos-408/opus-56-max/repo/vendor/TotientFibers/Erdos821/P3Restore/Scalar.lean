module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scalar asymptotic absorption for the restored memory norm: the low-rank margin,
the high-rank geometric tail, the rank cutoff `r0`, and eventual facts in `L x`. -/

public section

namespace Erdos821.P3Restore

open Filter

section
variable {ℓ : ℝ} (hℓ : 0 < ℓ)
include hℓ

theorem npow_eq_exp (k : ℕ) :
    ℓ ^ k = Real.exp (k * Real.log ℓ) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hℓ, mul_comm]

theorem rpow_eq_exp (y) :
    ℓ ^ y = Real.exp (Real.log ℓ * y) :=
  Real.rpow_def_of_pos hℓ y

end

theorem exp_pow' (y) (k : ℕ) : Real.exp y ^ k = Real.exp (k * y) :=
  (Real.exp_nat_mul y k).symm

theorem sq_le_exp_eight {ℓ } {a : ℕ} (hℓ : 0 < ℓ) (ha : (a : ℝ) ≤ ℓ ^ 4) :
    (a : ℝ) ^ 2 ≤ Real.exp (8 * Real.log ℓ) := by
  calc (a : ℝ) ^ 2 ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2
    _ = ℓ ^ 8 := by ring
    _ = Real.exp (8 * Real.log ℓ) := by rw [npow_eq_exp hℓ]; norm_num

theorem smallV_le {ℓ C c : ℝ} {a : ℕ} (hℓ : 0 < ℓ) (hC : 0 < C)
    (ha : a ≤ ℓ ^ 4) (h5 : 8 * Real.log ℓ + Real.log C ≤ ℓ ^ c / 2) :
    (a : ℝ) ^ 2 * (C / Real.exp (ℓ ^ c)) ≤ Real.exp (-(ℓ ^ c / 2)) := by
  calc _
      ≤ _ :=
        mul_le_mul_of_nonneg_right (sq_le_exp_eight hℓ ha)
          (div_nonneg hC.le (Real.exp_pos _).le)
    _ = Real.exp (8 * Real.log ℓ + Real.log C - ℓ ^ c) := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_log hC]; ring
    _ ≤ Real.exp (-(ℓ ^ c / 2)) := Real.exp_le_exp.mpr (by linarith)

theorem exp_neg_half_le {y } (h6 : 2 * Real.log 2 ≤ y) :
    Real.exp (-(y / 2)) ≤ 1 / 2 := by
  rw [show 1 / 2 = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Low ranks against the margin `G - E - Cv = 5`, high ranks against the geometric tail. -/
theorem scalar_bound (ℓ E Cv Ca Ch C c CG G K : ℝ) (n a r0 : ℕ)
    (hG : G = E + Cv + 5) (hK : K = 8 + 2 * (Ca + G))
    (hℓ : 4 ≤ ℓ) (hCv : 0 ≤ Cv) (hCa : 0 ≤ Ca) (hE : 0 ≤ E) (hC : 0 < C)
    (hCG0 : 0 ≤ CG) (hCG : CG ≤ ℓ ^ Cv) (ha : a ≤ ℓ ^ 4)
    (hr0 : (r0 : ℝ) * (K + 1) + 1 + Cv ≤ 5 * n)
    (hr0' : 2 * (Ch + E + 2) * n * Real.log ℓ ≤ ℓ ^ c * r0)
    (h5 : 8 * Real.log ℓ + Real.log C ≤ ℓ ^ c / 2)
    (h6 : 2 * Real.log 2 ≤ ℓ ^ c)
    (h7 : Real.log 4 + Ch * Real.log ℓ ≤ 2 * n * Real.log ℓ) :
    r0 * (2 * CG ^ (n + 1) * (ℓ ^ (-G)) ^ n) *
        max 1 (a ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2) ^ r0 +
      ℓ ^ (Ch * (n + 1 : ℕ)) * (a ^ 2 * (C / Real.exp (ℓ ^ c))) ^ r0 /
        (1 - a ^ 2 * (C / Real.exp (ℓ ^ c))) ≤
      ℓ ^ (-E * n) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hT0 := Real.log_nonneg (show 1 ≤ ℓ by linarith)
  have hfin : ℓ ^ (-E * n) = Real.exp (Real.log ℓ * (-E * n)) := rpow_eq_exp hℓ0 _
  -- low ranks
  have hCGp : CG ^ (n + 1) ≤ Real.exp ((n + 1) * (Real.log ℓ * Cv)) := by
    calc _ ≤ _ := pow_le_pow_left₀ hCG0 hCG _
      _ = _ := by rw [rpow_eq_exp hℓ0, exp_pow']; push_cast; ring_nf
  have hMax : max 1 (a ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2) ≤ Real.exp (Real.log ℓ * K) :=
    max_le (Real.one_le_exp (mul_nonneg hT0 (by linarith))) (by
        rw [show (ℓ ^ Ca / ℓ ^ (-G)) ^ 2 = Real.exp (2 * (Real.log ℓ * Ca - Real.log ℓ * -G)) by
            rw [rpow_eq_exp hℓ0, rpow_eq_exp hℓ0, ← Real.exp_sub, exp_pow']
            norm_num]
        calc _ ≤ _ :=
              mul_le_mul_of_nonneg_right (sq_le_exp_eight hℓ0 ha) (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add, hK]; ring_nf)
  have hlow : r0 * (2 * CG ^ (n + 1) * (ℓ ^ (-G)) ^ n) *
      max 1 (a ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2) ^ r0 ≤
      1 / 2 * Real.exp (Real.log ℓ * (-E * n)) := by
    calc _ ≤ _ := by
          apply mul_le_mul (mul_le_mul (show r0 ≤ Real.exp ((r0 + 1) * Real.log ℓ) / 4 by
              have h1 : (r0 : ℝ) ≤ 4 ^ r0 := by
                have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 3 by norm_num) r0
                grind
              have h2 : 4 ^ (r0 + 1) ≤ ℓ ^ (r0 + 1) := by gcongr
              have h3 : ℓ ^ (r0 + 1) = Real.exp ((r0 + 1) * Real.log ℓ) := by
                rw [npow_eq_exp hℓ0]; push_cast; ring_nf
              rw [pow_succ] at h2
              grind) (show 2 * CG ^ (n + 1) * (ℓ ^ (-G)) ^ n ≤ 2 * Real.exp ((n + 1) * (Real.log ℓ * Cv)) * Real.exp (n * (Real.log ℓ * -G)) by
              rw [show (ℓ ^ (-G)) ^ n = Real.exp (n * (Real.log ℓ * -G)) by rw [rpow_eq_exp hℓ0, exp_pow']]
              gcongr) (show 0 ≤ 2 * CG ^ (n + 1) * (ℓ ^ (-G)) ^ n from mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCG0 _))
                (pow_nonneg (Real.rpow_nonneg hℓ0.le _) _)) (by positivity)) (show max 1 (a ^ 2 * (ℓ ^ Ca / ℓ ^ (-G)) ^ 2) ^ r0 ≤ Real.exp (r0 * (Real.log ℓ * K)) by
              rw [← exp_pow']
              gcongr)
            (pow_nonneg (by positivity) _) (by positivity)
      _ = 1 / 2 * Real.exp ((r0 + 1) * Real.log ℓ +
            (n + 1) * (Real.log ℓ * Cv) + n * (Real.log ℓ * -G) +
              r0 * (Real.log ℓ * K)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ 1 / 2 * Real.exp (Real.log ℓ * (-E * n)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          rw [show (r0 + 1) * Real.log ℓ + (n + 1) * (Real.log ℓ * Cv) + n * (Real.log ℓ * -G) + r0 * (Real.log ℓ * K) = Real.log ℓ * (-E * n) - Real.log ℓ * (5 * n - (r0 * (K + 1) + 1 + Cv)) by grind]
          have := mul_nonneg hT0 (sub_nonneg.mpr hr0)
          linarith
  -- high ranks
  set V := a ^ 2 * (C / Real.exp (ℓ ^ c)) with hV
  have hVle : V ≤ Real.exp (-(ℓ ^ c / 2)) := smallV_le hℓ0 hC ha h5
  have hhalf : Real.exp (-(ℓ ^ c / 2)) ≤ 1 / 2 := exp_neg_half_le h6
  have hhigh : ℓ ^ (Ch * (n + 1 : ℕ)) * V ^ r0 / (1 - V) ≤
      1 / 2 * Real.exp (Real.log ℓ * (-E * n)) := by
    rw [div_le_iff₀ (by linarith), show ℓ ^ (Ch * (n + 1 : ℕ)) = Real.exp (Real.log ℓ * (Ch * (n + 1))) by
        rw [rpow_eq_exp hℓ0]
        push_cast
        ring_nf]
    calc _
        ≤ _ :=
          mul_le_mul_of_nonneg_left (show V ^ r0 ≤ Real.exp (r0 * -(ℓ ^ c / 2)) by
              rw [← exp_pow']
              gcongr) (Real.exp_pos _).le
      _ = Real.exp (Real.log ℓ * (Ch * (n + 1)) + r0 * -(ℓ ^ c / 2)) := by
          rw [Real.exp_add]
      _ ≤ Real.exp (Real.log (1 / 4) + Real.log ℓ * (-E * n)) := by
          apply Real.exp_le_exp.mpr
          have h14 : Real.log (1 / 4) = - Real.log 4 := by
            simp
          grind
      _ = _ := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1 / 2 * Real.exp (Real.log ℓ * (-E * n)) * (1 - V) := by
          have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - V by linarith) (show 0 ≤ 1 / 2 * Real.exp (Real.log ℓ * (-E * n)) by positivity)
          linarith
  grind

theorem r0_bounds (ℓ c K C'' Cv : ℝ) (n : ℕ) (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) (hC'' : 0 ≤ C'')
    (hA3 : (K + 1) * C'' * Real.log ℓ ≤ ℓ ^ c) (hA4 : K + 2 + Cv ≤ 4 * n) :
    (⌈C'' * n * Real.log ℓ / ℓ ^ c⌉₊ : ℝ) * (K + 1) + 1 + Cv ≤ 5 * n ∧
      C'' * n * Real.log ℓ ≤ ℓ ^ c * ⌈C'' * n * Real.log ℓ / ℓ ^ c⌉₊ := by
  have hℓ0 : 0 < ℓ := by linarith
  have hc := Real.rpow_pos_of_pos hℓ0 c
  have hT : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ
  set y := C'' * n * Real.log ℓ / ℓ ^ c with hy
  have hup := Nat.ceil_lt_add_one (show 0 ≤ y by positivity)
  constructor
  · have h1 : y * (K + 1) ≤ n := by
      rw [hy, div_mul_eq_mul_div, div_le_iff₀ hc]
      nlinarith
    have h2 : ⌈y⌉₊ * (K + 1) ≤ (y + 1) * (K + 1) :=
      by gcongr
    linarith
  · have := (div_le_iff₀ hc).mp (Nat.le_ceil y)
    linarith

section
variable {c : ℝ} (hc : 0 < c)
include hc

theorem ev_log_le (D) :
    ∀ᶠ ℓ : ℝ in atTop, D * Real.log ℓ ≤ ℓ ^ c := by
  have hD : 0 < |D| + 1 := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop hc).bound (show 0 < 1 / (|D| + 1) by positivity), eventually_ge_atTop (1 : ℝ)]
    with ℓ h hℓ
  have hT : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ
  have hp : 0 ≤ ℓ ^ c := by positivity
  rw [Real.norm_of_nonneg hT, Real.norm_of_nonneg hp] at h
  have h' : (|D| + 1) * Real.log ℓ ≤ ℓ ^ c := by
    calc (|D| + 1) * Real.log ℓ ≤ (|D| + 1) * (1 / (|D| + 1) * ℓ ^ c) :=
          mul_le_mul_of_nonneg_left h hD.le
      _ = ℓ ^ c := by grind
  calc _ ≤ _ :=
        mul_le_mul_of_nonneg_right (by grind) hT
    _ ≤ _ := h'

theorem ev_rpow_ge (M) : ∀ᶠ ℓ : ℝ in atTop, M ≤ ℓ ^ c :=
  (tendsto_rpow_atTop hc).eventually (eventually_ge_atTop M)

end

theorem ev_N_ge (M : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop, M ≤ (2 * ⌈ℓ ^ ((52 : ℝ) / 100)⌉₊ : ℕ) := by
  filter_upwards [ev_rpow_ge (by norm_num : (0 : ℝ) < 52 / 100) M,
    eventually_ge_atTop (0 : ℝ)] with ℓ h h0
  have h1 := Nat.le_ceil (ℓ ^ ((52 : ℝ) / 100))
  grind
