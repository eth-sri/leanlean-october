module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicDyadicDecay

section
variable (α : ℝ)

def decayConstant  :=
  2 ^α / (2 ^α - 1) + (1 - (2 : ℝ)^(α - 3))⁻¹

lemma dyadic_rpow (j) :
    (2 ^j)^α = ((2 : ℝ)^α)^j := by
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm,
    Real.rpow_mul_natCast (by norm_num)]

end

section
variable (t α : ℝ) (ht : 0 < t)
include ht

lemma decay_le_high (j) :
    (2 ^j)^α / (1 + t * 2 ^j)^3 ≤
      t^(-3 : ℝ) * (2 ^(α - 3))^j := by
  calc
    _ ≤ (2^j)^α / (t * 2^j)^3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 3)
    _ = _ := by
      rw [← dyadic_rpow, Real.rpow_sub (by positivity), Real.rpow_neg ht.le, mul_pow]
      simp only [Real.rpow_ofNat]
      ring

lemma decay_summable (hα : α < 3) :
    Summable (fun j => (2 ^j)^α / (1 + t * 2 ^j)^3) := ((summable_geometric_of_lt_one (by positivity) (by exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left (t^(-3))).of_nonneg_of_le
    (fun j => by positivity) (decay_le_high t α ht)

end

lemma decayConstant_pos (α) (hα : 0 < α) (hα3 : α < 3) :
    0 < decayConstant α := by
  have hq : 1 < (2 : ℝ)^α := Real.one_lt_rpow (by norm_num) hα
  have hr : (2 : ℝ)^(α - 3) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  unfold decayConstant
  positivity

section
variable (t α : ℝ) (ht : 0 < t)
include ht

lemma decay_tail_le (hα3 : α < 3) (k) :
    ∑' j : ℕ, (2 ^(j+k))^α / (1 + t * 2 ^(j+k))^3 ≤
      t^(-3 : ℝ) * (2 ^(α-3))^k * (1 - 2 ^(α-3))⁻¹ := by
  have hr0 : 0 ≤ (2 : ℝ)^(α-3) := by positivity
  have hr : (2 : ℝ)^(α-3) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  calc
    _ ≤ _ := by
      apply (decay_summable t α ht hα3).comp_injective (add_left_injective k) |>.tsum_le_tsum
        fun j => decay_le_high t α ht _
      exact ((summable_geometric_of_lt_one hr0 hr).comp_injective (add_left_injective k)).mul_left _
    _ = _ := by
      simp_rw [pow_add]
      rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one hr0 hr]
      ring

theorem dyadic_decay_bound (hα : 0 < α) (hα3 : α < 3) :
    ∑' j : ℕ, (2 ^j)^α / (1 + t * 2 ^j)^3 ≤
      decayConstant α * t^(-α) := by
  have hq : 1 < (2 : ℝ)^α := Real.one_lt_rpow (by norm_num) hα
  have hr : (2 : ℝ)^(α-3) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 0 < (1 - (2 : ℝ)^(α-3))⁻¹ := by positivity
  by_cases ht1 : 1 ≤ t
  · have hp : t^(-3 : ℝ) ≤ t^(-α) :=
      by gcongr
    have hh := decay_tail_le t α ht hα3 0
    apply hh.trans
    unfold decayConstant
    nlinarith [mul_nonneg (div_nonneg (by positivity : 0 ≤ (2 : ℝ)^α) (by linarith : 0 ≤ (2 : ℝ)^α - 1)) (by positivity : 0 ≤ t^(-α))]
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_inv₀ ht).mpr (le_of_not_ge ht1)) (by norm_num : (1 : ℝ) < 2)
    let k := n+1
    have hk' : 2^k ≤ 2*t⁻¹ := by
      rw [pow_succ]
      nlinarith
    have hlow : ∑ j ∈ Finset.range k,
        (2^j)^α / (1 + t * 2^j)^3 ≤
        2^α / (2^α - 1) * t^(-α) := by
      calc
        _ ≤ _ :=
          Finset.sum_le_sum (fun j hj => show ((2 : ℝ)^j)^α / (1 + t * (2 : ℝ)^j)^3 ≤ ((2 : ℝ)^α)^j by
              rw [← dyadic_rpow]
              exact div_le_self (by positivity) (one_le_pow₀ (by
                have : 0 ≤ t * 2^j := by positivity
                linarith)))
        _ ≤ _ := show ∑ j ∈ Finset.range k, (2 ^ α)^j ≤ (2 ^ α)^k / (2 ^ α - 1) by
            rw [geom_sum_eq (ne_of_gt hq)]
            exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ (2*t⁻¹)^α / ((2 : ℝ)^α - 1) := by
          rw [← dyadic_rpow]
          gcongr
        _ = _ := by
          rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr ht.le),
            ← Real.rpow_neg_eq_inv_rpow]
          ring
    rw [← (decay_summable t α ht hα3).sum_add_tsum_nat_add k]
    have htail := (decay_tail_le t α ht hα3 k).trans
      (mul_le_mul_of_nonneg_right (show t^(-3 : ℝ) * ((2 : ℝ)^(α-3))^k ≤ t^(-α) by
          rw [← dyadic_rpow]
          calc
            _ ≤ _ :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (inv_pos.mpr ht)
                (le_of_lt hn') (by linarith)) (by positivity)
            _ = _ := by
              rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add ht]
              congr 1
              ring) hden.le)
    unfold decayConstant
    nlinarith

end

theorem two_power_majorant (B : ℝ → ℝ) (C P Q t α β)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ht : 0 < t)
    (hα : 0 < α) (hα3 : α < 3) (hβ : 0 < β) (hβ3 : β < 3)
    (hB0 : ∀ K, 1 ≤ K → 0 ≤ B K)
    (hB : ∀ K, 1 ≤ K → B K ≤ C * (P*K^α + Q*K^β)) :
    Summable (fun j => B (2 ^j) / (1 + t* 2 ^j)^3) ∧
    ∑' j : ℕ, B (2 ^j) / (1 + t* 2 ^j)^3 ≤
      C * (P*decayConstant α*t^(-α) + Q*decayConstant β*t^(-β)) := by
  let f (γ : ℝ) (j : ℕ) := ((2 : ℝ)^j)^γ / (1+t*(2 : ℝ)^j)^3
  have hsα := decay_summable t α ht hα3
  have hsβ := decay_summable t β ht hβ3
  have hs := ((hsα.mul_left P).add (hsβ.mul_left Q)).mul_left C
  have hle (j : ℕ) : B ((2 : ℝ)^j) / (1+t*(2 : ℝ)^j)^3 ≤
      C*(P*f α j+Q*f β j) := by
    have hi := div_le_div_of_nonneg_right (hB ((2 : ℝ)^j)
      (one_le_pow₀ (by norm_num))) (by positivity : 0 ≤ (1+t*(2 : ℝ)^j)^3)
    grind
  have hsum := hs.of_nonneg_of_le
    (fun j => div_nonneg (hB0 _ (one_le_pow₀ (by norm_num))) (by positivity)) hle
  refine ⟨hsum, (hsum.tsum_le_tsum hle hs).trans ?_⟩
  rw [tsum_mul_left, (hsα.mul_left P).tsum_add (hsβ.mul_left Q), tsum_mul_left,
    tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ hC
  linarith [mul_le_mul_of_nonneg_left (dyadic_decay_bound t α ht hα hα3) hP, mul_le_mul_of_nonneg_left (dyadic_decay_bound t β ht hβ hβ3) hQ]

lemma poisson_small_power_identity (M N δ β : ℝ) (hM : 0 < M) (hN : 0 < N) :
    N^δ * (M/N) * (M/N^2)^(-(β+δ)) =
      N^(3*δ)*M^(-δ)*M^(1-β)*N^(2*β-1) := by
  rw [mul_assoc, show M/N * (M/N^2)^(-(β+δ)) = M^(1-(β+δ)) * N^(2*(β+δ)-1) by
      rw [Real.div_rpow hM.le (sq_nonneg N), Real.rpow_neg hM.le,
        Real.rpow_neg (sq_nonneg N), div_inv_eq_mul,
        ← Real.rpow_natCast_mul hN.le 2 (β+δ), Real.rpow_sub hM,
        Real.rpow_sub hN, Real.rpow_one, Real.rpow_one]
      norm_num
      ring]
  calc
    _ = M^(1-(β+δ)) * (N^δ*N^(2*(β+δ)-1)) := by ring
    _ = M^(-δ+(1-β)) * N^(3*δ+(2*β-1)) := by
      rw [← Real.rpow_add hN]
      ring
    _ = _ := by rw [Real.rpow_add hM, Real.rpow_add hN]; ring

theorem sieve_poisson_bound (B : ℝ → ℝ) (A M N δ ξ)
    (hA : 0 ≤ A) (hM : 0 < M) (hN : 0 < N)
    (hα : 0 < 1/3+δ) (hα3 : 1/3+δ < 3)
    (hβ : 0 < ξ+δ) (hβ3 : ξ+δ < 3)
    (hB0 : ∀ K, 1 ≤ K → 0 ≤ B K)
    (hB : ∀ K, 1 ≤ K → B K ≤ A*(K*N)^δ*(N*K^(1/3 : ℝ)+K^ξ)) :
    M/N * ∑' j : ℕ, B (2 ^j) / (1+M* 2 ^j/N^2)^3 ≤
      A*N^(3*δ)*M^(-δ) *
        (decayConstant (1/3+δ)*(M*N)^(2/3 : ℝ) +
          decayConstant (ξ+δ)*M^(1-ξ)*N^(2*ξ-1)) := by
  have hh := (show Summable (fun j : ℕ => B ((2 : ℝ)^j) / (1+ M / N ^ 2 *(2 : ℝ)^j)^3) ∧ ∑' j : ℕ, B ((2 : ℝ)^j) / (1+ M / N ^ 2 *(2 : ℝ)^j)^3 ≤ A*N^δ * (N*decayConstant (1/3+δ)*(M / N ^ 2)^(-(1/3+δ)) + decayConstant (ξ+δ)*(M / N ^ 2)^(-(ξ+δ))) by
      have hh := two_power_majorant B (A*N^δ) N 1 (M / N ^ 2) _ _
        (by positivity) hN.le (by norm_num) (show 0 < M/N^2 by positivity) hα hα3 hβ hβ3 hB0
      simp only [one_mul] at hh
      apply hh
      intro K hK
      have hK0 : 0 < K := by positivity
      apply (hB K hK).trans_eq
      rw [Real.mul_rpow hK0.le hN.le, Real.rpow_add hK0, Real.rpow_add hK0]
      ring).2
  rw [show (fun j => B _/(1+ M/N^2 *2^j)^3) = fun j => B ((2 : ℝ)^j)/(1+M*(2 : ℝ)^j/N^2)^3 by grind] at hh
  apply (mul_le_mul_of_nonneg_left hh (div_pos hM hN).le).trans_eq
  have hid₁ := poisson_small_power_identity M N δ (1/3) hM hN
  have hid₂ := poisson_small_power_identity M N δ ξ hM hN
  have hmix : N * M^(1-(1/3 : ℝ)) * N^(2*(1/3 : ℝ)-1) =
      (M*N)^(2/3 : ℝ) := by
    norm_num
    rw [Real.mul_rpow hM.le hN.le]
    have hn' : N * N^(- (1/3 : ℝ)) = N^(2/3 : ℝ) := by
      calc
        _ = N^(1 : ℝ) * N^(-(1/3 : ℝ)) := by simp
        _ = _ := by rw [← Real.rpow_add hN]; norm_num
    grind
  grind

lemma monomial_descendant_le (M N e d u v : ℝ) (hM : 0 < M) (hN : 0 < N)
    (he : 1 ≤ e) (hed : e ≤ d) (hv : 0 ≤ v) (huv : 0 ≤ u+v) :
    (M/e)^u*(N/d)^v ≤ M^u*N^v := by
  have he0 : 0 < e := by linarith
  have hd0 : 0 < d := by linarith
  calc
    _ = _ := by
      rw [Real.div_rpow hM.le he0.le, Real.div_rpow hN.le hd0.le,
        Real.rpow_neg he0.le, Real.rpow_neg hd0.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (show e^(-u)*d^(-v) ≤ 1 by
        have hd := he.trans hed
        by_cases hu : 0 ≤ -u
        · calc
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (by linarith) hed hu) (by positivity)
            _ = _ := (Real.rpow_add (by linarith) (-u) (-v)).symm
            _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd (by linarith)
        · exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos he (le_of_not_ge hu))
            (Real.rpow_le_one_of_one_le_of_nonpos hd (by linarith)) (by positivity) (by norm_num)).trans_eq
            (one_mul 1)) (by positivity)
    _ = _ := mul_one _

variable (M N δ : ℝ)

lemma mixed_monomial_identity (hM : 0 < M) (hN : 0 < N) :
    N^(3*δ)*M^(-δ)*(M*N)^(2/3 : ℝ) =
      M^(2/3-δ)*N^(2/3+3*δ) := by
  rw [Real.mul_rpow hM.le hN.le]
  calc
    _ = M^(-δ)*M^(2/3 : ℝ) *(N^(3*δ)*N^(2/3 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hM, ← Real.rpow_add hN]
      ring

lemma secondary_monomial_identity (ξ) (hM : 0 < M) (hN : 0 < N) :
    N^(3*δ)*M^(-δ)*M^(1-ξ)*N^(2*ξ-1) =
      M^(1-ξ-δ)*N^(2*ξ-1+3*δ) := by
  calc
    _ = M^(-δ)*M^(1-ξ) *(N^(3*δ)*N^(2*ξ-1)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hM, ← Real.rpow_add hN]
      ring
