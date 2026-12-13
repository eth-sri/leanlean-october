module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public noncomputable section

namespace Erdos821.S34Core

def bilinearDecay (U V r : ℝ) : ℝ :=
  1 / V + 1 / r + Real.log (2 * r) / U + r * Real.log (2 * r) / (U * V)

theorem bilinear_scale_sqrt_bound (U V r H : ℝ)
    (hU : 0 < U) (hV : 0 < V) (hr : 1 ≤ r) (hH : 0 ≤ H) :
    Real.sqrt (2 * H / U) * Real.sqrt (2 * H / V) *
        Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) ≤
      4 * H * Real.sqrt (bilinearDecay U V r) := by
  let F := U + (1 + V / r) * (U + r * Real.log (2 * r))
  have hrpos : 0 < r := by linarith
  have hlog : 0 ≤ Real.log (2 * r) := Real.log_nonneg <| by linarith
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hUV := mul_pos hU hV
  have hB : F / (U * V) ≤ 4 * bilinearDecay U V r := by
    rw [show F / (U * V) = 2 / V + 1 / r + Real.log (2 * r) / U + r * Real.log (2 * r) / (U * V) by
      dsimp [F]
      field_simp
      ring, show 2 / V = 2 * (1 / V) by ring]
    unfold bilinearDecay
    have h1 : 0 ≤ 1 / r := by positivity
    have h2 : 0 ≤ Real.log (2 * r) / U := div_nonneg hlog hU.le
    have h3 : 0 ≤ r * Real.log (2 * r) / (U * V) := by positivity
    have h4 : 0 ≤ 1 / V := by positivity
    linarith
  have heq : Real.sqrt (2 * H / U) * Real.sqrt (2 * H / V) * Real.sqrt F =
      2 * H * Real.sqrt (F / (U * V)) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * H / U),
      ← Real.sqrt_mul (by positivity : 0 ≤ 2 * H / U * (2 * H / V))]
    rw [show 2 * H / U * (2 * H / V) * F = (2 * H) ^ 2 * (F / (U * V)) by ring, Real.sqrt_mul <| sq_nonneg _, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * H)]
  rw [heq]
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) <| by positivity) <| by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num; ring

theorem bilinear_decay_minor_bound (U V r Q S Y : ℝ)
    (hU : 0 < U) (hV : 0 < V) (hr : 1 ≤ r) (hQ : 0 < Q) (hS : 0 < S)
    (hrQ : Q < r) (hrS : r ≤ U * V / S)
    (hlog : Real.log (2 * r) ≤ Y) :
    bilinearDecay U V r ≤ 1 / V + 1 / Q + Y / U + Y / S := by
  unfold bilinearDecay
  apply add_le_add
  · gcongr
  · have hnum := mul_le_mul hrS hlog (Real.log_nonneg <| by linarith) (by positivity : 0 ≤ U * V / S)
    exact le_of_le_of_eq (div_le_div_of_nonneg_right hnum (mul_pos hU hV).le) <| by field_simp

def comparisonPowerQ (B κ d : ℝ) : ℝ := 2 * (B + κ + 10) + d + 3
def comparisonPowerH (B q C₄ : ℝ) : ℝ := 5 * q + C₄ + B + 20
def comparisonPowerXi (B d h : ℝ) : ℝ := 2 * B + d + 1 + h + 20
def comparisonPowerD (B q ξ : ℝ) : ℝ := B + ξ + 3 * q + 20

section
variable (L a : ℝ) (n : ℕ) (hL : 0 ≤ L)
include hL

theorem rpow_nat_pow :
    (L ^ a) ^ n = L ^ ((n : ℝ) * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
  congr 1
  ring

theorem sqrt_rpow : Real.sqrt (L ^ a) = L ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL]
  congr 1
  ring

end

theorem rpow_cost_absorption (L C a b : ℝ) (hL : 1 ≤ L) (hC : C ≤ L) (hab : b + 1 ≤ a) :
    C * L ^ b ≤ L ^ a := by
  have hp : 0 < L := by linarith
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hC <| Real.rpow_nonneg hp.le _
    _ ≤ _ :=
      le_of_eq_of_le (Eq.trans (by rw [Real.rpow_one]; ring) (Real.rpow_add hp _ _).symm) <| Real.rpow_le_rpow_of_exponent_le hL hab

theorem floor_rpow_bounds (L q : ℝ) (hL : 0 < L) (hpow : 2 ≤ L ^ q) :
    0 < (⌊L ^ q⌋₊ : ℝ) ∧ L ^ q / 2 ≤ (⌊L ^ q⌋₊ : ℝ) ∧ (⌊L ^ q⌋₊ : ℝ) ≤ L ^ q := by
  have hfloor := Nat.lt_floor_add_one <| L ^ q
  refine ⟨?_, by linarith, Nat.floor_le <| Real.rpow_nonneg hL.le _⟩
  linarith

theorem minor_power_precision (L K B κ d U V r : ℝ)
    (hL : 2 ≤ L) (hK : 0 < K) (hKL : 60 * K ≤ L)
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hd : 0 ≤ d)
    (hU : L ^ comparisonPowerQ B κ d ≤ U) (hV : L ^ comparisonPowerQ B κ d ≤ V)
    (hr : 1 ≤ r) (hrQ : (⌊L ^ comparisonPowerQ B κ d⌋₊ : ℝ) < r)
    (hrS : r ≤ U * V / L ^ comparisonPowerQ B κ d)
    (hlog : Real.log (2 * r) ≤ L ^ (d + 1)) :
    20 * K * L ^ κ * Real.sqrt (bilinearDecay U V r) ≤ L ^ (-B - 2) := by
  let q := comparisonPowerQ B κ d
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hq : 1 ≤ q := by dsimp [q, comparisonPowerQ]; linarith
  have hp2 := hL.trans <| by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 hq
  have hpowp : 0 < L ^ q := Real.rpow_pos_of_pos hLp _
  obtain ⟨hQp, hQlo, hQhi⟩ := floor_rpow_bounds L q hLp hp2
  have hUp := hpowp.trans_le hU
  have hminor := bilinear_decay_minor_bound U V r ⌊L ^ q⌋₊ (L ^ q) (L ^ (d + 1))
    hUp (hpowp.trans_le hV) hr hQp hpowp hrQ hrS hlog
  have hVinv : 1 / V ≤ L ^ (-q) := le_of_le_of_eq (one_div_le_one_div_of_le hpowp hV) <| by rw [Real.rpow_neg hLp.le, one_div]
  have hQinv : 1 / (⌊L ^ q⌋₊ : ℝ) ≤ 2 * L ^ (-q) := le_of_le_of_eq (one_div_le_one_div_of_le (by positivity) hQlo) <| by rw [Real.rpow_neg hLp.le]; ring
  have hUdiv : L ^ (d + 1) / U ≤ L ^ (d + 1 - q) := by
    rw [Real.rpow_sub hLp]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hLp.le _) hpowp hU
  have hcomp : L ^ (-q) ≤ L ^ (d + 1 - q) := Real.rpow_le_rpow_of_exponent_le hL1 <| by linarith
  have hdec : bilinearDecay U V r ≤ 5 * L ^ (-2 * (B + κ + 11)) := by
    have hqeq : d + 1 - q = -2 * (B + κ + 11) := by dsimp [q, comparisonPowerQ]; ring
    rw [Real.rpow_sub hLp] at hUdiv
    rw [show L ^ (d + 1) / L ^ q = L ^ (-2 * (B + κ + 11)) by rw [← Real.rpow_sub hLp, hqeq]] at hminor hUdiv
    rw [hqeq] at hcomp
    linarith
  have hs5 : Real.sqrt 5 ≤ 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  calc
    _ ≤ 60 * K * L ^ (-B - 11) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left (by
        calc
          _ ≤ Real.sqrt (5 * L ^ (-2 * (B + κ + 11))) := Real.sqrt_le_sqrt hdec
          _ = Real.sqrt 5 * L ^ (-(B + κ + 11)) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5), sqrt_rpow L _ hLp.le]
            congr 1
            congr 1
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hs5 <| Real.rpow_nonneg hLp.le _) <| by positivity) <| by
      have he : L ^ κ * L ^ (-(B + κ + 11)) = L ^ (-B - 11) := by
        rw [← Real.rpow_add hLp]
        congr 1
        ring
      grind
    _ ≤ _ := rpow_cost_absorption L (60 * K) (-B - 2) (-B - 11) hL1 hKL <| by linarith

theorem rpow_quot_product (L K a b c : ℝ) (hL : 0 < L) :
    L ^ a * (K * L ^ b) / L ^ c = K * L ^ (a + b - c) := by
  trans K * (L ^ a * L ^ b / L ^ c)
  · ring
  · rw [← Real.rpow_add hL, ← Real.rpow_sub hL]

theorem major_power_precision (L K B q d C₄ hExp ξExp DExp ζ NA NB : ℝ) (Q : ℕ)
    (hL : 3 ≤ L) (hK : 0 < K) (hKL : 3 * K ≤ L)
    (hπL : 2 * (1 + 64 * Real.pi) ≤ L)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hC₄ : 0 ≤ C₄)
    (hhEq : hExp = comparisonPowerH B q C₄)
    (hξEq : ξExp = comparisonPowerXi B d hExp)
    (hDEq : DExp = comparisonPowerD B q ξExp)
    (hQ : (Q : ℝ) ≤ L ^ q) (hζ : |ζ| ≤ L ^ C₄)
    (hNA : NA ≤ L ^ (d + 1 + hExp)) (hNB : NB ≤ L ^ (d + 1 + hExp)) :
    (Q : ℝ) ^ 2 * (K * L ^ (-DExp)) / L ^ (-ξExp) ≤ 1 ∧
    Real.sqrt ((NA + NB) * L ^ (-ξExp)) +
        (Q : ℝ) ^ 4 * (2 * L ^ (-hExp) * (|ζ| + 64 * Real.pi * L ^ q)) +
        3 * ((Q : ℝ) ^ 2 * (K * L ^ (-DExp)) / L ^ (-ξExp)) * Real.sqrt (Q : ℝ) ≤ L ^ (-B) := by
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hKle : K ≤ L := by linarith
  let ε := (Q : ℝ) ^ 2 * (K * L ^ (-DExp)) / L ^ (-ξExp)
  have hε0 : 0 ≤ ε := by dsimp [ε]; positivity
  have hQ2 : (Q : ℝ) ^ 2 ≤ L ^ (2 * q) := by
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2
    simpa only [rpow_nat_pow L q 2 hLp.le, Nat.cast_ofNat] using ht
  have hQ4 : (Q : ℝ) ^ 4 ≤ L ^ (4 * q) := by
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 4
    simpa only [rpow_nat_pow L q 4 hLp.le, Nat.cast_ofNat] using ht
  have hε : ε ≤ K * L ^ (-B - q - 20) := by
    calc
      _ ≤ L ^ (2 * q) * (K * L ^ (-DExp)) / L ^ (-ξExp) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQ2 <| by positivity) <| by positivity
      _ = _ := by
        rw [rpow_quot_product L K _ _ _ hLp]
        congr 1
        congr 1
        rw [hDEq]
        unfold comparisonPowerD
        ring
  have hε1 : ε ≤ 1 := by
    calc
      _ ≤ K * L ^ (-B - q - 20) := hε
      _ ≤ L ^ (0 : ℝ) := rpow_cost_absorption L K 0 (-B - q - 20) hL1 hKle <| by linarith
      _ = _ := Real.rpow_zero _
  have hdiscard : Real.sqrt ((NA + NB) * L ^ (-ξExp)) ≤ L ^ (-B - 2) := by
    have hm : (NA + NB) * L ^ (-ξExp) ≤ 2 * L ^ (-2 * B - 20) := by
      calc
        _ ≤ 2 * L ^ (d + 1 + hExp) * L ^ (-ξExp) :=
          mul_le_mul_of_nonneg_right (by linarith [hNA, hNB]) <| Real.rpow_nonneg hLp.le _
        _ = _ := by
          rw [mul_assoc, ← Real.rpow_add hLp]
          congr 1
          congr 1
          rw [hξEq]
          unfold comparisonPowerXi
          ring
    have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    calc
      _ ≤ Real.sqrt (2 * L ^ (-2 * B - 20)) := Real.sqrt_le_sqrt hm
      _ = Real.sqrt 2 * L ^ (-B - 10) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_rpow L _ hLp.le]
        congr 1
        congr 1
        ring
      _ ≤ 2 * L ^ (-B - 10) := mul_le_mul_of_nonneg_right hs2 <| Real.rpow_nonneg hLp.le _
      _ ≤ _ := rpow_cost_absorption L 2 (-B - 2) (-B - 10) hL1 (by linarith) <| by linarith
  have hfreeze : (Q : ℝ) ^ 4 * (2 * L ^ (-hExp) * (|ζ| + 64 * Real.pi * L ^ q)) ≤ L ^ (-B - 2) := by
    have hC : |ζ| + 64 * Real.pi * L ^ q ≤ (1 + 64 * Real.pi) * L ^ (q + C₄) := by
      have hz : L ^ C₄ ≤ L ^ (q + C₄) := Real.rpow_le_rpow_of_exponent_le hL1 <| by linarith
      have hq' : L ^ q ≤ L ^ (q + C₄) := Real.rpow_le_rpow_of_exponent_le hL1 <| by linarith
      have ht := mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ 64 * Real.pi)
      nlinarith [hζ.trans hz]
    calc
      _ ≤ L ^ (4 * q) * (2 * L ^ (-hExp) * ((1 + 64 * Real.pi) * L ^ (q + C₄))) :=
        mul_le_mul hQ4 (mul_le_mul_of_nonneg_left hC <| by positivity) (by positivity) <| by positivity
      _ = 2 * (1 + 64 * Real.pi) * L ^ (-B - 20) := by
        have he : L ^ (4 * q) * L ^ (-hExp) * L ^ (q + C₄) = L ^ (-B - 20) := by
          rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
          congr 1
          rw [hhEq]
          unfold comparisonPowerH
          ring
        calc
          _ = 2 * (1 + 64 * Real.pi) * (L ^ (4 * q) * L ^ (-hExp) * L ^ (q + C₄)) := by ring
          _ = _ := by rw [he]
      _ ≤ _ := rpow_cost_absorption L _ (-B - 2) (-B - 20) hL1 hπL <| by linarith
  have hchar : 3 * ε * Real.sqrt (Q : ℝ) ≤ L ^ (-B - 2) := by
    have hrootQ : Real.sqrt (Q : ℝ) ≤ L ^ (q / 2) := by
      calc
        _ ≤ Real.sqrt (L ^ q) := Real.sqrt_le_sqrt hQ
        _ = _ := sqrt_rpow L q hLp.le
    calc
      _ ≤ 3 * (K * L ^ (-B - q - 20)) * L ^ (q / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hε <| by norm_num) hrootQ (Real.sqrt_nonneg _) <| by positivity
      _ = 3 * K * L ^ (-B - q / 2 - 20) := by
        have he : L ^ (-B - q - 20) * L ^ (q / 2) = L ^ (-B - q / 2 - 20) := by
          rw [← Real.rpow_add hLp]
          congr 1
          ring
        calc
          _ = 3 * K * (L ^ (-B - q - 20) * L ^ (q / 2)) := by ring
          _ = _ := by rw [he]
      _ ≤ _ := rpow_cost_absorption L (3 * K) (-B - 2) (-B - q / 2 - 20) hL1 hKL <| by linarith
  refine ⟨hε1, ?_⟩
  have hs := add_le_add (add_le_add hdiscard hfreeze) hchar
  have hlast := rpow_cost_absorption L 3 (-B) (-B - 2) hL1 hL <| by linarith
  exact hs.trans <| by convert hlast using 1; ring

end Erdos821.S34Core
