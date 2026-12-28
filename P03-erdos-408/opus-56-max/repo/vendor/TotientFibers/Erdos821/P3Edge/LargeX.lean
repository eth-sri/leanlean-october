module

public import Erdos821.P3Edge.AuxSum
public import Erdos821.P3Edge.Analytic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {x : ℝ}

/-- Logarithmic scale exceeds one from `x ≥ 3`. -/
lemma one_lt_L (hx : 3 ≤ x) : 1 < L x := by
  unfold L
  calc _ = _ := by simp
    _ < _ := Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
    _ ≤ _ := Real.log_le_log (by norm_num) hx

lemma V_pos_of_adm {x } (hP : P.Admissible F x) (g) : 0 < P.V g :=
  lt_of_lt_of_le F.vMin_pos ((hP.2.2.2.2.1 g).1)

/-- Fixed-data constant: how many Taylor terms dominate `L x`. -/
def taylorTerms (F : FixedData)  := ⌈2 / F.c⌉₊ + 1

/-- Baseline is at least one half for large `x`. -/
lemma baseline_ge_half {x } (hx1 : 1 ≤ L x)
    (hP : P.Admissible F x) (n) (hn : n = N x)
    (hL : 10 * (taylorTerms F).factorial ≤ L x)
    (g : P.BigGroup) (p : P.Prime g.val) :
    (1:ℝ)/2 ≤ baselinePrime F n p.val := by
  have hS : ∑ i : Fin (n + 1), eta F n i ≤ 5 * L x := by
    have h1 : ∑ i : Fin (n + 1), eta F n i ≤ ((n + 1 : ℕ) : ℝ) := by
        simpa [Finset.card_univ] using Finset.sum_le_card_nsmul Finset.univ (eta F n) 1
              (fun i _ => le_of_lt (by
                  unfold eta
                  linarith [show 0 < visitQ F.q n i by
                      have hq0 := F.q_pos
                      unfold visitQ
                      positivity]))
    have h2 : (n + 1 : ℕ) ≤ 5 * L x := by
      rw [hn]; exact show ((N x + 1 : ℕ) : ℝ) ≤ 5 * L x by
          have hrpow52 : L x ^ ((52 : ℝ) / 100) ≤ L x := by
            calc L x ^ ((52 : ℝ) / 100) ≤ _ :=
                  Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
              _ = _ := Real.rpow_one _
          have hR : R x ≤ L x ^ ((52 : ℝ) / 100) + 1 := by
            simpa [R] using le_of_lt (Nat.ceil_lt_add_one (a := L x ^ ((52 : ℝ) / 100))
                  (Real.rpow_nonneg (le_trans zero_le_one hx1) ((52 : ℝ) / 100)))
          have hN : N x ≤ 4 * L x := by
            have : N x = 2 * (R x : ℝ) := by simp [N]
            linarith
          grind
    linarith
  have hpge := show Real.exp (L x ^ F.c) ≤ (p.val : ℝ) by
      have h := hP.2.2.2.2.2 g.val p.val p.property
      grind
  have hexp := show 10 * L x ≤ Real.exp (L x ^ F.c) by
      set k := taylorTerms F with hk
      have hterm := by
          calc _
              ≤ _ :=
                Finset.single_le_sum (by
                    intro i _
                    positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
            _ ≤ _ := Real.sum_le_exp_of_nonneg (show 0 ≤ L x ^ F.c by positivity) (k + 1)
      have hpow : (L x ^ F.c) ^ k = L x ^ (F.c * k) := by
        rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (le_trans zero_le_one hx1)]
      have hL2 : L x ^ (2:ℝ) ≤ L x ^ (F.c * k) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (show 2 ≤ F.c * (taylorTerms F : ℝ) by
            have hc : 0 < F.c := lt_trans (lt_trans F.a_pos F.ab) F.bc
            unfold taylorTerms
            have h1 : 2 / F.c ≤ ⌈2 / F.c⌉₊ := Nat.le_ceil _
            have h2 : ⌈2 / F.c⌉₊ ≤ ((⌈2 / F.c⌉₊ + 1 : ℕ) : ℝ) := by
              apply Nat.cast_le.mpr
              omega
            have h3 : F.c * (2 / F.c) = 2 := by field_simp
            nlinarith)
      have hL2eq : L x ^ (2:ℝ) = L x * L x := by
        rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast, pow_two]
      have hterm2 : L x ^ (F.c * k) / (k.factorial : ℝ) ≤ Real.exp (L x ^ F.c) := by
        grind
      calc _ ≤ _ := (show 10 * L x ≤ L x * L x / (k.factorial : ℝ) by
          rw [le_div_iff₀ (by positivity)]
          nlinarith)
        _ = L x ^ (2:ℝ) / (k.factorial : ℝ) := by grind
        _ ≤ _ := by
            have hdiv : L x ^ (2:ℝ) / (k.factorial : ℝ)
                ≤ L x ^ (F.c * k) / (k.factorial : ℝ) := by
              gcongr
            linarith
  have hSp : (∑ i : Fin (n + 1), eta F n i) / p.val ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [← show (1:ℝ) - 1/2 = 1/2 by norm_num]
  unfold baselinePrime
  grind

/-- Tilted densities are positive for large `x`. -/
lemma tiltedMu_pos {x } (hx1 : 1 ≤ L x)
    (hP : P.Admissible F x) (n) (hn : n = N x)
    (hL : 10 * (taylorTerms F).factorial ≤ L x)
    (g : P.BigGroup) (p) : 0 < tiltedMu F P n g.val p := by
  unfold tiltedMu
  apply inv_pos.mpr
  apply mul_pos
  · apply mul_pos
    · exact V_pos_of_adm hP g.val
    · exact_mod_cast (P.prime g.val p.val p.property).pos
  · linarith [baseline_ge_half hx1 hP n hn hL g p]

/-- Fresh tilted mass per big group is at most two for large `x`. -/
lemma tiltedMu_sum_le_two {x } (hx1 : 1 ≤ L x)
    (hP : P.Admissible F x) (n) (hn : n = N x)
    (hL : 10 * (taylorTerms F).factorial ≤ L x)
    (g : P.BigGroup) : ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2 := by
  have hb : ∀ p : P.Prime g.val, 1/2 ≤ baselinePrime F n p.val :=
    baseline_ge_half hx1 hP n hn hL g
  calc _
      = ∑ p : P.Prime g.val, P.mu g.val p * (baselinePrime F n p.val)⁻¹ := by
        apply Finset.sum_congr rfl
        intro p _
        unfold tiltedMu PrimeGroups.mu
        ring
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p _
        apply mul_le_mul_of_nonneg_left ((show ∀ p : P.Prime g.val, (baselinePrime F n p.val)⁻¹ ≤ 2 by
            intro p
            have hbp : 0 < baselinePrime F n p.val := by grind
            rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]
            exact (inv_le_inv₀ hbp (by norm_num)).mpr (hb p)) p)
        exact (mu_pos_of_V_pos g.val (V_pos_of_adm hP g.val) p).le
    _ = 2 := by
        rw [← Finset.sum_mul, mu_sum_eq_one g.val (ne_of_gt (V_pos_of_adm hP g.val)),
          one_mul]
