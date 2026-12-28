module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace OAI.Problem337.ExponentialSum

section
variable (x : ℝ)

noncomputable def phase  := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

noncomputable def phaseWeight  :=
  - 1 / 2 - Real.cot (Real.pi * x) * Complex.I / 2

lemma phase_norm : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma phase_add (y) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end

lemma abs_cot_pi_le {β x } (hβ : 0 < β) (hlo : β ≤ x) (hhi : x ≤ 1 - β) :
    |Real.cot (Real.pi * x)| ≤ 1 / (2 * β) := by
  have hs := show 2 * β ≤ Real.sin (Real.pi * x) by
      have hp := Real.pi_pos
      by_cases hx : x ≤ 1 / 2
      · have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
        linarith [Real.mul_le_sin (x := Real.pi * x) (by nlinarith) (by nlinarith)]
      · have h := Real.mul_le_sin (x := Real.pi * (1 - x)) (by nlinarith) (by nlinarith)
        rw [show 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) by field_simp, show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub] at h
        linarith
  have hsp : 0 < Real.sin (Real.pi * x) := by linarith
  rw [Real.cot_eq_cos_div_sin, abs_div, abs_of_pos hsp]
  exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hsp.le).trans
    (one_div_le_one_div_of_le (by positivity) hs)

lemma phaseWeight_identity {x } (hx : 0 < x) (hx' : x < 1) :
    (phase x - 1) * phaseWeight x = 1 := by
  have hs : Real.sin (Real.pi * x) ≠ 0 := ne_of_gt
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
  unfold phase phaseWeight
  rw [Complex.exp_ofReal_mul_I, show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul, Real.cos_two_mul, Real.cot_eq_cos_div_sin]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_div]
  have hsc : Real.sin (Real.pi * x) ^ 2 + (Real.cos (Real.pi * x) : ℂ) ^ 2 = 1 := by
    simp
  have hsC : (Real.sin (Real.pi * x) : ℂ) ≠ 0 := by exact_mod_cast hs
  field_simp
  ring_nf
  norm_num only [Complex.ofReal_one, Complex.I_sq]
  grind

lemma phaseWeight_norm_le {β x } (hβ : 0 < β) (hlo : β ≤ x) (hhi : x ≤ 1 - β) :
    ‖phaseWeight x‖ ≤ 1 / 2 + 1 / (4 * β) := by
  have hc := abs_cot_pi_le hβ hlo hhi
  calc
    _ ≤ _ :=
      norm_sub_le _ _
    _ = 1 / 2 + |Real.cot (Real.pi * x)| / 2 := by
      simp only [norm_div, norm_neg, norm_one, norm_mul, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_one]
    _ ≤ 1 / 2 + 1 / (2 * β) / 2 := by gcongr
    _ = 1 / 2 + 1 / (4 * β) := by ring

lemma phaseWeight_difference_norm {x y } (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    ‖phaseWeight x - phaseWeight y‖ =
      (Real.cot (Real.pi * x) - Real.cot (Real.pi * y)) / 2 := by
  have hc := show Real.cot (Real.pi * y) ≤ Real.cot (Real.pi * x) by
      have hpi := Real.pi_pos
      have hsy := Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (show Real.pi * y < Real.pi by nlinarith)
      rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
      apply (div_le_div_iff₀ hsy (Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi hx) (by nlinarith))).2
      have hs : 0 ≤ Real.sin (Real.pi * y - Real.pi * x) := by
        apply Real.sin_nonneg_of_mem_Icc
        constructor <;> nlinarith
      rw [Real.sin_sub] at hs
      nlinarith
  rw [show phaseWeight x - phaseWeight y = ((Real.cot (Real.pi * x) - Real.cot (Real.pi * y)) / 2 : ℝ) * -Complex.I by
      unfold phaseWeight
      push_cast
      ring, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]

lemma phase_step_weight (f : ℕ → ℝ) (i)
    (hlo : 0 < f (i + 1) - f i) (hhi : f (i + 1) - f i < 1) :
    (phase (f (i + 1)) - phase (f i)) * phaseWeight (f (i + 1) - f i) = phase (f i) := by
  have heq : phase (f (i + 1)) = phase (f i) * phase (f (i + 1) - f i) := by
    rw [← phase_add]
    congr 1
    ring
  grind [phaseWeight_identity]

section
variable (z w : ℕ → ℂ) (N : ℕ)

/-- Summation by parts for a sequence whose differences have a reciprocal weight. -/
lemma weighted_telescope
    (hstep : ∀ i < N, (z (i + 1) - z i) * w i = z i) :
    ∑ i ∈ Finset.range N, z i = z N * w N - z 0 * w 0 +
      ∑ i ∈ Finset.range N, z (i + 1) * (w i - w (i + 1)) := by
  calc
    _ =
        ∑ i ∈ Finset.range N,
          (z (i + 1) * w (i + 1) - z i * w i + z (i + 1) * (w i - w (i + 1))) := by
      apply Finset.sum_congr rfl
      grind
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => z i * w i)]

/-- Endpoint-efficient form: the last weight is attached to the last summand. -/
lemma weighted_telescope_succ
    (hstep : ∀ i ≤ N, (z (i + 1) - z i) * w i = z i) :
    ∑ i ∈ Finset.range (N + 1), z i = z (N + 1) * w N - z 0 * w 0 +
      ∑ i ∈ Finset.range N, z (i + 1) * (w i - w (i + 1)) := by
  rw [Finset.sum_range_succ, weighted_telescope z w N (fun i hi => hstep i hi.le)]
  grind

end

lemma phase_int (q : ℤ) : phase (q : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I q using 2
  push_cast
  ring

section
variable (x : ℝ)

lemma phase_neg : phase (-x) = (starRingEnd ℂ) (phase x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma phase_sub_int_mul (q : ℤ) (n : ℕ) :
    phase (x - (q : ℝ) * n) = phase x := by
  rw [show x - q * n = x + (-(q * n) : ℤ) by
      push_cast
      ring, phase_add, phase_int, mul_one]

end

variable (f : ℕ → ℝ) (N : ℕ) (β : ℝ) (q : ℤ) (hβ : 0 < β) (hlo : ∀ i ≤ N, (q : ℝ) + β ≤ f (i + 1) - f i) (hhi : ∀ i ≤ N, f (i + 1) - f i ≤ (q : ℝ) + 1 - β)
include q hβ hlo hhi

section
variable (hmono : MonotoneOn (fun i => f (i + 1) - f i) (Set.Iic N))
include hmono

/-- Integer translations of the increment strip do not affect the estimate. -/
theorem first_derivative_sum_bound_strip :
    ‖∑ i ∈ Finset.range N, phase (f i)‖ ≤ 2 / β := by
  let g : ℕ → ℝ := fun i => f i - (q : ℝ) * i
  have hg : ∀ i, g (i + 1) - g i = f (i + 1) - f i - q := by
    grind
  simpa only [g, phase_sub_int_mul] using show ‖∑ i ∈ Finset.range N, phase (g i)‖ ≤ 2 / β by
      have hlo : ∀ i ≤ N, β ≤ g (i + 1) - g i := (by grind)
      have hhi : ∀ i ≤ N, g (i + 1) - g i ≤ 1 - β := (by grind)
      have hmono : MonotoneOn (fun i => g (i + 1) - g i) (Set.Iic N) := (by
          intro i hi j hj hij
          dsimp only
          rw [hg, hg]
          exact sub_le_sub_right (hmono hi hj hij) _)
      let d : ℕ → ℝ := fun i => g (i + 1) - g i
      let w : ℕ → ℂ := fun i => phaseWeight (d i)
      have hdlo : ∀ i ≤ N, 0 < d i := by grind
      have hdhi : ∀ i ≤ N, d i < 1 := by grind
      have htel := weighted_telescope (fun i => phase (g i)) w N (by
        intro i hi
        exact phase_step_weight g i (hdlo i hi.le) (hdhi i hi.le))
      have hvbound : ∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖ ≤ 1 / (2 * β) := by
        rw [show ∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖ = (Real.cot (Real.pi * d 0) - Real.cot (Real.pi * d N)) / 2 by
            calc
              _ =
                  ∑ i ∈ Finset.range N,
                    (Real.cot (Real.pi * d i) - Real.cot (Real.pi * d (i + 1))) / 2 := by
                apply Finset.sum_congr rfl
                intro i hi
                have hiN := Finset.mem_range.mp hi
                exact phaseWeight_difference_norm (hdlo i hiN.le)
                  (hmono hiN.le (show i + 1 ≤ N by omega) (by omega)) (hdhi (i + 1) (by omega))
              _ = _ := by rw [← Finset.sum_div, Finset.sum_range_sub']]
        have h0 := (abs_le.mp (abs_cot_pi_le hβ (hlo 0 (Nat.zero_le N)) (hhi 0 (Nat.zero_le N)))).2
        have hN := (abs_le.mp (abs_cot_pi_le hβ (hlo N le_rfl) (hhi N le_rfl))).1
        linarith
      have hw0 := phaseWeight_norm_le hβ (hlo 0 (Nat.zero_le N)) (hhi 0 (Nat.zero_le N))
      have hwN := phaseWeight_norm_le hβ (hlo N le_rfl) (hhi N le_rfl)
      have hinv : 1 ≤ 1 / β := (le_div_iff₀ hβ).2 (by simpa using (by
          have := hlo 0 (Nat.zero_le N)
          have := hhi 0 (Nat.zero_le N)
          linarith))
      rw [htel]
      calc
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_sub_le _ _) (show ‖∑ i ∈ Finset.range N, phase (g (i + 1)) * (w i - w (i + 1))‖ ≤ ∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖ by
            calc
              _ ≤ _ := norm_sum_le _ _
              _ = _ := by simp only [norm_mul, phase_norm, one_mul])
        _ = ‖w N‖ + ‖w 0‖ + ∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖ := by
          simp only [norm_mul, phase_norm, one_mul]
        _ ≤ 1 / 2 + 1 / (4 * β) + (1 / 2 + 1 / (4 * β)) + 1 / (2 * β) := by
          gcongr
        _ = 1 + 1 / β := by ring
        _ ≤ 1 / β + 1 / β := by gcongr
        _ = 2 / β := by ring

theorem first_derivative_sum_bound_strip_succ :
    ‖∑ i ∈ Finset.range (N + 1), phase (f i)‖ ≤ 2 / β := by
  let g : ℕ → ℝ := fun i => f i - (q : ℝ) * i
  have hg : ∀ i, g (i + 1) - g i = f (i + 1) - f i - q := by
    grind
  simpa only [g, phase_sub_int_mul] using show ‖∑ i ∈ Finset.range (N + 1), phase (g i)‖ ≤ 2 / β by
      have hlo : ∀ i ≤ N, β ≤ g (i + 1) - g i := (by grind)
      have hhi : ∀ i ≤ N, g (i + 1) - g i ≤ 1 - β := (by grind)
      have hmono : MonotoneOn (fun i => g (i + 1) - g i) (Set.Iic N) := (by
          intro i hi j hj hij
          dsimp only
          rw [hg, hg]
          exact sub_le_sub_right (hmono hi hj hij) _)
      let d : ℕ → ℝ := fun i => g (i + 1) - g i
      let w : ℕ → ℂ := fun i => phaseWeight (d i)
      have hdlo : ∀ i ≤ N, 0 < d i := by grind
      have hdhi : ∀ i ≤ N, d i < 1 := by grind
      have htel := weighted_telescope_succ (fun i => phase (g i)) w N (by
        intro i hi
        exact phase_step_weight g i (hdlo i hi) (hdhi i hi))
      have hvbound : ∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖ ≤ 1 / (2 * β) := by
        rw [show ∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖ = (Real.cot (Real.pi * d 0) - Real.cot (Real.pi * d N)) / 2 by
            calc
              _ =
                  ∑ i ∈ Finset.range N,
                    (Real.cot (Real.pi * d i) - Real.cot (Real.pi * d (i + 1))) / 2 := by
                apply Finset.sum_congr rfl
                intro i hi
                have hiN := Finset.mem_range.mp hi
                exact phaseWeight_difference_norm (hdlo i hiN.le)
                  (hmono hiN.le (show i + 1 ≤ N by omega) (by omega)) (hdhi (i + 1) (by omega))
              _ = _ := by rw [← Finset.sum_div, Finset.sum_range_sub']]
        have h0 := (abs_le.mp (abs_cot_pi_le hβ (hlo 0 (Nat.zero_le N)) (hhi 0 (Nat.zero_le N)))).2
        have hN := (abs_le.mp (abs_cot_pi_le hβ (hlo N le_rfl) (hhi N le_rfl))).1
        linarith
      have hw0 := phaseWeight_norm_le hβ (hlo 0 (Nat.zero_le N)) (hhi 0 (Nat.zero_le N))
      have hwN := phaseWeight_norm_le hβ (hlo N le_rfl) (hhi N le_rfl)
      have hinv : 1 ≤ 1 / β := (le_div_iff₀ hβ).2 (by simpa using (by
          have := hlo 0 (Nat.zero_le N)
          have := hhi 0 (Nat.zero_le N)
          linarith))
      rw [htel]
      calc
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_sub_le _ _) (show ‖∑ i ∈ Finset.range N, phase (g (i + 1)) * (w i - w (i + 1))‖ ≤ ∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖ by
            calc
              _ ≤ _ := norm_sum_le _ _
              _ = _ := by simp only [norm_mul, phase_norm, one_mul])
        _ = ‖w N‖ + ‖w 0‖ + ∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖ := by
          simp only [norm_mul, phase_norm, one_mul]
        _ ≤ 1 / 2 + 1 / (4 * β) + (1 / 2 + 1 / (4 * β)) + 1 / (2 * β) := by
          gcongr
        _ = 1 + 1 / β := by ring
        _ ≤ 1 / β + 1 / β := by gcongr
        _ = 2 / β := by ring

end

/-- Both directions of monotonicity are allowed in the discrete
first-derivative estimate. -/
theorem first_derivative_sum_bound_either_succ
    (hmono : MonotoneOn (fun i => f (i + 1) - f i) (Set.Iic N) ∨
      AntitoneOn (fun i => f (i + 1) - f i) (Set.Iic N)) :
    ‖∑ i ∈ Finset.range (N + 1), phase (f i)‖ ≤ 2 / β := by
  rcases hmono with hmono | hanti
  · exact first_derivative_sum_bound_strip_succ f N β q hβ hlo hhi hmono
  · simpa only [phase_neg, ← map_sum, Complex.norm_conj] using first_derivative_sum_bound_strip_succ (fun i => -f i) N β (-q - 1) hβ
            (by grind)
            (by grind)
            (by
              intro i hi j hj hij
              have := hanti hi hj hij
              dsimp only
              linarith)
