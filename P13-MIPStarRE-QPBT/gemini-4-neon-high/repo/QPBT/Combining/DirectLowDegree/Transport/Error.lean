module

public import QPBT.Combining.DirectLowDegree.Game
public import QPBT.Combining.DirectLowDegree.Transport.Correspondence
public import QPBT.Games.DistanceTheorems.TensorSupport
public import MIPStarRE.LDT.Test.MainTheorem.ScalarBounds.EnvelopeBounds

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum

def directLdAuxParameter (D : DirectLdParams) : ℕ := 2560000 * D.m ^ 3 * D.d

theorem directLdAuxParameter_pos (D : DirectLdParams) : 0 < directLdAuxParameter D :=
  Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos D.hm 3)) D.hd

theorem four_hundred_mul_le_directLdAuxParameter (D : DirectLdParams) :
    400 * D.toLDTParameters.m * D.toLDTParameters.d ≤ directLdAuxParameter D :=
  Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by norm_num) D.m)) le_rfl

noncomputable def transportEnvelope (D : DirectLdParams) (ε : ℝ) : ℝ :=
  Real.rpow ε (1 / 80000) + Real.rpow (D.q : ℝ) (-(1 / 80000)) +
    Real.rpow 2 (-((1 / 80000) * ((D.m * D.d : ℕ) : ℝ)))

theorem transportEnvelope_nonneg (D : DirectLdParams) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ transportEnvelope D ε := by
  unfold transportEnvelope; simp only [Real.rpow_eq_pow]; positivity

theorem direct_ld_transport_constants_explicit (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    1 ≤ 2500000000 * C₀ ∧ 0 < (1 / 80000 : ℝ) ∧ (1 / 80000 : ℝ) ≤ 1 ∧
      ∀ (D : DirectLdParams) (ε : ℝ), 0 < ε → ε ≤ 1 →
        C₀ * (D.k : ℝ) *
            Real.sqrt
              (Test.mainFormalError D.toLDTParameters (directLdAuxParameter D) (3 * ε) +
                ((D.m : ℝ) * (D.d : ℝ)) / (D.q : ℝ) + ε) ≤
          deltaLd (2500000000 * C₀) (1 / 80000) ε D.q D.m D.d D.k := by
  refine ⟨by linarith, by norm_num, by norm_num, fun D ε hε0 hε1 => ?_⟩
  have hm1 : (1 : ℝ) ≤ D.m := by exact_mod_cast D.hm
  have hd1 : (1 : ℝ) ≤ D.d := by exact_mod_cast D.hd
  have hk1 : (1 : ℝ) ≤ D.k := by exact_mod_cast D.hk
  have hq1 : (1 : ℝ) ≤ D.q := by exact_mod_cast D.toLDTParameters.hq
  have hT := transportEnvelope_nonneg D hε0.le
  have hK : (directLdAuxParameter D : ℝ) = 2560000 * (D.m : ℝ) ^ 3 * (D.d : ℝ) := by
    unfold directLdAuxParameter; push_cast; ring
  have hexp_arg : (directLdAuxParameter D : ℝ) / (2560000 * (D.m : ℝ) ^ 2) = (D.m : ℝ) * D.d := by
    rw [hK, div_eq_iff (by positivity)]; ring
  have hpre : Real.sqrt (100000 * (directLdAuxParameter D : ℝ) ^ 2 * (D.m : ℝ) ^ 4) ≤
      820000000 * (D.m : ℝ) ^ 5 * D.d :=
    (Real.sqrt_le_sqrt (by rw [hK]; nlinarith [show (0 : ℝ) ≤ (D.m : ℝ) ^ 10 * (D.d : ℝ) ^ 2 by positivity])).trans_eq
      (Real.sqrt_sq (by positivity))
  have hb1 : Real.sqrt (Real.rpow (3 * ε) (1 / 40000)) ≤ 3 * ε ^ (1 / 80000 : ℝ) := by
    rw [Test.sqrt_rpow_one_div (by linarith) (by norm_num)]
    have : (1 : ℝ) / (2 * 40000) = 1 / 80000 := by norm_num
    rw [this, Real.rpow_eq_pow, Real.mul_rpow (by norm_num) hε0.le]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
      (Real.rpow_one 3)) (Real.rpow_nonneg hε0.le _)
  have hb2 : Real.sqrt (Real.rpow ((D.d : ℝ) / D.q) (1 / 40000)) ≤ (D.d : ℝ) * (D.q : ℝ) ^ (-(1 / 80000 : ℝ)) := by
    rw [Test.sqrt_rpow_one_div (by positivity) (by norm_num)]
    have : (1 : ℝ) / (2 * 40000) = 1 / 80000 := by norm_num
    rw [this, Real.rpow_eq_pow, Real.div_rpow (by linarith) (by linarith), div_eq_mul_inv,
      ← Real.rpow_neg (by linarith : (0 : ℝ) ≤ D.q)]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)).trans_eq
      (Real.rpow_one _)) (Real.rpow_nonneg (by linarith) _)
  have hb3 : Real.sqrt (Real.exp (-((directLdAuxParameter D : ℝ) / (2560000 * (D.m : ℝ) ^ 2)))) ≤
      (2 : ℝ) ^ (-((1 / 80000 : ℝ) * ((D.m * D.d : ℕ) : ℝ))) := by
    rw [hexp_arg, ← Real.exp_half, Real.rpow_def_of_pos (by norm_num)]
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    push_cast; exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ D.m * D.d)])
  have henv : Real.sqrt (Real.rpow (3 * ε) (1 / 40000) + Real.rpow ((D.d : ℝ) / D.q) (1 / 40000) +
      Real.exp (-((directLdAuxParameter D : ℝ) / (2560000 * (D.m : ℝ) ^ 2)))) ≤
      3 * (D.d : ℝ) * transportEnvelope D ε := by
    refine (MIPStarRE.LDT.sqrt_add3_le_add3_sqrt (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le).trans ?_
    unfold transportEnvelope; simp only [Real.rpow_eq_pow]
    have hx := Real.rpow_nonneg hε0.le (1 / 80000 : ℝ)
    have hy := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ D.q) (-(1 / 80000 : ℝ))
    have hz := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((1 / 80000 : ℝ) * ((D.m * D.d : ℕ) : ℝ)))
    simp only [Real.rpow_eq_pow] at hb1 hb2
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) hx, mul_nonneg (by linarith : (0 : ℝ) ≤ D.d) hy,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * D.d - 1) hz]
  have hsE : Real.sqrt (Test.mainFormalError D.toLDTParameters (directLdAuxParameter D) (3 * ε)) ≤
      2460000000 * (D.m : ℝ) ^ 5 * (D.d : ℝ) ^ 2 * transportEnvelope D ε := by
    change Real.sqrt (100000 * (directLdAuxParameter D : ℝ) ^ 2 * (D.m : ℝ) ^ 4 * _) ≤ _
    rw [Real.sqrt_mul (by positivity)]
    exact (mul_le_mul hpre henv (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  have hsmd : Real.sqrt ((D.m : ℝ) * D.d / D.q) ≤ (D.m : ℝ) * D.d * transportEnvelope D ε := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow (by positivity) (by linarith), div_eq_mul_inv,
      ← Real.rpow_neg (by linarith : (0 : ℝ) ≤ D.q)]
    have h1 : ((D.m : ℝ) * D.d) ^ (1 / 2 : ℝ) ≤ (D.m : ℝ) * D.d :=
      (Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have h2 : (D.q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ transportEnvelope D ε :=
      (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 80000))).trans (by
        unfold transportEnvelope; simp only [Real.rpow_eq_pow]; linarith [Real.rpow_nonneg hε0.le (1 / 80000 : ℝ),
          Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((1 / 80000 : ℝ) * ((D.m * D.d : ℕ) : ℝ)))])
    exact mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _) (by positivity)
  have hsε : Real.sqrt ε ≤ transportEnvelope D ε := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num : (1 / 80000 : ℝ) ≤ 1 / 2)).trans (by
      unfold transportEnvelope; simp only [Real.rpow_eq_pow]; linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ D.q) (-(1 / 80000 : ℝ)),
        Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((1 / 80000 : ℝ) * ((D.m * D.d : ℕ) : ℝ)))])
  have hsqrt : Real.sqrt (Test.mainFormalError D.toLDTParameters (directLdAuxParameter D) (3 * ε) +
      (D.m : ℝ) * D.d / D.q + ε) ≤ 2500000000 * (D.m : ℝ) ^ 5 * (D.d : ℝ) ^ 2 * transportEnvelope D ε := by
    have hE0 : 0 ≤ Test.mainFormalError D.toLDTParameters (directLdAuxParameter D) (3 * ε) := by
      change 0 ≤ 100000 * _ * _ * _; simp only [Real.rpow_eq_pow]; positivity
    have h1 := MIPStarRE.LDT.sqrt_add3_le_add3_sqrt hE0
      (show (0 : ℝ) ≤ (D.m : ℝ) * D.d / D.q by positivity) hε0.le
    have hP : (D.m : ℝ) * D.d ≤ (D.m : ℝ) ^ 5 * (D.d : ℝ) ^ 2 :=
      mul_le_mul (by simpa using pow_le_pow_right₀ hm1 (by norm_num : 1 ≤ 5))
        (by simpa using pow_le_pow_right₀ hd1 (by norm_num : 1 ≤ 2)) (by linarith) (by positivity)
    have hP1 : (1 : ℝ) ≤ (D.m : ℝ) ^ 5 * (D.d : ℝ) ^ 2 := by nlinarith [one_le_pow₀ hm1 (n := 5), one_le_pow₀ hd1 (n := 2)]
    have hcoef : 2460000000 * (D.m : ℝ) ^ 5 * (D.d : ℝ) ^ 2 + (D.m : ℝ) * D.d + 1 ≤
        2500000000 * (D.m : ℝ) ^ 5 * (D.d : ℝ) ^ 2 := by nlinarith
    have h3 : 2460000000 * (D.m : ℝ) ^ 5 * (D.d : ℝ) ^ 2 * transportEnvelope D ε +
        (D.m : ℝ) * D.d * transportEnvelope D ε + transportEnvelope D ε ≤
        2500000000 * (D.m : ℝ) ^ 5 * (D.d : ℝ) ^ 2 * transportEnvelope D ε := by
      nlinarith [mul_le_mul_of_nonneg_right hcoef hT]
    linarith [h1, hsE, hsmd, hsε, h3]
  have hbase : (1 : ℝ) ≤ ((D.d * D.m * D.k : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos D.hd D.hm) D.hk
  have hmono : (D.k : ℝ) * (D.m : ℝ) ^ 5 * (D.d : ℝ) ^ 2 ≤
      Real.rpow ((D.d * D.m * D.k : ℕ) : ℝ) (2500000000 * C₀) := by
    have h8 : (D.k : ℝ) * (D.m : ℝ) ^ 5 * (D.d : ℝ) ^ 2 ≤ ((D.d * D.m * D.k : ℕ) : ℝ) ^ 8 := by
      push_cast
      exact (mul_le_mul (mul_le_mul (by simpa using pow_le_pow_right₀ hk1 (by norm_num : 1 ≤ 8))
        (pow_le_pow_right₀ hm1 (by norm_num : 5 ≤ 8)) (by positivity) (by positivity))
        (pow_le_pow_right₀ hd1 (by norm_num : 2 ≤ 8)) (by positivity) (by positivity)).trans_eq (by ring)
    exact h8.trans (by rw [Real.rpow_eq_pow, ← Real.rpow_natCast _ 8]; exact Real.rpow_le_rpow_of_exponent_le hbase (by push_cast; linarith))
  change _ ≤ 2500000000 * C₀ * Real.rpow ((D.d * D.m * D.k : ℕ) : ℝ) (2500000000 * C₀) * transportEnvelope D ε
  calc _ ≤ C₀ * (D.k : ℝ) * (2500000000 * (D.m : ℝ) ^ 5 * (D.d : ℝ) ^ 2 * transportEnvelope D ε) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = 2500000000 * C₀ * ((D.k : ℝ) * (D.m : ℝ) ^ 5 * (D.d : ℝ) ^ 2) * transportEnvelope D ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by linarith)) hT

theorem one_le_deltaLd_of_one_le_error {a b ε : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hε : 1 ≤ ε) {q m d k : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    1 ≤ deltaLd a b ε q m d k := by
  have hbase : (1 : ℝ) ≤ ((d * m * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hd hm) hk
  have hX : 1 ≤ ((d * m * k : ℕ) : ℝ) ^ a := Real.one_le_rpow hbase (by linarith)
  have hY : 1 ≤ ε ^ b := Real.one_le_rpow hε hb
  unfold deltaLd; simp only [Real.rpow_eq_pow]
  have hsum : 1 ≤ ε ^ b + (q : ℝ) ^ (-b) + (2 : ℝ) ^ (-(b * ((m * d : ℕ) : ℝ))) := by
    linarith [Real.rpow_nonneg (Nat.cast_nonneg q) (-b), Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(b * ((m * d : ℕ) : ℝ)))]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hX) hsum

theorem consistencyDefect_heteroKron_le_one {X α ιA ιB : Type*}
    [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (μ : Distribution X) (hμ : μ.IsProbability)
    (A : X → Quantum.Measurement α ιA) (B : X → Quantum.Measurement α ιB)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (hψ : ‖ψ‖ = 1) :
    consistencyDefect μ (fun x a => heteroKron ((A x).effect a) 1)
        (fun x a => heteroKron 1 ((B x).effect a)) ψ ≤ 1 := by
  have hEq := DistanceCalculus.consistencyDefect_eq_one_sub_overlap μ
    (fun x => DistanceCalculus.leftPlacedMeasurement (A x))
    (fun x => DistanceCalculus.rightPlacedMeasurement (B x)) ψ hμ hψ
  simp only [DistanceCalculus.leftPlacedMeasurement, DistanceCalculus.rightPlacedMeasurement,
    Quantum.Measurement.ofSumEqOne] at hEq
  rw [hEq, sub_le_self_iff]
  refine avgOver_nonneg μ _ fun x => Finset.sum_nonneg fun a _ => ?_
  rw [show heteroKron ((A x).effect a) (1 : Op ιB) * heteroKron (1 : Op ιA) ((B x).effect a) =
      heteroKron ((A x).effect a) ((B x).effect a) by rw [heteroKron_mul, mul_one, one_mul]]
  exact DistanceCalculus.stateQForm_nonneg ψ (kronecker_nonneg ((A x).pos a) ((B x).pos a))

end MIPStarRE.QPBT
