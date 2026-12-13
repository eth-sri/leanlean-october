module
public import LaterPairs.NativeSharpRows78
public import LaterPairs.Native.ExponentPairAProcess
public import MathCollab.Density.Stronger.NativeDensity
public import MathCollab.Density.WeylInput
public import GuthMaynard.NativeSource.GuthMaynard.SecondDerivative

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Real Complex MeasureTheory Set Filter Finset
open scoped BigOperators Topology

namespace Montgomery.WrittenDensity
open MathCollab.Density MathCollab.Density.Stronger
open Montgomery.RationalMoment Montgomery.RationalMoment.RightDetector
open Montgomery.RationalMoment.RightDetector.Physical
open TaoTrudgianYang2025

private lemma sharpCountWindow_affine {σ P Q C : ℝ}
    (hσlo : 4/5 ≤ σ) (hσhi : σ < 1) (hd : 0 < Q*σ - C)
    (halo : 1/2 ≤ P/(Q*σ - C)) (hahi : P/(Q*σ - C) < 2/3)
    (hm : ∀ (j : Fin 3) (i : Fin 5),
      0 ≤ (2 - gmTraceB j - gmTraceG j - gmTraceD j * gmEnergyR i) * (3 * P * (1 - σ)) -
          (gmTraceA j + gmTraceD j * gmEnergyV i) * (Q * σ - C) +
          ((4 - 2 * gmTraceB j - gmTraceD j * gmEnergyW i) * σ - 3 + gmTraceB j -
            gmTraceD j * gmEnergyU i) * P) :
    SharpCountWindow σ (P / (Q * σ - C)) := by
  refine ⟨hσlo, hσhi, halo, hahi, ?_⟩
  intro x hxa j i
  have h0 : 0 ≤ gmTraceEnergyMargin σ (P / (Q * σ - C)) (P / (Q * σ - C)) j i := by
    have he := gmTraceEnergyMargin_affine_length σ P Q C 1 hd.ne' j i
    simp only [one_mul] at he
    rw [he]
    exact div_nonneg (by simpa [mul_assoc, mul_left_comm, mul_comm] using hm j i) hd.le
  exact h0.trans (gmTraceEnergyMargin_mono_length hσlo hxa j i)

/-- P30 on [7/8, 23/26] directly from `density_of_pair_sharp_window` and `BTTY1` (no OAI). -/
theorem density_p30_right {σ ε : ℝ} (hlo : 7/8 ≤ σ) (hhi : σ ≤ 23/26) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T : ℝ) ≤ C * T ^ ((24 + -24 * σ) / (-11 + 30 * σ) + ε) := by
  have hd : 0 < 30 * σ - 11 := by linarith
  have hw : PhysicalDetectorWindow σ (8 / (30 * σ - 11)) := by
    refine ⟨by linarith, by linarith, (le_div_iff₀ hd).mpr (by linarith),
      (div_lt_iff₀ hd).mpr (by linarith), ?_⟩
    rw [show 3 * (8 / (30 * σ - 11)) / 4 * (σ - 1 / 2) =
      (6 * (σ - 1 / 2)) / (30 * σ - 11) by field_simp; ring]
    exact (lt_div_iff₀ hd).mpr (by linarith)
  have hc : SharpCountWindow σ (8 / (30 * σ - 11)) := by
    apply sharpCountWindow_affine (by linarith) (by linarith) hd
      ((le_div_iff₀ hd).mpr (by linarith)) ((div_lt_iff₀ hd).mpr (by linarith))
    intro j i
    fin_cases j <;> fin_cases i <;>
      norm_num [gmTraceA, gmTraceB, gmTraceG, gmTraceD, gmEnergyU, gmEnergyV, gmEnergyW, gmEnergyR] <;>
      linarith
  have h1 : 1 - 6 * (3 * (8 / (30 * σ - 11)) / 4 * (σ - 1 / 2)) ≤
      3 * (8 / (30 * σ - 11)) * (1 - σ) := by
    have : (1 - 6 * (3 * (8 / (30 * σ - 11)) / 4 * (σ - 1 / 2))) * (30 * σ - 11) ≤
        (3 * (8 / (30 * σ - 11)) * (1 - σ)) * (30 * σ - 11) := by
      field_simp [hd.ne']; linarith
    exact le_of_mul_le_mul_right this hd
  have h2 : 1 + (365/641 : ℝ)/(178/641) - (4 + (2 + 4*(365/641))/(178/641)) *
      (3 * (8 / (30 * σ - 11)) / 4 * (σ - 1 / 2)) ≤
      3 * (8 / (30 * σ - 11)) * (1 - σ) := by
    have : (1 + (365/641 : ℝ)/(178/641) - (4 + (2 + 4*(365/641))/(178/641)) *
        (3 * (8 / (30 * σ - 11)) / 4 * (σ - 1 / 2))) * (30 * σ - 11) ≤
        (3 * (8 / (30 * σ - 11)) * (1 - σ)) * (30 * σ - 11) := by
      field_simp [hd.ne']; linarith
    exact le_of_mul_le_mul_right this hd
  have h := density_of_pair_sharp_window exponentPair_BTTY1 (by norm_num) hw hc h1 h2 hε
  convert h using 4
  field_simp [hd.ne']
  ring

/-- P31 on [23/26, 1] directly from `density_of_pair_sharp_window` and `BTTY1` (no OAI). -/
theorem density_p31_full {σ ε : ℝ} (hlo : 23/26 ≤ σ) (_hhi : σ ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T : ℝ) ≤ C * T ^ ((6 + -6 * σ) / (3 + σ) + ε) := by
  by_cases h1 : σ < 1
  · have hd : 0 < 1 * σ - (-3) := by linarith
    have hd' : 0 < σ + 3 := by linarith
    have hEq : 2 / (1 * σ - (-3)) = 2 / (σ + 3) := by ring
    have hw : PhysicalDetectorWindow σ (2 / (1 * σ - (-3))) := by
      refine ⟨by linarith, h1, (le_div_iff₀ hd).mpr (by linarith),
        (div_lt_iff₀ hd).mpr (by linarith), ?_⟩
      rw [hEq, show 3 * (2 / (σ + 3)) / 4 * (σ - 1 / 2) =
        (3 * (σ - 1 / 2)) / (2 * (σ + 3)) by field_simp [hd'.ne']; ring]
      exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have hc : SharpCountWindow σ (2 / (1 * σ - (-3))) := by
      apply sharpCountWindow_affine (by linarith) h1 hd
        ((le_div_iff₀ hd).mpr (by linarith)) ((div_lt_iff₀ hd).mpr (by linarith))
      intro j i
      fin_cases j <;> fin_cases i <;>
        norm_num [gmTraceA, gmTraceB, gmTraceG, gmTraceD, gmEnergyU, gmEnergyV, gmEnergyW, gmEnergyR] <;>
        linarith
    have hf : 1 - 6 * (3 * (2 / (1 * σ - (-3))) / 4 * (σ - 1 / 2)) ≤
        3 * (2 / (1 * σ - (-3))) * (1 - σ) := by
      rw [hEq]
      have : (1 - 6 * (3 * (2 / (σ + 3)) / 4 * (σ - 1 / 2))) * (σ + 3) ≤
          (3 * (2 / (σ + 3)) * (1 - σ)) * (σ + 3) := by
        field_simp [hd'.ne']; linarith
      exact le_of_mul_le_mul_right this hd'
    have hs : 1 + (365/641 : ℝ)/(178/641) - (4 + (2 + 4*(365/641))/(178/641)) *
        (3 * (2 / (1 * σ - (-3))) / 4 * (σ - 1 / 2)) ≤
        3 * (2 / (1 * σ - (-3))) * (1 - σ) := by
      rw [hEq]
      have : (1 + (365/641 : ℝ)/(178/641) - (4 + (2 + 4*(365/641))/(178/641)) *
          (3 * (2 / (σ + 3)) / 4 * (σ - 1 / 2))) * (σ + 3) ≤
          (3 * (2 / (σ + 3)) * (1 - σ)) * (σ + 3) := by
        field_simp [hd'.ne']; linarith
      exact le_of_mul_le_mul_right this hd'
    have h := density_of_pair_sharp_window exponentPair_BTTY1 (by norm_num) hw hc hf hs hε
    have hexp : 3 * (2 / (1 * σ - (-3))) * (1 - σ) + ε = (6 + -6 * σ) / (3 + σ) + ε := by
      rw [hEq]; field_simp [hd'.ne']; ring
    simpa only [hexp] using h
  · refine ⟨1, by norm_num, fun T hT => ?_⟩
    rw [zetaDensityCount_eq_zero_of_one_le (not_lt.mp h1), Nat.cast_zero, one_mul]
    positivity

end Montgomery.WrittenDensity

namespace Montgomery.WrittenDensity
open Expdb GuthMaynard.NativeMoment TaoTrudgianYang2025

private lemma abel_sum_antitone {a b : ℕ} {w : ℕ → ℝ} {z : ℕ → ℂ} {B : ℝ}
    (hab : a ≤ b) (hB : 0 ≤ B)
    (hw0 : ∀ n ∈ Finset.Icc a b, 0 ≤ w n)
    (hwA : ∀ n ∈ Finset.Icc a b, ∀ m ∈ Finset.Icc a b, n ≤ m → w m ≤ w n)
    (hS : ∀ m ∈ Finset.Icc a b, ‖∑ n ∈ Finset.Icc a m, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc a b, (w n : ℂ) * z n‖ ≤ w a * B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  let S : ℕ → ℂ := fun m => ∑ n ∈ Finset.Icc a m, z n
  have hid : ∀ k ≤ d, ∑ n ∈ Finset.Icc a (a + k), (w n : ℂ) * z n =
      (w (a + k) : ℂ) * S (a + k) +
        ∑ j ∈ Finset.range k, ((w (a + j) - w (a + j + 1) : ℝ) : ℂ) * S (a + j) := by
    intro k hk
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have hIcc : Finset.Icc a (a + (k + 1)) = insert (a + k + 1) (Finset.Icc a (a + k)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : a + k + 1 ∉ Finset.Icc a (a + k) := by simp
      rw [hIcc, Finset.sum_insert hnot, ih (by omega), Finset.sum_range_succ]
      have hSsucc : S (a + (k + 1)) = z (a + k + 1) + S (a + k) := by
        dsimp only [S]
        rw [hIcc, Finset.sum_insert hnot]
      rw [hSsucc, show a + (k + 1) = a + k + 1 by omega]
      push_cast
      ring
  rw [hid d le_rfl]
  have hnorm : ‖(w (a + d) : ℂ) * S (a + d) +
      ∑ j ∈ Finset.range d, ((w (a + j) - w (a + j + 1) : ℝ) : ℂ) * S (a + j)‖ ≤
      w (a + d) * B + ∑ j ∈ Finset.range d, (w (a + j) - w (a + j + 1)) * B := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw0 _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))]
      exact mul_le_mul_of_nonneg_left (hS _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
        (hw0 _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hjlt : j < d := Finset.mem_range.mp hj
      have hdiff : 0 ≤ w (a + j) - w (a + j + 1) := sub_nonneg.mpr <|
        hwA (a + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (a + j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff]
      exact mul_le_mul_of_nonneg_left (hS _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hdiff
  have htele : ∀ k : ℕ, w (a + k) + ∑ j ∈ Finset.range k, (w (a + j) - w (a + j + 1)) = w a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, show a + (k + 1) = a + k + 1 by omega]; linarith
  calc _ ≤ w (a + d) * B + ∑ j ∈ Finset.range d, (w (a + j) - w (a + j + 1)) * B := hnorm
    _ = (w (a + d) + ∑ j ∈ Finset.range d, (w (a + j) - w (a + j + 1))) * B := by
      rw [← Finset.sum_mul, add_mul]
    _ = w a * B := by rw [htele d]

private lemma isApproxModelPhase_log (P : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IsApproximateModelPhaseFunction Real.log 1 P δ := by
  refine ⟨?_, ?_⟩
  · exact Real.contDiffOn_log.mono fun u hu => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)
  · intro p _ u
    simp only [modelPhaseErrorAt, iteratedDerivWithin_log_eq_rpow_neg_one, sub_self, norm_zero]
    exact hδ.le

private lemma norm_dirichlet_dyadic_eq_expSum {T M : ℝ} (hM : 0 < M) (a b : ℕ)
    (ha : 1 ≤ a) :
    ‖∑ n ∈ Finset.Icc a b, (n : ℂ) ^ (-(2 * Real.pi * T : ℂ) * I)‖ =
      ‖exponentialSumAt Real.log T M a b‖ := by
  have hconj : (∑ n ∈ Finset.Icc a b, (n : ℂ) ^ (-(2 * Real.pi * T : ℂ) * I)) =
      starRingEnd ℂ (Complex.exp ((2 * Real.pi * T * Real.log M : ℝ) * I) *
        exponentialSumAt Real.log T M a b) := by
    rw [exponentialSumAt, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 1 ≤ n := ha.trans (Finset.mem_Icc.mp hn).1
    have hnPos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [oscillatory, Real.fourierChar_apply, ← Complex.exp_add, ← Complex.exp_conj]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by omega : n ≠ 0))]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hnPos.le]
    congr 1
    simp only [map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [Real.log_div hnPos.ne' hM.ne']
    push_cast
    ring
  rw [hconj, RCLike.norm_conj, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_dirichlet_dyadic_le_expPair {k l ε : ℝ}
    (hpair : ExponentPair k l) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T M : ℝ) (a b : ℕ),
      C ≤ T → 1 ≤ M → M ≤ T → M ≤ (a : ℝ) → (b : ℝ) ≤ 2 * M →
      ‖∑ n ∈ Finset.Icc a b, (n : ℂ) ^ (-(2 * Real.pi * T : ℂ) * I)‖ ≤
        C * T ^ (k + ε) * M ^ (l - k) := by
  obtain ⟨δ, hδ, P, _hP, C, hC, hbound⟩ :=
    (isExponentPairEstimate_iff_nonAsymptotic.mp hpair.2) ε hε 1 zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro T M a b hCT hM1 hMT hMa hbM
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hTpos : 0 < T := lt_of_lt_of_le hMpos hMT
  have ha1 : 1 ≤ a := by
    have : (1 : ℝ) ≤ (a : ℝ) := hM1.trans hMa
    exact_mod_cast this
  rw [norm_dirichlet_dyadic_eq_expSum hMpos a b ha1]
  have hb := hbound T M Real.log a b
    ⟨hCT, hM1, hMT, isApproxModelPhase_log P hδ, hMa, hbM⟩
  refine hb.trans_eq ?_
  rw [Real.div_rpow hTpos.le hMpos.le, div_eq_mul_inv, ← Real.rpow_neg hMpos.le]
  calc
    C * (T ^ (k + ε) * M ^ (-(k + ε))) * M ^ (l + ε) =
        C * T ^ (k + ε) * (M ^ (-(k + ε)) * M ^ (l + ε)) := by ring
    _ = C * T ^ (k + ε) * M ^ (l - k) := by
      rw [← Real.rpow_add hMpos]
      congr 2; ring

private lemma log_second_diff_bounds {x : ℝ} (hx : 1 ≤ x) :
    1 / (2 * (x + 2) ^ 2) ≤ (2 * Real.log (x + 1) - Real.log (x + 2) - Real.log x) ∧
      (2 * Real.log (x + 1) - Real.log (x + 2) - Real.log x) ≤ 1 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hx2 : 0 < x + 2 := by linarith
  have hu0 : 0 < 1 / (x * (x + 2)) := by positivity
  have hid : 2 * Real.log (x + 1) - Real.log (x + 2) - Real.log x =
      Real.log (1 + 1 / (x * (x + 2))) := by
    rw [show 1 + 1 / (x * (x + 2)) = (x + 1) ^ 2 / (x * (x + 2)) by field_simp; ring]
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hx0.ne' hx2.ne']
    push_cast; ring
  rw [hid]
  constructor
  · have hlow := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / (x * (x + 2)) by positivity)
    have hstep : 1 / (2 * (x + 2) ^ 2) ≤ 1 - (1 + 1 / (x * (x + 2)))⁻¹ := by
      have heq : 1 - (1 + 1 / (x * (x + 2)))⁻¹ = 1 / (x * (x + 2) + 1) := by
        field_simp; ring
      rw [heq]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    exact hstep.trans hlow
  · have hup := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (x * (x + 2)) by positivity)
    have hstep : 1 / (x * (x + 2)) ≤ 1 / x ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith

private lemma norm_dirichlet_dyadic_tail_le_vdc {t : ℝ} {M a b : ℕ}
    (ht : 2 ≤ t) (hM1 : 1 ≤ M) (hMlo : t / (2 * Real.pi) ≤ (M : ℝ))
    (hMhi : (M : ℝ) ≤ 6 * t) (hab : a ≤ b) (hMa : M ≤ a) (hbM : b ≤ 2 * M) :
    ‖∑ n ∈ Finset.Icc a b, (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤ 5000 * Real.sqrt t := by
  have ht0 : 0 < t := by linarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let N : ℕ := b - a
  let f : ℕ → ℝ := fun j => -t * Real.log ((a + j : ℕ) : ℝ)
  have hsum : (∑ n ∈ Finset.Icc a b, (n : ℂ) ^ (-(t : ℂ) * I)) =
      ∑ j ∈ Finset.range (N + 1), unitaryPhase (f j) := by
    rw [sum_Icc_eq_shifted_range _ a b hab]
    apply Finset.sum_congr rfl
    intro j _
    have haj : 0 < a + j := by omega
    have hajR : (0 : ℝ) < ((a + j : ℕ) : ℝ) := by exact_mod_cast haj
    rw [unitaryPhase, Complex.cpow_def_of_ne_zero (by exact_mod_cast haj.ne'),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hajR.le]
    dsimp only [f]
    congr 1; push_cast; ring
  rw [hsum]
  let lam : ℝ := t / (2 * ((2 * M + 2 : ℕ) : ℝ) ^ 2)
  let Lam : ℝ := t / (M : ℝ) ^ 2
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hlower : ∀ j, j < N → lam ≤ (f (j + 2) - f (j + 1)) - (f (j + 1) - f j) := by
    intro j hj
    have hx : (1 : ℝ) ≤ ((a + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a + j)
    have hbd := (log_second_diff_bounds hx).1
    have hdiff : (f (j + 2) - f (j + 1)) - (f (j + 1) - f j) =
        t * (2 * Real.log (((a + j : ℕ) : ℝ) + 1) -
          Real.log (((a + j : ℕ) : ℝ) + 2) - Real.log ((a + j : ℕ) : ℝ)) := by
      dsimp only [f]
      have h1 : ((a + (j + 1) : ℕ) : ℝ) = ((a + j : ℕ) : ℝ) + 1 := by push_cast; ring
      have h2 : ((a + (j + 2) : ℕ) : ℝ) = ((a + j : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [h1, h2]; ring
    rw [hdiff]
    have hle : ((a + j : ℕ) : ℝ) + 2 ≤ ((2 * M + 2 : ℕ) : ℝ) := by
      have : a + j + 2 ≤ 2 * M + 2 := by omega
      have hcast : ((a + j + 2 : ℕ) : ℝ) ≤ ((2 * M + 2 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast ⊢; linarith
    have hinv : 1 / (2 * ((2 * M + 2 : ℕ) : ℝ) ^ 2) ≤ 1 / (2 * (((a + j : ℕ) : ℝ) + 2) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    dsimp only [lam]
    rw [show t / (2 * ((2 * M + 2 : ℕ) : ℝ) ^ 2) = t * (1 / (2 * ((2 * M + 2 : ℕ) : ℝ) ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_left (hinv.trans hbd) ht0.le
  have hupper : ∀ j, j < N → (f (j + 2) - f (j + 1)) - (f (j + 1) - f j) ≤ Lam := by
    intro j hj
    have hx : (1 : ℝ) ≤ ((a + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a + j)
    have hbd := (log_second_diff_bounds hx).2
    have hdiff : (f (j + 2) - f (j + 1)) - (f (j + 1) - f j) =
        t * (2 * Real.log (((a + j : ℕ) : ℝ) + 1) -
          Real.log (((a + j : ℕ) : ℝ) + 2) - Real.log ((a + j : ℕ) : ℝ)) := by
      dsimp only [f]
      have h1 : ((a + (j + 1) : ℕ) : ℝ) = ((a + j : ℕ) : ℝ) + 1 := by push_cast; ring
      have h2 : ((a + (j + 2) : ℕ) : ℝ) = ((a + j : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [h1, h2]; ring
    rw [hdiff]
    have hMle : (M : ℝ) ≤ ((a + j : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ a + j)
    have hinv : 1 / ((a + j : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    dsimp only [Lam]
    rw [show t / (M : ℝ) ^ 2 = t * (1 / (M : ℝ) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (hbd.trans hinv) ht0.le
  have hvdc := vanDerCorput_B_process f N lam Lam hlam hlower hupper
  have hNle : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : b - a ≤ M)
  have hF1 : (N : ℝ) * Lam / (2 * Real.pi) + 2 ≤ 3 := by
    have h1 : (N : ℝ) * Lam ≤ t / (M : ℝ) := by
      dsimp only [Lam]
      calc (N : ℝ) * (t / (M : ℝ) ^ 2) ≤ (M : ℝ) * (t / (M : ℝ) ^ 2) := by gcongr
        _ = t / (M : ℝ) := by field_simp
    have h2 : t / (M : ℝ) ≤ 2 * Real.pi := by
      rw [div_le_iff₀ hMpos]
      have := (div_le_iff₀ Real.two_pi_pos).mp hMlo
      linarith
    have h3 : (N : ℝ) * Lam / (2 * Real.pi) ≤ 1 :=
      (div_le_one Real.two_pi_pos).mpr (h1.trans h2)
    linarith
  have hsqrt_t : 1 ≤ Real.sqrt t := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have h2M2 : ((2 * M + 2 : ℕ) : ℝ) ≤ 14 * t := by
    push_cast; linarith
  have hinv_sqrt : 1 / Real.sqrt lam ≤ 20 * Real.sqrt t := by
    have hlam_eq : Real.sqrt lam = Real.sqrt t / (Real.sqrt 2 * ((2 * M + 2 : ℕ) : ℝ)) := by
      dsimp only [lam]
      rw [Real.sqrt_div ht0.le, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((2 * M + 2 : ℕ) : ℝ))]
    rw [hlam_eq, one_div_div]
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hmul : Real.sqrt 2 * ((2 * M + 2 : ℕ) : ℝ) ≤ 21 * t := by nlinarith
    -- Actually 14 * 1.42 = 19.88 < 20! Let's use 21 * sqrt t or sqrt 2 <= 10/7:
    have hsq2' : Real.sqrt 2 ≤ 10 / 7 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hmul' : Real.sqrt 2 * ((2 * M + 2 : ℕ) : ℝ) ≤ 20 * t := by nlinarith
    rw [div_le_iff₀ (Real.sqrt_pos.mpr ht0)]
    calc Real.sqrt 2 * ((2 * M + 2 : ℕ) : ℝ) ≤ 20 * t := hmul'
      _ = 20 * Real.sqrt t * Real.sqrt t := by rw [mul_assoc, Real.mul_self_sqrt ht0.le]
  have hF2 : 2 * Real.pi / Real.sqrt lam + 2 * (Real.sqrt lam / lam + 1) ≤ 210 * Real.sqrt t := by
    have hrat : Real.sqrt lam / lam = 1 / Real.sqrt lam := by
      field_simp [Real.sqrt_ne_zero'.mpr hlam]
      exact Real.sq_sqrt hlam.le
    rw [hrat]
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hinv_nn : 0 ≤ 1 / Real.sqrt lam := by positivity
    have h1 : 2 * Real.pi / Real.sqrt lam = 2 * Real.pi * (1 / Real.sqrt lam) := by ring
    rw [h1]
    have h2pi : 2 * Real.pi * (1 / Real.sqrt lam) ≤ 8 * (1 / Real.sqrt lam) :=
      mul_le_mul_of_nonneg_right (by linarith) hinv_nn
    linarith
  have hF2pos : 0 ≤ 2 * Real.pi / Real.sqrt lam + 2 * (Real.sqrt lam / lam + 1) := by positivity
  calc ‖∑ j ∈ Finset.range (N + 1), unitaryPhase (f j)‖
      ≤ ((N : ℝ) * Lam / (2 * Real.pi) + 2) *
          (2 * Real.pi / Real.sqrt lam + 2 * (Real.sqrt lam / lam + 1)) := hvdc
    _ ≤ 3 * (210 * Real.sqrt t) := mul_le_mul hF1 hF2 hF2pos (by norm_num)
    _ ≤ 5000 * Real.sqrt t := by linarith [Real.sqrt_nonneg t]

/-- Pointwise vertical-line bound for `riemannZeta` from an arbitrary `ExponentPair`. -/
theorem ExponentPair.riemannZeta_bound {k l ε : ℝ}
    (hpair : ExponentPair k l) (hαlo : 1 / 2 ≤ l - k) (hαhi : l - k < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta (((l - k : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ (k + ε) := by
  let α : ℝ := l - k
  have hk0 : 0 ≤ k := hpair.inTriangle.1
  have hα0 : 0 < α := by dsimp [α]; linarith
  obtain ⟨Ce, hCe1, hExp⟩ := norm_dirichlet_dyadic_le_expPair hpair (show 0 < ε / 2 by positivity)
  let T₀ : ℝ := max (2 * Real.pi * Ce) 16
  have hT₀ : 16 ≤ T₀ := le_max_right _ _
  -- Step 1: Bound for t ≥ T₀
  have hpos_bound : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, T₀ ≤ t →
      ‖riemannZeta ((α : ℂ) + (t : ℂ) * I)‖ ≤ C₁ * (1 + t) ^ (k + ε) := by
    let C₁ : ℝ := 100000 * Ce * (1 + 2 / ε)
    refine ⟨C₁, by dsimp [C₁]; positivity, ?_⟩
    intro t ht
    have ht16 : 16 ≤ t := hT₀.trans ht
    have ht0 : 0 < t := by linarith
    have ht1 : 1 ≤ t := by linarith
    let s : ℂ := (α : ℂ) + (t : ℂ) * I
    have hs1 : s ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp [s] at this; linarith
    have hsre : s.re = α := by simp [s]
    let K : ℕ := ⌈t ^ (4 / 3 : ℝ)⌉₊
    have hK_ge : t ^ (4 / 3 : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
    have hKpos : 1 ≤ K := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos ht0 _)
    have hKRpos : (0 : ℝ) < K := by exact_mod_cast hKpos
    have hK_le_2t : (K : ℝ) ≤ 2 * t ^ (4 / 3 : ℝ) := by
      have h1 : (1 : ℝ) ≤ t ^ (4 / 3 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
      have h2 : (K : ℝ) < t ^ (4 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hEM := MathCollab.Density.riemannZeta_eulerMaclaurin_truncation (s := s) (by rw [hsre]; linarith) hs1 hKpos
    have hErr : ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-s)) -
        (K : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 2 := by
      refine hEM.trans ?_
      rw [hsre]
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos
      have hKneg : (K : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK1 (by linarith)
      have hs_bd : ‖s‖ ≤ 2 * t := by
        calc ‖s‖ ≤ ‖(α : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
          _ = α + t := by simp [abs_of_pos (by linarith : 0 < α), abs_of_pos ht0]
          _ ≤ 2 * t := by linarith
      have hs1_bd : ‖s + 1‖ ≤ 2 * t := by
        have h1 : ‖s‖ ≤ α + t := by
          calc ‖s‖ ≤ ‖(α : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
            _ = α + t := by simp [abs_of_pos (by linarith : 0 < α), abs_of_pos ht0]
        calc ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 2 * t := by simp; linarith
      have hKpow : (K : ℝ) ^ (-α - 1) ≤ t ^ (-(2 : ℝ)) := by
        calc (K : ℝ) ^ (-α - 1)
            ≤ (K : ℝ) ^ (-(3 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
          _ ≤ (t ^ (4 / 3 : ℝ)) ^ (-(3 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht0 _) hK_ge (by norm_num)
          _ = t ^ (-(2 : ℝ)) := by rw [← Real.rpow_mul ht0.le]; norm_num
      have hprod : ‖s‖ * ‖s + 1‖ * (K : ℝ) ^ (-α - 1) ≤ 4 := by
        calc ‖s‖ * ‖s + 1‖ * (K : ℝ) ^ (-α - 1)
            ≤ (2 * t) * (2 * t) * t ^ (-(2 : ℝ)) := by gcongr
          _ = 4 * (t ^ (2 : ℝ) * t ^ (-(2 : ℝ))) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          _ = 4 := by rw [← Real.rpow_add ht0]; norm_num
      have hden12 : (12 : ℝ) ≤ 8 * (α + 1) := by linarith
      have hsec : ‖s‖ * ‖s + 1‖ / (8 * (α + 1)) * (K : ℝ) ^ (-α - 1) ≤ 1 := by
        rw [show ‖s‖ * ‖s + 1‖ / (8 * (α + 1)) * (K : ℝ) ^ (-α - 1) =
          (‖s‖ * ‖s + 1‖ * (K : ℝ) ^ (-α - 1)) / (8 * (α + 1)) by ring]
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have hpole : ‖(K : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 2 := by
      rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hKRpos]
      simp only [sub_re, one_re, hsre]
      have hden : t ≤ ‖s - 1‖ := by
        calc t = |(s - 1).im| := by simp [s, abs_of_pos ht0]
          _ ≤ ‖s - 1‖ := abs_im_le_norm _
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos
      have hnum : (K : ℝ) ^ (1 - α) ≤ 2 * t := by
        calc (K : ℝ) ^ (1 - α)
            ≤ (K : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
          _ ≤ (2 * t ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hKRpos.le hK_le_2t (by norm_num)
          _ = 2 ^ (1 / 2 : ℝ) * t ^ (2 / 3 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht0.le]; norm_num
          _ ≤ 2 * t := by
              have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
                simpa only [Real.rpow_one] using
                  Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
              have ht23 : t ^ (2 / 3 : ℝ) ≤ t := by
                simpa only [Real.rpow_one] using
                  Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
              exact mul_le_mul h2 ht23 (by positivity) (by norm_num)
      rw [div_le_iff₀ (lt_of_lt_of_le ht0 hden)]; nlinarith
    let J : ℕ := Nat.log 2 K
    have hK_le : K < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
    have hpart : ∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-s) =
        ∑ j ∈ Finset.range (J + 1),
          ∑ n ∈ Finset.Icc (2 ^ j) (min (2 ^ (j + 1) - 1) K), (n : ℂ) ^ (-s) := by
      have hdisj : ∀ j₁ ∈ Finset.range (J + 1), ∀ j₂ ∈ Finset.range (J + 1), j₁ ≠ j₂ →
          Disjoint (Finset.Icc (2 ^ j₁) (min (2 ^ (j₁ + 1) - 1) K))
                   (Finset.Icc (2 ^ j₂) (min (2 ^ (j₂ + 1) - 1) K)) := by
        intro j₁ _ j₂ _ hne
        rw [Finset.disjoint_left]
        intro n hn₁ hn₂
        have h1 := Finset.mem_Icc.mp hn₁
        have h2 := Finset.mem_Icc.mp hn₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt
          have : 1 ≤ 2 ^ (j₁ + 1) := Nat.one_le_pow _ 2 (by norm_num)
          omega
        · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) hgt
          have : 1 ≤ 2 ^ (j₂ + 1) := Nat.one_le_pow _ 2 (by norm_num)
          omega
      have hunion : (Finset.range (J + 1)).biUnion
          (fun j => Finset.Icc (2 ^ j) (min (2 ^ (j + 1) - 1) K)) = Finset.Icc 1 K := by
        ext n
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨j, _, hlo, hhi⟩
          have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          omega
        · rintro ⟨hn1, hnK⟩
          refine ⟨Nat.log 2 n, Nat.lt_succ_of_le (Nat.log_mono_right hnK),
            Nat.pow_log_le_self 2 (by omega), le_min ?_ hnK⟩
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
          omega
      rw [← Finset.sum_biUnion hdisj, hunion]
    -- Bound each dyadic block j ≤ J:
    have hblock : ∀ j ∈ Finset.range (J + 1),
        ‖∑ n ∈ Finset.Icc (2 ^ j) (min (2 ^ (j + 1) - 1) K), (n : ℂ) ^ (-s)‖ ≤
          15000 * Ce * t ^ (k + ε / 2) := by
      intro j hj
      let M : ℕ := 2 ^ j
      let B : ℕ := min (2 ^ (j + 1) - 1) K
      have hM1 : 1 ≤ M := Nat.one_le_pow j 2 (by norm_num)
      have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have hMK : M ≤ K := by
        have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (Nat.pow_le_pow_right (by norm_num) hjJ).trans (Nat.pow_log_le_self 2 (by omega))
      have hMB : M ≤ B := le_min (by
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
        omega) hMK
      have hB2M : B ≤ 2 * M := by
        calc B ≤ 2 ^ (j + 1) - 1 := min_le_left _ _
          _ ≤ 2 * M := by dsimp [M]; rw [pow_succ]; omega
      have hsplit : ∑ n ∈ Finset.Icc M B, (n : ℂ) ^ (-s) =
          ∑ n ∈ Finset.Icc M B, (((n : ℝ) ^ (-α) : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hnPos : 0 < n := lt_of_lt_of_le (by omega : 0 < M) (Finset.mem_Icc.mp hn).1
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast,
          ← Complex.cpow_add _ _ (by exact_mod_cast hnPos.ne')]
        congr 1; dsimp [s]; push_cast; ring
      rw [hsplit]
      by_cases hMle : (M : ℝ) ≤ t / (2 * Real.pi)
      · -- Use ExponentPair!
        let T' : ℝ := t / (2 * Real.pi)
        have hCT' : Ce ≤ T' := by
          dsimp [T']
          rw [le_div_iff₀ Real.two_pi_pos]
          linarith [le_max_left (2 * Real.pi * Ce) 16]
        have hT't : T' ≤ t := by
          dsimp [T']
          rw [div_le_iff₀ Real.two_pi_pos]
          nlinarith [Real.pi_gt_three]
        have habel := abel_sum_antitone (w := fun n => (n : ℝ) ^ (-α))
          (z := fun n => (n : ℂ) ^ (-(t : ℂ) * I))
          (B := Ce * T' ^ (k + ε / 2) * (M : ℝ) ^ α) hMB (by positivity)
          (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
          (fun n hn m hm hnm => Real.rpow_le_rpow_of_nonpos
            (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < M) (Finset.mem_Icc.mp hn).1))
            (by exact_mod_cast hnm) (by linarith))
          (fun m hm => by
            have hm2M : (m : ℝ) ≤ 2 * (M : ℝ) := by
              exact_mod_cast (Finset.mem_Icc.mp hm).2.trans hB2M
            have hT'eq : (2 * Real.pi * T' : ℂ) = (t : ℂ) := by
              dsimp [T']; push_cast; field_simp [Real.pi_ne_zero]
            have hstep := hExp T' (M : ℝ) M m hCT' (by exact_mod_cast hM1) hMle le_rfl hm2M
            simpa only [hT'eq, α] using hstep)
        refine habel.trans ?_
        have hcancel : (M : ℝ) ^ (-α) * (Ce * T' ^ (k + ε / 2) * (M : ℝ) ^ α) =
            Ce * T' ^ (k + ε / 2) := by
          calc _ = Ce * T' ^ (k + ε / 2) * ((M : ℝ) ^ (-α) * (M : ℝ) ^ α) := by ring
            _ = Ce * T' ^ (k + ε / 2) * 1 := by rw [← Real.rpow_add hMpos, neg_add_cancel, Real.rpow_zero]
            _ = Ce * T' ^ (k + ε / 2) := mul_one _
        rw [hcancel]
        have hT'pow : T' ^ (k + ε / 2) ≤ t ^ (k + ε / 2) :=
          Real.rpow_le_rpow (by dsimp [T']; positivity) hT't (by positivity)
        have := mul_le_mul_of_nonneg_left hT'pow (by positivity : 0 ≤ Ce)
        nlinarith [Real.rpow_nonneg ht0.le (k + ε / 2)]
      · -- Use van der Corput for M ≤ 6*t, Kusmin–Landau for M > 6*t!
        push Not at hMle
        by_cases hMhi : (M : ℝ) ≤ 6 * t
        · have habel := abel_sum_antitone (w := fun n => (n : ℝ) ^ (-α))
            (z := fun n => (n : ℂ) ^ (-(t : ℂ) * I))
            (B := 5000 * Real.sqrt t) hMB (by positivity)
            (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
            (fun n hn m hm hnm => Real.rpow_le_rpow_of_nonpos
              (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < M) (Finset.mem_Icc.mp hn).1))
              (by exact_mod_cast hnm) (by linarith))
            (fun m hm => norm_dirichlet_dyadic_tail_le_vdc (by linarith) hM1 hMle.le hMhi
              (Finset.mem_Icc.mp hm).1 le_rfl ((Finset.mem_Icc.mp hm).2.trans hB2M))
          refine habel.trans ?_
          have hMneg : (M : ℝ) ^ (-α) ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (by dsimp [α]; linarith)
          have hMsqrt : (M : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hMle.le (by norm_num)
          have hcancel : (t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * Real.sqrt t = Real.sqrt (2 * Real.pi) := by
            rw [Real.rpow_neg (by positivity), Real.div_rpow ht0.le Real.two_pi_pos.le,
              ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, inv_div]
            field_simp [Real.sqrt_ne_zero'.mpr ht0]
          have hsq2pi : Real.sqrt (2 * Real.pi) ≤ 3 := by
            rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
          have htpow : 1 ≤ t ^ (k + ε / 2) := Real.one_le_rpow ht1 (by positivity)
          have hprod : (M : ℝ) ^ (-α) * (5000 * Real.sqrt t) ≤ 15000 := by
            calc (M : ℝ) ^ (-α) * (5000 * Real.sqrt t)
                ≤ (t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * (5000 * Real.sqrt t) :=
                  mul_le_mul_of_nonneg_right (hMneg.trans hMsqrt) (by positivity)
              _ = 5000 * ((t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * Real.sqrt t) := by ring
              _ = 5000 * Real.sqrt (2 * Real.pi) := by rw [hcancel]
              _ ≤ 15000 := by linarith
          nlinarith [mul_le_mul hCe1 htpow (by norm_num) (by linarith)]
        · push Not at hMhi
          have hM_le_2t : (M : ℝ) ≤ 2 * t ^ (4 / 3 : ℝ) :=
            (by exact_mod_cast hMK : (M : ℝ) ≤ K).trans hK_le_2t
          have habel := abel_sum_antitone (w := fun n => (n : ℝ) ^ (-α))
            (z := fun n => (n : ℂ) ^ (-(t : ℂ) * I))
            (B := 1 + 6 * Real.pi * (M : ℝ) / t) hMB (by positivity)
            (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
            (fun n hn m hm hnm => Real.rpow_le_rpow_of_nonpos
              (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < M) (Finset.mem_Icc.mp hn).1))
              (by exact_mod_cast hnm) (by linarith))
            (fun m hm => by
              have hMm : M ≤ m := (Finset.mem_Icc.mp hm).1
              have hm2M : m ≤ 2 * M := (Finset.mem_Icc.mp hm).2.trans hB2M
              have hIcc : Finset.Icc M m = insert M (Finset.Icc (M + 1) m) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp)]
              have hhead : ‖(M : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
                rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hMpos]; simp
              have htail : ‖∑ n ∈ Finset.Icc (M + 1) m, (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤
                  6 * Real.pi * (M : ℝ) / t := by
                have hcongr : ∑ n ∈ Finset.Icc (M + 1) m, (n : ℂ) ^ (-(t : ℂ) * I) =
                    ∑ i ∈ Finset.range (m - M), unitaryPhase (logarithmicPhase t (M + 1 + i)) := by
                  rw [show Finset.Icc (M + 1) m = Finset.Ico (M + 1) (m + 1) by ext x; simp,
                    Finset.sum_Ico_eq_sum_range, show m + 1 - (M + 1) = m - M by omega]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [← unitaryPhase_logarithmicPhase_eq_cpow t (M + 1 + i) (by omega)]
                  push_cast; rfl
                rw [hcongr]
                exact norm_logarithmicPhase_prefix_le_div M (m - M) t (by omega) (by omega) (by linarith) (by linarith)
              exact (norm_add_le _ _).trans (by linarith))
          refine habel.trans ?_
          have hMneg : (M : ℝ) ^ (-α) ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (by dsimp [α]; linarith)
          have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
          have hMneg1 : (M : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1R (by linarith)
          have hMsqrt : (M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) = (M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add hMpos]; norm_num
          have hMhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * t := by
            calc (M : ℝ) ^ (1 / 2 : ℝ)
                ≤ (2 * t ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hMpos.le hM_le_2t (by norm_num)
              _ = 2 ^ (1 / 2 : ℝ) * t ^ (2 / 3 : ℝ) := by
                  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht0.le]; norm_num
              _ ≤ 2 * t := by
                  have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
                    simpa only [Real.rpow_one] using
                      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
                  have ht23 : t ^ (2 / 3 : ℝ) ≤ t := by
                    simpa only [Real.rpow_one] using
                      Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
                  exact mul_le_mul h2 ht23 (by positivity) (by norm_num)
          have hterm2 : (M : ℝ) ^ (-α) * (6 * Real.pi * (M : ℝ) / t) ≤ 12 * Real.pi := by
            calc (M : ℝ) ^ (-α) * (6 * Real.pi * (M : ℝ) / t)
                ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) * (6 * Real.pi * (M : ℝ) / t) :=
                  mul_le_mul_of_nonneg_right hMneg (by positivity)
              _ = 6 * Real.pi * ((M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ)) / t := by ring
              _ = 6 * Real.pi * (M : ℝ) ^ (1 / 2 : ℝ) / t := by rw [hMsqrt]
              _ ≤ 6 * Real.pi * (2 * t) / t := by gcongr
              _ = 12 * Real.pi := by field_simp [ht0.ne']; ring
          have htpow : 1 ≤ t ^ (k + ε / 2) := Real.one_le_rpow ht1 (by positivity)
          have hprod : (M : ℝ) ^ (-α) * (1 + 6 * Real.pi * (M : ℝ) / t) ≤ 50 := by
            rw [mul_add, mul_one]; linarith [Real.pi_lt_four]
          nlinarith [mul_le_mul hCe1 htpow (by norm_num) (by linarith)]
    -- Sum over j ∈ range (J + 1):
    have hJbound : (J + 1 : ℝ) ≤ 5 * (1 + Real.log t) := by
      have h2J : (2 : ℝ) ^ J ≤ (K : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : K ≠ 0)
      have hlog : (J : ℝ) * Real.log 2 ≤ Real.log (2 * t ^ (4 / 3 : ℝ)) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (h2J.trans hK_le_2t)
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos ht0 _).ne', Real.log_rpow ht0] at hlog
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht1
      have hJhalf : (J : ℝ) * (1 / 2) ≤ (J : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg J)
      linarith
    have hlogpow : Real.log t ≤ t ^ (ε / 2) / (ε / 2) :=
      Real.log_le_rpow_div ht0.le (by positivity)
    have htpow_eps : 1 ≤ t ^ (ε / 2) := Real.one_le_rpow ht1 (by positivity)
    have hJpow : (J + 1 : ℝ) ≤ 5 * (1 + 2 / ε) * t ^ (ε / 2) := by
      have hdiv : t ^ (ε / 2) / (ε / 2) = (2 / ε) * t ^ (ε / 2) := by ring
      rw [hdiv] at hlogpow
      nlinarith
    have hsum_bound : ‖∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-s)‖ ≤
        75000 * Ce * (1 + 2 / ε) * t ^ (k + ε) := by
      rw [hpart]
      calc ‖∑ j ∈ Finset.range (J + 1),
            ∑ n ∈ Finset.Icc (2 ^ j) (min (2 ^ (j + 1) - 1) K), (n : ℂ) ^ (-s)‖
          ≤ ∑ j ∈ Finset.range (J + 1),
            ‖∑ n ∈ Finset.Icc (2 ^ j) (min (2 ^ (j + 1) - 1) K), (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (J + 1), (15000 * Ce * t ^ (k + ε / 2)) := Finset.sum_le_sum hblock
        _ = (J + 1 : ℝ) * (15000 * Ce * t ^ (k + ε / 2)) := by simp
        _ ≤ (5 * (1 + 2 / ε) * t ^ (ε / 2)) * (15000 * Ce * t ^ (k + ε / 2)) :=
            mul_le_mul_of_nonneg_right hJpow (by positivity)
        _ = 75000 * Ce * (1 + 2 / ε) * (t ^ (k + ε / 2) * t ^ (ε / 2)) := by ring
        _ = 75000 * Ce * (1 + 2 / ε) * t ^ (k + ε) := by
            rw [← Real.rpow_add ht0]; congr 2; ring
    have hzeta_norm : ‖riemannZeta s‖ ≤
        ‖∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-s)‖ + ‖(K : ℂ) ^ (1 - s) / (s - 1)‖ + 2 := by
      have hsub : riemannZeta s =
          (riemannZeta s - (∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-s)) - (K : ℂ) ^ (1 - s) / (s - 1)) +
            ((∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-s)) + (K : ℂ) ^ (1 - s) / (s - 1)) := by ring
      rw [hsub]
      have h1 := norm_add_le
        (riemannZeta s - (∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-s)) - (K : ℂ) ^ (1 - s) / (s - 1))
        ((∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-s)) + (K : ℂ) ^ (1 - s) / (s - 1))
      have h2 := norm_add_le (∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-s)) ((K : ℂ) ^ (1 - s) / (s - 1))
      linarith
    have htpow_full : 1 ≤ t ^ (k + ε) := Real.one_le_rpow ht1 (by positivity)
    have h1t : t ^ (k + ε) ≤ (1 + t) ^ (k + ε) :=
      Real.rpow_le_rpow ht0.le (by linarith) (by positivity)
    have hC1_step : 75000 * Ce * (1 + 2 / ε) * t ^ (k + ε) + 4 ≤ C₁ * t ^ (k + ε) := by
      dsimp only [C₁]
      have h1 : 1 ≤ Ce * (1 + 2 / ε) := by
        have : (1 : ℝ) ≤ 1 + 2 / ε := by linarith [show 0 < 2 / ε by positivity]
        nlinarith
      nlinarith
    calc ‖riemannZeta s‖ ≤ 75000 * Ce * (1 + 2 / ε) * t ^ (k + ε) + 4 := by linarith
      _ ≤ C₁ * t ^ (k + ε) := hC1_step
      _ ≤ C₁ * (1 + t) ^ (k + ε) := mul_le_mul_of_nonneg_left h1t (by dsimp [C₁]; positivity)
  -- Step 2: Compactness on [-T₀, T₀]
  obtain ⟨C₁, hC₁, hpos⟩ := hpos_bound
  have hcont : ContinuousOn (fun t : ℝ => ‖riemannZeta ((α : ℂ) + (t : ℂ) * I)‖) (Set.Icc (-T₀) T₀) := by
    apply ContinuousOn.norm
    intro t _
    apply ContinuousAt.continuousWithinAt
    apply (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
    intro h; have := congrArg Complex.re h; simp [α] at this; linarith
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C : ℝ := max C₁ (|M₀| + 1)
  refine ⟨C, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro t
  by_cases hbig : T₀ ≤ |t|
  · rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hbig ⊢
      exact (hpos t hbig).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hnt : T₀ ≤ -t := by rw [abs_of_neg ht0] at hbig; exact hbig
      have hconj : riemannZeta ((α : ℂ) + (t : ℂ) * I) =
          starRingEnd ℂ (riemannZeta ((α : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
        rw [← _root_.riemannZeta_conj]
        congr 1; simp [Complex.conj_ofReal]
      rw [hconj, RCLike.norm_conj, abs_of_neg ht0]
      exact (hpos (-t) hnt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith) _))
  · push Not at hbig
    have htmem : t ∈ Set.Icc (-T₀) T₀ := abs_le.mp hbig.le
    have hbd := hM₀ t htmem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hbd
    have hpow1 : 1 ≤ (1 + |t|) ^ (k + ε) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
    have hleC : M₀ ≤ C := (le_abs_self M₀).trans (by linarith [le_max_right C₁ (|M₀| + 1)])
    have hC0 : 0 ≤ C := (lt_of_lt_of_le hC₁ (le_max_left _ _)).le
    calc ‖riemannZeta ((α : ℂ) + (t : ℂ) * I)‖ ≤ M₀ := hbd
      _ ≤ C := hleC
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (1 + |t|) ^ (k + ε) := mul_le_mul_of_nonneg_left hpow1 hC0

end Montgomery.WrittenDensity

