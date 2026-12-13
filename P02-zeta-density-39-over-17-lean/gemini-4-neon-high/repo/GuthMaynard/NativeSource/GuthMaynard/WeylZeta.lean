module
public import GuthMaynard.NativeSource.GuthMaynard.Weyl
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open Complex Finset Set
open scoped BigOperators

namespace GuthMaynard.NativeMoment

/-!
# Critical-line consequences of the Weyl estimate

The finite Abel lemma below transfers uniform bounds for unweighted phase
prefixes to monotone nonnegative weights.  It is then applied to the actual
`n^(-1/2-it)` critical-line weight.
-/

theorem norm_weighted_sum_le_of_antitone
    (f : Nat -> Real) (g : Nat -> Complex) (N : Nat) (B : Real)
    (hN : 0 < N)
    (hf : forall i, i < N -> 0 <= f i)
    (hanti : forall i, i + 1 < N -> f (i + 1) <= f i)
    (hpartial : forall j, j <= N -> ‖∑ i ∈ Finset.range j, g i‖ <= B) :
    ‖∑ i ∈ Finset.range N, f i • g i‖ <= f 0 * B := by
  have hparts := Finset.sum_Ico_by_parts f g hN
  rw [Finset.range_eq_Ico]
  calc
    ‖∑ i ∈ Finset.Ico 0 N, f i • g i‖ =
        ‖f (N - 1) • (∑ i ∈ Finset.range N, g i) -
          f 0 • (∑ i ∈ Finset.range 0, g i) -
          ∑ i ∈ Finset.Ico 0 (N - 1),
            (f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j)‖ :=
      congrArg norm hparts
    _ = ‖(f (N - 1) : Complex) * (∑ i ∈ Finset.range N, g i) -
        ∑ i ∈ Finset.Ico 0 (N - 1),
          ((f (i + 1) - f i : Real) : Complex) *
            (∑ j ∈ Finset.range (i + 1), g j)‖ := by
      simp only [Finset.sum_range_zero, Complex.real_smul, mul_zero, sub_zero]
    _ <= ‖(f (N - 1) : Complex) * (∑ i ∈ Finset.range N, g i)‖ +
        ‖∑ i ∈ Finset.Ico 0 (N - 1),
          ((f (i + 1) - f i : Real) : Complex) * (∑ j ∈ Finset.range (i + 1), g j)‖ :=
      norm_sub_le _ _
    _ <= f (N - 1) * B +
        ∑ i ∈ Finset.Ico 0 (N - 1), (f i - f (i + 1)) * B := by
      apply add_le_add
      · rw [norm_mul, norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hf (N - 1) (by omega))]
        exact mul_le_mul_of_nonneg_left (hpartial N le_rfl) (hf (N - 1) (by omega))
      · calc
          ‖∑ i ∈ Finset.Ico 0 (N - 1),
              ((f (i + 1) - f i : Real) : Complex) *
                (∑ j ∈ Finset.range (i + 1), g j)‖ <=
              ∑ i ∈ Finset.Ico 0 (N - 1),
                ‖((f (i + 1) - f i : Real) : Complex) *
                  (∑ j ∈ Finset.range (i + 1), g j)‖ := norm_sum_le _ _
          _ <= ∑ i ∈ Finset.Ico 0 (N - 1), (f i - f (i + 1)) * B := by
            apply Finset.sum_le_sum
            intro i hi
            have hi' := Finset.mem_Ico.mp hi
            rw [norm_mul, norm_real, Real.norm_eq_abs,
              abs_of_nonpos (sub_nonpos.mpr (hanti i (by omega)))]
            rw [neg_sub]
            exact mul_le_mul_of_nonneg_left (hpartial (i + 1) (by omega))
              (sub_nonneg.mpr (hanti i (by omega)))
    _ = f 0 * B := by
      have htel : ∑ i ∈ Finset.Ico 0 (N - 1), (f i - f (i + 1)) =
          f 0 - f (N - 1) := by
        rw [Nat.Ico_zero_eq_range, Finset.sum_range_sub']
      rw [← Finset.sum_mul, htel]
      ring

theorem logarithmicSum_eq_sum_range (t : Real) (A N : Nat) :
    logarithmicSum t A (A + N) =
      ∑ n ∈ Finset.range N, unitaryPhase (logarithmicPhase t (A + n)) := by
  unfold logarithmicSum phaseSum
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left, Nat.cast_add]

theorem norm_logarithmicPhase_prefix_le_div
    (A L : ℕ) (t : ℝ) (hA : 0 < A) (hL : L ≤ A)
    (htOne : 1 ≤ t) (htA : t ≤ (A : ℝ)) :
    ‖∑ n ∈ Finset.range L,
        unitaryPhase (logarithmicPhase t (A + 1 + n))‖ ≤
      6 * Real.pi * (A : ℝ) / t := by
  by_cases hL0 : L = 0
  · subst L; simp; positivity
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
  have hAReal : 0 < (A : ℝ) := by exact_mod_cast hA
  let δ : ℝ := t / (3 * (A : ℝ))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hinc (n : ℕ) (hn : n ≤ L - 1) :
      let m := A + 1 + n
      δ ≤ logarithmicPhase t (m + 1) - logarithmicPhase t m + 2 * Real.pi ∧
        logarithmicPhase t (m + 1) - logarithmicPhase t m + 2 * Real.pi ≤
          2 * Real.pi - δ := by
    dsimp only
    let m := A + 1 + n
    have hm : 0 < m := by omega
    have hmReal : 0 < (m : ℝ) := by exact_mod_cast hm
    have hratio : 0 < (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by positivity
    have hlog : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
        Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := Real.log_div (by positivity) hmReal.ne'
    have hlo : 1 / ((m : ℝ) + 1) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      rw [← hlog]; calc
        1 / ((m : ℝ) + 1) = 1 - ((((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹) := by
          push_cast; field_simp [hmReal.ne']; ring
        _ ≤ _ := Real.one_sub_inv_le_log_of_pos hratio
    have hhi : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
      rw [← hlog]; calc
        _ ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hratio
        _ = 1 / (m : ℝ) := by push_cast; field_simp [hmReal.ne']; ring
    have hphase : logarithmicPhase t (m + 1) - logarithmicPhase t m =
        -t * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
      simp only [logarithmicPhase, Nat.cast_add, Nat.cast_one]; ring
    rw [hphase]
    have hmLowerReal : (A : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show A ≤ m by omega)
    have hmUpperReal : ((m : ℝ) + 1) ≤ 3 * (A : ℝ) := by exact_mod_cast (show m + 1 ≤ 3 * A by omega)
    have hdeltaLeThird : δ ≤ 1 / 3 := (div_le_iff₀ (by positivity : 0 < 3 * (A : ℝ))).mpr (by nlinarith)
    have hdeltaLog : δ ≤ t * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
      have hrecip : 1 / (3 * (A : ℝ)) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hmUpperReal
      dsimp only [δ]
      simpa only [div_eq_mul_inv, one_mul] using
        (mul_le_mul_of_nonneg_left hrecip (by linarith)).trans (mul_le_mul_of_nonneg_left hlo (by linarith))
    have hlogUpper : t * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ≤ 1 := by
      have htOverM : t / (m : ℝ) ≤ 1 := (div_le_one hmReal).mpr (htA.trans hmLowerReal)
      exact (mul_le_mul_of_nonneg_left hhi (by linarith)).trans (by simpa only [div_eq_mul_inv, one_mul] using htOverM)
    exact ⟨by nlinarith [Real.pi_gt_three], by linarith⟩
  have hmono : ∀ n < L - 1,
      logarithmicPhase t (A + 1 + n + 1) - logarithmicPhase t (A + 1 + n) ≤
        logarithmicPhase t (A + 1 + n + 2) - logarithmicPhase t (A + 1 + n + 1) := by
    intro n _
    let m := A + 1 + n
    have hmReal : 0 < (m : ℝ) := by positivity
    have hmOneReal : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have hratioLe : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ hmOneReal hmReal]; push_cast; nlinarith
    have hlogLe := Real.strictMonoOn_log.monotoneOn
      (by show 0 < ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ); positivity)
      (by show 0 < ((m + 1 : ℕ) : ℝ) / (m : ℝ); positivity) hratioLe
    have h1 : logarithmicPhase t (m + 1) - logarithmicPhase t m =
        -t * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      rw [Real.log_div (by positivity) hmReal.ne']; simp only [logarithmicPhase, Nat.cast_add, Nat.cast_one]; ring
    have h2 : logarithmicPhase t (m + 2) - logarithmicPhase t (m + 1) =
        -t * Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      rw [Real.log_div (by positivity) hmOneReal.ne']; simp only [logarithmicPhase, Nat.cast_add, Nat.cast_ofNat]; ring_nf
    have hfinal := mul_le_mul_of_nonpos_left hlogLe (by linarith : -t ≤ 0)
    rw [← h1, ← h2] at hfinal
    simpa only [m, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc] using hfinal
  have hKL := kusminLandau_interval (fun n : ℕ => logarithmicPhase t n) (A + 1) (L - 1) (-1) δ hδ
    (fun n hn => by simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc] using (hinc n hn).1)
    (fun n hn => by simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc] using (hinc n hn).2)
    (fun n hn => by simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc] using hmono n hn)
  rw [show L - 1 + 1 = L by omega] at hKL
  calc ‖∑ n ∈ Finset.range L, unitaryPhase (logarithmicPhase t (A + 1 + n))‖
      ≤ 2 * Real.pi / δ := by simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc] using hKL
    _ = 6 * Real.pi * (A : ℝ) / t := by dsimp only [δ]; field_simp [show t ≠ 0 by linarith, hAReal.ne']; ring

end GuthMaynard.NativeMoment
