module

public import PottsDiscontinuity.SixVertex.Sec33Partition
public import PottsDiscontinuity.Torus.SectorBounds
public import PottsDiscontinuity.TorusRC.MeasureFacts

/-! # Eigenvalue ratios and vertical windings on the square torus -/

@[expose] public section

open Finset PottsDiscontinuity.SixVertex PottsDiscontinuity.Torus PottsDiscontinuity.TorusLoops

namespace PottsDiscontinuity.TorusRC

variable {N : ℕ} (hN : Even N) (hNp : 0 < N) (q : Set.Ici (1 : ℝ)) (hq : 4 < q.val) {r : ℕ} (hr : r ≤ N / 2)

theorem Z6Vr_bounds {c : ℝ} (hc : 0 < c) (hN : Even N) (hNp : 0 < N) (hr : r ≤ N / 2) :
    Lambda c N r ^ N ≤ Z6Vr c N N r ∧ Z6Vr c N N r ≤ 2 ^ N * Lambda c N r ^ N := by
  have : Nonempty (State N (N / 2 - r)) := ⟨packed (by omega)⟩
  rw [Z6Vr_eq_trace_block hNp hNp c hr]
  refine ⟨trace_pow_ge_pfRoot_pow_even (transferBlock_isHermitian _) hN,
    (trace_pow_le_card_mul_pfRoot_pow (transferBlock_isHermitian _) (transferBlock_nonneg hc.le _) (Lambda_pos hc hr) N).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Lambda_pos hc hr).le _))⟩
  exact_mod_cast (Fintype.card_subtype_le _).trans_eq (by simp)

theorem torusRCProbability_mul_partition {N M : ℕ} (hN : Even N) (hM : Even M) (E : Set (RCConfig N M)) :
    torusRCProbability hN hM q E * torusRCPartition hN hM q = ∑ A, E.indicator (torusRCWeight hN hM q) A := by
  rw [torusRCProbability_eq_sum, sum_mul]
  refine sum_congr rfl fun A _ => ?_
  by_cases h : A ∈ E <;> simp [h, torusRCMass, (torusRCPartition_pos hN hM q).ne']

include hNp hq in
theorem sector_partition_bounds :
    torusNormalization q N N * Z6Vr (√(2 + √q.val)) N N r ≤
        torusRCProbability hN hN q {A | r ≤ rcVerticalWinding hN hN ⟨0, hNp⟩ A} * torusRCPartition hN hN q ∧
      ∀ E : Set (RCConfig N N), (∀ A ∈ E, ∃ T : Finset (Loop hN hN (rcSmoothing A)), T.card = r ∧
          ∀ l ∈ T, loopVertical _ _ (checkerArrows_compatible hN hN (rcSmoothing A)) ⟨0, hNp⟩ l = 1) →
        torusRCProbability hN hN q E * torusRCPartition hN hN q ≤
          q.val ^ (N + 1) * (torusNormalization q N N * Z6Vr (√(2 + √q.val)) N N r) := by
  simp_rw [torusRCProbability_mul_partition, ← sum_sectorWeight q hq, mul_sum]
  refine ⟨sum_le_sum fun A _ => ?_, fun E hE => sum_le_sum fun A _ => ?_⟩
  · simpa [Set.indicator_apply] using sectorWeight_le hN hN ⟨0, hNp⟩ ⟨0, hNp⟩ q hq A r
  have h : 0 ≤ torusNormalization q N N * sectorWeight q A r :=
    mul_nonneg (torusNormalization_pos q N N).le (sum_nonneg fun ω _ => smoothingWeight_nonneg _ ω _)
  by_cases hA : A ∈ E
  · obtain ⟨T, rfl, hT⟩ := hE A hA
    rw [Set.indicator_of_mem hA, ← Real.sq_sqrt (show 0 ≤ q.val by linarith), ← pow_mul,
      show 2 * (N + 1) = N + N + 2 by ring]
    exact le_sectorWeight hN hN ⟨0, hNp⟩ ⟨0, hNp⟩ q hq A T hT
  · rw [Set.indicator_of_notMem hA]
    have := q.2
    positivity

include hNp hq hr

/-- The probability of `r` vertical windings is the `N`-th power of an eigenvalue ratio, up to a factor
exponential in `N` which does not depend on `r`. -/
theorem sector_ratio_le_probability :
    Lambda (√(2 + √q.val)) N r ^ N ≤ (2 * q.val) ^ (N + 1) * Lambda (√(2 + √q.val)) N 0 ^ N *
      torusRCProbability hN hN q {A | r ≤ rcVerticalWinding hN hN ⟨0, hNp⟩ A} := by
  have hC := torusNormalization_pos q N N
  have h₁ := (sector_partition_bounds hN hNp q hq (r := r)).1
  have h₂ := (sector_partition_bounds hN hNp q hq (r := 0)).2 Set.univ fun _ _ => ⟨∅, by simp⟩
  have h₃ := (Z6Vr_bounds (c := √(2 + √q.val)) (by positivity) hN hNp hr).1
  have h₄ := (Z6Vr_bounds (c := √(2 + √q.val)) (by positivity) hN hNp (Nat.zero_le _)).2
  have hq0 := q.2
  have hP := torusRCProbability_nonneg hN hN q {A | r ≤ rcVerticalWinding hN hN ⟨0, hNp⟩ A}
  have hL := (Lambda_pos (c := √(2 + √q.val)) (by positivity) (Nat.zero_le (N / 2))).le
  rw [torusRCProbability_univ, one_mul] at h₂
  refine le_of_mul_le_mul_left ?_ hC
  grw [h₃, h₁, h₂, h₄, mul_pow, ← pow_le_pow_right₀ one_le_two N.le_succ]
  exact le_of_eq (by ring)

theorem probability_le_sector_ratio (E : Set (RCConfig N N))
    (hE : ∀ A ∈ E, ∃ T : Finset (Loop hN hN (rcSmoothing A)), T.card = r ∧
      ∀ l ∈ T, loopVertical _ _ (checkerArrows_compatible hN hN (rcSmoothing A)) ⟨0, hNp⟩ l = 1) :
    torusRCProbability hN hN q E * Lambda (√(2 + √q.val)) N 0 ^ N ≤
      (2 * q.val) ^ (N + 1) * Lambda (√(2 + √q.val)) N r ^ N := by
  have hC := torusNormalization_pos q N N
  have h₁ := (sector_partition_bounds hN hNp q hq (r := 0)).1
  have h₂ := (sector_partition_bounds hN hNp q hq).2 E hE
  have h₃ := (Z6Vr_bounds (c := √(2 + √q.val)) (by positivity) hN hNp (Nat.zero_le _)).1
  have h₄ := (Z6Vr_bounds (c := √(2 + √q.val)) (by positivity) hN hNp hr).2
  have hq0 := q.2
  have hP := torusRCProbability_nonneg hN hN q E
  have hL := (Lambda_pos (c := √(2 + √q.val)) (by positivity) hr).le
  simp only [zero_le, Set.ofPred_true, torusRCProbability_univ, one_mul] at h₁
  refine le_of_mul_le_mul_left ?_ hC
  calc _ = torusRCProbability hN hN q E * (torusNormalization q N N * Lambda (√(2 + √q.val)) N 0 ^ N) := by ring
    _ ≤ _ := by
      grw [h₃, h₁, h₂, h₄, mul_pow, ← pow_le_pow_right₀ one_le_two N.le_succ]
      exact le_of_eq (by ring)

end PottsDiscontinuity.TorusRC
