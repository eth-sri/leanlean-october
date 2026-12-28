module

public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

namespace OAI.Problem337

variable (d : ℕ → ℝ)

section
variable (N : ℕ) (β : ℝ)

/-- Good derivative indices in the integer cell labelled by `k`. -/
noncomputable def phaseGoodBlock (k : ℤ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun j => (k : ℝ) + β ≤ d j ∧ d j ≤ (k : ℝ) + 1 - β)

lemma phaseGoodBlock_pairwise_disjoint (hβ : 0 < β) : Pairwise (fun k l =>
      Disjoint (phaseGoodBlock d N β k) (phaseGoodBlock d N β l)) := by
  classical
  intro k l hkl
  apply Finset.disjoint_left.mpr
  intro j hjk hjl
  have hk := (Finset.mem_filter.mp hjk).2
  have hl := (Finset.mem_filter.mp hjl).2
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · have hgap : k + 1 ≤ (l : ℝ) := by
      exact_mod_cast show k + 1 ≤ l by omega
    linarith
  · have hgap : l + 1 ≤ (k : ℝ) := by
      exact_mod_cast show l + 1 ≤ k by omega
    linarith

/-- Outside the good integer cells, an increment is close to an integer. -/
theorem phase_bad_near_integer (L U)
    (hrange : ∀ j < N, L ≤ d j ∧ d j ≤ U) (j)
    (hj : j ∈ Finset.range N \ (Finset.Icc ⌊L⌋ ⌊U⌋).biUnion (phaseGoodBlock d N β)) :
    ∃ k : ℤ, |d j - (k : ℝ)| < β := by
  classical
  have hjN : j < N := by grind
  let k : ℤ := ⌊d j⌋
  have hnot : ¬(k + β ≤ d j ∧ d j ≤ k + 1 - β) := by
    intro hgood
    apply (Finset.mem_sdiff.mp hj).2
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨Int.floor_le_floor (hrange j hjN).1,
          Int.floor_le_floor (hrange j hjN).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hgood⟩⟩
  have hklo : k ≤ d j := Int.floor_le _
  have hkhi : d j < k + 1 := Int.lt_floor_add_one _
  by_cases hleft : d j - k < β
  · grind
  · refine ⟨k + 1, ?_⟩
    grind

noncomputable def nearIntegerIndices : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun j => ∃ k : ℤ, |d j - (k : ℝ)| < β)

end

/-- A second-derivative partition estimate, separating the packing estimate
for bad points from the cancellation estimate on good intervals. -/
theorem norm_sum_le_near_integer_bound (hd : Monotone d) (N) (β L U) (hβ : 0 < β)
    (hLU : L ≤ U) (hrange : ∀ j < N, L ≤ d j ∧ d j ≤ U)
    (z : ℕ → ℂ) (B C : ℝ) (hC : 0 ≤ C)
    (hz : ∀ j < N, ‖z j‖ ≤ 1)
    (hbad : ((nearIntegerIndices d N β).card : ℝ) ≤ B)
    (hcancel : ∀ k ∈ Finset.Icc ⌊L⌋ ⌊U⌋, ∀ a b, a ≤ b → b ≤ N →
      (∀ j ∈ Finset.Ico a b, k + β ≤ d j ∧ d j ≤ k + 1 - β) →
      ‖∑ j ∈ Finset.Ico a b, z j‖ ≤ C) :
    ‖∑ j ∈ Finset.range N, z j‖ ≤ B + (U - L + 2) * C := by
  classical
  have hsub : Finset.range N \ (Finset.Icc ⌊L⌋ ⌊U⌋).biUnion (phaseGoodBlock d N β) ⊆
      (Finset.range N).filter (fun j => ∃ k : ℤ, |d j - (k : ℝ)| < β) := by
    grind [phase_bad_near_integer]
  exact (show ‖∑ j ∈ Finset.range N, z j‖ ≤ ((Finset.range N \ (Finset.Icc ⌊L⌋ ⌊U⌋).biUnion (phaseGoodBlock d N β)).card : ℝ) + ((Finset.Icc ⌊L⌋ ⌊U⌋).card : ℝ) * C by
      classical
      let G := (Finset.Icc ⌊L⌋ ⌊U⌋).biUnion (phaseGoodBlock d N β)
      rw [← Finset.sum_sdiff (show G ⊆ Finset.range N by
          intro j hj
          obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hj
          exact (Finset.mem_filter.mp hjk).1)]
      exact (norm_add_le _ _).trans (add_le_add (show ‖∑ j ∈ Finset.range N \ G, z j‖ ≤ (Finset.range N \ G).card by
          calc
            _ ≤ _ := norm_sum_le _ _
            _ ≤ ∑ _j ∈ Finset.range N \ G, 1 := by
              apply Finset.sum_le_sum
              grind
            _ = _ := by simp) (by
          rw [Finset.sum_biUnion (by
              intro k hk l hl hkl
              exact phaseGoodBlock_pairwise_disjoint d N β hβ hkl)]
          calc
            _ ≤ _ := norm_sum_le _ _
            _ ≤ _ := by
              apply Finset.sum_le_sum
              intro k hk
              exact show ‖∑ j ∈ (Finset.range N).filter (fun j => ↑k + β ≤ d j ∧ d j ≤ ↑k + 1 - β), z j‖ ≤ C by
                  classical
                  obtain ⟨a, b, hab, hbN, heq⟩ := show ∃ a b : ℕ, a ≤ b ∧ b ≤ N ∧ (Finset.range N).filter (fun j => ↑k + β ≤ d j ∧ d j ≤ ↑k + 1 - β) = Finset.Ico a b by
                      classical
                      let s := (Finset.range N).filter (fun j => ↑k + β ≤ d j ∧ d j ≤ ↑k + 1 - β)
                      by_cases hs : s.Nonempty
                      · let a := s.min' hs
                        let b := s.max' hs
                        have hb := Finset.max'_mem _ hs
                        have hab : a ≤ b := Finset.min'_le _ _ hb
                        have hbN : b < N := by grind
                        refine ⟨a, b + 1, by omega, by omega, ?_⟩
                        ext j
                        constructor
                        · intro hj
                          exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hj, Nat.lt_succ_iff.mpr (Finset.le_max' _ _ hj)⟩
                        · intro hj
                          rcases Finset.mem_Ico.mp hj with ⟨haj, hjb⟩
                          have hjb' := Nat.lt_succ_iff.mp hjb
                          apply Finset.mem_filter.mpr
                          refine ⟨Finset.mem_range.mpr (lt_of_le_of_lt hjb' hbN), ?_⟩
                          exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hs)).2.1.trans (hd haj),
                            (hd hjb').trans (Finset.mem_filter.mp hb).2.2⟩
                      · refine ⟨0, 0, le_rfl, Nat.zero_le _, ?_⟩
                        grind
                  grind
            _ = _ := by simp))).trans (add_le_add ((show (Finset.range N \ (Finset.Icc ⌊L⌋ ⌊U⌋).biUnion (phaseGoodBlock d N β)).card ≤ ((nearIntegerIndices d N β).card : ℝ) by exact_mod_cast Finset.card_le_card hsub).trans hbad) (mul_le_mul_of_nonneg_right (by
            have hfloor : ⌊L⌋ ≤ ⌊U⌋ := Int.floor_le_floor hLU
            have hcardZ := Int.card_Icc_of_le ⌊L⌋ ⌊U⌋ (show ⌊L⌋ ≤ ⌊U⌋ + 1 by omega)
            rw [show ((Finset.Icc ⌊L⌋ ⌊U⌋).card : ℝ) = ⌊U⌋ + 1 - ⌊L⌋ by exact_mod_cast hcardZ]
            have hU := Int.floor_le U
            have hL := Int.lt_floor_add_one L
            linarith) hC))

/-- Local monotonicity on the sampled range suffices for the partition bound;
extend by a constant after the last sampled increment. -/
theorem norm_sum_le_near_integer_bound_local (N : ℕ) (hd : MonotoneOn d (Set.Iio N))
    (β L U : ℝ) (hβ : 0 < β) (hLU : L ≤ U)
    (hrange : ∀ j < N, L ≤ d j ∧ d j ≤ U)
    (z : ℕ → ℂ) (B C : ℝ) (hC : 0 ≤ C)
    (hz : ∀ j < N, ‖z j‖ ≤ 1)
    (hbad : ((nearIntegerIndices d N β).card : ℝ) ≤ B)
    (hcancel : ∀ k ∈ Finset.Icc ⌊L⌋ ⌊U⌋, ∀ a b : ℕ, a ≤ b → b ≤ N →
      (∀ j ∈ Finset.Ico a b, (k : ℝ) + β ≤ d j ∧ d j ≤ (k : ℝ) + 1 - β) →
      ‖∑ j ∈ Finset.Ico a b, z j‖ ≤ C) :
    ‖∑ j ∈ Finset.range N, z j‖ ≤ B + (U - L + 2) * C := by
  classical
  let e : ℕ → ℝ := fun j => d (min j (N - 1))
  have heq (j : ℕ) (hj : j < N) : e j = d j := by
    grind
  have hem : Monotone e := by
    intro i j hij
    by_cases hN : N = 0
    · grind
    · apply hd
      · grind
      · grind
      omega
  have hindices : nearIntegerIndices e N β = nearIntegerIndices d N β := by
    ext j
    by_cases hj : j < N
    · simp only [nearIntegerIndices, Finset.mem_filter, Finset.mem_range, hj, true_and, heq j hj]
    · simp only [nearIntegerIndices, Finset.mem_filter, Finset.mem_range, hj, false_and]
  apply norm_sum_le_near_integer_bound e hem N β L U hβ hLU
    (fun j hj => by grind) z B C hC hz
  · grind
  grind

