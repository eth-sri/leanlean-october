module

public import ThreeSumApsp.Sec4.Theorem30

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp Finset

noncomputable def tailX (L m t : ℕ) : ℝ := (∑ d ∈ Finset.Icc t m, (beta L m d : ℝ)) / (M L m : ℝ)

theorem tailX_nonneg (L m t : ℕ) : 0 ≤ tailX L m t :=
  div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem cost8X_first_term_nonneg (L m t N : ℕ) :
    0 ≤ (L : ℝ) * (m : ℝ) * tailX L m t * (N : ℝ) ^ 2 :=
  mul_nonneg (mul_nonneg (by positivity) (tailX_nonneg L m t)) (by positivity)

theorem boxes_costX {L m t N : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L) (ht : t ≤ m)
    (hN : sqrtKN0 L m ≤ N) :
    (L : ℝ) * ((numBands L m N : ℝ) ^ 2 * ((boxes L m t).card : ℝ))
      ≤ 8 * ((L : ℝ) * (m : ℝ) * tailX L m t * (N : ℝ) ^ 2) := by
  have hboxes : ((boxes L m t).card : ℝ)
      ≤ ((m : ℝ) + 1) * ∑ d ∈ Finset.Icc t m, (beta L m d : ℝ) := by
    exact_mod_cast lemma_29_count L m t hL ht
  have htot : (numBands L m N : ℝ) ^ 2 * ((boxes L m t).card : ℝ)
      ≤ 4 * ((m : ℝ) + 1) * tailX L m t * (N : ℝ) ^ 2 :=
    (mul_le_mul (Theorem30.tiles hm hL hN) hboxes (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by unfold tailX; ring)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have htail := tailX_nonneg L m t
  have h1 := mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg L)
  have h2 : (L : ℝ) * (4 * ((m : ℝ) + 1) * tailX L m t * (N : ℝ) ^ 2) ≤
      (L : ℝ) * (4 * (2 * (m : ℝ)) * tailX L m t * (N : ℝ) ^ 2) := by gcongr; linarith
  linarith

end ImprovedExponents
