module

public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.Costs
public import ImprovedExponents.Cost8P.Within
public import ImprovedExponents.PrunedProgram.Wrapper.Times

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp ThreeSumApsp.Spec Light Light.Sec4

noncomputable abbrev preCostP (G : RatParams) (N D₀ : ℕ) : ℝ :=
  cost8P (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) N

structure CostsWithinP (G : RatParams) (C : ℝ) (N D₀ : ℕ) (tp tq : ℝ) : Prop where
  one_le_N : 1 ≤ N
  one_le_D : 1 ≤ D₀
  D_le_N : D₀ ≤ N
  one_le_pre : 1 ≤ tp
  one_le_query : 1 ≤ tq
  above : G.m₀ ≤ logFour D₀ → Hyp30 (parOf G N D₀) (switchOf31 G D₀) ∧
    cost8P (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) N ≤ C * tp ∧
    costQuery (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) ≤ C * tq

theorem exists_tOffline32P_le (G : RatParams) {C : ℝ} (hC : 0 ≤ C) (c0 k : ℕ) : ∃ A : ℝ,
    ∀ {N D₀ : ℕ} {tp tq : ℝ} (w : ℕ), CostsWithinP G C N D₀ tp tq →
      (tOffline32P c0 G N D₀ w : ℝ) + k ≤ A * (tp + w * tq) := by
  obtain ⟨ks, hks⟩ := exists_tPre31_le_setup G
  obtain ⟨Cp, hCp0, hCp⟩ := exists_tPreCore_leP c0
  obtain ⟨Ap, hAp0, hAp⟩ := exists_le_of_small_of_large G hC
    (S := ((20 * G.m₀ + 50 : ℕ) : ℝ)) (by positivity) (by positivity : (0 : ℝ) ≤ ks * 4 + Cp)
  obtain ⟨Aq, hAq0, hAq⟩ := exists_tQuery31_le G (hC.trans (le_max_left C 1))
  refine ⟨(Ap + 20 + k) + (Aq + 30), fun {N D₀ tp tq} w h => ?_⟩
  have hpre : (tPre31P c0 G N D₀ : ℝ) ≤ Ap * tp := by
    refine hAp D₀ _ tp _ h.one_le_pre (fun hm => (h.above hm).2.1) (fun hm => ?_) fun hm => ?_
    · exact_mod_cast (show tPre31P c0 G N D₀ ≤ 20 * G.m₀ + 50 by
        unfold tPre31P tLog4; rw [ite_eq_left hm]; omega)
    · have hhyp := (h.above hm).1
      have hdiff : tPre31P c0 G N D₀ + tPreCore c0 (parOf G N D₀) (switchOf31 G D₀) =
          tPre31 c0 G N D₀ + tPreCoreP c0 (parOf G N D₀) (switchOf31 G D₀) := by
        unfold tPre31P tPre31; rw [ite_eq_right (not_lt.2 hm), ite_eq_right (not_lt.2 hm)]; ring
      have hsetup : (tPre31P c0 G N D₀ : ℝ) ≤
          ks * ((G.L (logFour D₀) : ℝ) + 1 + N * (4 : ℝ) ^ logFour D₀ + N)
          + (tPreCoreP c0 (parOf G N D₀) (switchOf31 G D₀) : ℝ) := by
        exact_mod_cast (by have := hks c0 N D₀ hm; omega :
          tPre31P c0 G N D₀ ≤ ks * (G.L (logFour D₀) + 1 + N * 4 ^ logFour D₀ + N)
            + tPreCoreP c0 (parOf G N D₀) (switchOf31 G D₀))
      have hcore : (tPreCoreP c0 (parOf G N D₀) (switchOf31 G D₀) : ℝ) ≤ Cp * preCostP G N D₀ :=
        hCp (parOf G N D₀) (switchOf31 G D₀) hhyp
      have hNF : (N : ℝ) * (4 : ℝ) ^ logFour D₀ ≤ preCostP G N D₀ := N_mul_pow_le_cost8P hhyp
      have hNL : (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) ≤ preCostP G N D₀ := N_mul_le_cost8P hhyp
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h.one_le_N
      have hL0 : (0 : ℝ) ≤ G.L (logFour D₀) := Nat.cast_nonneg _
      have hks0 : (0 : ℝ) ≤ ks := Nat.cast_nonneg _
      have hL : (G.L (logFour D₀) : ℝ) + 1 ≤ (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) :=
        le_mul_of_one_le_left (by positivity) hN1
      have hNle : (N : ℝ) ≤ (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      have hsum := mul_le_mul_of_nonneg_left (show (G.L (logFour D₀) : ℝ) + 1 +
        N * (4 : ℝ) ^ logFour D₀ + N ≤ 4 * preCostP G N D₀ by linarith) hks0
      have : (0 : ℝ) ≤ ((20 * G.m₀ + 50 : ℕ) : ℝ) := by positivity
      linarith
  have hcw : CostsWithin G (max C 1) N D₀ (max 1 (G.preCost N D₀)) tq :=
    ⟨h.one_le_N, h.one_le_D, h.D_le_N, le_max_left _ _, h.one_le_query, fun hm =>
      ⟨(h.above hm).1,
        (le_max_right 1 _).trans (le_mul_of_one_le_left (by positivity) (le_max_right C 1)),
        (h.above hm).2.2.trans
          (mul_le_mul_of_nonneg_right (le_max_left C 1) (zero_le_one.trans h.one_le_query))⟩⟩
  have hquery := hAq hcw
  have htp := h.one_le_pre; have htq := h.one_le_query
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  simp only [tOffline32P]; push_cast
  nlinarith [mul_nonneg hw (by linarith : 0 ≤ tq)]

end ImprovedExponents
