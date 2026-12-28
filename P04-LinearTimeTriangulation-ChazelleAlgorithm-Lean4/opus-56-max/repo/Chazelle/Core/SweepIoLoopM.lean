module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoSpec2
public import Chazelle.Core.SweepEvOrgM

/-!
# The sweep RAM (WP-D), answers: the cost of the query loop

* `qPt_end`: the point of an endpoint query `j < 2 K₂` of side `1` is the endpoint `endOrigin j`;
* `brute_card`: at most `5` queries of side `1` are brute-force queries (`TopCountSpec`, at most
  `3` queries after the endpoint queries);
* `qCost_sum`: the sum of the query costs.
-/

namespace Chazelle.Core.SweepIo

open Programs SweepRam Sweep

@[expose] public section

variable {J : Merge.Junction} {P : Polygon} {N₂ N₁ : NF} {j i : ℕ} {L : List (ℕ × ℕ × ℕ)}
  {κ F : ℕ → ℕ}

/-- **The point of an endpoint query** is the endpoint. -/
theorem qPt_end (hN : J.right.model.IsNF P.sheared N₂)
    (L₁ : List (ℕ × ℕ × ℕ)) (hj : j < 2 * N₂.nChords) :
    qPt J P 1 (sweepEndQ N₂.chords ++ L₁) j = J.endOrigin P.sheared N₂ j := by
  rw [(endOrigin_eq J hN hj).1]
  have hlen : (sweepEndQ N₂.chords).length = 2 * N₂.nChords := by
    simp [sweepEndQ, NF.nChords]
  grind [CRec.rpos, NF.chord, Merge.Junction.sideChain, endPos, qPt, CRec.lpos, sweepEndQ]

section
variable (hT : TopCountSpec) (hG : P.GoodEnv) (hP : J.P.Simple)
  (hN : J.right.model.IsNF P.sheared N₂)
include hT hG hP hN

open Classical in
/-- **At most five brute-force queries.** -/
theorem brute_card
    (hend : i = 1 → ∃ L₁ : List (ℕ × ℕ × ℕ), L = sweepEndQ N₂.chords ++ L₁ ∧ L₁.length ≤ 3) :
    ((Finset.range L.length).filter
      fun j => i = 1 ∧ BruteQ J N₂ j (qPt J P i L j)).card ≤ 5 := by
  by_cases hi : i = 1
  swap
  · rw [auto Finset.filter_false_of_mem]; simp
  obtain ⟨L₁, rfl, hL₁⟩ := hend hi
  subst hi
  have hlen : (sweepEndQ N₂.chords ++ L₁).length = 2 * N₂.nChords + L₁.length := by
    simp [sweepEndQ, NF.nChords]
  set K := 2 * N₂.nChords with hK
  have h2 : ((Finset.range K).filter fun j => J.endOrigin P.sheared N₂ j = J.right.top).card ≤ 2 := by
    have := auto hT P J N₂
    refine le_trans (le_of_eq ?_) this
    show (Multiset.filter _ (Multiset.range K)).card = _
    rw [Multiset.range, Multiset.filter_coe, Multiset.coe_card]
  calc _ ≤ (Finset.Ico K (K + L₁.length) ∪
        (Finset.range K).filter fun j => J.endOrigin P.sheared N₂ j = J.right.top).card :=
      Finset.card_le_card (by grind [qPt_end, BruteQ])
    _ ≤ (Finset.Ico K (K + L₁.length)).card +
        ((Finset.range K).filter fun j => J.endOrigin P.sheared N₂ j = J.right.top).card :=
      Finset.card_union_le _ _
    _ ≤ 5 := by rw [Nat.card_Ico]; omega

open Classical in
/-- **The sum of the query costs.** -/
theorem qCost_sum {c₀ : Config}
    (hend : i = 1 → ∃ L₁, L = sweepEndQ N₂.chords ++ L₁ ∧ L₁.length ≤ 3) :
    ∑ j ∈ Finset.range L.length, qCost κ F c₀ J P N₁ N₂ L i j ≤
      L.length * (κ (c₀.nreg (sw 6)) * (F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1)) +
        5 * (κ (c₀.nreg (sw 6)) * (N₁.arcs.length + 1) * (F (c₀.nreg (sw 5)) + 1)) := by
  unfold qCost
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (brute_card hT hG hP hN hend (i := i))) _
