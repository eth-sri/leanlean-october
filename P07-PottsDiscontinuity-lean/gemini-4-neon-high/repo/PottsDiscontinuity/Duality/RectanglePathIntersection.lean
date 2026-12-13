module

public import Mathlib

@[expose] public section

open Set Topology Filter unitInterval Finset

namespace PottsDiscontinuity.FK.Curves

private def edge01 (a b : Fin 3) : ZMod 2 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else 0

private lemma edge01_symm : ∀ a b, edge01 a b = edge01 b a := by decide

private lemma zmod2_telescope (f : ℕ → ZMod 2) (n : ℕ) :
    ∑ i ∈ range n, (f i + f (i + 1)) = f 0 + f n := by
  induction n with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ k ih =>
    rw [sum_range_succ, ih, add_assoc, ← add_assoc (f k), CharTwo.add_self_eq_zero, zero_add]

private lemma sq_panchromatic : ∀ a b d f : Fin 3,
    edge01 a b + edge01 b d + edge01 d f + edge01 f a = 1 →
    (a = 0 ∨ b = 0 ∨ d = 0 ∨ f = 0) ∧
    (a = 1 ∨ b = 1 ∨ d = 1 ∨ f = 1) ∧
    (a = 2 ∨ b = 2 ∨ d = 2 ∨ f = 2) := by
  decide

private lemma edge01_of_ne_two : ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 →
    edge01 a b = (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) := by
  decide

private lemma grid_sperner {n : ℕ} (c : ℕ → ℕ → Fin 3)
    (hL : ∀ j ≤ n, c 0 j = 0) (hR : ∀ j ≤ n, c n j ≠ 0)
    (hT : ∀ i ≤ n, c i n ≠ 1) (hB : ∀ i ≤ n, c i 0 ≠ 2) :
    ∃ i < n, ∃ j < n,
      let S : Finset (ℕ × ℕ) := {(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)}
      (∃ u ∈ S, c u.1 u.2 = 0) ∧ (∃ u ∈ S, c u.1 u.2 = 1) ∧ (∃ u ∈ S, c u.1 u.2 = 2) := by
  let H (i j : ℕ) := edge01 (c i j) (c (i + 1) j)
  let V (i j : ℕ) := edge01 (c i j) (c i (j + 1))
  let sq (i j : ℕ) := H i j + V (i + 1) j + H i (j + 1) + V i j
  have hsum : ∑ i ∈ range n, ∑ j ∈ range n, sq i j = 1 := by
    have hsplit : ∑ i ∈ range n, ∑ j ∈ range n, sq i j =
        (∑ i ∈ range n, ∑ j ∈ range n, (H i j + H i (j + 1))) +
        (∑ j ∈ range n, ∑ i ∈ range n, (V i j + V (i + 1) j)) := by
      rw [sum_comm (s := range n) (t := range n) (f := fun j i => V i j + V (i + 1) j),
        ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by simp only [sq]; ring
    rw [hsplit, sum_congr rfl fun i _ => zmod2_telescope (H i) n,
      sum_congr rfl fun j _ => zmod2_telescope (fun i => V i j) n]
    have hV0 : ∀ j ∈ range n, V 0 j + V n j = 0 := fun j hj => by
      have hj' := mem_range.mp hj
      simp [V, edge01, hL j (by omega), hL (j + 1) (by omega),
        hR j (by omega), hR (j + 1) (by omega)]
    have hHn : ∀ i ∈ range n, H i n = 0 := fun i hi => by
      have hi' := mem_range.mp hi
      simp [H, edge01, hT i (by omega), hT (i + 1) (by omega)]
    have hH0 : ∑ i ∈ range n, H i 0 = 1 := by
      rw [sum_congr rfl fun i hi =>
          edge01_of_ne_two _ _ (hB i (by have := mem_range.mp hi; omega))
            (hB (i + 1) (by have := mem_range.mp hi; omega)),
        zmod2_telescope (fun i => if c i 0 = 1 then (1 : ZMod 2) else 0) n]
      have h0 : c 0 0 = 0 := hL 0 (Nat.zero_le n)
      have hn : c n 0 = 1 := by
        have h1 := hR 0 (Nat.zero_le n); have h2 := hB n le_rfl
        generalize c n 0 = x at h1 h2 ⊢; fin_cases x <;> simp_all
      simp [h0, hn]
    simp [sum_add_distrib, sum_eq_zero hV0, sum_eq_zero hHn, hH0]
  have hex : ∃ i ∈ range n, ∃ j ∈ range n, sq i j ≠ 0 := by
    by_contra h; push Not at h
    exact one_ne_zero (hsum.symm.trans (sum_eq_zero fun i hi => sum_eq_zero fun j hj => h i hi j hj))
  obtain ⟨i, hi, j, hj, hsq⟩ := hex
  have hsq1 : sq i j = 1 := by generalize sq i j = x at hsq ⊢; fin_cases x <;> first | exact absurd rfl hsq | rfl
  have hpan := sq_panchromatic (c i j) (c (i + 1) j) (c (i + 1) (j + 1)) (c i (j + 1)) (by
    rw [← hsq1]; dsimp only [sq, H, V]
    rw [edge01_symm (c (i + 1) (j + 1)), edge01_symm (c i (j + 1)) (c i j)])
  refine ⟨i, mem_range.mp hi, j, mem_range.mp hj, ?_, ?_, ?_⟩
  · rcases hpan.1 with h | h | h | h
    · exact ⟨(i, j), by simp, h⟩
    · exact ⟨(i + 1, j), by simp, h⟩
    · exact ⟨(i + 1, j + 1), by simp, h⟩
    · exact ⟨(i, j + 1), by simp, h⟩
  · rcases hpan.2.1 with h | h | h | h
    · exact ⟨(i, j), by simp, h⟩
    · exact ⟨(i + 1, j), by simp, h⟩
    · exact ⟨(i + 1, j + 1), by simp, h⟩
    · exact ⟨(i, j + 1), by simp, h⟩
  · rcases hpan.2.2 with h | h | h | h
    · exact ⟨(i, j), by simp, h⟩
    · exact ⟨(i + 1, j), by simp, h⟩
    · exact ⟨(i + 1, j + 1), by simp, h⟩
    · exact ⟨(i, j + 1), by simp, h⟩

/-- Two continuous paths joining opposite sides of a closed rectangle intersect.
No simplicity, genericity, or nondegeneracy of the rectangle is required. -/
theorem pathRectangle_crossing_intersection
    {a b : ℝ × ℝ} {p₀ p₁ q₀ q₁ : ℝ × ℝ}
    (P : Path p₀ p₁) (Q : Path q₀ q₁)
    (hPbox : ∀ t, a.1 ≤ (P t).1 ∧ (P t).1 ≤ b.1 ∧
      a.2 ≤ (P t).2 ∧ (P t).2 ≤ b.2)
    (hQbox : ∀ t, a.1 ≤ (Q t).1 ∧ (Q t).1 ≤ b.1 ∧
      a.2 ≤ (Q t).2 ∧ (Q t).2 ≤ b.2)
    (hPleft : (P 0).1 = a.1) (hPright : (P 1).1 = b.1)
    (hQbottom : (Q 0).2 = a.2) (hQtop : (Q 1).2 = b.2) :
    ∃ s t : I, P s = Q t := by
  let f₁ (z : I × I) : ℝ := (P z.1).1 - (Q z.2).1
  let f₂ (z : I × I) : ℝ := (Q z.2).2 - (P z.1).2
  have hf₁ : Continuous f₁ := by fun_prop
  have hf₂ : Continuous f₂ := by fun_prop
  have hstep : ∀ n : ℕ, ∃ z₀ z₁ z₂ : I × I,
      f₁ z₀ ≤ 0 ∧ 0 ≤ f₁ z₁ ∧ f₂ z₁ ≤ 0 ∧ 0 ≤ f₂ z₂ ∧
      |(z₁.1 : ℝ) - z₀.1| ≤ 1 / ((n + 1 : ℕ) : ℝ) ∧ |(z₁.2 : ℝ) - z₀.2| ≤ 1 / ((n + 1 : ℕ) : ℝ) ∧
      |(z₂.1 : ℝ) - z₀.1| ≤ 1 / ((n + 1 : ℕ) : ℝ) ∧ |(z₂.2 : ℝ) - z₀.2| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    intro n
    let N := n + 1
    let pt (k : ℕ) : I := ⟨min 1 ((k : ℝ) / N), by positivity, min_le_left _ _⟩
    have hpt_le : ∀ {k}, k ≤ N → (pt k : ℝ) = (k : ℝ) / N := fun hk =>
      min_eq_right ((div_le_one (by positivity)).2 (by exact_mod_cast hk))
    have hpt0 : pt 0 = 0 := Subtype.ext (by simp [pt])
    have hptN : pt N = 1 := Subtype.ext (by rw [hpt_le le_rfl, div_self (by positivity)]; rfl)
    let c (i j : ℕ) : Fin 3 :=
      if i = 0 ∨ (i < N ∧ f₁ (pt i, pt j) < 0) then 0
      else if j = 0 ∨ (j < N ∧ f₂ (pt i, pt j) < 0) then 1
      else 2
    obtain ⟨i, hi, j, hj, ⟨u₀, hu₀, hc₀⟩, ⟨u₁, hu₁, hc₁⟩, ⟨u₂, hu₂, hc₂⟩⟩ :=
      grid_sperner (n := N) c
        (fun j _ => by simp [c])
        (fun j _ => by simp [c]; split_ifs <;> decide)
        (fun i _ => by simp [c]; split_ifs <;> decide)
        (fun i _ => by simp [c]; split_ifs <;> decide)
    have hmem : ∀ {u : ℕ × ℕ},
        u ∈ ({(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)} : Finset (ℕ × ℕ)) →
        u.1 ≤ N ∧ u.2 ≤ N ∧ (u.1 = i ∨ u.1 = i + 1) ∧ (u.2 = j ∨ u.2 = j + 1) := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hdist1 : ∀ {k l m : ℕ}, k ≤ N → l ≤ N → (k = m ∨ k = m + 1) → (l = m ∨ l = m + 1) →
        |(pt k : ℝ) - pt l| ≤ 1 / (N : ℝ) := by
      intro k l m hk hl hkm hlm
      rw [hpt_le hk, hpt_le hl, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N)]
      rcases hkm with rfl | rfl <;> rcases hlm with rfl | rfl <;> simp
    have hdist : ∀ {u v : ℕ × ℕ},
        u ∈ ({(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)} : Finset (ℕ × ℕ)) →
        v ∈ ({(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)} : Finset (ℕ × ℕ)) →
        |(pt u.1 : ℝ) - pt v.1| ≤ 1 / (N : ℝ) ∧ |(pt u.2 : ℝ) - pt v.2| ≤ 1 / (N : ℝ) :=
      fun hu hv =>
        ⟨hdist1 (hmem hu).1 (hmem hv).1 (hmem hu).2.2.1 (hmem hv).2.2.1,
         hdist1 (hmem hu).2.1 (hmem hv).2.1 (hmem hu).2.2.2 (hmem hv).2.2.2⟩
    refine ⟨(pt u₀.1, pt u₀.2), (pt u₁.1, pt u₁.2), (pt u₂.1, pt u₂.2),
      ?_, ?_, ?_, ?_, (hdist hu₁ hu₀).1, (hdist hu₁ hu₀).2, (hdist hu₂ hu₀).1, (hdist hu₂ hu₀).2⟩
    · simp only [c] at hc₀
      split_ifs at hc₀ with h0
      · rcases h0 with h0 | ⟨_, h0⟩
        · rw [h0, hpt0]; change (P 0).1 - (Q _).1 ≤ 0; linarith [hPleft, (hQbox (pt u₀.2)).1]
        · exact le_of_lt h0
      · exact absurd hc₀ (by decide)
      · exact absurd hc₀ (by decide)
    · simp only [c] at hc₁
      split_ifs at hc₁ with h0 h1
      · exact absurd hc₁ (by decide)
      · push Not at h0
        rcases lt_or_eq_of_le (hmem hu₁).1 with hlt | heq
        · exact h0.2 hlt
        · rw [heq, hptN]; change 0 ≤ (P 1).1 - (Q _).1; linarith [hPright, (hQbox (pt u₁.2)).2.1]
      · exact absurd hc₁ (by decide)
    · simp only [c] at hc₁
      split_ifs at hc₁ with h0 h1
      · exact absurd hc₁ (by decide)
      · rcases h1 with h1 | ⟨_, h1⟩
        · rw [h1, hpt0]; change (Q 0).2 - (P _).2 ≤ 0; linarith [hQbottom, (hPbox (pt u₁.1)).2.2.1]
        · exact le_of_lt h1
      · exact absurd hc₁ (by decide)
    · simp only [c] at hc₂
      split_ifs at hc₂ with h0 h1
      · exact absurd hc₂ (by decide)
      · exact absurd hc₂ (by decide)
      · push Not at h1
        rcases lt_or_eq_of_le (hmem hu₂).2.1 with hlt | heq
        · exact h1.2 hlt
        · rw [heq, hptN]; change 0 ≤ (Q 1).2 - (P _).2; linarith [hQtop, (hPbox (pt u₂.1)).2.2.2]
  choose z₀ z₁ z₂ hz using hstep
  obtain ⟨z, _, φ, hφ, hlim₀⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (z₀ n))
  have hclose : ∀ w : ℕ → I × I,
      (∀ n, |((w n).1 : ℝ) - (z₀ n).1| ≤ 1 / ((n + 1 : ℕ) : ℝ) ∧
            |((w n).2 : ℝ) - (z₀ n).2| ≤ 1 / ((n + 1 : ℕ) : ℝ)) →
      Tendsto (w ∘ φ) atTop (𝓝 z) := by
    intro w hw
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (((φ n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have hcoord : ∀ (p : I × I → I), Continuous p →
        (∀ n, |(p (w n) : ℝ) - p (z₀ n)| ≤ 1 / ((n + 1 : ℕ) : ℝ)) →
        Tendsto (fun n => p (w (φ n))) atTop (𝓝 (p z)) := by
      intro p hp_cont hp
      rw [tendsto_subtype_rng]
      have hdiff : Tendsto (fun n => (p (w (φ n)) : ℝ) - p (z₀ (φ n))) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hp (φ n)) h0
      have hlimp : Tendsto (fun n => (p (z₀ (φ n)) : ℝ)) atTop (𝓝 (p z : ℝ)) :=
        ((continuous_subtype_val.comp hp_cont).tendsto z).comp hlim₀
      simpa using hdiff.add hlimp
    exact (hcoord Prod.fst continuous_fst fun n => (hw n).1).prodMk_nhds
      (hcoord Prod.snd continuous_snd fun n => (hw n).2)
  have hlim₁ := hclose z₁ fun n => ⟨(hz n).2.2.2.2.1, (hz n).2.2.2.2.2.1⟩
  have hlim₂ := hclose z₂ fun n => ⟨(hz n).2.2.2.2.2.2.1, (hz n).2.2.2.2.2.2.2⟩
  have h1le : f₁ z ≤ 0 := le_of_tendsto ((hf₁.tendsto z).comp hlim₀) (Eventually.of_forall fun n => (hz (φ n)).1)
  have h1ge : 0 ≤ f₁ z := ge_of_tendsto ((hf₁.tendsto z).comp hlim₁) (Eventually.of_forall fun n => (hz (φ n)).2.1)
  have h2le : f₂ z ≤ 0 := le_of_tendsto ((hf₂.tendsto z).comp hlim₁) (Eventually.of_forall fun n => (hz (φ n)).2.2.1)
  have h2ge : 0 ≤ f₂ z := ge_of_tendsto ((hf₂.tendsto z).comp hlim₂) (Eventually.of_forall fun n => (hz (φ n)).2.2.2.1)
  exact ⟨z.1, z.2, Prod.ext (by linarith) (by linarith)⟩

end PottsDiscontinuity.FK.Curves
