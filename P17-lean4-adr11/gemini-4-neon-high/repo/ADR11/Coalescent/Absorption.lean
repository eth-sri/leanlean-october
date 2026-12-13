module

public import ADR11.Coalescent.Factorization

@[expose] public section

namespace ADR11

open Finset Real Filter Topology

variable {L : Type*} [Fintype L] [DecidableEq L]

private theorem deathPow_decomp (k j : ℕ) (hk : 1 ≤ k) :
    ∃ a : ℕ → ℝ, a 1 = (if j = 1 then 1 else 0) ∧
      ∀ m, deathPow m k j = ∑ r ∈ Icc 1 k, a r * (-((r.choose 2 : ℕ) : ℝ)) ^ m := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · exact ⟨fun _ => if j = 1 then 1 else 0, rfl, fun m => by cases m <;> simp [deathPow, eq_comm]⟩
    · obtain ⟨a, ha1, ha⟩ := ih hk'
      let c : ℕ → ℝ := fun r => ((r.choose 2 : ℕ) : ℝ)
      let b : ℕ → ℝ := fun r =>
        if r ≤ k then c (k + 1) / (c (k + 1) - c r) * a r
        else (if k + 1 = j then 1 else 0) - ∑ s ∈ Icc 1 k, c (k + 1) / (c (k + 1) - c s) * a s
      have hcpos : (0 : ℝ) < c (k + 1) := Nat.cast_pos.2 (Nat.choose_pos (by omega : 2 ≤ k + 1))
      refine ⟨b, by simpa [b, show 1 ≤ k from hk', c, div_self hcpos.ne'] using ha1, fun m => ?_⟩
      induction m with
      | zero =>
        simp only [deathPow, pow_zero, mul_one, sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
        have : ∑ r ∈ Icc 1 k, b r = ∑ s ∈ Icc 1 k, c (k + 1) / (c (k + 1) - c s) * a s :=
          sum_congr rfl fun r hr => ite_eq_left (mem_Icc.1 hr).2
        rw [this]; simp [b]
      | succ m ihm =>
        simp only [deathPow, Nat.add_sub_cancel, ha m, ihm, sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
        rw [sub_add_eq_sub_sub, mul_sub, ← sum_sub_distrib, mul_sum, sub_eq_add_neg]
        congr 1
        · refine sum_congr rfl fun r hr => ?_
          have hrk := (mem_Icc.1 hr).2
          have hlt : c r < c (k + 1) := Nat.cast_lt.2 (by
            have h1 : (k + 1).choose 2 = k + k.choose 2 := by simpa using Nat.choose_succ_succ k 1
            have h2 := Nat.choose_le_choose 2 hrk; omega)
          have hne : ((k + 1).choose 2 : ℝ) - (r.choose 2 : ℝ) ≠ 0 := (sub_pos.2 hlt).ne'
          simp only [b, hrk, ↓reduceIte, pow_succ, c]; field_simp [hne]; ring
        · rw [pow_succ]; ring

theorem tendsto_deathProb (k j : ℕ) (hk : 1 ≤ k) :
    Tendsto (deathProb k j) atTop (𝓝 (if j = 1 then 1 else 0)) := by
  obtain ⟨a, ha1, ha⟩ := deathPow_decomp k j hk
  have hprob t : deathProb k j t = ∑ r ∈ Icc 1 k, exp (-((r.choose 2 : ℕ) : ℝ) * t) * a r := by
    rw [deathProb, ← (hasSum_sum fun r _ => (hasSum_exp_mul (-((r.choose 2 : ℕ) : ℝ)) t).mul_right (a r)).tsum_eq]
    exact tsum_congr fun m => by rw [ha m, mul_sum]; exact sum_congr rfl fun r _ => by ring
  rw [funext hprob, show (if j = 1 then (1 : ℝ) else 0) = ∑ r ∈ Icc 1 k, (if r = 1 then 1 else 0) * a r by
    simp [sum_ite_eq', hk, ha1]]
  refine tendsto_finsetSum _ fun r hr => Tendsto.mul_const (a r) ?_
  have hr1 := (mem_Icc.1 hr).1
  split_ifs with h
  · subst h; simp
  · have hpos : (0 : ℝ) < ((r.choose 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    exact tendsto_exp_comp_nhds_zero.mpr (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hpos) tendsto_id)

private theorem absorb_tendsto {F : Finset (Finset L)} (hF : IsForest F) (G : Finset (Finset L)) :
    Tendsto (fun t => kingmanTransition t F G) atTop
      (𝓝 (if #(roots F) = 0 then (if G = F then 1 else 0)
        else if #(roots G) = 1 then (jumpMatrix ^ (#(roots F) - 1)) F G else 0)) := by
  rcases Nat.eq_zero_or_pos (#(roots F)) with h0 | hpos
  · simp [h0, kingmanTransition_of_card_roots_le_one hF (by omega)]
  · simp_rw [ite_eq_right (by omega : #(roots F) ≠ 0), kingmanTransition_apply hF]
    have hl := (tendsto_deathProb (#(roots F)) (#(roots G)) hpos).mul_const ((jumpMatrix ^ (#(roots F) - #(roots G))) F G)
    split_ifs at hl ⊢ with hG <;> [rw [hG] at hl ⊢; skip] <;> simpa using hl

theorem tendsto_kingmanTransition {F : Finset (Finset L)} (hF : IsForest F) (G : Finset (Finset L)) :
    Tendsto (fun t => kingmanTransition t F G) atTop (𝓝 (kingmanAbsorption F G)) := by
  have h := absorb_tendsto hF G; rwa [kingmanAbsorption, h.limUnder_eq]

theorem kingmanAbsorption_apply {F : Finset (Finset L)} (hF : IsForest F) (G : Finset (Finset L)) :
    kingmanAbsorption F G =
      if #(roots F) = 0 then (if G = F then 1 else 0)
      else if #(roots G) = 1 then (jumpMatrix ^ (#(roots F) - 1)) F G else 0 :=
  (absorb_tendsto hF G).limUnder_eq

theorem kingmanAbsorption_nonneg {F : Finset (Finset L)} (hF : IsForest F) (G : Finset (Finset L)) :
    0 ≤ kingmanAbsorption F G := by
  rw [kingmanAbsorption_apply hF]; split_ifs <;> first | exact jumpMatrix_pow_nonneg _ _ _ | positivity

theorem kingmanAbsorption_sum {F : Finset (Finset L)} (hF : IsForest F) :
    ∑ G, kingmanAbsorption F G = 1 := by
  refine tendsto_nhds_unique (l := (atTop : Filter ℝ)) ?_ tendsto_const_nhds
  simpa [kingmanTransition_sum hF] using tendsto_finsetSum univ fun G _ => tendsto_kingmanTransition hF G

theorem kingmanTransition_mul_kingmanAbsorption {F : Finset (Finset L)} (hF : IsForest F)
    (t : ℝ) (G : Finset (Finset L)) :
    ∑ F', kingmanTransition t F F' * kingmanAbsorption F' G = kingmanAbsorption F G := by
  have hlim : Tendsto (fun s => ∑ F', kingmanTransition t F F' * kingmanTransition s F' G) atTop (𝓝 (kingmanAbsorption F G)) := by
    simpa [Function.comp_def, ← Matrix.mul_apply, ← kingmanTransition_add] using
      (tendsto_kingmanTransition hF G).comp (tendsto_atTop_add_const_left atTop t tendsto_id)
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun F' _ => ?_) hlim
  rcases eq_or_ne (kingmanTransition t F F') 0 with h | h
  · simp [h]
  · rw [kingmanTransition_apply hF] at h
    exact (tendsto_kingmanTransition (jumpMatrix_pow_support hF (right_ne_zero_of_mul h)).1 G).const_mul _

end ADR11
