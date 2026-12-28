/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.SharpWitnessComposition
public import VaughtConjecture.Knight.CountedRecoding

/-! # Interpolating bounded maps by faithful witnesses

A bounded map kills at most one block partially. Adjusting it on that single block turns it into
a faithful witness with prescribed readings on any finite set of sources on which it kills whole
blocks.
-/

@[expose] public section

namespace VaughtConjecture.Knight
open Transform Value ExtOrd

noncomputable def blockFloor : ExtOrd → ExtOrd
  | ⊥ => ⊥
  | some ⊤ => ⊤
  | some (some a) => ofOrd (limitPart a)

@[simp] theorem blockFloor_bot : blockFloor ⊥ = ⊥ := rfl
@[simp] theorem blockFloor_ofOrd (a : Ordinal.{0}) :
    blockFloor (ofOrd a) = ofOrd (limitPart a) := rfl

theorem blockFloor_le (x) : blockFloor x ≤ x := by
  rcases x.cases with rfl | rfl | ⟨a, rfl⟩
  all_goals simp [limitPart_le]

theorem blockFloor_mono : Monotone blockFloor := fun x y h => by
  rcases x.cases with rfl | rfl | ⟨a, rfl⟩
  · simp
  · grind
  rcases y.cases with rfl | rfl | ⟨b, rfl⟩
  exacts [by grind, le_top,
    by simp_all [limitPart_mono]]

theorem blockFloor_evr (x k i) :
    blockFloor (extVisibilityReplace x k i) = blockFloor x := by
  rcases x.cases with rfl | rfl | ⟨a, rfl⟩
  · rfl
  · rfl
  rw [extVisibilityReplace_ofOrd, visibilityReplace]
  split_ifs
  · exact congrArg ofOrd (limitPart_limitPart_add_nat a i)
  rfl

/-- A value and its block floor are replacements of each other. -/
theorem exists_replace_blockFloor (x) : ∃ k i : ℕ, i ≤ k ∧
    extVisibilityReplace x k 0 = blockFloor x ∧ extVisibilityReplace (blockFloor x) k i = x := by
  rcases x.cases with rfl | rfl | ⟨a, rfl⟩
  · exact ⟨0, 0, le_rfl, rfl, rfl⟩
  · exact ⟨0, 0, le_rfl, rfl, rfl⟩
  refine ⟨finitePart a + 1, finitePart a, Nat.le_succ _, ?_, ?_⟩
  all_goals grind [extVisibilityReplace_of_finitePart_lt, Nat.cast_zero, blockFloor_ofOrd, finitePart_limitPart, limitPart_add_finitePart]

theorem lt_blockFloor {x y} (h : blockFloor x < blockFloor y) : x < blockFloor y := by
  rcases y.cases with rfl | rfl | ⟨b, rfl⟩
  · simp_all
  · exact lt_top_iff_ne_top.mpr (by grind)
  rcases x.cases with rfl | rfl | ⟨a, rfl⟩
  exacts [bot_lt_ofOrd _, by assumption,
    by simp_all [lt_limitPart_of_limitPart_lt]]

namespace SharpWitnessComposition

theorem witness_bot_of_same_block {g τ}
    (hτ : Witness g τ) {x y} (hb : blockFloor x = blockFloor y)
    (hx : τ x = ⊥) : τ y = ⊥ := by
  obtain ⟨k, _, _, hk, _⟩ := exists_replace_blockFloor x
  obtain ⟨l, i, hi, _, hl⟩ := exists_replace_blockFloor y
  have h := hτ.clause5 x k (by simp_all) 0 (Nat.zero_le _)
  rw [hk, hx, extVisibilityReplace_bot, hb] at h
  rw [← hl, hτ.clause5 _ l (by simp_all) i hi, h, extVisibilityReplace_bot]

theorem visible_or_replace (m x) :
    SelfVis m x ∨ ∃ i ≤ m, extVisibilityReplace (blockFloor x) m i = x := by
  rcases x.cases with rfl | rfl | ⟨a, rfl⟩
  · aesop
  · aesop
  refine (le_or_gt m _).imp selfVis_ofOrd_iff.mpr fun h => ⟨_, h.le, ?_⟩
  grind [blockFloor_ofOrd, extVisibilityReplace_of_finitePart_lt, finitePart_limitPart, limitPart_idem, limitPart_add_finitePart]

/-- A map kills whole blocks on a set of sources. -/
def BlockBottom (s : Finset ExtOrd) (f : ExtOrd → ExtOrd) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, blockFloor x = blockFloor y → f x = ⊥ → f y = ⊥

theorem BoundedMap.interpolate {m : ℕ} {f : ExtOrd → ExtOrd} (hf : BoundedMap m f)
    (s : Finset ExtOrd) (hb : BlockBottom s f) :
    ∃ τ : ExtOrd → ExtOrd, Witness (gTop m) τ ∧ ∀ x ∈ s, τ x = f x := by
  classical
  have hv (b : ExtOrd) : ∃ v, (v = ⊥ ∨ ∃ x ∈ s, blockFloor x = b ∧ v = f x) ∧
      ∀ x ∈ s, blockFloor x = b → v ≤ f x ∧ (v = ⊥ → f x = ⊥) := by
    by_cases h : (s.filter (blockFloor · = b)).Nonempty
    · obtain ⟨x, hx, hm⟩ := Finset.exists_min_image _ f h
      exact ⟨f x, by grind, by aesop⟩
    simp_all
  choose v hv hvs using hv
  let τ z := if f (blockFloor z) = ⊥ then if v (blockFloor z) = ⊥ then ⊥ else
    max (f z) (v (blockFloor z)) else f z
  have hvis (z) (hz : f (blockFloor z) = ⊥) : SelfVis m (v (blockFloor z)) := by
    rcases hv (blockFloor z) with h | ⟨x, _, hx, h⟩
    · aesop
    rw [h]
    rcases visible_or_replace m x with hm | ⟨i, hi, hxi⟩
    · exact (hf.comm x m m le_rfl le_rfl).symm.trans (by grind)
    · rw [← hxi, hf.comm _ m i le_rfl hi, hx, hz]
      rfl
  have hkill {x y} (h : blockFloor x = blockFloor y) (hx : τ x = ⊥) : τ y = ⊥ := by
    simp only [τ, h] at hx ⊢
    split_ifs at hx ⊢ with h₁ h₂
    · rfl
    · grind
    · exact (h₁ (le_bot_iff.mp ((hf.mono (h ▸ blockFloor_le x)).trans_eq hx))).elim
  refine ⟨τ, ⟨(witness_id m).anti, (witness_id m).vis, ?_, ?_, ?_⟩, fun x hx => ?_⟩
  · refine if_pos hf.bot |>.trans (if_pos ?_)
    rcases hv ⊥ with h | ⟨x, _, hx, h⟩
    · assumption
    · refine h.trans ?_
      rcases ExtOrd.cases x with rfl | rfl | ⟨a, rfl⟩
      exacts [hf.bot, (top_ne_bot hx).elim, by simp_all]
  · intro x y hxy
    rcases (blockFloor_mono hxy).lt_or_eq with h | h
    · refine le_trans (b := f (blockFloor y)) ?_ ?_
      · have hle {z} (hz : blockFloor z = blockFloor x) : f z ≤ f (blockFloor y) :=
          hf.mono (lt_blockFloor (by grind)).le
        dsimp only [τ]
        split_ifs
        · simp
        · refine max_le (hle rfl) ?_
          all_goals grind
        grind
      · dsimp only [τ]
        split_ifs with h₁
        exacts [h₁.le, by grind, hf.mono (blockFloor_le y)]
    · simp only [τ, h]
      split_ifs
      exacts [le_rfl, max_le_max (hf.mono hxy) le_rfl, hf.mono hxy]
  · intro x k hx i hi
    by_cases hk : k ≤ m
    · simp only [τ, blockFloor_evr]
      split_ifs with h₁ h₂
      · rfl
      · rw [hf.comm x k i hk hi, extVisibilityReplace_max _ _ hi,
          evr_eq_self_of_selfVis ((hvis x h₁).mono hk)]
      · exact hf.comm x k i hk hi
    grind [gTop_of_gt, extVisibilityReplace_bot, blockFloor_evr]
  grind

section Scheme

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
  {sem : Semantics D} {BJ : Finset ι × ℕ} {r : D.below BJ → ExtOrd}

/-- Actual normalized local witnesses of an already respecting labelling. The
source-floor values are auxiliary witness data, not new semantic occurrences. -/
structure LocalCharts (sem : Semantics D) (BJ)
    (r : D.below BJ → ExtOrd) where
  shift : D.below BJ → ExtOrd → ExtOrd
  witness : ∀ c, Witness (gTop (D.grade c.1)) (shift c)
  read : ∀ (c d),
    shift c (sem.E c.1 d) = min (r (c.incl d)) (r c)

/-- Existence is extracted from the old localities; it is not a new producer assumption. -/
theorem exists_localCharts (hr : RespectsSemanticsBelow sem BJ r) :
    Nonempty (LocalCharts sem BJ r) := by
  have h (c ) : ∃ σ, Witness (gTop (D.grade c.1)) σ ∧
      ∀ d ,
        σ (sem.E c.1 d) = min (r (c.incl d)) (r c) := by
    obtain ⟨σ, hw, _, he⟩ := exists_bounded_exact_capped_witness
      (c := (⟨c.1, GradedLe.refl _⟩ : D.below _))
      (fun d => d.2.2) (hr.orderly c).symm (hr.locality c)
    exact ⟨σ, hw, he⟩
  choose σ hw he using h
  exact ⟨⟨σ, hw, he⟩⟩

end Scheme

end SharpWitnessComposition
end VaughtConjecture.Knight
