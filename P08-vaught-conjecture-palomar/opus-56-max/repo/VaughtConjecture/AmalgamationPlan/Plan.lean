/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Order.Interval.Finset.Nat

/-! # Finite support plans and visible faces

A **support plan** on a finite set `A` is a family of subsets of `A`, the **visible faces**, that
contains `∅` and `A`, is closed under intersection, and joins any two nested faces by a one-point
step.  Plans restrict to visible faces, transport along injections, and a one-point plan over a
visible face attaches to the whole plan. -/

@[expose] public section

namespace VaughtConjecture.AmalgamationPlan

namespace Plan

variable {α : Type*} [DecidableEq α]

/-- `IsPlan A P`: `P` is a support plan on the finite set `A`.  It contains `∅` and `A`, is closed
under intersection, and joins any two nested faces by a one-point step. -/
structure IsPlan (A : Finset α) (P : Finset (Finset α)) : Prop where
  subset_of_mem : ∀ {S}, S ∈ P → S ⊆ A
  domain_mem : A ∈ P
  empty_mem : ∅ ∈ P
  inter_mem : ∀ {S T}, S ∈ P → T ∈ P → S ∩ T ∈ P
  exists_step : ∀ {S T}, S ∈ P → T ∈ P → S ⊂ T → ∃ a ∈ T, a ∉ S ∧ insert a S ∈ P

/-- Restriction of a plan to a subset `B` of its domain (Knight, Def. 2.1.5): the visible
faces contained in `B`. -/
def restrictPlan (P : Finset (Finset α)) (B : Finset α) : Finset (Finset α) :=
  P ∩ B.powerset

/-- The graded plan `P̂` (Knight, Def. 2.1.8): the pairs `(B, j)` with `B` a visible face and
grade `0 < j ≤ |B|`.  These index the cells of a cell scheme over `P`. -/
def gradedPlan (P : Finset (Finset α)) : Finset (Finset α × ℕ) :=
  P.biUnion fun B =>
    (Finset.Ioc 0 B.card).image fun j => (B, j)

/-- Membership in the graded plan, spelled out: the face is visible and the grade is positive
and at most the size of the face. -/
def MemGraded (P : Finset (Finset α)) (BJ : Finset α × ℕ) : Prop :=
  BJ.1 ∈ P ∧ 0 < BJ.2 ∧ BJ.2 ≤ BJ.1.card

theorem mem_gradedPlan {P} {BJ : Finset α × ℕ} :
    BJ ∈ gradedPlan P ↔ MemGraded P BJ := by
  grind [gradedPlan, MemGraded]

/-! ### Basic structure of a plan -/

theorem IsPlan.exists_visible_card_succ_superface {A P} (hP : IsPlan A P) {B : Finset α}
    (hB : B ∈ P) (hne : B ≠ A) : ∃ C ∈ P, B ⊂ C ∧ C.card = B.card + 1 := by
  obtain ⟨a, -, h, h'⟩ := hP.exists_step hB hP.domain_mem ((hP.subset_of_mem hB).ssubset_of_ne hne)
  exact ⟨_, h', Finset.ssubset_insert h, Finset.card_insert_of_notMem h⟩

/-- The image of a plan along an injection is a plan. -/
theorem isPlan_image {β} [DecidableEq β] {A : Finset α} {P} (f : α ↪ β) (hP : IsPlan A P) :
    IsPlan (A.image f) (P.image (Finset.image f)) where
  subset_of_mem h := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h
    exact Finset.image_subset_image (hP.subset_of_mem hS)
  domain_mem := Finset.mem_image_of_mem _ hP.domain_mem
  empty_mem := Finset.mem_image.mpr ⟨∅, hP.empty_mem, rfl⟩
  inter_mem h h' := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h'
    exact Finset.mem_image.mpr ⟨_, hP.inter_mem hS hT, Finset.image_inter _ _ f.injective⟩
  exists_step h h' hST := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h'
    obtain ⟨a, ha, h, h'⟩ := hP.exists_step hS hT ((Finset.image_ssubset_image f.injective).mp hST)
    exact ⟨f a, Finset.mem_image_of_mem _ ha, by simpa using h,
      Finset.mem_image.mpr ⟨_, h', Finset.image_insert _ _ _⟩⟩

/-- Pullback of a plan on `Fin n` along `f : Fin m ↪ Fin n` whose range is a visible face:
`{C ⊆ Fin m | f[C] ∈ P}` is a plan on `Fin m`. -/
theorem pullback_isPlan_fin {n m} (f : Fin m ↪ Fin n) {P} (hP : IsPlan Finset.univ P)
    (hr : Finset.univ.image f ∈ P) :
    IsPlan Finset.univ (Finset.univ.powerset.filter fun C => C.image f ∈ P) where
  subset_of_mem _ := Finset.subset_univ _
  domain_mem := by simpa using hr
  empty_mem := by simpa using hP.empty_mem
  inter_mem h h' := by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at h h' ⊢
    exact (Finset.image_inter _ _ f.injective).symm ▸ hP.inter_mem h h'
  exists_step h h' hST := by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at h h' ⊢
    obtain ⟨_, ha, hS, hP⟩ := hP.exists_step h h' ((Finset.image_ssubset_image f.injective).mpr hST)
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
    exact ⟨a, ha', fun h => hS (Finset.mem_image_of_mem _ h), by rwa [Finset.image_insert]⟩

/-- Attach a prescribed one-point plan over any visible face. Both the old whole and the candidate
face retain their plans literally. -/
theorem IsPlan.attach_one_over_face {A B : Finset α} {P Q} {x : α} (hP : IsPlan A P) (hB : B ∈ P)
    (hx : x ∉ A) (hQ : IsPlan (B ∪ {x}) Q) (hBQ : B ∈ Q)
    (hres : restrictPlan Q B = restrictPlan P B) :
    ∃ R, IsPlan (A ∪ {x}) R ∧ A ∈ R ∧ restrictPlan R A = P ∧
      B ∪ {x} ∈ R ∧ restrictPlan R (B ∪ {x}) = Q := by
  have hBA := hP.subset_of_mem hB
  have hxB := fun h => hx (hBA h)
  have hPQ {S} (h : S ⊆ B) : S ∈ P ↔ S ∈ Q := by
    simpa [restrictPlan, h] using (Finset.ext_iff.mp hres S).symm
  have hPA {S} := @hP.subset_of_mem S
  have hQB {S} := @hQ.subset_of_mem S
  have hPx {S} (h : S ∈ P) : x ∉ S := fun h' => hx (hPA h h')
  have hPQ' {S} (h : S ∈ Q) (h' : x ∉ S) : S ∈ P :=
    (hPQ fun y hy => (Finset.mem_union.mp (hQB h hy)).resolve_right (by grind)).mpr h
  have hR {S} : S ∈ P ∪ Q ∪ (P.filter (B ⊆ ·)).image (insert x) ↔
      S ∈ P ∨ S ∈ Q ∨ ∃ T ∈ P, B ⊆ T ∧ insert x T = S := by
    simp [or_assoc, and_assoc]
  have hQB' {S} (h : S ∈ Q) : S ⊆ insert x B := by grind
  have hinter {S T} (hS : S ∈ P) (hT : T ∈ Q) : S ∩ T ∈ P := by
    have := hP.inter_mem hS ((hPQ Finset.inter_subset_right).mpr (hQ.inter_mem hT hBQ))
    rwa [show S ∩ (T ∩ B) = S ∩ T by grind] at this
  have hu (S : Finset α) : S ∪ {x} = insert x S := by grind
  rw [hu] at hQ
  simp only [hu]
  refine ⟨P ∪ Q ∪ (P.filter (B ⊆ ·)).image (insert x), ⟨fun h => ?_, ?_, ?_, fun h h' => ?_,
    fun {S T} h h' hST => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rcases hR.mp h with h | h | ⟨T, hT, -, rfl⟩
    exacts [(hPA h).trans (Finset.subset_insert _ _), (hQB' h).trans
      (Finset.insert_subset_insert _ hBA), Finset.insert_subset_insert _ (hPA hT)]
  · exact hR.mpr (.inr (.inr ⟨A, hP.domain_mem, hBA, rfl⟩))
  · exact hR.mpr (.inl hP.empty_mem)
  · rw [hR] at h h' ⊢
    rcases h with h | h | ⟨S, h, hS, rfl⟩ <;> rcases h' with h' | h' | ⟨T, h', hT, rfl⟩
    · exact .inl (hP.inter_mem h h')
    · exact .inl (hinter h h')
    · exact .inl (by rw [Finset.inter_insert_of_notMem (hPx h)]; exact hP.inter_mem h h')
    · exact .inl (by rw [Finset.inter_comm]; exact hinter h' h)
    · exact .inr (.inl (hQ.inter_mem h h'))
    · exact .inr (.inl (by rwa [Finset.inter_eq_left.mpr ((hQB' h).trans
        (Finset.insert_subset_insert _ hT))]))
    · exact .inl (by rw [Finset.insert_inter_of_notMem (hPx h')]; exact hP.inter_mem h h')
    · exact .inr (.inl (by rwa [Finset.inter_eq_right.mpr ((hQB' h').trans
        (Finset.insert_subset_insert _ hS))]))
    · exact .inr (.inr ⟨_, hP.inter_mem h h', Finset.subset_inter hS hT,
        Finset.insert_inter_distrib S T x⟩)
  · rw [hR] at h h'
    simp only [hR]
    have hSP (hx : x ∉ S) : S ∈ P := by
      rcases h with h | h | ⟨T, h, -, rfl⟩
      exacts [h, hPQ' h hx, absurd (Finset.mem_insert_self _ _) hx]
    rcases h' with h' | h' | ⟨T, h', hT, rfl⟩
    · obtain ⟨a, ha, haS, hi⟩ := hP.exists_step (hSP fun h => hPx h' (hST.1 h)) h' hST
      exact ⟨a, ha, haS, .inl hi⟩
    · have hS : S ∈ Q := by
        rcases h with h | h | ⟨S, h, hS, rfl⟩
        · exact (hPQ ((Finset.subset_insert_iff_of_notMem (hPx h)).mp (hST.1.trans (hQB' h')))).mp h
        · exact h
        · exact absurd ((hQB' h').trans (Finset.insert_subset_insert _ hS)) hST.2
      obtain ⟨a, ha, haS, hi⟩ := hQ.exists_step hS h' hST
      exact ⟨a, ha, haS, .inr (.inl hi)⟩
    · by_cases hxS : x ∈ S
      · have : S ∈ Q ∧ S ≠ insert x B ∨ ∃ T ∈ P, B ⊆ T ∧ insert x T = S := by
          rcases h with h | h | h
          · exact absurd hxS (hPx h)
          · by_cases he : S = insert x B
            exacts [.inr ⟨B, hB, subset_rfl, he.symm⟩, .inl ⟨h, he⟩]
          · exact .inr h
        rcases this with ⟨h, hne⟩ | ⟨S, h'', hS, rfl⟩
        · obtain ⟨a, ha, haS, hi⟩ := hQ.exists_step h hQ.domain_mem ((hQB' h).ssubset_of_ne hne)
          exact ⟨a, Finset.insert_subset_insert _ hT ha, haS, .inr (.inl hi)⟩
        · obtain ⟨a, ha, haS, hi⟩ := hP.exists_step h'' h'
            ⟨(Finset.insert_subset_insert_iff (hPx h'')).mp hST.1,
              fun h => hST.2 (Finset.insert_subset_insert _ h)⟩
          exact ⟨a, Finset.mem_insert_of_mem ha, fun h => (Finset.mem_insert.mp h).elim
            (fun he => hPx h' (he ▸ ha)) haS, .inr (.inr ⟨_, hi,
            hS.trans (Finset.subset_insert _ _), Finset.insert_comm _ _ _⟩)⟩
      · by_cases he : S = T
        · exact ⟨x, Finset.mem_insert_self _ _, hxS, .inr (.inr ⟨T, h', hT, he ▸ rfl⟩)⟩
        · obtain ⟨a, ha, haS, hi⟩ := hP.exists_step (hSP hxS) h'
            (((Finset.subset_insert_iff_of_notMem hxS).mp hST.1).ssubset_of_ne he)
          exact ⟨a, Finset.mem_insert_of_mem ha, haS, .inl hi⟩
  · exact hR.mpr (.inl hP.domain_mem)
  · ext S
    simp only [restrictPlan, Finset.mem_inter, Finset.mem_powerset, hR]
    refine ⟨?_, fun h => ⟨.inl h, hPA h⟩⟩
    rintro ⟨h | h | ⟨T, -, -, rfl⟩, hS⟩
    exacts [h, hPQ' h fun h => hx (hS h), absurd (hS (Finset.mem_insert_self _ _)) hx]
  · exact hR.mpr (.inr (.inl hQ.domain_mem))
  · ext S
    simp only [restrictPlan, Finset.mem_inter, Finset.mem_powerset, hR]
    refine ⟨?_, fun h => ⟨.inr (.inl h), hQB' h⟩⟩
    rintro ⟨h | h | ⟨T, h, hT, rfl⟩, hS⟩
    · exact (hPQ ((Finset.subset_insert_iff_of_notMem (hPx h)).mp hS)).mp h
    · exact h
    · rw [((Finset.insert_subset_insert_iff (hPx h)).mp hS).antisymm hT]
      exact hQ.domain_mem

/-- Partial pullback of a plan along an embedding of index sets (the plan-level shadow of the
`TypeTower` partial `pull`): for `f : Fin n ↪ Fin m` and `P` on `Fin m`, the pullback is
`{C ⊆ Fin n | f[C] ∈ P}` when the range `f[Fin n]` is a visible face of `P`, and `none`
otherwise. -/
def pullbackPlan {n m} (f : Fin n ↪ Fin m) (P : Finset (Finset (Fin m))) :
    Option (Finset (Finset (Fin n))) :=
  if _ : Finset.univ.image f ∈ P then
    some (Finset.univ.powerset.filter fun C => C.image f ∈ P)
  else
    none

theorem pullbackPlan_eq_some {n m} (f : Fin n ↪ Fin m) {P}
    (hr : Finset.univ.image f ∈ P) :
    pullbackPlan f P =
      some (Finset.univ.powerset.filter fun C => C.image f ∈ P) :=
  dite_eq_left hr

theorem pullbackPlan_eq_none {n m} (f : Fin n ↪ Fin m) {P}
    (hr : Finset.univ.image f ∉ P) :
    pullbackPlan f P = none :=
  dite_eq_right hr

/-- Pullback along the identity is the identity on plans on `Fin n`. -/
theorem pullbackPlan_refl {n P} (hP : IsPlan Finset.univ P) :
    pullbackPlan (Function.Embedding.refl (Fin n)) P = some P := by
  rw [pullbackPlan_eq_some _ (by
    simpa [Function.Embedding.coe_refl] using hP.domain_mem)]
  congr
  grind [Function.Embedding.coe_refl, Finset.image_id]

/-- **Conditional composition** of pullbacks (Knight, Lemma 2.1.11 style): when the
intermediate pullback `pullbackPlan g P` is defined (i.e. the range of `g` is visible), pulling
it back further along `f` agrees with the pullback along the composite `f.trans g` — including
definedness.  Nothing is asserted when the intermediate face is invisible, which is exactly the
conditional `pull_trans` law of `TypeTower`.  Holds for an arbitrary family `P`. -/
theorem pullbackPlan_trans {ℓ m n} (f : Fin ℓ ↪ Fin m) (g : Fin m ↪ Fin n)
    {P Q}
    (hQ : pullbackPlan g P = some Q) :
    pullbackPlan f Q = pullbackPlan (f.trans g) P := by
  by_cases hg : Finset.univ.image g ∈ P
  · rw [pullbackPlan_eq_some g hg, Option.some.injEq] at hQ
    subst hQ
    have key : ∀ C : Finset _,
        C.image f ∈ Finset.univ.powerset.filter
          (fun D => D.image g ∈ P) ↔ C.image (f.trans g) ∈ P := by
      simp [Finset.image_image]
    by_cases hf : Finset.univ.image f ∈ Finset.univ.powerset.filter
        fun D => D.image g ∈ P
    · rw [pullbackPlan_eq_some f hf, pullbackPlan_eq_some _ (by grind)]
      aesop
    grind [pullbackPlan_eq_none]
  grind [pullbackPlan_eq_none]

/-- One-point extension: a plan `P` on `A` and a fresh point `x ∉ A` yield a plan `Q` on
`A ∪ {x}` in which `A` is visible and whose restriction to `A` is `P`. -/
theorem isPlan_extend_one {A : Finset α} {P : Finset (Finset α)} {x : α} (hx : x ∉ A)
    (hP : IsPlan A P) : ∃ Q : Finset (Finset α), IsPlan (A ∪ {x}) Q ∧ A ∈ Q ∧ restrictPlan Q A = P := by
  obtain ⟨R, h, h', h'', -⟩ := hP.attach_one_over_face (Q := {∅, {x}}) hP.empty_mem hx
    ⟨by simp, by simp, by simp, by grind, by grind⟩ (by simp) (by
      ext S
      simp +contextual [restrictPlan, hP.empty_mem])
  exact ⟨R, h, h', h''⟩

end Plan

end VaughtConjecture.AmalgamationPlan
