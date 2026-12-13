module

public import ADR11.Defs

@[expose] public section

namespace ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

def restrictClusters (S : Finset X) (H : Finset (Finset X)) : Finset (Finset S) :=
  (H.filter fun A => (A ∩ S).Nonempty).image fun A => A.subtype (· ∈ S)

def restrictSplits (S : Finset X) (T : Finset (Finset X)) : Finset (Finset S) :=
  (T.filter fun A => (A ∩ S).Nonempty ∧ (Aᶜ ∩ S).Nonempty).image fun A => A.subtype (· ∈ S)

theorem mem_unroot {G : Finset (Finset X)} {A : Finset X} :
    A ∈ unroot G ↔ (A ∈ G ∧ A ≠ univ) ∨ (Aᶜ ∈ G ∧ Aᶜ ≠ univ) := by
  simp only [unroot, mem_union, mem_erase, mem_image]
  exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)
      fun ⟨B, ⟨h1, h2⟩, h3⟩ => Or.inr (by subst h3; simpa using ⟨h2, h1⟩),
    fun h => h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)
      fun ⟨h1, h2⟩ => Or.inr ⟨Aᶜ, ⟨h2, h1⟩, compl_compl A⟩⟩

theorem compl_mem_unroot {G : Finset (Finset X)} {A : Finset X} :
    Aᶜ ∈ unroot G ↔ A ∈ unroot G := by
  rw [mem_unroot, mem_unroot, compl_compl, or_comm]

theorem subtype_compl {S : Finset X} (A : Finset X) :
    Aᶜ.subtype (· ∈ S) = (A.subtype (· ∈ S))ᶜ := by ext x; simp

omit [Fintype X] in
theorem mem_iff_of_subtype_eq {S A B : Finset X}
    (h : A.subtype (· ∈ S) = B.subtype (· ∈ S)) {x : X} (hx : x ∈ S) : x ∈ A ↔ x ∈ B := by
  simpa only [mem_subtype, eq_iff_iff] using congrArg ((⟨x, hx⟩ : S) ∈ ·) h

namespace SpeciesTree

theorem unrootedLength_compl (σ : SpeciesTree X) (A : Finset X) :
    σ.unrootedLength Aᶜ = σ.unrootedLength A :=
  Finset.sum_congr (filter_congr fun _ _ => by rw [compl_compl, or_comm]) fun _ _ => rfl

noncomputable def restrictLength (σ : SpeciesTree X) (S : Finset X) (C : Finset S) : ℝ :=
  ∑ A ∈ σ.clusters with A ≠ univ ∧ A.subtype (· ∈ S) = C, σ.length A

noncomputable def restrict (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty) : SpeciesTree S where
  clusters := restrictClusters S σ.clusters
  univ_mem := mem_image.2 ⟨univ, mem_filter.2 ⟨σ.univ_mem, by simpa using hS⟩, by simp⟩
  singleton_mem x := mem_image.2 ⟨{x.1}, mem_filter.2 ⟨σ.singleton_mem x.1, ⟨x.1, by simp [x.2]⟩⟩,
    by ext ⟨y, _⟩; simp [Subtype.ext_iff]⟩
  nonempty_of_mem C hC := by
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
    obtain ⟨y, hy⟩ := (mem_filter.1 hA).2
    exact ⟨⟨y, (mem_inter.1 hy).2⟩, by simp [(mem_inter.1 hy).1]⟩
  laminar C hC D hD := by
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hD
    rcases σ.laminar A (mem_filter.1 hA).1 B (mem_filter.1 hB).1 with h | h | h
    · exact Or.inl (subtype_mono h)
    · exact Or.inr (Or.inl (subtype_mono h))
    · exact Or.inr (Or.inr (disjoint_left.2 fun _ ha hb => disjoint_left.1 h (mem_subtype.1 ha) (mem_subtype.1 hb)))
  length := σ.restrictLength S
  length_pos C hC hCu := by
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
    refine sum_pos (fun B hB => σ.length_pos B (mem_filter.1 hB).1 (mem_filter.1 hB).2.1)
      ⟨A, mem_filter.2 ⟨(mem_filter.1 hA).1, fun h => hCu (h ▸ subtype_univ _), rfl⟩⟩

end SpeciesTree

end ADR11
