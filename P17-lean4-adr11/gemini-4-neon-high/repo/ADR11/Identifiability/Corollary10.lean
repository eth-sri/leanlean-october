module

public import ADR11.MSC.MultiSample

@[expose] public section

namespace ADR11

open Finset

universe u

variable {X : Type u} [Fintype X] [DecidableEq X]

theorem c10_of_theorem9
    (thm9 : ∀ {Y : Type u} [Fintype Y] [DecidableEq Y], 5 ≤ Fintype.card Y →
      ∀ τ τ' : SpeciesTree Y, τ.unrootedDist id = τ'.unrootedDist id → τ.SameRootedMetricTree τ')
    (ℓ : X → ℕ) (hℓ : ∀ x, 0 < ℓ x)
    (hcond : (4 ≤ Fintype.card X ∧ ∃ x, 2 ≤ ℓ x) ∨
      (Fintype.card X = 3 ∧ ∃ x y, x ≠ y ∧ 2 ≤ ℓ x ∧ 2 ≤ ℓ y))
    (σ σ' : SpeciesTree X)
    (h : σ.unrootedDist (Sigma.fst : (Σ x, Fin (ℓ x)) → X) =
      σ'.unrootedDist (Sigma.fst : (Σ x, Fin (ℓ x)) → X)) :
    σ.SameRootedMetricTree σ' ∧ ∀ x, 2 ≤ ℓ x → σ.length {x} = σ'.length {x} := by
  let keepTwo : (Σ x, Fin (min (ℓ x) 2)) ↪ (Σ x, Fin (ℓ x)) :=
    ⟨fun p => ⟨p.1, Fin.castLE (min_le_left _ _) p.2⟩, fun ⟨x, i⟩ ⟨y, j⟩ e => by
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e; simp_all [Fin.ext_iff]⟩
  set s' : (Σ x, Fin (min (ℓ x) 2)) → X := Sigma.fst
  have h' : σ.unrootedDist s' = σ'.unrootedDist s' := funext fun T' => by
    change σ.unrootedDist ((Sigma.fst : (Σ x, Fin (ℓ x)) → X) ∘ keepTwo) T' =
      σ'.unrootedDist ((Sigma.fst : (Σ x, Fin (ℓ x)) → X) ∘ keepTwo) T'
    rw [σ.unrootedDist_comp_embedding, σ'.unrootedDist_comp_embedding, h]
  have hsurj : Function.Surjective s' := fun x => ⟨⟨x, ⟨0, lt_min (hℓ x) (by norm_num)⟩⟩, rfl⟩
  have hfib x : #(univ.filter fun l : (Σ y, Fin (min (ℓ y) 2)) => l.1 = x) = min (ℓ x) 2 := by
    rw [show (univ.filter fun p : (Σ y, Fin (min (ℓ y) 2)) => p.1 = x) =
        (univ : Finset (Fin (min (ℓ x) 2))).map ⟨Sigma.mk x, sigma_mk_injective⟩ by
      ext ⟨y, i⟩; simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun e => e ▸ ⟨i, rfl⟩, fun ⟨_, hj⟩ => (Sigma.mk.inj_iff.1 hj).1.symm⟩, card_map, card_univ, Fintype.card_fin]
  have h2 x : #(univ.filter fun l => s' l = x) ≤ 2 := (hfib x).le.trans (min_le_right _ _)
  have h5 : 5 ≤ Fintype.card (Σ x, Fin (min (ℓ x) 2)) := by
    rw [Fintype.card_sigma, show ∑ x, Fintype.card (Fin (min (ℓ x) 2)) =
        Fintype.card X + #(univ.filter fun x => 2 ≤ ℓ x) by
      simp_rw [Fintype.card_fin, show ∀ x, min (ℓ x) 2 = 1 + if 2 ≤ ℓ x then 1 else 0 from fun x => by have := hℓ x; split_ifs <;> omega]
      simp [sum_add_distrib]]
    rcases hcond with ⟨h4, x, hx⟩ | ⟨h3, x, y, hxy, hx, hy⟩
    · have : 1 ≤ #(univ.filter fun z => 2 ≤ ℓ z) := card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩⟩; omega
    · have : 2 ≤ #(univ.filter fun z => 2 ≤ ℓ z) := one_lt_card.2 ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩, y, mem_filter.2 ⟨mem_univ y, hy⟩, hxy⟩; omega
  have hext : (σ.extend s' hsurj).unrootedDist id = (σ'.extend s' hsurj).unrootedDist id := by
    have e1 (τ : SpeciesTree X) : (τ.extend s' hsurj).unrootedDist id = τ.unrootedDist s' :=
      funext fun T => by unfold SpeciesTree.unrootedDist; simp_rw [← τ.rootedDist_extend hsurj h2]
    rw [e1, e1, h']
  obtain ⟨hc, hlen⟩ := SpeciesTree.sameRootedMetricTree_of_extend (by rcases hcond with ⟨h4, -⟩ | ⟨h3, -⟩ <;> omega)
    σ σ' hsurj (thm9 h5 _ _ hext)
  exact ⟨hc, fun x hx => hlen x (by rw [hfib, min_eq_right hx])⟩

end ADR11
