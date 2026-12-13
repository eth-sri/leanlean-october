/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

public section

open Finset

theorem ListEdgeColouring.gale_shapley {M W : Type*} [Finite M] [Finite W] (E : M → W → Prop)
    (rm : M → W → ℕ) (rw : W → M → ℕ) (hrm : ∀ m, Function.Injective <| rm m)
    (hrw : ∀ w, Function.Injective <| rw w) :
    ∃ μ : M → W → Prop, (∀ m w, μ m w → E m w) ∧
      (∀ m w w', μ m w → μ m w' → w = w') ∧ (∀ m m' w, μ m w → μ m' w → m = m') ∧
      ∀ m w, E m w → ¬ μ m w →
        (∃ w', μ m w' ∧ rm m w' < rm m w) ∨ ∃ m', μ m' w ∧ rw w m' < rw w m := by
  classical
  cases nonempty_fintype M
  cases nonempty_fintype W
  generalize hS : univ.filter (Function.uncurry E) = S
  induction S using strongInduction generalizing E with
  | H S ih =>
  let top m w := E m w ∧ ∀ v, E m v → rm m w ≤ rm m v
  rcases em (∃ m₁ m₂ w, top m₁ w ∧ top m₂ w ∧ rw w m₁ < rw w m₂) with ⟨m₁, m₂, w, _⟩ | _
  · let S' := S.erase (m₂, w)
    exact (ih S' (erase_ssubset <| by grind) (Function.curry (· ∈ S')) (by simp)).imp
      fun _ h => by
        have := h.2.2.2 m₁ w
        grind
  · refine ⟨top, ?_, ?_, ?_, fun m w _ _ => Or.inl <|
      (exists_min_image (univ.filter <| E m) (rm m) ⟨w, ?_⟩).imp fun _ _ => ?_⟩ <;>
      grind [Function.Injective]

open Classical in
lemma ListEdgeColouring.bipartite_galvin {V Color} [Fintype V]
    (E : Finset (V × V)) Δ
    (hdeg : ∀ b v, #(univ.filter fun w => cond b (v, w) (w, v) ∈ E) ≤ Δ)
    (L : _ → _) (hL : ∀ e ∈ E, Δ ≤ #(L e)) :
    ∃ c : E → Color, ∀ e, c e ∈ L e.1 ∧
      ∀ f, e ≠ f → e.1.1 = f.1.1 ∨ e.1.2 = f.1.2 → c e ≠ c f := by
  obtain ⟨φ, _⟩ : ∃ φ : _ → _, ∀ e ∈ E, φ e < Δ ∧
      ∀ f ∈ E, e ≠ f → e.1 = f.1 ∨ e.2 = f.2 → φ e ≠ φ f := by
    clear hL
    induction E using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert e₀ E _ ih =>
      obtain ⟨φ, _⟩ := ih fun b v => le_trans (card_le_card <| by grind) <| hdeg b v
      have free b := exists_mem_notMem_of_card_lt_card (t := range Δ) <|
        lt_of_le_of_lt (card_image_le (f := fun w => φ <| cond b (e₀.1, w) (w, e₀.2))) <|
          flip lt_of_lt_of_le (by simpa using hdeg b <| cond b e₀.1 e₀.2) <|
            card_erase_lt_of_mem (by grind : cond b e₀.2 e₀.1 ∈ _)
      obtain ⟨a, _⟩ := free true
      obtain ⟨b, _⟩ := free false
      let c m w k := (m, w) ∈ E ∧ φ (m, w) = k
      let RW := Relation.ReflTransGen (fun w₁ w₂ => ∃ m, c m w₁ a ∧ c m w₂ b) e₀.2
      have : ∀ m w, RW w → c m w b → ∃ w', RW w' ∧ c m w' a := by
        intro _ _ hw
        cases hw.cases_tail <;> grind
      exact ⟨fun e => if e ∈ E then if RW e.2 then Equiv.swap a b <| φ e else φ e else a, by grind⟩
  obtain ⟨idx, _⟩ := Countable.exists_injective_nat V
  let rm m w := if (m, w) ∈ E then φ (m, w) else Δ + idx w
  let rw w m := if (m, w) ∈ E then Δ - φ (m, w) else Δ + 1 + idx m
  let arc (e f : V × V) :=
    e.1 = f.1 ∧ rm e.1 f.2 < rm e.1 e.2 ∨ e.2 = f.2 ∧ rw e.2 f.1 < rw e.2 e.1
  have : ∀ e ∈ E, #(E.filter <| arc e) < #(L e) := by
    intro e _
    refine lt_of_le_of_lt (card_le_card_of_injOn φ (t := erase (range Δ) <| φ e) ?_ ?_) ?_ <;>
      grind [Set.MapsTo, Set.InjOn, card_erase_of_mem, card_range]
  clear hL
  revert this
  generalize E = U
  induction U using strongInduction generalizing L with
  | H U ih =>
  intro hLU
  rcases U.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · exact ⟨by grind, by simp⟩
  obtain ⟨κ, _⟩ := card_pos.1 <| pos_of_gt <| hLU e₀ he₀
  obtain ⟨μ, h⟩ := ListEdgeColouring.gale_shapley (Function.curry (· ∈ U.filter (κ ∈ L ·))) rm rw
    (by grind [Function.Injective]) (by
      intro _ _
      grind [Function.Injective, Nat.cast_inj])
  let K := U.filter <| Function.uncurry μ
  obtain ⟨c', _⟩ := ih (U \ K)
    ⟨sdiff_subset, by
      have := h.2.2.2 e₀.1 e₀.2
      simp [subset_iff, K]
      grind⟩
    ((erase · κ) ∘ L) fun e _ => by
      by_cases κ ∈ L e
      · have := h.2.2.2 e.1 e.2
        refine lt_of_lt_of_le (card_lt_card (t := U.filter <| arc e) ⟨?_, ?_⟩) ?_ <;>
          simp [subset_iff, K] <;> grind [card_erase_of_mem]
      · grw [sdiff_subset]
        grind [erase_eq_of_notMem]
  exact ⟨fun e => if h : e.1 ∈ K then κ else c' ⟨e.1, by grind⟩, by grind⟩

theorem ListEdgeColouring.galvin {V Color} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Colorable 2) (lists : G.edgeSet → Finset Color)
    (hLists : ∀ e, G.maxDegree ≤ #(lists e)) :
    ∃ coloring : G.lineGraph.Coloring Color, ∀ e, coloring e ∈ lists e := by
  obtain ⟨s⟩ := hG
  obtain ⟨c, _⟩ := ListEdgeColouring.bipartite_galvin
    (univ.filter <| Function.uncurry fun u v => s u = 0 ∧ G.Adj u v) G.maxDegree
    (fun _ v => flip le_trans (G.card_neighborFinset_eq_degree v ▸ G.degree_le_maxDegree v) <|
      card_le_card <| by grind [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm])
    (fun p => if h : Quot.mk _ p ∈ G.edgeSet then lists ⟨_, h⟩ else ∅)
    (by grind [SimpleGraph.mem_edgeSet])
  refine ⟨⟨fun e => c ⟨if s e.1.out.1 = 0 then e.1.out else e.1.out.swap, ?_⟩, ?_⟩, ?_⟩ <;>
    grind [Quot.out_eq, SimpleGraph.mem_edgeSet, SimpleGraph.lineGraph_adj_iff_exists,
      s.valid, SimpleGraph.adj_comm, SimpleGraph.top_adj, RelHom.coeFn_mk]

theorem ListEdgeColouring.dinitz {Symbol} n (lists : Fin n → Fin n → Finset Symbol)
    (hLists : ∀ i j, n ≤ #(lists i j)) :
    ∃ f : _ → _ → _, (∀ i j, f i j ∈ lists i j) ∧
      (∀ i j j', j ≠ j' → f i j ≠ f i j') ∧ ∀ i i' j, i ≠ i' → f i j ≠ f i' j := by
  obtain ⟨c, _⟩ := ListEdgeColouring.bipartite_galvin univ n (by simp)
    (Function.uncurry lists) (by grind)
  exact ⟨Function.curry (c ⟨·, mem_univ _⟩), by grind⟩
