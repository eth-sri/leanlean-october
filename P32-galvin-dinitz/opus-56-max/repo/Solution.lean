/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Proofs of the statements in `Challenge.lean`

An edge set is modelled abstractly by a type `X` with end maps `v 0, v 1 : X → Y`.

* `kernel`: with ranks `p 0`, `p 1` at the two ends, every finite set `S` of edges has a *kernel*
  `K`: an edge of `S` lies in `K` iff no edge of `K` sharing an end with it has a smaller rank
  there. This is the existence of stable matchings.
* `main`: list edge colouring for degrees at most `n` and lists of size at least `n`, by induction
  on the set of edges. It contains Kőnig's theorem as the case of constant lists.

Gale–Shapley is `kernel` for the pairs `M × W`. Galvin's theorem and the Dinitz problem are
`main` for the edges of the graph and for the cells of the array.
-/

public section

open Classical

attribute [local simp] Set.InjOn Set.Subsingleton Relation.Comp SimpleGraph.incidenceSet
  Fintype.card_filter_piFinset_const Fin.forall_fin_succ_pi

variable (v : Fin 2 → X → Y)

/-- Kernels exist. By induction on `S`: if some edge that is best at its end `0` is beaten at its
end `1` by another such edge, then the kernel without it still works. Otherwise the edges that are
best at their end `0` form a kernel. -/
theorem kernel (p : _ → X → ℕ) (S : Finset X) :
    ∃ K : X → Prop, ∀ x, K x ↔ x ∈ S ∧ ∀ y i, K y → v i x = v i y → p i x ≤ p i y := by
  simp
  apply S.eraseInduction
  intro S ih
  choose! K _ using ih
  by_contra! h
  choose x _ using h fun x => x ∈ S ∧ ∀ y ∈ S, v 0 x = v 0 y → p 0 x ≤ p 0 y
  have := Finset.exists_min_image (S.filter (v 0 x = v 0 ·)) (p 0)
  grind [h (K x), Finset.filter_nonempty_iff]

/-- If at most `n` edges meet at every end, then colours can be chosen from lists `L` such that
every edge whose list has at least `n` colours gets one (`F k` is the class of colour `k`).

Induction step for a new edge `e`: constant lists give an `n`-colouring `f` of the old edges `S`,
and `a i` is a colour that is free at the end `i` of `e`. At the end where the free colour is
smaller, small colours are preferred, and at the other end large ones. In these ranks `p` fewer
than `n` edges beat any given edge. Now run through the colours `k` along a well-order and let
`F k` be the kernel of the uncoloured edges with `k` in their list. An edge that stays uncoloured
is beaten once for every colour of its list, each time in a different slot `(i, rank)`, so its
list has fewer than `n` colours. -/
theorem main [Fintype X] n (h : ∀ i u, Finset.card {x | v i x = u} ≤ n) :
    ∀ ⦃C⦄ (L : X → Finset C), ∃ F : C → Set X, ∀ x ∈ Finset.univ, n ≤ (L x).card →
      ∃ k ∈ L x, x ∈ F k ∧ ∀ i, Set.InjOn (v i) (F k) := by
  refine Finset.univ.induction_on ?_ ?_
  simp
  intro e S he ih C L
  cases exists_wellFoundedLT C
  choose! F f hf using by simpa using ih fun _ => (Finset.range n).map Equiv.ulift.symm.toEmbedding
  choose a ha using fun i => @Finset.exists_card_fiber_lt_of_card_lt_mul _ _ _ _ (.range n.succ)
    (Function.update f e n) 1 (by simpa using h i (v i e))
  simp at ha
  let p i x :=
    let c := Function.update f e (a i) x
    if i = a.argmin then c else n - 1 - c
  choose K hK using kernel v p
  replace hK k := WellFoundedLT.fix_eq
    (fun k F => K {x ∈ insert e S | k ∈ L x ∧ ∀ l h, ¬F l h x}) k ▸ hK _
  set F : C → _ := WellFoundedLT.fix _
  use Set.ofPred ∘ F
  have hp i : Set.InjOn (Function.prod (v i) (p i)) (insert e S) := by
    dsimp
    grind
  dsimp at *
  intro x
  have := @Finset.card_le_card_of_forall_subsingleton _ _
    (Relation.Comp F fun y t => v t.1 x = v t.1 y ∧ p t.1 y = t.2) (L x)
    (Finset.univ.sigma (Finset.range ∘ Function.swap p x))
  simp at this hK ⊢
  have := a.argmin_le
  grind

/-- **Gale–Shapley (1962).** For a bipartite acceptability relation `E` between finite sets `M`
and `W`, with strict preferences given by injective rank functions (`rm m w < rm m w'` means that
`m` prefers `w` to `w'`), there is a stable matching. -/
theorem ListEdgeColouring.gale_shapley {M W : Type*} [Finite M] [Finite W] (E : M → W → Prop)
    (rm : M → W → ℕ) (rw : W → M → ℕ) (hrm : ∀ m, Function.Injective (rm m))
    (hrw : ∀ w, Function.Injective (rw w)) :
    ∃ μ : M → W → Prop, (∀ m w, μ m w → E m w) ∧
      (∀ m w w', μ m w → μ m w' → w = w') ∧ (∀ m m' w, μ m w → μ m' w → m = m') ∧
      ∀ m w, E m w → ¬ μ m w →
        (∃ w', μ m w' ∧ rm m w' < rm m w) ∨ ∃ m', μ m' w ∧ rw w m' < rw w m := by
  choose K h using kernel ![Sum.inl ∘ Prod.fst, Sum.inr ∘ Prod.snd]
    ![rm.uncurry, rw.uncurry ∘ Prod.swap] (Set.ofPred E.uncurry).toFinite.toFinset
  use K.curry
  simp at *
  grind

/-- **Galvin's theorem (1995).** If every edge of a finite bipartite graph `G` has a list of at
least `Δ(G)` colours, then `G` has a proper edge colouring choosing every colour from the list of
its edge. The end `i` of an edge is its endpoint of colour `i` in a 2-colouring of `G`. -/
theorem ListEdgeColouring.galvin [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Colorable 2) (lists : G.edgeSet → Finset C)
    (hLists : ∀ e, G.maxDegree ≤ (lists e).card) :
    ∃ coloring : G.lineGraph.Coloring C, ∀ e, coloring e ∈ lists e := by
  choose F c h _ using main
    (fun i e => if hG.some e.1.out.1 = i then e.1.out.1 else e.1.out.2) _
    (fun i u => (Finset.card_le_card_of_injOn Subtype.val (by
      intro
      simp
      grind [Quot.out_eq]) Subtype.val_injective.injOn).trans
        (G.card_incidenceFinset_eq_degree u ▸ G.degree_le_maxDegree u)) lists
  simp_all [-Subtype.forall]
  refine ⟨.mk _ ?_, h⟩
  grind [SimpleGraph.lineGraph_adj_iff_exists, Quot.out_eq, SimpleGraph.mem_edgeSet,
    → hG.some.valid]

/-- **The Dinitz problem** (Galvin 1995). If every cell of an `n × n` array has a list of at least
`n` symbols, there is a choice of one symbol from each list with all symbols in each row distinct
and all symbols in each column distinct. -/
theorem ListEdgeColouring.dinitz n (lists : Fin n → Fin n → Finset A)
    (hLists : ∀ i j, n ≤ (lists i j).card) :
    ∃ f : _ → _ → A, (∀ i j, f i j ∈ lists i j) ∧
      (∀ i j j', j ≠ j' → f i j ≠ f i j') ∧ ∀ i i' j, i ≠ i' → f i j ≠ f i' j := by
  choose F c h _ using main Function.eval n (by simp [← Fintype.piFinset_univ])
    (lists.uncurry ∘ finTwoArrowEquiv _)
  simp_all
  exists _, h
  grind
