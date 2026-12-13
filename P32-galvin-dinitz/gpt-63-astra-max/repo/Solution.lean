/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Stable matchings, Galvin's theorem and the Dinitz problem

We use an edge type with two endpoint maps. The same kernel construction gives a stable
matching, the two-colour recolouring step in Kőnig's theorem, and the colour classes in
Galvin's list colouring. The edges can be graph edges or simply cells of an array.
-/

open Finset

/-- A kernel of the preference digraph on `s`. An edge belongs to `K` iff it is in `s` and
neither endpoint strictly prefers any edge in `K`. Smaller ranks are better; ties are allowed. -/
lemma exists_kernel (l : E → M) (r : E → W) (a b : E → ℕ) :
    ∀ s : Finset E, ∃ K : Set E, ∀ x, K x ↔ x ∈ s ∧ ∀ y,
      a y < a x ∧ l x = l y ∨ r x = r y ∧ b y < b x → ¬K y := by
  classical
  apply eraseInduction
  intro s ih
  by_contra! bad
  -- Test the set of all left favourites. Each non-favourite in s loses to a left minimum,
  -- so failure must be at a favourite x beaten on the right by another favourite y.
  choose x hx using bad fun x => x ∈ s ∧ ∀ y ∈ s, l x = l y → a x ≤ a y
  have := exists_min_image {y ∈ s | l x = l y} a ⟨x, by grind⟩
  -- Delete x. In the smaller kernel, y is either chosen or beaten on the right.
  -- Either way the right endpoint still rejects x, so the kernel works for s too.
  specialize bad (ih x ?_).choose
  all_goals grind

/-- **Gale–Shapley.** With strict preferences, two edges of a kernel cannot share an
endpoint, and each acceptable pair outside it loses to a matched pair. -/
public theorem ListEdgeColouring.gale_shapley {M W : Type*} [Finite M] [Finite W]
    (E : M → W → Prop) (rm : M → W → ℕ) (rw : W → M → ℕ)
    (hrm : ∀ m, Function.Injective (rm m)) (hrw : ∀ w, Function.Injective (rw w)) :
    ∃ μ : M → W → Prop, (∀ m w, μ m w → E m w) ∧
      (∀ m w w', μ m w → μ m w' → w = w') ∧ (∀ m m' w, μ m w → μ m' w → m = m') ∧
      ∀ m w, E m w → ¬ μ m w →
        (∃ w', μ m w' ∧ rm m w' < rm m w) ∨ (∃ m', μ m' w ∧ rw w m' < rw w m) :=
  ⟨(exists_kernel Prod.fst Prod.snd rm.uncurry (rw.uncurry.comp Prod.swap)
      (Set.ofPred E.uncurry).toFinite.toFinset).choose.curry,
    by grind [Function.Injective, Set.Finite.mem_toFinset]⟩

/-- List colouring for bipartite multigraphs. The two copies of `V` are separate: two
edges meet if they agree under `l` or under `r`. Each fibre has at most `n` edges. -/
lemma list_colour_edges [Fintype E] [DecidableEq V] (l r : E → V)
    (deg : ∀ v f, f = l ∨ f = r → #{x | v = f x} ≤ n)
    (L : E → Finset C) (len : ∀ x, n ≤ #(L x)) :
    let apart x y := x = y ∨ l x ≠ l y ∧ r x ≠ r y
    ∃ f : E → C, (∀ x, f x ∈ L x) ∧ ∀ x y, f x = f y → apart x y := by
  intro apart
  rw [← card_range n] at deg len
  classical
  choose K hK using exists_kernel l r
  -- Kőnig: first colour the edges with numbers below n. Taking y = x gives the bound.
  choose p hp using show ∃ p : E → ℕ, ∀ x ∈ univ, ∀ y ∈ univ,
      p x = p y → p x ∈ Set.Iio n ∧ apart x y by
    refine univ.induction_on ⟨0, by simp⟩ ?_
    intro e s he
    choose p h
    -- At either end f of the new edge e, the fibre minus e uses fewer than n colours.
    choose! spare hspare using fun f hf => exists_mem_notMem_of_card_lt_card
      ((card_image_le (f := p)).trans_lt
        ((card_erase_lt_of_mem (show e ∈ _ by simp)).trans_le (deg (f e) f hf)))
    let rank f x := if p x = spare f ∨ x = e then 0 else 1
    -- Recolour just e and the edges of the two spare colours (rank 0 at either end).
    -- When two of these edges meet, their ranks there are 0 and 1, so at most one is
    -- in K. If the rank-1 edge is rejected, it must lose here, since it has rank 0 at
    -- its other end. So the unique rank-0 edge here is in K. Both classes are matchings.
    exact ⟨fun x =>
      if rank l x + rank r x < 2 then
        if K (rank l) (rank r) (insert e s) x then spare l else spare r
      else p x, by grind⟩
  -- Process the union of the lists one colour at a time. A blocker y for x has smaller
  -- p at the same left endpoint or larger p at the same right endpoint. Equal labels
  -- cannot meet, so comparing labels tells `onFun` which endpoint to compare.
  -- If x is uncoloured, each processed colour in its list has a blocker. If x has
  -- colour c, the same equivalence says c is in its list and has no blocker.
  choose g hg using show ∃ g : E → Option C, ∀ x c, g x = none ∨ g x = some c →
      (g x = none ↔ c ∈ L x ∩ univ.biUnion L → ∃ y ≠ x, g y = c ∧
        Eq.onFun (if p y < p x then l else r) x y) by
    refine (univ.biUnion L).induction_on ⟨default, by simp⟩ ?_
    intro c T hc
    choose g hg
    -- Give c to a kernel of the uncoloured edges that list it, using opposite ranks.
    exact ⟨fun x => if K p (n - p ·) {x | g x = none ∧ c ∈ L x} x then c else g x, by grind⟩
  -- If x is still uncoloured, choose a blocker for every colour in its list. Their
  -- labels are distinct: equal labels would force the same endpoint, hence the same
  -- edge and colour. They must cover all n labels, but none can equal p x.
  exact ⟨fun x => (Option.ne_none_iff_exists'.mp fun hx => by
    let := Nonempty.intro x
    choose! blocker hblocker using fun c => (hg x c (.inl hx)).mp hx
    have := surjOn_of_injOn_of_card_le (p.comp blocker) ?_ ?_ (len x)
    all_goals grind [Set.MapsTo, Set.InjOn, Set.SurjOn]).choose, by grind⟩

/-- **Galvin's theorem.** Lists of size at least the maximum degree suffice for a
proper edge colouring of a finite bipartite graph. -/
public theorem ListEdgeColouring.galvin [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Colorable 2) (lists : G.edgeSet → Finset C)
    (hLists : ∀ e, G.maxDegree ≤ (lists e).card) :
    ∃ coloring : G.lineGraph.Coloring C, ∀ e, coloring e ∈ lists e := by
  classical
  -- Order the endpoints by the two-colouring, so shared vertices are on the same side.
  choose l r he using show ∀ e : G.edgeSet, ∃ x y, e.1 = s(x, y) ∧ hG.some x < hG.some y by
    rintro ⟨⟨⟩, h⟩
    grind [hG.some.valid h, Sym2.eq_swap]
  have h := list_colour_edges l r ?_ lists hLists
  · exact ⟨.mk h.choose (by grind [SimpleGraph.lineGraph_adj_iff_exists]), h.choose_spec.1⟩
  -- Each fibre injects into the set of edges incident to its vertex.
  intro v f hf
  grw [← G.degree_le_maxDegree v, ← G.card_incidenceFinset_eq_degree]
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro
  grind [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]

/-- **Dinitz's problem.** Use cells as edges: the two endpoint fibres are rows and columns. -/
public theorem ListEdgeColouring.dinitz (n : ℕ) (lists : Fin n → Fin n → Finset C)
    (hLists : ∀ i j, n ≤ (lists i j).card) :
    ∃ f : Fin n → Fin n → C, (∀ i j, f i j ∈ lists i j) ∧
      (∀ i j j', j ≠ j' → f i j ≠ f i j') ∧ (∀ i i' j, i ≠ i' → f i j ≠ f i' j) :=
  ⟨(list_colour_edges Prod.fst Prod.snd (by
      simp [← univ_product_univ, filter_product_left, filter_product_right, filter_eq])
      lists.uncurry (Prod.rec hLists)).choose.curry, by grind⟩
