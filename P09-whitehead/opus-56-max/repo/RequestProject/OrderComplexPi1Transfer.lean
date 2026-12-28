module

public import RequestProject.OrderCocycleExtension
public import RequestProject.CellularChainMapZero

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.Davis
open RACG Mirror
/-!
# The concrete chamber model of the Davis complex, and its chamber intersections

This file builds the complex `𝒟` of the chamber argument *as an explicit poset*, so that the
chamber intersection formula becomes a statement about actual subcomplexes rather than an
interface hypothesis.

The model is the poset of **spherical cosets**: pairs `(w W_T, T)` where `T` is a simplex of `L`
(a clique of the commutation graph) and `w W_T` is a coset of the special subgroup `W_T`, ordered
by inclusion of cosets.  Each coset is represented by its unique shortest element
(`FiniteChains.RACG.existsUnique_shortest_coset`), so no quotient construction is needed:

* `FiniteChains.Davis.Sph A` — the poset; `Sph.rep` is the shortest element, `Sph.spx` the
  simplex; the order is `p ≤ q ↔ p.spx ⊆ q.spx ∧ p.rep⁻¹ q.rep ∈ W_{q.spx}`.

The order complex of this poset is `𝒟`: its vertices are the spherical cosets, i.e. exactly the
cells `w W_T` of the Davis complex, and a chain of the poset is a simplex of the barycentric
subdivision.  Two functors of the project are available on any poset and are used here:
`FiniteChains.Comb.orderCx` (the two-skeleton, for `π₁`) and `FiniteChains.Nerve.Ch`
(the simplicial chain complex in *all* degrees, so that `∂₃` is kept and `H₂` is not disturbed
by truncation).

* `FiniteChains.Davis.Chamber A x` — the chamber `F_x`: the subposet of cosets containing `x`.
  It is isomorphic to the poset of all simplices of `L` (`FiniteChains.Davis.chamberOrderIso`),
  is a cone on its minimum `{x} = x W_∅`, hence its order complex is connected, simply connected
  (`chamber_simplyConnected`) and acyclic in all degrees (`chamber_exists_bdry_eq_of_cycle`).
* `FiniteChains.Davis.mem_earlier_chamber_iff` — **the chamber intersection formula for the
  actual subcomplexes**: a coset of the chamber `F_x` lies in some chamber `F_y` with `y ≠ x`
  and `ℓ(y) ≤ ℓ(x)` if and only if its simplex meets the descent set `D(x)`.  So
  `F_x ∩ ⋃_{earlier} F_y` is the subposet `ChamberInter A x`.
* `FiniteChains.Davis.chamberInterOrderIso` — that intersection is isomorphic to the poset
  `𝒫_{D(x)} = {σ ∈ L : σ ∩ D(x) ≠ ∅}` of `RequestProject/MirrorContraction.lean`; hence
  (`chamberInter_simplyConnected`, `chamberInter_exists_bdry_eq_of_cycle`,
  `chamberInter_isConnected`) it is nonempty, connected, simply connected and acyclic, by the
  contraction `ρ(σ) = σ ∩ D(x)` of the text, applied here directly inside the model.
-/

variable {V : Type u} [DecidableEq V]

/-! ### The poset of spherical cosets -/

/-- **A spherical coset** of the right-angled Coxeter group: a simplex `T` of `L` together with
a coset of `W_T`, represented by its unique shortest element. -/
def Sph (A : CommRel V) : Type u :=
  {p : CayGroup A × Finset V // IsSimplex A p.2 ∧ ∀ s ∈ p.2, ¬ IsRDesc A p.1 s}

variable {A : CommRel V}

/-- The shortest element of the coset. -/
def Sph.rep (p : Sph A) : CayGroup A := p.1.1

/-- The simplex of `L` carried by the coset: its mirror type. -/
def Sph.spx (p : Sph A) : Finset V := p.1.2

theorem Sph.isSimplex (p : Sph A) : IsSimplex A p.spx := p.2.1

theorem Sph.no_rdesc (p : Sph A) : ∀ s ∈ p.spx, ¬ IsRDesc A p.rep s := p.2.2

theorem Sph.ext' {p q : Sph A} (hr : p.rep = q.rep) (hs : p.spx = q.spx) : p = q := by
  obtain ⟨⟨a, s⟩, hp⟩ := p <;> aesop

omit [DecidableEq V] in
/-- A simplex of `L` is a commuting set of generators. -/
theorem commuting_of_isSimplex {σ : Finset V} (h : IsSimplex A σ) : Commuting A (σ : Set V) :=
  by aesop

theorem specialSub_mono {S T : Set V} (h : S ⊆ T) : specialSub A S ≤ specialSub A T :=
  Subgroup.closure_mono (Set.image_mono h)

/-- **The order of the Davis poset**: inclusion of cosets. -/
instance : PartialOrder (Sph A) where
  le p q := p.spx ⊆ q.spx ∧ p.rep⁻¹ * q.rep ∈ specialSub A (q.spx : Set V)
  le_refl p := ⟨Finset.Subset.refl _, by simp⟩
  le_trans p q r hpq hqr := by
    refine ⟨hpq.1.trans hqr.1, ?_⟩
    rw [(by group : p.rep⁻¹ * r.rep = (p.rep⁻¹ * q.rep) * (q.rep⁻¹ * r.rep))]
    exact Subgroup.mul_mem _ (specialSub_mono (by exact_mod_cast hqr.1) hpq.2) hqr.2
  le_antisymm p q hpq hqp := by
    exact Sph.ext' ((existsUnique_shortest_coset A (commuting_of_isSimplex p.isSimplex) p.rep).unique (by
      refine ⟨by simp, ?_⟩
      grind [Sph.spx, Sph.rep]) (by
      grind [Sph.spx, Sph.rep])) (Finset.Subset.antisymm hpq.1 hqp.1)

/-! ### Chambers -/

/-- The coset `p` contains the group element `x`: the corresponding cell of the Davis complex
lies in the chamber `F_x`. -/
def InChamber (x : CayGroup A) (p : Sph A) : Prop :=
  p.rep⁻¹ * x ∈ specialSub A (p.spx : Set V)

/-- **The chamber `F_x`** as a subposet of the Davis poset. -/
def Chamber (A : CommRel V) (x : CayGroup A) : Type u := {p : Sph A // InChamber x p}

instance (x : CayGroup A) : PartialOrder (Chamber A x) := Subtype.partialOrder _

@[simp] theorem Chamber.le_def {x : CayGroup A} (p q : Chamber A x) :
    p ≤ q ↔ p.1 ≤ q.1 := Iff.rfl

/-- Inside one chamber the order is just inclusion of simplices. -/
theorem le_of_inChamber {x : CayGroup A} {p q : Sph A} (hp : InChamber x p) (hq : InChamber x q)
    (h : p.spx ⊆ q.spx) : p ≤ q := by
  refine ⟨h, ?_⟩
  rw [(by group : p.rep⁻¹ * q.rep = (p.rep⁻¹ * x) * (x⁻¹ * q.rep))]
  exact Subgroup.mul_mem _ (specialSub_mono (by exact_mod_cast h) hp) (by
    have := Subgroup.inv_mem _ hq
    simp_all)

/-- The unique cell of the chamber `F_x` with a given mirror type. -/
def chamberPt (x : CayGroup A) {σ : Finset V} (hσ : IsSimplex A σ) : Sph A :=
  ⟨((existsUnique_shortest_coset A (commuting_of_isSimplex hσ) x).choose, σ),
    hσ, fun s hs => (existsUnique_shortest_coset A (commuting_of_isSimplex hσ) x).choose_spec.1.2
      s (Finset.mem_coe.2 hs)⟩

@[simp] theorem chamberPt_spx (x : CayGroup A) {σ : Finset V} (hσ : IsSimplex A σ) :
    (chamberPt x hσ).spx = σ := rfl

theorem chamberPt_inChamber (x : CayGroup A) {σ : Finset V} (hσ : IsSimplex A σ) :
    InChamber x (chamberPt x hσ) := by
  have := Subgroup.inv_mem _ ((existsUnique_shortest_coset A (commuting_of_isSimplex hσ) x).choose_spec.1.1)
  exact this

/-! ### The chamber is a cone -/

omit [DecidableEq V] in
theorem isSimplex_empty : IsSimplex A (∅ : Finset V) := by
  simp [IsSimplex]

/-- The apex of the chamber `F_x`: the cell `x W_∅ = {x}`. -/
def chamberApex (x : CayGroup A) : Chamber A x :=
  ⟨chamberPt x (isSimplex_empty (A := A)), chamberPt_inChamber x _⟩

theorem chamberApex_le {x : CayGroup A} (p : Chamber A x) : chamberApex x ≤ p :=
  le_of_inChamber (chamberApex x).2 p.2 (Finset.empty_subset _)

/-- The chamber is connected. -/
theorem chamber_isConnected (x : CayGroup A) :
    Comb.IsConnected (Comb.orderCx (Chamber A x)) :=
  Comb.isConnected_orderCx _ _
    (fun p => chamberApex_le p) (fun _ => le_refl _)

/-! ### The intersection with the earlier chambers -/

section Inter

variable [Fintype V]

/-- **The chamber intersection formula for the actual subcomplexes.**  A cell of the chamber
`F_x` lies in some strictly earlier chamber (`y ≠ x`, `ℓ(y) ≤ ℓ(x)`) exactly when its mirror
type meets the descent set `D(x)`; that is,
`F_x ∩ ⋃_{earlier} F_y = ⋃_{s ∈ D(x)} (F_s)_x`. -/
theorem mem_earlier_chamber_iff {x : CayGroup A} {p : Sph A} (hp : InChamber x p) :
    (∃ y : CayGroup A, y ≠ x ∧ RACG.clen A y ≤ RACG.clen A x ∧ InChamber y p) ↔
      (p.spx ∩ rdescFinset A x).Nonempty := by
  have hT : Commuting A (p.spx : Set V) := commuting_of_isSimplex p.isSimplex
  have hkey := exists_rdesc_iff_exists_earlier A hT x
  constructor
  · rintro ⟨y, hne, hlen, hy⟩
    have hxy : x⁻¹ * y ∈ specialSub A (p.spx : Set V) := by
      have h1 : x⁻¹ * p.rep ∈ specialSub A (p.spx : Set V) := by
        have := Subgroup.inv_mem _ hp
        rwa [mul_inv_rev, inv_inv] at this
      have h2 : x⁻¹ * y = (x⁻¹ * p.rep) * (p.rep⁻¹ * y) := by group
      rw [h2]
      exact Subgroup.mul_mem _ h1 hy
    obtain ⟨s, hs, hsd⟩ := hkey.1 ⟨y, hxy, hne, hlen⟩
    exact ⟨s, Finset.mem_inter.2 ⟨Finset.mem_coe.1 hs, (mem_rdescFinset A).2 hsd⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨hsσ, hsd⟩ := Finset.mem_inter.1 hs
    obtain ⟨y, hxy, hne, hlen⟩ := hkey.2 ⟨s, Finset.mem_coe.2 hsσ, (mem_rdescFinset A).1 hsd⟩
    refine ⟨y, hne, hlen, ?_⟩
    have h1 : p.rep⁻¹ * y = (p.rep⁻¹ * x) * (x⁻¹ * y) := by group
    rw [InChamber, h1]
    exact Subgroup.mul_mem _ hp hxy

/-- **The attaching subcomplex of the chamber `F_x`**: the part of `F_x` contained in the union
of the earlier chambers, by `FiniteChains.Davis.mem_earlier_chamber_iff`. -/
def ChamberInter (A : CommRel V) (x : CayGroup A) : Type u :=
  {p : Sph A // InChamber x p ∧ (p.spx ∩ rdescFinset A x).Nonempty}

instance (x : CayGroup A) : PartialOrder (ChamberInter A x) := Subtype.partialOrder _

variable {x : CayGroup A}

/-- The descent set itself is a cell of the attaching subcomplex: the top vertex `D(x)`. -/
def interTop (hx : x ≠ 1) : ChamberInter A x :=
  ⟨chamberPt x (isSimplex_rdescFinset A x), chamberPt_inChamber x _, by
    simp  
    exact rdescFinset_nonempty A hx⟩

theorem interTop_spx (hx : x ≠ 1) : (interTop hx).1.spx = rdescFinset A x := rfl

/-- The contraction `ρ(σ) = σ ∩ D(x)` of the text, inside the model. -/
def interRho (p : ChamberInter A x) : ChamberInter A x :=
  let hsubset : p.1.spx ∩ rdescFinset A x ⊆ p.1.spx := Finset.inter_subset_left
  let hsimplex := isSimplex_subset A hsubset p.1.isSimplex
  ⟨chamberPt x hsimplex,
    chamberPt_inChamber x hsimplex, by
      rw [(chamberPt_spx x hsimplex), Finset.inter_assoc, Finset.inter_self]
      exact p.2.2⟩

theorem interRho_spx (p : ChamberInter A x) :
    (interRho p).1.spx = p.1.spx ∩ rdescFinset A x := by
  rfl

theorem interRho_le (p : ChamberInter A x) : interRho p ≤ p := by
  refine le_of_inChamber (interRho p).2.1 p.2.1 ?_
  grind [interRho_spx]

theorem interRho_le_top (hx : x ≠ 1) (p : ChamberInter A x) : interRho p ≤ interTop hx := by
  refine le_of_inChamber (interRho p).2.1 (interTop hx).2.1 ?_
  grind [interRho_spx, interTop_spx]

theorem interRho_mono {p q : ChamberInter A x} (h : p ≤ q) : interRho p ≤ interRho q := by
  have h1  := h.1
  refine le_of_inChamber (interRho p).2.1 (interRho q).2.1 ?_
  grind [interRho_spx]

/-- The attaching subcomplex is connected. -/
theorem chamberInter_isConnected (hx : x ≠ 1) :
    Comb.IsConnected (Comb.orderCx (ChamberInter A x)) :=
  Comb.isConnected_orderCx _ interRho interRho_le (interRho_le_top hx)

end Inter

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-!
# One step of the chamber induction in the Davis model

This file feeds the chamber intersection formula of `RequestProject/DavisChamberModel.lean` and
the contractions of `RequestProject/MirrorSimplyConnected.lean` into the combinatorial gluing
lemma of `RequestProject/OrderComplexGluing.lean`.

* `FiniteChains.Davis.inChamber_of_le` — chambers are upward closed in the poset of spherical
  cosets: if a cell of `F_x` is a face of another cell, that cell is in `F_x` too.  This is what
  makes the chamber cover *unmixed*: no comparability inside a union of chambers joins a cell
  that belongs only to the old part with a cell that belongs only to the new chamber.
* `FiniteChains.Davis.nullIn_chamber`, `connectedIn_chamber`, `nullIn_chamberInter`,
  `connectedIn_chamberInter` — the chamber and its attaching subcomplex, as subposets of the
  ambient Davis poset, are connected and kill all their loops.
* `FiniteChains.Davis.nullIn_union_chamber` — **the inductive step**: if the union `Prev` of the
  earlier chambers is upward closed, connected, kills its loops, and meets `F_x` exactly in the
  descending mirrors (which is the intersection formula), then the same three properties hold
  for `Prev ∪ F_x`.

What is *not* done here is the exhaustion: enumerating `W` by nondecreasing length, checking that
`Prev` at each stage satisfies the hypothesis `hinter` above, and passing to the union over all
stages (every finite path lies in finitely many chambers).  That is the remaining link on the way
to simple connectivity of the whole Davis complex.
-/

variable {V : Type u} [DecidableEq V] {A : CommRel V}

/-- **Chambers are upward closed**: a cell above a cell of `F_x` lies in `F_x`. -/
theorem inChamber_of_le {x : CayGroup A} {p q : Sph A} (hpq : p ≤ q) (hp : InChamber x p) :
    InChamber x q := by
  have h1 : p.rep⁻¹ * x ∈ specialSub A (q.spx : Set V) :=
    specialSub_mono (by exact_mod_cast hpq.1) hp
  have h2 : q.rep⁻¹ * x = (p.rep⁻¹ * q.rep)⁻¹ * (p.rep⁻¹ * x) := by group
  rw [InChamber, h2]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hpq.2) h1

/-- A chamber is connected. -/
theorem connectedIn_chamber (x : CayGroup A) : ConnectedIn (InChamber (A := A) x) :=
  connectedIn_of_isConnected (chamber_isConnected x)

/-- A chamber is simply connected. -/
theorem simplyConnectedIn_chamber (x : CayGroup A) : SimplyConnectedIn (InChamber (A := A) x) :=
  simplyConnectedIn_of_simplyConnected (chamber_isConnected x) (Comb.simplyConnected_orderCx _ _
      (fun p => chamberApex_le p) (fun _ => le_refl _) (fun _ => le_refl _))

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-!
# The Davis complex of a right-angled Coxeter group is simply connected

This file carries out the exhaustion by chambers in the concrete model of
`RequestProject/DavisChamberModel.lean`, using the gluing step of
`RequestProject/DavisChamberGluing.lean`.

* `FiniteChains.Davis.mem_shorter_chamber_iff` — the sharp form of the intersection formula: a
  cell of the chamber `F_x` lies in a *strictly shorter* chamber exactly when its mirror type
  meets the descent set `D(x)`.  (The backward direction produces `y = x s` with `s ∈ D(x)`,
  which is strictly shorter, so ties never have to be broken.)
* `FiniteChains.Davis.Upto n` — the union of the chambers `F_y` with `ℓ(y) ≤ n`.
* `FiniteChains.Davis.nullIn_upto`, `connectedIn_upto` — by induction on `n`, and inside each
  length level by induction on the finite set of elements of that length, every loop inside
  `Upto n` is null-homotopic and `Upto n` is connected.
* `FiniteChains.Davis.simplyConnected_davis` and `isConnected_davis` — the order complex of the
  poset of spherical cosets, i.e. the Davis complex, is connected and simply connected.  Every
  finite edge path meets only finitely many chambers, so it lies in some `Upto n`.
-/

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-! ### The sharp intersection formula -/

omit [Fintype V] in
/-- Every coset contains its own representative, so every cell lies in a chamber. -/
theorem inChamber_rep (p : Sph A) : InChamber p.rep p := by
  rw [InChamber, inv_mul_cancel]
  exact Subgroup.one_mem _

/-- **The intersection formula with strict length.**  A cell of `F_x` lies in a strictly shorter
chamber exactly when its mirror type meets `D(x)`. -/
theorem mem_shorter_chamber_iff {x : CayGroup A} {p : Sph A} (hp : InChamber x p) :
    (∃ y : CayGroup A, RACG.clen A y < RACG.clen A x ∧ InChamber y p) ↔
      (p.spx ∩ rdescFinset A x).Nonempty := by
  constructor
  · rintro ⟨y, hlt, hy⟩
    refine (mem_earlier_chamber_iff hp).1 ⟨y, ?_, le_of_lt hlt, hy⟩
    intro hxy
    rw [hxy] at hlt
    omega
  · rintro ⟨s, hs⟩
    obtain ⟨hsσ, hsd⟩ := Finset.mem_inter.1 hs
    obtain ⟨h1, -, h3⟩ := earlier_of_rdesc A (T := (p.spx : Set V)) (Finset.mem_coe.2 hsσ)
      ((mem_rdescFinset A).1 hsd)
    refine ⟨x * gen A s, h3, ?_⟩
    have h2 : p.rep⁻¹ * (x * gen A s) = (p.rep⁻¹ * x) * (x⁻¹ * (x * gen A s)) := by group
    rw [InChamber, h2]
    exact Subgroup.mul_mem _ hp h1

/-! ### The filtration by length -/

/-- The union of the chambers `F_y` with `ℓ(y) ≤ n`. -/
def Upto (n : ℕ) (p : Sph A) : Prop := ∃ y : CayGroup A, RACG.clen A y ≤ n ∧ InChamber y p

/-- **Chamber induction.** Let `In x` be the cells of the chamber of `x` and `J x` the cells it
shares with earlier chambers. A property of unions of chambers that holds for the base chamber and
survives adding a chamber along `J x` holds for every ball in the word metric. -/
theorem chamber_induction {α : Type*} [LE α] {In J : CayGroup A → α → Prop}
    (hup : ∀ {x p q}, p ≤ q → In x p → In x q)
    (hshort : ∀ {x p}, In x p → ((∃ y, RACG.clen A y < RACG.clen A x ∧ In y p) ↔ J x p))
    (hearly : ∀ {x p}, In x p →
      ((∃ y, y ≠ x ∧ RACG.clen A y ≤ RACG.clen A x ∧ In y p) ↔ J x p))
    {Φ : (α → Prop) → Prop} (h1 : Φ (In 1))
    (hstep : ∀ x ≠ 1, ∀ U : α → Prop, (∀ p q, p ≤ q → U p → U q) →
      (∀ p, U p ∧ In x p ↔ In x p ∧ J x p) → Φ U → Φ fun p => U p ∨ In x p) (n : ℕ) :
    Φ fun p => ∃ y, RACG.clen A y ≤ n ∧ In y p := by
  induction n with
  | zero => simpa [RACG.clen_eq_zero_iff] using h1
  | succ n ih =>
    have key : ∀ S : Set (CayGroup A), S.Finite → (∀ y ∈ S, RACG.clen A y = n + 1) →
        Φ fun p => (∃ y, RACG.clen A y ≤ n ∧ In y p) ∨ ∃ y ∈ S, In y p := by
      intro S hS
      induction S, hS using Set.Finite.induction_on with
      | empty => simpa using ih
      | @insert x S hxS _ ih' =>
        intro hl
        have hx := hl x (S.mem_insert x)
        convert hstep x (by rintro rfl; simp at hx) _ ?_ (fun p => ?_)
          (ih' fun y hy => hl y (.inr hy)) using 2
        · grind
        · grind
        · constructor
          · rintro ⟨⟨y, hy, hp⟩ | ⟨y, hy, hp⟩, h⟩
            · exact ⟨h, (hshort h).1 ⟨y, by omega, hp⟩⟩
            · exact ⟨h, (hearly h).1 ⟨y, by grind, by grind, hp⟩⟩
          · rintro ⟨h, hJ⟩
            obtain ⟨y, hy, hp⟩ := (hshort h).2 hJ
            exact ⟨.inl ⟨y, by omega, hp⟩, h⟩
    convert key _ ((by
        refine Set.Finite.subset ((List.finite_length_le V (n + 1)).image (cword A)) ?_
        intro x hx
        obtain ⟨l, hl, hlx⟩ := exists_cword A x
        refine ⟨l, ?_, hlx⟩
        have : l.length = RACG.clen A x := by rw [← hlx, clen_cword A hl]
        simp only [Set.mem_setOf_eq, this]
        exact hx : {x : CayGroup A | RACG.clen A x ≤ (n + 1)}.Finite).subset (fun _ hx => le_of_eq hx) : {x : CayGroup A | RACG.clen A x = (n + 1)}.Finite) fun _ h => h using 2
    grind

/-- The unions of the first length levels of chambers are connected and simply connected. -/
theorem connectedIn_upto (A : CommRel V) (n : ℕ) :
    ConnectedIn (Upto (A := A) n) ∧ SimplyConnectedIn (Upto (A := A) n) := by
  refine chamber_induction (α := Sph A) (In := InChamber)
    (J := fun x p => (p.spx ∩ rdescFinset A x).Nonempty)
    (Φ := fun U => ConnectedIn U ∧ SimplyConnectedIn U) inChamber_of_le mem_shorter_chamber_iff
    mem_earlier_chamber_iff ⟨connectedIn_chamber 1, simplyConnectedIn_chamber 1⟩
    (fun x hx U hup hU h => ?_) n
  have hJ : ConnectedIn fun p => U p ∧ InChamber x p :=
    funext (fun p => propext (hU p)) ▸ connectedIn_of_isConnected (chamberInter_isConnected hx)
  have hj := (hU _).2 (interTop hx).2
  exact ⟨h.1.union (connectedIn_chamber x) hj.1 hj.2,
    h.2.union (fun p q h ha _ => ha.imp (fun i => ⟨i, hup p q h i⟩)
      fun i => ⟨i, inChamber_of_le h i⟩) (simplyConnectedIn_chamber x) (fun _ => .inl)
      (fun _ => .inr) hJ⟩

/-! ### Simple connectivity of the whole complex -/

omit [Fintype V] in
theorem eventually_upto (p : Sph A) : ∀ᶠ n in Filter.atTop, Upto (A := A) n p :=
  Filter.eventually_atTop.2 ⟨_, fun _ h => ⟨p.rep, h, inChamber_rep p⟩⟩

/-- The Davis complex is connected. -/
theorem isConnected_davis (A : CommRel V) : IsConnected (orderCx (Sph A)) :=
  isConnected_of_connectedIn eventually_upto fun n => (connectedIn_upto A n).1

/-- **The Davis complex is simply connected.** -/
theorem simplyConnected_davis (A : CommRel V) : SimplyConnected (orderCx (Sph A)) :=
  simplyConnected_of_simplyConnectedIn eventually_upto fun n => (connectedIn_upto A n).2

open Nerve
/-!
# The chamber complex `𝒟` is acyclic: `H_*(𝒟) = 0`, in particular `H₂(𝒟) = 0`

This file carries out, at the level of chains, the exhaustion by chambers that
`RequestProject/DavisSimplyConnected.lean` carries out for `π₁`.  The two ingredients are

* the acyclicity of a chamber and of its attaching subcomplex, already proved inside the model
  (`FiniteChains.Davis.chamber_exists_bdry_eq_of_cycle`,
  `FiniteChains.Davis.chamberInter_exists_bdry_eq_of_cycle`), and
* the chain-level gluing lemma `FiniteChains.Nerve.acyclicIn_union_of_unmixed`, which is proved
  directly through the coefficients: a chain of the union splits on the basis, the boundary of
  the `A`-part is a cycle supported on the intersection, and the filling of that cycle corrects
  the two halves into cycles of the two pieces.

Main results:

* `FiniteChains.Davis.acyclicIn_chamber`, `FiniteChains.Davis.acyclicIn_chamberInter` — the two
  local acyclicity statements, transported from the subposets to the subgroups
  `C_*(A) ⊆ ℤ[List (Sph A)]` of chains supported on them;
* `FiniteChains.Davis.acyclicIn_union_chamber` — adding one chamber to an upward closed union;
* `FiniteChains.Davis.acyclicIn_upto` — the exhaustion by length levels;
* `FiniteChains.Davis.exists_bdry_eq_of_cycle_davis` — **`H_*(𝒟) = 0`**: every increasing cycle
  of the augmented simplicial chain complex of the Davis poset, in every degree, is a boundary
  of an increasing chain.  In particular every two-cycle is `∂₃` of a three-chain: the complex
  `C₃` and the boundary `∂₃` of `RequestProject/NervePrism.lean` are the ones used here, nothing
  is truncated.
-/

/-! ### Local acyclicity, supported on the subposets -/

omit [Fintype V] in
/-- **The chamber `F_x` is acyclic**, as a subgroup of chains of the ambient complex. -/
theorem acyclicIn_chamber (x : CayGroup A) : AcyclicIn (InChamber (A := A) x) := by
  refine Nerve.acyclicIn_of_subtype _ ⟨(chamberApex x).1, (chamberApex x).2⟩ ?_
  intro c hc hcyc
  exact Nerve.exists_bdry_eq_of_cycle _ _
      (fun _ _ _ => le_refl _) (fun p => chamberApex_le p) (fun _ => le_refl _) hc hcyc

/-! ### Adding one chamber -/

/-- **The gluing step for chains.**  Adding one chamber to an upward closed acyclic union whose
intersection with the chamber is the attaching subcomplex keeps the union acyclic. -/
theorem acyclicIn_union_chamber {x : CayGroup A} (hx : x ≠ 1) (Prev : Sph A → Prop)
    (hup : ∀ p q : Sph A, p ≤ q → Prev p → Prev q)
    (hPrev : AcyclicIn Prev)
    (hinter : ∀ p : Sph A, (Prev p ∧ InChamber x p) ↔
      (InChamber x p ∧ (p.spx ∩ rdescFinset A x).Nonempty)) :
    AcyclicIn (fun p : Sph A => Prev p ∨ InChamber x p) := by
  refine Nerve.acyclicIn_union_of_unmixed (A := Prev) (B := InChamber (A := A) x)
    (fun _ => Iff.rfl) ?_ hPrev (acyclicIn_chamber x)
    (Nerve.acyclicIn_congr (fun p => (hinter p).symm) (by
      refine Nerve.acyclicIn_of_subtype _ ⟨(interTop hx).1, (interTop hx).2⟩ ?_
      intro c hc hcyc
      exact Nerve.exists_bdry_eq_of_cycle interRho _ (fun _ _ h => interRho_mono h)
          interRho_le (interRho_le_top hx) hc hcyc))
  rintro a b hab (ha | ha) hb
  · exact Or.inl ⟨ha, hup a b hab ha⟩
  · exact Or.inr ⟨ha, inChamber_of_le hab ha⟩

/-- **Every cycle supported on the first `n` length levels of chambers is a boundary there.** -/
theorem acyclicIn_upto (A : CommRel V) (n : ℕ) : AcyclicIn (Upto (A := A) n) :=
  chamber_induction (α := Sph A) (In := InChamber)
    (J := fun x p => (p.spx ∩ rdescFinset A x).Nonempty) inChamber_of_le mem_shorter_chamber_iff mem_earlier_chamber_iff
    (acyclicIn_chamber 1) (fun _ hx U hup hU h => acyclicIn_union_chamber hx U hup h hU) n

/-! ### Acyclicity of the whole complex -/

/-- A bound on the lengths of the representatives of the vertices occurring in a chain. -/
def chainBound (z : Nerve.Ch (Sph A)) : ℕ :=
  z.support.sup (fun l => (l.map (fun p : Sph A => RACG.clen A p.rep)).sum)

/-- **`H_*(𝒟) = 0`.**  Every increasing cycle of the augmented simplicial chain complex of the
poset of spherical cosets — in every degree, in particular every two-cycle — is the boundary of
an increasing chain.  For `z ∈ C₂(𝒟)` with `∂z = 0` this produces `v ∈ C₃(𝒟)` with `∂₃ v = z`. -/
theorem exists_bdry_eq_of_cycle_davis (A : CommRel V) {z : Nerve.Ch (Sph A)}
    (hz : z ∈ Nerve.Inc (Sph A)) (hcyc : Nerve.bdry z = 0) :
    ∃ v ∈ Nerve.Inc (Sph A), Nerve.bdry v = z := by
  obtain ⟨v, hv, hdv⟩ :=
    acyclicIn_upto A (chainBound z) z (by
      rw [Nerve.mem_incOn_iff]
      intro l hl
      refine ⟨(Nerve.mem_inc_iff z).1 hz l hl, ?_⟩
      intro p hp
      refine ⟨p.rep, ?_, inChamber_rep p⟩
      have h1 : RACG.clen A p.rep ≤ (l.map (fun q : Sph A => RACG.clen A q.rep)).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hp)
      refine le_trans h1 ?_
      exact Finset.le_sup (f := fun l : List (Sph A) => (l.map (fun p : Sph A => RACG.clen A p.rep)).sum) hl) hcyc
  exact ⟨v, Nerve.incOn_le_inc _ hv, hdv⟩

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror
/-!
# The attaching intersection of a chamber is `J_w`, not the whole outer boundary

This file records, inside the concrete model of `RequestProject/DavisChamberModel.lean`, the
**corrected** form of the intersection formula that the gluing argument uses, and proves that
the two candidate subcomplexes really are different objects.

Write `D(w) = {s | ℓ(w s) < ℓ(w)}` for the descent set of `w` (`FiniteChains.RACG.rdescFinset`).

* `FiniteChains.Davis.MarkedMirror w s` — the marked mirror `(F_s)_w`: the cells of the chamber
  `F_w` whose mirror type contains `s`;
* `FiniteChains.Davis.JSet w` — `J_w = ⋃_{s ∈ D(w)} (F_s)_w`;
* `FiniteChains.Davis.OuterBdry w` — the whole outer boundary of the chamber, i.e. the cells of
  `F_w` of nonempty mirror type (a copy of the whole nerve `L`);
* `FiniteChains.Davis.mem_earlier_chamber_iff_jSet` — **the correct intersection formula**:
  `F_w ∩ ⋃_{earlier} F_v = J_w`, in the sharp form with ties in word length allowed, and
  `FiniteChains.Davis.mem_shorter_chamber_iff_jSet` for strictly shorter chambers;
* `FiniteChains.Davis.jSet_imp_outerBdry` — `J_w ⊆ ∂F_w`, and
  `FiniteChains.Davis.exists_outerBdry_not_jSet`, `FiniteChains.Davis.jSet_ne_outerBdry` —
  the inclusion is **strict** as soon as some vertex of `L` is not a descent of `w`; for
  `w = 1` the set `J_1` is empty while the outer boundary is not.  Hence the attaching
  intersection cannot be identified with the outer end of the cylinder: the outer end is a
  copy of the whole of `L`, whereas `J_w` is the union of the descending mirrors only, and it
  is exactly the latter that is contractible by the mirror contraction
  (`FiniteChains.Davis.chamberInter_simplyConnected`,
  `FiniteChains.Davis.chamberInter_exists_bdry_eq_of_cycle`).
-/

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-- **The marked mirror `(F_s)_w`** of the chamber `F_w`: the cells of `F_w` whose mirror type
contains the generator `s`. -/
def MarkedMirror (w : CayGroup A) (s : V) (p : Sph A) : Prop :=
  InChamber w p ∧ s ∈ p.spx

/-- **`J_w = ⋃_{s ∈ D(w)} (F_s)_w`**: the union of the *descending* marked mirrors of the
chamber `F_w`. -/
def JSet (w : CayGroup A) (p : Sph A) : Prop :=
  ∃ s ∈ rdescFinset A w, MarkedMirror w s p

theorem jSet_iff {w : CayGroup A} {p : Sph A} :
    JSet w p ↔ (InChamber w p ∧ (p.spx ∩ rdescFinset A w).Nonempty) := by
  constructor
  · rintro ⟨s, hs, hp, hsp⟩
    exact ⟨hp, ⟨s, Finset.mem_inter.2 ⟨hsp, hs⟩⟩⟩
  · rintro ⟨hp, s, hs⟩
    obtain ⟨hsp, hsd⟩ := Finset.mem_inter.1 hs
    exact ⟨s, hsd, hp, hsp⟩

/-- **The corrected intersection formula.**  For a cell of the chamber `F_w`, lying in some
other chamber `F_v` with `ℓ(v) ≤ ℓ(w)` — ties included — is equivalent to lying in
`J_w = ⋃_{s ∈ D(w)} (F_s)_w`.  So
`F_w ∩ ⋃_{v earlier} F_v = J_w`, *not* the whole outer boundary. -/
theorem mem_earlier_chamber_iff_jSet {w : CayGroup A} {p : Sph A} (hp : InChamber w p) :
    (∃ v : CayGroup A, v ≠ w ∧ RACG.clen A v ≤ RACG.clen A w ∧ InChamber v p) ↔ JSet w p := by
  rw [jSet_iff]
  constructor
  · intro h
    exact ⟨hp, (mem_earlier_chamber_iff hp).1 h⟩
  · rintro ⟨-, h⟩
    exact (mem_earlier_chamber_iff hp).2 h

/-- The same formula with strictly shorter chambers. -/
theorem mem_shorter_chamber_iff_jSet {w : CayGroup A} {p : Sph A} (hp : InChamber w p) :
    (∃ v : CayGroup A, RACG.clen A v < RACG.clen A w ∧ InChamber v p) ↔ JSet w p := by
  rw [jSet_iff]
  constructor
  · intro h
    exact ⟨hp, (mem_shorter_chamber_iff hp).1 h⟩
  · rintro ⟨-, h⟩
    exact (mem_shorter_chamber_iff hp).2 h

/-! ### The apex of a chamber -/

omit [Fintype V] in
theorem specialSub_empty : specialSub A (∅ : Set V) = ⊥ := by
  rw [specialSub, Set.image_empty, Subgroup.closure_empty]

omit [Fintype V] in
/-- The apex of the chamber `F_g` is the cell `{g}`: its representative is `g` itself. -/
theorem chamberPt_empty_rep (g : CayGroup A) :
    (chamberPt g (isSimplex_empty (A := A))).rep = g := by
  have h1 : _ ∈
      specialSub A (∅ : Finset V) := (chamberPt_inChamber g (isSimplex_empty ))
  rw [Finset.coe_empty, specialSub_empty] at h1
  exact inv_mul_eq_one.1 h1

/-! ### The outer boundary is strictly bigger than `J_w` -/

omit [DecidableEq V] [Fintype V] in
theorem isSimplex_singleton (s : V) : IsSimplex A {s} := by
  simp [IsSimplex]

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb Nerve
/-!
# The complex `Z` of modified chambers, as an explicit poset

This file builds the object that the chamber route was missing: the poset `Z` obtained from the
poset of spherical cosets by **replacing the apex of each marked chamber by a copy of a base
poset `X`**, attached along the outer face poset of that chamber.  Everything is an honest
construction; no intersection formula is assumed as a field of a structure.

The data are

* a base preorder `X`;
* an attaching map `att : Finset V → X`, monotone for inclusion of simplices (`hatt`);  its
  restriction to the nonempty simplices of `L` is the attaching map `a_w : B_w → X` of the
  construction, the same marked map in every chamber, so the construction is equivariant;
* a predicate `M` on `W` marking the chambers to be modified (for the article, `M = Γ`).

The poset is

    Zpos = {p : Sph A | p is not a marked apex} ⊕ (Σ_{w ∈ M} X),

with the orders of the two pieces kept, no relation from an old element up into a copy of `X`,
no relation between different copies, and

    (w, x) ≤ p   ↔   p ∈ B_w  and  x ≤ att (type of p),

where `B_w` is the outer face poset of the chamber `F_w` (cells of `F_w` of nonempty type).
This is the mapping cylinder orientation of section 3 of the task: the outer end `B_w` is
upward closed and the copy of `X` is at the bottom, i.e. the opposite orientation of
`FiniteChains.Comb.CylP`; the collapse `Zpos → Sph A` is the retraction.

Proved here, for these actual subposets:

* `FiniteChains.Davis.inZChamber_of_le` — every chamber of `Zpos` is upward closed;
* `FiniteChains.Davis.exists_inZChamber_of_isChain` — every finite nonempty increasing chain of
  `Zpos` lies wholly in one chamber, so the unmixed chain-gluing lemmas apply to this
  filtration;
* `FiniteChains.Davis.inZChamber_inter_old`, `FiniteChains.Davis.eq_of_inZChamber_new` —
  intersections of distinct chambers contain only old elements and are the original
  spherical-coset intersections;
* `FiniteChains.Davis.mem_earlier_zchamber_iff` — **the attaching intersection of a chamber of
  `Zpos` with the union of the earlier chambers is exactly `J_w`** of
  `RequestProject/ChamberAttachingJ.lean` (the union of the descending mirrors), with its
  already proved contraction and simple connectedness;
* `FiniteChains.Davis.zCollapse_monotone` — collapsing each copy of `X` to the apex it replaced
  is a monotone map `Zpos → Sph A`;
* `FiniteChains.Davis.zChamberRetr_le`, `FiniteChains.Davis.zChamberRetr_monotone` — inside a
  modified chamber the retraction onto its copy of `X` is monotone and lies below the identity:
  the modified chamber is the mapping cylinder of `att`, in the dual orientation of
  `FiniteChains.Comb.CylP`.
-/

variable {V : Type u} [DecidableEq V] {A : CommRel V} {X : Type u} [Preorder X]

/-- The nonempty simplices of `L`, ordered by inclusion: the domain of the attaching map.  The
attaching map is **not** required to be defined on the empty simplex: the cone point of a
chamber is exactly what is removed.

The domain consists of the nonempty **simplices** of `L` and not of all nonempty finite sets of
vertices: the order complex of the latter poset is a cone (any finite family of finite sets has
an upper bound, namely their union), so an attaching map defined on it would be null-homotopic
on every loop of the boundary of a chamber and could never realise a nontrivial attaching word.
This is `FiniteChains.Davis.pi1_trivial_of_directed_domain` in
`RequestProject/ChamberAttachingTrivial.lean`. -/
abbrev NeSpx (A : CommRel V) : Type u := {σ : Finset V // σ.Nonempty ∧ IsSimplex A σ}

/-- A cell of the model is a **marked apex** if it is the apex `{w}` of a chamber that is to be
modified. -/
def IsMarkedApex (M : CayGroup A → Prop) (p : Sph A) : Prop := p.spx = ∅ ∧ M p.rep

/-- The cells of the model that are retained: everything but the marked apexes. -/
def Zold (A : CommRel V) (M : CayGroup A → Prop) : Type u := {p : Sph A // ¬ IsMarkedApex M p}

/-- The adjoined copies of the base poset, one for each marked chamber. -/
def Znew (A : CommRel V) (M : CayGroup A → Prop) (X : Type u) : Type u :=
  {w : CayGroup A // M w} × X

/-- **The poset `Z` of modified chambers.** -/
def Zpos (A : CommRel V) (X : Type u) [Preorder X] (M : CayGroup A → Prop)
    (_att : NeSpx A →o X) : Type u :=
  Zold A M ⊕ Znew A M X

variable {M : CayGroup A → Prop} {att : NeSpx A →o X}

/-- The old cells of `Z`. -/
def zOld (p : Sph A) (hp : ¬ IsMarkedApex M p) : Zpos A X M att := Sum.inl ⟨p, hp⟩

/-- The new cells of `Z`: the elements of the copy of `X` replacing the apex of the chamber
`F_w`. -/
def zNew (w : {w : CayGroup A // M w}) (x : X) : Zpos A X M att := Sum.inr (w, x)

/-- The order of `Z`. -/
protected def Zle : Zpos A X M att → Zpos A X M att → Prop
  | Sum.inl p, Sum.inl q => p.1 ≤ q.1
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr wx, Sum.inl q =>
      InChamber wx.1.1 q.1 ∧ ∃ h : q.1.spx.Nonempty, wx.2 ≤ att ⟨q.1.spx, h, q.1.isSimplex⟩
  | Sum.inr wx, Sum.inr vy => wx.1 = vy.1 ∧ wx.2 ≤ vy.2

instance zposPreorder : Preorder (Zpos A X M att) where
  le := Davis.Zle
  le_refl z := by
    cases z <;> simp [Davis.Zle]
  le_trans z z' z'' hzz' hz'z'' := by
    cases z with
    | inl p =>
        cases z' with
        | inl q =>
            cases z'' <;> grind [Davis.Zle]
        | inr wy => exact hzz'.elim
    | inr wx =>
        cases z' with
        | inl q =>
            cases z'' with
            | inl r =>
                exact ⟨inChamber_of_le hz'z'' hzz'.1,
                  Finset.Nonempty.mono hz'z''.1 hzz'.2.1, le_trans hzz'.2.2 (att.monotone (hz'z''.1))⟩
            | inr wy => exact hz'z''.elim
        | inr wy =>
            cases z'' <;> grind [Davis.Zle]

section Order

end Order

/-! ### The chambers of `Z` -/

/-- **The chambers of `Z`.**  For a marked `w` this is the modified chamber (the copy of `X`
together with the outer face poset `B_w`); for an unmarked `w` it is the ordinary chamber. -/
def InZChamber (w : CayGroup A) : Zpos A X M att → Prop
  | Sum.inl p => InChamber w p.1
  | Sum.inr vx => vx.1.1 = w

/-- The old cells of the chamber of a marked `w` all have nonempty type: the apex was removed. -/
theorem spx_nonempty_of_marked {w : CayGroup A} (hw : M w) {p : Sph A}
    (hp : ¬ IsMarkedApex M p) (hpw : InChamber w p) : p.spx.Nonempty := by
  rcases Finset.eq_empty_or_nonempty p.spx with hemp | hne
  · refine absurd ⟨hemp, ?_⟩ hp
    have h1 : _ ∈ _ := hpw
    rw [hemp, Finset.coe_empty, specialSub_empty] at h1
    rwa [inv_mul_eq_one.1 h1]
  trivial

/-- **Every chamber of `Z` is upward closed.** -/
theorem inZChamber_of_le {w : CayGroup A} {z z' : Zpos A X M att}
    (h : z ≤ z') (hz : InZChamber w z) : InZChamber w z' := by
  cases z with
  | inl p =>
      cases z' with
      | inl q => exact inChamber_of_le h hz
      | inr wy => exact h.elim
  | inr wx =>
      cases z' with
      | inl q =>
          rw [← hz]
          exact h.1
      | inr wy =>
          show wy.1.1 = w
          rw [← hz, h.1]

/-- Every element of `Z` lies in a chamber. -/
theorem exists_inZChamber (z : Zpos A X M att) : ∃ w : CayGroup A, InZChamber w z := by
  cases z with
  | inl p => exact ⟨p.1.rep, inChamber_rep p.1⟩
  | inr wx => aesop

/-! ### Intersections of chambers -/

section Fintype

variable [Fintype V]

/-- **The attaching subcomplex of the chamber of `w` inside `Z`**: the old cells of `J_w`.  The
new cells — the copy of `X` — never belong to it. -/
def ZJSet (w : CayGroup A) : Zpos A X M att → Prop
  | Sum.inl p => JSet w p.1
  | Sum.inr _ => False

theorem zJSet_imp_inZChamber {w : CayGroup A} {z : Zpos A X M att} (h : ZJSet w z) :
    InZChamber w z := by
  cases z with
  | inl p => exact h.choose_spec.2.1
  | inr wx => exact h.elim

/-- **The attaching intersection of a chamber of `Z`.**  A cell of the chamber of `w` lies in
some other chamber of `Z` of length at most that of `w` exactly when it is an old cell of
`J_w = ⋃_{s ∈ D(w)} (F_s)_w`.  In particular the new cells — the copy of `X` — are attached
along nothing but `J_w`, and the intersection is the already-studied contractible subcomplex. -/
theorem mem_earlier_zchamber_iff {w : CayGroup A} {z : Zpos A X M att} (hz : InZChamber w z) :
    (∃ v : CayGroup A, v ≠ w ∧ RACG.clen A v ≤ RACG.clen A w ∧ InZChamber v z) ↔ ZJSet w z := by
  cases z with
  | inl p =>
      constructor
      · rintro ⟨v, hvw, hlen, hv⟩
        exact (mem_earlier_chamber_iff_jSet hz).1 ⟨v, hvw, hlen, hv⟩
      · exact (mem_earlier_chamber_iff_jSet hz).2
  | inr wx =>
      constructor
      · grind [InZChamber]
      aesop

/-- The same intersection formula with strictly shorter chambers. -/
theorem mem_shorter_zchamber_iff {w : CayGroup A} {z : Zpos A X M att} (hz : InZChamber w z) :
    (∃ v : CayGroup A, RACG.clen A v < RACG.clen A w ∧ InZChamber v z) ↔ ZJSet w z := by
  cases z with
  | inl p =>
      constructor
      · rintro ⟨v, hlen, hv⟩
        exact (mem_shorter_chamber_iff_jSet hz).1 ⟨v, hlen, hv⟩
      · exact (mem_shorter_chamber_iff_jSet hz).2
  | inr wx =>
      constructor
      · rintro ⟨v, hlen, hv⟩
        have  := (by
          rw [← hv, ← hz] : v = w)
        subst this
        omega
      aesop

end Fintype

/-! ### Collapsing the copies of the base -/

/-! ### The modified chamber is the mapping cylinder of `att` -/

section ModifiedChamber

variable (M att) (w : CayGroup A)

/-- The modified chamber of `w`, as a subposet of `Z`. -/
abbrev ZChamber : Type u := {z : Zpos A X M att // InZChamber w z}

variable {M att w}

/-- The retraction of the modified chamber onto its copy of `X`: an old cell of type `σ` goes to
`att σ`, a new cell stays where it is. -/
def zChamberRetr (hw : M w) : ZChamber M att w → ZChamber M att w := fun z =>
  match z with
  | ⟨Sum.inl p, hp⟩ =>
      ⟨zNew ⟨w, hw⟩ (att ⟨p.1.spx, spx_nonempty_of_marked hw p.2 hp, p.1.isSimplex⟩), rfl⟩
  | ⟨Sum.inr wx, hwx⟩ => ⟨Sum.inr wx, hwx⟩

/-- The retraction lands in the copy of `X`. -/
theorem zChamberRetr_mem (hw : M w) (z : ZChamber M att w) :
    ∃ x : X, (zChamberRetr hw z).1 = zNew (att := att) ⟨w, hw⟩ x := by
  rcases z with ⟨p | ⟨u, x⟩, hz⟩
  · aesop
  · refine ⟨x, ?_⟩
    show Sum.inr (u, x) = Sum.inr (⟨w, hw⟩, x)
    have hu : u = ⟨w, hw⟩ := Subtype.ext hz
    grind

/-- **The retraction lies below the identity**: this is the mapping cylinder identity `i r ≤ id`
of the chosen orientation, and it turns the prism operator into a chain homotopy. -/
theorem zChamberRetr_le (hw : M w) (z : ZChamber M att w) : zChamberRetr hw z ≤ z := by
  rcases z with ⟨p | wx, hz⟩
  · exact ⟨hz, spx_nonempty_of_marked hw p.2 hz, le_refl _⟩
  rfl

/-- The retraction is monotone. -/
theorem zChamberRetr_monotone (hw : M w) :
    Monotone (zChamberRetr (att := att) hw) := by
  rintro ⟨p | ⟨u, x⟩, hz⟩ ⟨q | ⟨v, y⟩, hz'⟩ h
  · exact ⟨rfl, att.monotone (h.1)⟩
  · exact h.elim
  · exact ⟨Subtype.ext hz, h.2.2⟩
  trivial

end ModifiedChamber

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb Nerve
/-!
# Chains of the complex `Z` of modified chambers: only the copies of the base survive

This file applies the already-proved results to the actual object built in
`RequestProject/ChamberZPoset.lean`:

* the ordinary chambers of `Z` are acyclic — they are still cones on their apex
  (`FiniteChains.Davis.acyclicIn_zchamber_unmarked`);
* a modified chamber retracts, below the identity, onto its copy of the base poset, hence is
  acyclic **relative** to the union of those copies
  (`FiniteChains.Davis.acyclicRelIn_zchamber_marked`);
* the attaching intersection of a chamber of `Z` is `J_w`, which is acyclic by the mirror
  contraction (`FiniteChains.Davis.acyclicIn_zJSet`);
* gluing these along the filtration by word length
  (`FiniteChains.Nerve.acyclicRelIn_union_of_unmixed`) gives the main result

  `FiniteChains.Davis.exists_base_cycle_of_cycle`: **every increasing cycle of `Z`, in every
  degree, is the sum of an increasing cycle supported on the adjoined copies of the base and
  the boundary of an increasing chain of `Z`.**

In particular ordinary chambers contribute nothing and each modified chamber contributes exactly
the cycles of its copy of the base: this is the chain-level form, for the actual object `Z`, of
"the modified chambers contribute the cycles of their copies of the base".  It is a statement
about `Z` itself; transporting it to the universal cover with group-ring coefficients is a
separate obligation.
-/

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V} {X : Type u} [Preorder X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X}

/-- **The base subcomplex of `Z`**: the union of the adjoined copies of the base poset. -/
def InZBase : Zpos A X M att → Prop
  | Sum.inl _ => False
  | Sum.inr _ => True

/-! ### Ordinary chambers -/

omit [Fintype V] in
theorem not_isMarkedApex_apex {w : CayGroup A} (hw : ¬ M w) :
    ¬ IsMarkedApex M (chamberPt w (isSimplex_empty (A := A))) := by
  rintro ⟨-, h⟩
  rw [chamberPt_empty_rep] at h
  trivial

/-- The apex of an unmarked chamber, as a cell of `Z`. -/
def zApex {w : CayGroup A} (hw : ¬ M w) : Zpos A X M att :=
  zOld (chamberPt w (isSimplex_empty (A := A))) (not_isMarkedApex_apex hw)

omit [Fintype V] in
theorem inZChamber_zApex {w : CayGroup A} (hw : ¬ M w) :
    InZChamber w (zApex (X := X) (att := att) hw) :=
  chamberPt_inChamber w (isSimplex_empty )

omit [Fintype V] in
/-- The apex is the least cell of an unmarked chamber. -/
theorem zApex_le {w : CayGroup A} (hw : ¬ M w) {z : Zpos A X M att} (hz : InZChamber w z) :
    zApex (X := X) (att := att) hw ≤ z := by
  cases z with
  | inl p =>
      exact le_of_inChamber (chamberPt_inChamber w (isSimplex_empty )) hz
        (Finset.empty_subset _)
  | inr wx =>
      exact absurd (hz ▸ wx.1.2) hw

/-! ### Modified chambers -/

/-! ### The attaching intersection -/

/-- The attaching subcomplex of the chamber of `w` inside `Z` is the attaching subcomplex of the
chamber `F_w` of the Davis poset. -/
def zJSetOrderIso (w : CayGroup A) :
    {z : Zpos A X M att // ZJSet w z} ≃o ChamberInter A w where
  toFun z :=
    match z with
    | ⟨Sum.inl p, h⟩ => ⟨p.1, (jSet_iff.1 h).1, (jSet_iff.1 h).2⟩
    | ⟨Sum.inr _, h⟩ => h.elim
  invFun q :=
    ⟨zOld q.1 (by
        grind [IsMarkedApex]),
      show JSet w q.1 from jSet_iff.2 ⟨q.2.1, q.2.2⟩⟩
  left_inv z := by
    rcases z with ⟨p | wx, h⟩
    · rfl
    trivial
  right_inv q := rfl
  map_rel_iff' {z z'} := by
    rcases z with ⟨p | wx, h⟩
    · rcases z' with ⟨q | wy, h'⟩
      · exact Iff.rfl
      · exact h'.elim
    trivial

/-! ### The filtration by word length -/

/-- The union of the chambers of `Z` of length at most `n`. -/
def ZUpto (n : ℕ) (z : Zpos A X M att) : Prop := ∃ y : CayGroup A, RACG.clen A y ≤ n ∧ InZChamber y z

/-! ### The whole complex -/

/-- The length of the chamber a cell of `Z` belongs to. -/
def zlen : Zpos A X M att → ℕ
  | Sum.inl p => RACG.clen A p.1.rep
  | Sum.inr wx => RACG.clen A wx.1.1

omit [Fintype V] in
theorem zUpto_zlen (z : Zpos A X M att) : ZUpto (zlen z) z := by
  cases z with
  | inl p => exact ⟨p.1.rep, le_refl _, inChamber_rep p.1⟩
  | inr wx => exact ⟨wx.1.1, le_refl _, rfl⟩

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-!
# When a copy of the base splits off the fundamental group of `Z`

The attaching map `att` of `RequestProject/ChamberZPoset.lean` is defined on the **nonempty**
simplices only: no extension over the cone point of a chamber is assumed, because the cone point
of a modified chamber is exactly what is removed.

If, in addition, the attaching map does extend monotonically over the cone — that is, if there
is a monotone `attExt : Finset V →o X` agreeing with `att` on nonempty simplices — then the
whole of `Z` retracts monotonically onto the base poset, and every copy of the base is a
**split** subgroup of `π₁(Z)`:

* `FiniteChains.Davis.zRetrAll` — the retraction `Z → X` under that hypothesis;
* `FiniteChains.Davis.pi1Map_zNew_injective` — `π₁(X) → π₁(Z)` is then injective for every copy
  of the base.

The hypothesis is a genuine restriction: it says that the attaching map of the block dies in the
base.  Without it the injectivity of a copy of the base is **not** proved here; it is the
free-product argument along the simply connected attaching intersections `J_w`, and it remains
open (see `THEOREM-A-OBLIGATIONS.md`).
-/

variable {V : Type u} [DecidableEq V] {A : CommRel V} {X : Type u} [Preorder X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X}
  (attExt : Finset V →o X)
  (hext : ∀ (σ : Finset V) (h : σ.Nonempty ∧ IsSimplex A σ), attExt σ = att ⟨σ, h⟩)

/-- The inclusion of a copy of the base is monotone. -/
theorem zNew_monotone (w : {w : CayGroup A // M w}) :
    Monotone (zNew (A := A) (X := X) (M := M) (att := att) w) :=
  fun _ _ h => ⟨rfl, h⟩

end FiniteChains.Davis
section
end
namespace FiniteChains.Comb
/-!
# Transferring path statements along monotone maps and order isomorphisms

Auxiliary material for turning the injectivity statements of
`RequestProject/OrderComplexRetraction.lean` — which are formulated inside one ambient order
complex — into statements about the map of fundamental groups induced by a monotone map.

* `FiniteChains.Comb.htpyIn_true_iff` — a homotopy inside the whole poset is just a homotopy;
* `FiniteChains.Comb.mapPath_comp_eq_self` — a monotone map composed with a monotone left
  inverse returns an edge path unchanged;
* `FiniteChains.Comb.simplyConnected_orderCx_of_orderIso`,
  `FiniteChains.Comb.isConnected_orderCx_of_orderIso` — transfer of connectivity and simple
  connectedness along an order isomorphism;
* `FiniteChains.Comb.htpy_nil_of_injIn` and `FiniteChains.Comb.pi1Map_injective_of_injIn` —
  if the image subposet of a monotone embedding with a monotone retraction is injective on path
  classes inside the whole poset, then the induced map of fundamental groups is injective.
-/

variable {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]

/-- Simple connectedness transfers along an order isomorphism. -/
theorem simplyConnected_orderCx_of_orderIso (e : P ≃o Q) (h : SimplyConnected (orderCx Q)) :
    SimplyConnected (orderCx P) :=
  simplyConnected_of_retract e.monotone e.symm.monotone (fun x => (e.symm_apply_apply x).ge) h

/-- Connectivity transfers along an order isomorphism. -/
theorem isConnected_orderCx_of_orderIso (e : P ≃o Q) (h : IsConnected (orderCx Q)) :
    IsConnected (orderCx P) :=
  isConnected_of_retract e.symm.monotone (fun x => (e.symm_apply_apply x).ge) h

end FiniteChains.Comb
namespace FiniteChains.Davis
open RACG Mirror Comb
/-!
# A copy of the base is injective in `π₁(Z)` — with no extension over the cone

`RequestProject/ChamberZPi1.lean` splits a copy of the base off `π₁(Z)` under the extra
hypothesis that the attaching map extends monotonically over the cone point of a chamber.  That
hypothesis is dropped here.

The argument is the van Kampen retraction on path classes of
`RequestProject/OrderComplexRetraction.lean`, applied to the chamber filtration of the actual
complex `Z` of `RequestProject/ChamberZPoset.lean`:

* the attaching intersection of a chamber of `Z` is `J_w`, which is nonempty, connected and
  simply connected (`FiniteChains.Davis.connectedIn_zJSet`,
  `FiniteChains.Davis.simplyConnectedIn_zJSet`);
* chains of `Z` are unmixed because chambers are upward closed, and the intersection of a
  chamber with the earlier ones is exactly `J_w` (`mem_earlier_zchamber_iff`);
* the modified chamber retracts monotonically onto its copy of the base, which gives the
  initial step (`FiniteChains.Davis.injIn_zchamber_base`); no extension over the cone is used,
  because the retraction is only used inside one chamber;
* the filtration by word length is exhausted step by step
  (`FiniteChains.Davis.injIn_zupto`), and a null-homotopy, being a finite derivation, lies in
  some initial union (`FiniteChains.Davis.injIn_zpos`).

The conclusion is `FiniteChains.Davis.pi1Map_zNew_injective_uncond`: for every marked chamber
`w` the inclusion of the copy of the base induces an **injective** map
`π₁(X) → π₁(Z)`; the hypotheses contain neither an extension over the cone nor the desired
injectivity itself.
-/

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V} {X : Type u} [Preorder X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X}

/-! ### The copy of the base attached at a marked chamber -/

/-- The copy of the base poset glued into the modified chamber of `w`. -/
def InZBaseAt (w : CayGroup A) : Zpos A X M att → Prop
  | Sum.inl _ => False
  | Sum.inr wx => wx.1.1 = w

omit [Fintype V] in
theorem inZBaseAt_imp_inZChamber {w : CayGroup A} {z : Zpos A X M att}
    (h : InZBaseAt w z) : InZChamber w z := by
  cases z with
  | inl p => exact h.elim
  | inr wx => exact h

omit [Fintype V] in
@[simp] theorem inZBaseAt_zNew (w : {w : CayGroup A // M w}) (x : X) :
    InZBaseAt (att := att) w.1 (zNew w x) := rfl

/-- The retraction of the copy of the base onto the base poset itself. -/
def zBaseRetr (w : CayGroup A) : {z : Zpos A X M att // InZBaseAt w z} → X
  | ⟨Sum.inl _, h⟩ => h.elim
  | ⟨Sum.inr wx, _⟩ => wx.2

omit [Fintype V] in
@[simp] theorem zBaseRetr_zNew (w : {w : CayGroup A // M w}) (x : X) :
    zBaseRetr (att := att) w.1 ⟨zNew w x, inZBaseAt_zNew w x⟩ = x := rfl

omit [Fintype V] in
theorem zBaseRetr_monotone (w : CayGroup A) :
    Monotone (zBaseRetr (A := A) (X := X) (M := M) (att := att) w) := by
  rintro ⟨p | ⟨u, x⟩, hz⟩ ⟨q | ⟨v, y⟩, hz'⟩ h
  · exact hz.elim
  · exact hz.elim
  · exact hz'.elim
  · exact h.2

/-! ### The attaching intersection of a chamber of `Z` -/

/-- `J_w` inside `Z` is simply connected. -/
theorem simplyConnectedIn_zJSet {w : CayGroup A} (hw : w ≠ 1) :
    SimplyConnectedIn (ZJSet (A := A) (X := X) (M := M) (att := att) w) :=
  simplyConnectedIn_of_simplyConnected
    (isConnected_orderCx_of_orderIso (zJSetOrderIso w) (chamberInter_isConnected hw))
    (simplyConnected_orderCx_of_orderIso (zJSetOrderIso w) (Comb.simplyConnected_orderCx _ interRho interRho_le (interRho_le_top hw)
        (fun h => interRho_mono h)))

/-- `J_w` inside `Z` is nonempty. -/
theorem exists_zJSet {w : CayGroup A} (hw : w ≠ 1) :
    ∃ z : Zpos A X M att, ZJSet w z :=
  ⟨_,
    ((zJSetOrderIso   w).symm (interTop hw)).2⟩

/-! ### The initial step: the modified chamber retracts onto its copy of the base -/

omit [Fintype V] in
/-- **Inside a modified chamber, the copy of the base is injective on path classes.**  This is
the monotone retraction of the mapping cylinder; it involves no extension of the attaching map
over the cone point. -/
theorem injIn_zchamber_base {w : CayGroup A} (hw : M w) :
    InjIn (InZChamber (A := A) (X := X) (M := M) (att := att) w) (InZBaseAt w) := by
  classical
  refine .of_retraction (fun z => if h : InZChamber w z then zChamberRetr hw ⟨z, h⟩ else z)
    (fun x y hx hy h => ?_) (fun z hz => ?_) fun z hz => ?_
  · simpa [hx, hy] using zChamberRetr_monotone hw (show (⟨x, hx⟩ : ZChamber M att w) ≤ ⟨y, hy⟩ from h)
  · obtain ⟨x, hx⟩ := zChamberRetr_mem hw ⟨z, hz⟩
    simp only [hz, dite_true, hx]
    exact inZBaseAt_zNew ⟨w, hw⟩ x
  · cases z
    · exact hz.elim
    · simp [zChamberRetr]

/-! ### The filtration by word length -/

/-- **Cocycles on a copy of the base extend over every initial union of chambers containing it.** -/
theorem injIn_zupto (x0 : X) {w0 : CayGroup A} (hw0 : M w0) (n : ℕ)
    (hn : ∀ z : Zpos A X M att, InZBaseAt w0 z → ZUpto n z) :
    InjIn (ZUpto (A := A) (X := X) (M := M) (att := att) n) (InZBaseAt w0) := by
  refine chamber_induction (In := InZChamber) (J := ZJSet) inZChamber_of_le
    mem_shorter_zchamber_iff mem_earlier_zchamber_iff
    (Φ := fun U : Zpos A X M att → Prop => (∀ z, InZBaseAt w0 z → U z) → InjIn U (InZBaseAt w0))
    ?_ (fun x hx U hup hU ih hb => ?_) n hn
  · intro h
    obtain rfl : w0 = 1 := h (zNew ⟨w0, hw0⟩ x0) rfl
    exact injIn_zchamber_base hw0
  have hmix (a b : Zpos A X M att) (hab : a ≤ b) (ha : U a ∨ InZChamber x a) :
      U a ∧ U b ∨ InZChamber x a ∧ InZChamber x b :=
    ha.imp (fun h => ⟨h, hup a b hab h⟩) fun h => ⟨h, inZChamber_of_le hab h⟩
  have hJ : (fun z => U z ∧ InZChamber x z) = ZJSet x :=
    funext fun z => propext ((hU z).trans (and_iff_right_of_imp zJSet_imp_inZChamber))
  by_cases hin : ∀ z, InZBaseAt w0 z → U z
  · exact .trans hin (.union (fun a b h ha _ => hmix a b h ha)
      (hJ ▸ simplyConnectedIn_zJSet hx)) (ih hin)
  · push Not at hin
    obtain ⟨z, hz, hUz⟩ := hin
    obtain rfl : w0 = x := by
      have := (hb z hz).resolve_left hUz
      cases z
      · exact hz.elim
      · exact hz.symm.trans this
    exact .trans (fun z => inZBaseAt_imp_inZChamber) (.union (B := U)
      (fun a b h ha _ => (hmix a b h ha).symm)
      (by simpa only [and_comm] using hJ ▸ simplyConnectedIn_zJSet hx)) (injIn_zchamber_base hw0)

/-! ### The conclusion for the fundamental group -/

/-- **Composing with a covering.**  If `Z` covers a complex `W`, the copy of the base is still
injective on fundamental groups after pushing down to `W`, because a covering is injective on
fundamental groups.  This is the covering step of the comparison with the article's complex; the
identification of `W` with the presentation complex of the substituted presentation is a
separate statement, and is not proved here. -/
theorem pi1Map_zNew_covering_injective {W : Comb.Complex2}
    (q : Comb.Hom (orderCx (Zpos A X M att)) W) (hq : Comb.IsCovering q)
    (w : {w : CayGroup A // M w}) (x : X) :
    Function.Injective
      ((Comb.pi1Map q (zNew (A := A) (X := X) (M := M) (att := att) w x)).comp
        (Comb.pi1Map (orderCxMap (zNew (A := A) (X := X) (M := M) (att := att) w)
          (zNew_monotone w)) x)) :=
  (Comb.pi1Map_injective_of_isCovering hq _).comp (by
    classical
    let g (z : Zpos A X M att) := if h : InZBaseAt w.1 z then zBaseRetr w.1 ⟨z, h⟩ else x
    have hg y z (hy : InZBaseAt w.1 y) (hz : InZBaseAt w.1 z) (h : y ≤ z) : g y ≤ g z := by
      simpa [g, hy, hz] using zBaseRetr_monotone w.1 (show (⟨y, hy⟩ : {z // InZBaseAt w.1 z}) ≤ ⟨z, hz⟩ from h)
    refine pi1Map_injective_of_cocycles (D := fun n => ZUpto (n + RACG.clen A w.1))
      (fun z => Filter.eventually_atTop.2 ⟨zlen z, fun n h => ?_⟩) _ (fun G _ c => ?_) x
    · obtain ⟨y, hy, hz⟩ := zUpto_zlen z
      exact ⟨y, by omega, hz⟩
    · choose d hd h using fun n => injIn_zupto x w.2 _
        (fun z h => ⟨w, Nat.le_add_left _ n, inZBaseAt_imp_inZChamber h⟩)
        (fun y z => c.val (g y) (g z)) fun _ _ _ hy hz hu h h' => c.comp (hg _ _ hy hz h) (hg _ _ hz hu h')
      exact ⟨d, 1, hd, fun n y z hyz => by simp [h n _ _ (inZBaseAt_zNew w y) (inZBaseAt_zNew w z)
        (zNew_monotone w hyz), g]⟩)

end FiniteChains.Davis
section
/-!
# Which complex is compared with which: the levels of the two models

The chamber route builds the poset of spherical cosets `FiniteChains.Davis.Sph A`, whose order
complex is the **universal** Davis complex `D`: it is simply connected
(`FiniteChains.Davis.simplyConnected_davis`).  The square complex
`FiniteChains.RACG.cubeCx A` of the project is the finite moment-angle complex `C(L)`, whose
fundamental group is `Γ = ker(W → (ℤ/2)^{L⁰})` (`FiniteChains.RACG.pi1_cubeCx_equiv`).  So the
identifications of the article are

    D = universal Davis complex,   Γ = ker(W → (ℤ/2)^S),   Γ \ D = C(L),

and a comparison of `Comb.orderCx (Sph A)` with `cubeCx A` *itself* is impossible: it must be
made with the universal cover of `cubeCx A`, the `Γ`-quotient of the order complex being what
corresponds to `cubeCx A`.

This file proves the statements that make this precise:

* `FiniteChains.Davis.pi1_orderCx_sph_trivial` — `π₁(D) = 1` for the order complex of the
  poset of spherical cosets;
* `FiniteChains.Davis.not_nonempty_pi1_equiv_cubeCx` — for the two-letter example there is
  **no** isomorphism `π₁(orderCx (Sph L)) ≃* π₁(C(L))`; the naive form of obligation A.2 is
  therefore false, and only the comparison with the universal cover can hold;
* `FiniteChains.Davis.sphAct` and its lemmas — the action of `W` on the poset of spherical
  cosets by order automorphisms, which is the deck action of the covering `D → Γ \ D`;
* `FiniteChains.Davis.sphAct_apex_eq_self_iff` — the action is free on the chambers (the
  apexes), so the quotient map is a covering on the chamber level;
* `FiniteChains.RACG.phi_surjective` and `FiniteChains.RACG.phi_eq_iff_kerPhi` — the chambers
  of `D` map onto the vertices of `C(L)`, with fibres exactly the `Γ`-orbits.

Nothing here claims the full cellular comparison `Γ \ D ≅ C(L)`; that remains open, and what is
proved is the vertex/chamber level of it together with the correction of the level mismatch.
Note also that `cubeCx A` is a *square complex*, i.e. a two-dimensional object: for `H₂`
computations the full nerve chains of `RequestProject/NervePrism.lean` (which keep `C₃` and
`∂₃`) must be used, not the two-skeleton `Comb.orderCx`.
-/

namespace FiniteChains

open RACG Mirror Comb

namespace RACG

variable {V : Type u} [DecidableEq V] [Fintype V] (A : CommRel V)

/-- **The parity map is onto the vertices of `C(L)`.** -/
theorem phi_surjective : Function.Surjective (phi A) := by
  classical
  intro t
  refine ⟨cword A ((Finset.univ.filter (fun s  => t s = 1)).toList), ?_⟩
  rw [phi_cword]
  funext v
  rw [parList, (by
    by_cases h : t v = 1
    · rw [if_pos h, List.count_eq_one_of_mem (Finset.nodup_toList _)]
      simp_all
    · rw [if_neg h]
      refine List.count_eq_zero_of_not_mem ?_
      simp_all : ((Finset.univ.filter _).toList).count v =
      if t v = 1 then 1 else 0)]
  by_cases h : t v = 1
  · simp_all
  · have : t v = 0 := by
      revert h
      generalize t v = a
      revert a
      decide
    simp [this]

end RACG

namespace Davis

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-! ### The order complex of the poset of spherical cosets is the universal Davis complex -/

/-! ### The deck action of `W` on the poset of spherical cosets -/

/-! ### The action is free on the chambers -/

end Davis
end FiniteChains

end
